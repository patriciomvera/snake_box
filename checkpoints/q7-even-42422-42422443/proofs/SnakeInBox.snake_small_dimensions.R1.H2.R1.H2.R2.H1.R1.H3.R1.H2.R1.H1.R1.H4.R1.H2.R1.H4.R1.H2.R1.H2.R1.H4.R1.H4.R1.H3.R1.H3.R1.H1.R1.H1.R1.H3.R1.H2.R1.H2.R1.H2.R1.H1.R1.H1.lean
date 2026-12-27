import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29398 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 17181376544) (lf 90117)) (node (lf 8486285992611741450374) (lf 8265069173412979130398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 112158508449868) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 86870344810526) (lf 936853188446388286) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 8412553062806469427246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 1035945568885227606) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 7010438366023221690382) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 112159112527948) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 954862084565925940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 936830091722489876) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022454295) (lf 125353252061284) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551768223) (lf 7822338323837052616762) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701911) (lf 124807723647008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8560145016600784257046) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1044943972181000224) (lf 1335443)) (node (lf 12416524453) (lf 963857189192777758) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1026933971449757774) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659625) (lf 8559982881516640485388) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370651179753903570950) (lf 954858787440328750) (lf 7674728343549600366652) (lf 81605370651179753903570950)) (node (lf 3288719401) (lf 954858784554647598) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322190992) (lf 117656066654294) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312605488510795824) (lf 855761998686978062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963857191877664902) (lf 963886877550231636) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124557991190806554) (lf 98964368916532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1022435872199081998) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 7010609506107596963860) (lf 1007707) (lf 1007707))) (node (node (lf 34636696838159) (lf 139646903238780) (lf 34636696838159) (lf 34636696838159)) (node (lf 4765294659) (lf 963872582892437562) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 1022435873809694758) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 84668703834138) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3449251) (lf 1153024869706203172) (lf 319495)) (node (lf 12550758563) (lf 9371972897029367824414) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 8265105231896812109908) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 846777894411141132) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 936856480941473860) (lf 3288473615)) (node (lf 12550824099) (lf 95665833852974) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 8053981274) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 7231970431693979353102) (lf 2007251) (lf 2007251))) (node (node (lf 6107160603) (lf 1026938371845161046) (lf 6107160603) (lf 6107160603)) (node (lf 8389107771) (lf 113255738097718) (lf 8389107771) (lf 8389107771)) (node (lf 8265118743802991411352) (lf 1044959918052671508) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9445881521099734106302) (lf 7231817313704694988822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 270367) (lf 8486313008707584557086) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 102262903865402) (lf 125907840344261) (lf 125907840344261)) (node (lf 17181712592) (lf 17181376635) (lf 17181712592) (lf 17181712592)) (node (lf 3473729) (lf 7674692296060883664922) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1253509) (lf 3506559) (lf 101166881685552) (lf 1253509)) (node (lf 15906152589) (lf 810743598760230958) (lf 15906152589) (lf 15906152589)) (node (lf 100949364644899552838074382) (lf 9371954912317672259668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 102263507845178) (lf 140753058463838) (lf 1543675923)) (node (lf 103916265447589) (lf 963869282075590708) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070630109332) (lf 9371981942711529554020) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131093) (lf 675621310113693716) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093861909) (lf 8926462042) (lf 4093861909) (lf 4093861909)) (node (lf 4228309023) (lf 117656066375734) (lf 4228309023) (lf 4228309023)) (node (lf 1024091) (lf 1022431474957811738) (lf 1024091) (lf 1024091)) (node (lf 3383707) (lf 140747554947094) (lf 3383707) (lf 3383707))) (node (node (lf 10773348921001831055364) (lf 8264979101420431556638) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044291) (lf 1008918473160212556) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 124808529166416) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211601) (lf 101166210138144) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 936852081955274784) (lf 155659)) (node (lf 1384489) (lf 927828392710619166) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8265096221399022469198) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 1035914784774340638) (lf 140750240546878) (lf 11476885643)) (node (lf 97318524477583) (lf 918829989012013102) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 1144031961552732246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 1153003977508569102) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087049461892) (lf 963883579015348302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 963869284625989684) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 7231862348601457147924) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022421519) (lf 126452897808486) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 918836586887086138) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701855) (lf 15234482208) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178789) (lf 1153040261929697302) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3457393) (lf 140751447654432) (lf 1089541)) (node (lf 15637881001) (lf 1008893184392773662) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 113258019897422) (lf 13893197963) (lf 13893197963)) (node (lf 128108541313192) (lf 846753699786391564) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113811198713999) (lf 95666438012974) (lf 8560226102284798001212) (lf 113811198713999)) (node (lf 11879702697) (lf 954858786836348974) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 123152819290202) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1044913185855111182) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 116555749425157) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 102260621656118) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 1022399588717477908) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347516) (lf 7674701299961603538964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86441664369572614550798358) (lf 7600842271570151194654) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14161600707) (lf 1035930175722438714) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 1022425978875985968) (lf 6510338081) (lf 6510338081)) (node (lf 3473719) (lf 828759098794573850) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3219847) (lf 855785095410728998) (lf 1368199)) (node (lf 11879669901) (lf 86869741010974) (lf 11879669901) (lf 11879669901)) (node (lf 936861435992506508) (lf 963886876543598676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 101164465766412) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 117656670355510) (lf 1153049061109858372) (lf 5435957261)) (node (lf 29140480991253) (lf 9371954891426951331886) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385237) (lf 139646433427546) (lf 5973385237) (lf 5973385237)) (node (lf 2023635) (lf 855762000834707470) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776331) (lf 117656670634070) (lf 102815008776331) (lf 102815008776331)) (node (lf 499765) (lf 116554273030198) (lf 499765) (lf 499765)) (node (lf 1008925627771322520) (lf 1022425977131155478) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17249059040) (lf 693636812295585814) (lf 17249059040) (lf 17249059040))) (node (node (lf 270361) (lf 837756396002263070) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 8412643151291691417676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876195) (lf 1044959920737026108) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 891797394923503642) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 125353386082309) (lf 1153025970023153712) (lf 1384593)) (node (lf 1062946280492531852) (lf 954858784151748654) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858267791) (lf 1026937271595335764) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 5682263785514463297550) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 927853682484691020) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7822257255745224917044) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1144039658134372452) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 675621314274443284) (lf 8389566517) (lf 8389566517))) (node (node (lf 499739) (lf 1026943869269082208) (lf 499739) (lf 499739)) (node (lf 8523341855) (lf 7516930102) (lf 8523341855) (lf 8523341855)) (node (lf 8389402701) (lf 137999044821018) (lf 8389402701) (lf 8389402701)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681))) (node (node (lf 15369281699) (lf 837756400431480862) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 112158239834188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1044959922616074328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 846773490995822624) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 936853181466918944) (lf 1204357)) (node (lf 3288670245) (lf 8265096195010743402526) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8265105228598277226574) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 1153002877862707212) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940491) (lf 86870479274014) (lf 108863999950918) (lf 9731940491)) (node (lf 105015105904783) (lf 7896134300734210031662) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858316945) (lf 8486529212276024311894) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 7010456380421731205134) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 1008919575289135182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416516248) (lf 98964100300852) (lf 12416516248) (lf 12416516248)) (node (lf 972895731106496662) (lf 1044959917515800588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 52229017165839) (lf 8322416645) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228259873) (lf 7896161328929044070458) (lf 4228259873) (lf 4228259873)) (node (lf 69825364451407) (lf 17181925408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 792718200034033690) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3424627) (lf 17180639264) (lf 565253)) (node (lf 3959775267) (lf 86869740830750) (lf 3959775267) (lf 3959775267)) (node (lf 5436448837) (lf 1008919574550937678) (lf 5436448837) (lf 5436448837)) (node (lf 1007725) (lf 76972122439692) (lf 1007725) (lf 1007725))) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 1153049060572987452) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 963865985285799982) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1035953265466703962) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 828759097989267470) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 116557159039060) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 102262903357494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509781) (lf 1022413882368851988) (lf 123709622509781) (lf 123709622509781)) (node (lf 14093884496544902398014) (lf 1153040261795479572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014032031895) (lf 8412499010814847860766) (lf 105014032031895) (lf 105014032031895)) (node (lf 55531042086981) (lf 1144016568389943354) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 140754334122032) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 1153018271965249562) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3441021) (lf 1153024869840420902) (lf 335889)) (node (lf 12685025445) (lf 810743594062610478) (lf 12685025445) (lf 12685025445)) (node (lf 1062963875027648652) (lf 1035944469373599828) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056431) (lf 7305757406889440149516) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 8321941509) (lf 140750776680518) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 1026916380874407982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 1035951067114553440) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 882783598598979598) (lf 2056371) (lf 2056371))) (node (node (lf 102265185853578) (lf 123154228576346) (lf 102265185853578) (lf 102265185853578)) (node (lf 12685107381) (lf 116556286296118) (lf 12685107381) (lf 12685107381)) (node (lf 6510305357) (lf 1044959918186889238) (lf 6510305357) (lf 6510305357)) (node (lf 17249059040) (lf 101165136347158) (lf 17249059040) (lf 17249059040))) (node (node (lf 2617548835) (lf 86867458834462) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 954875277229064268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1044959921273897028) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1153035864151556122) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646761) (lf 837756401035460638) (lf 1153040263674527792) (lf 1646761)) (node (lf 1433647) (lf 1026916379263418414) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 116556286525524) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1941733) (lf 7674512145478718750734) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 112159112249420) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 837768495059386420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 126452159676518) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 6936669407425293664276) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093911053) (lf 123154228707424) (lf 4093911053) (lf 4093911053)) (node (lf 69823216705583) (lf 123152819290166) (lf 69823216705583) (lf 69823216705583)) (node (lf 696397) (lf 124805575901216) (lf 696397) (lf 696397)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221))) (node (node (lf 15369412773) (lf 918821191442595870) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 8486529206778466173004) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 140753059471464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 1044931877552914464) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 936856480001851424) (lf 1204359)) (node (lf 11879653543) (lf 9371900839435329765406) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 963883578008715342) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 693631310576697356) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1171471) (lf 95666437537838) (lf 140751985377368) (lf 1171471)) (node (lf 8781505959783715651726) (lf 8486430111093989425198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1035945569556414550) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 1153006176531857422) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532435) (lf 113258624155726) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 1026919678603984948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108003719927611542) (lf 1130488178395004942) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264484952) (lf 936849887495585812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 52228882915351) (lf 8322482181) (lf 52228882915351) (lf 52228882915351)) (node (lf 1441185969645944864) (lf 954865383637680186) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 52232641437727) (lf 1044959919126413348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3457327) (lf 882790193923620890) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3252619) (lf 140749837729828) (lf 1613957)) (node (lf 1532075) (lf 9371954882630858309662) (lf 1532075) (lf 1532075)) (node (lf 114912724082885) (lf 113258020077646) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 7674584201973245181964) (lf 909355) (lf 909355))) (node (node (lf 7600842271574514024582) (lf 1026919680013271092) (lf 7674737355146901635140) (lf 7600842271574514024582)) (node (lf 3691405347) (lf 1026916379263713326) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1144039658134208602) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 846777894545358862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 117656670388310) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 112157702848566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 1022425976996937748) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304358953151) (lf 6493947550754970746902) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 104464276209814) (lf 810734797969588254) (lf 104464276209814) (lf 104464276209814)) (node (lf 117111747289283) (lf 9371954898024021098554) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441489) (lf 12348842078) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 1044936278955327514) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3383707) (lf 855785096081817648) (lf 1253511)) (node (lf 15906349233) (lf 810743596478529582) (lf 15906349233) (lf 15906349233)) (node (lf 52232238784527) (lf 1144030862041104468) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 1153024868095590412) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 140751447769168) (lf 14026940557)) (node (lf 101716973740181) (lf 95665834033198) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 123153624793184) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056518695862450) (lf 1044913185855619086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214813709) (lf 7516930053) (lf 2214813709) (lf 2214813709)) (node (lf 4228341807) (lf 1008923970718318646) (lf 4228341807) (lf 4228341807)) (node (lf 8389353557) (lf 1022420479841370138) (lf 8389353557) (lf 8389353557)) (node (lf 3326211) (lf 891795194289324054) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 1144001175226859550) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 963882476483821644) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705812644037) (lf 124807858077766) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440975) (lf 1153049058291286042) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1812062219) (lf 954849991347306526) (lf 972880885953790012) (lf 1812062219)) (node (lf 34637770711055) (lf 7600896323561772761134) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 1144030862041350228) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523751535) (lf 675618011578810382) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 1035940073541779532) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 927840485325258804) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 139646433460344) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 792714901499150356) (lf 8523817079) (lf 8523817079))) (node (node (lf 172045) (lf 125353251962980) (lf 172045) (lf 172045)) (node (lf 69823216672799) (lf 126452159529014) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 124807186710560) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 140749837615126) (lf 3260687) (lf 3260687))) (node (node (lf 88858040197222780681601030) (lf 918821193455861790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 1035940071998275660) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 6936615359831718608908) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 114361557975072) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 855787287454646304) (lf 155653)) (node (lf 1035920284480454790) (lf 8412643126002923978782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 112158508515404) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403045515) (lf 86870479028254) (lf 972881985465417790) (lf 10403045515)) (node (lf 105015240155307) (lf 837765195719196718) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 117655261102166) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 7231799294908138962958) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136316053) (lf 1144026464464650316) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 954862085371232308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 101164465807372) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 81370168950804) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022454287) (lf 1144039658604183652) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015844126878) (lf 918836584605384762) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690001951) (lf 124807857881120) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359007) (lf 1153025968278323222) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3375473) (lf 140750776483872) (lf 1597587)) (node (lf 15637749925) (lf 963857189729648670) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1035941170838716494) (lf 13758980291) (lf 13758980291)) (node (lf 128108541542600) (lf 1153006176397639692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 95666437832750) (lf 882808887366418492) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 8486457132691753697326) (lf 3288719377) (lf 3288719377)) (node (lf 1008921229322158224) (lf 1144031961553010774) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488242360368) (lf 882783596853854222) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 963857191810515078) (lf 116557158760532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559987) (lf 98964368982068) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882121) (lf 124804099981326) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007675) (lf 7674692292762348781588) (lf 1007675) (lf 1007675))) (node (node (lf 52228882882575) (lf 139647037456508) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 963872583160873018) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1044919782924877850) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3473785) (lf 140748494979108) (lf 581639)) (node (lf 12550758539) (lf 1035914783230836766) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 8412679184486756958292) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 855785093665898508) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 102263507337270) (lf 8560226106682844512324) (lf 5435957263)) (node (lf 12550824083) (lf 1144009971320176686) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 8322416730) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 846754801579950094) (lf 2007219) (lf 2007219))) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 1008919572671742006) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905638552) (lf 140752723279892) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1153061709118619838) (lf 7305604289999667413014) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 6509830175) (lf 810734801861902366) (lf 6509830175) (lf 6509830175)) (node (lf 125908377247941) (lf 1144016568390221882) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589619408) (lf 1022424880169648188) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522881) (lf 846761398649716762) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384581) (lf 3539327) (lf 1044936280431722544) (lf 1384581)) (node (lf 15906349197) (lf 837765192095285294) (lf 15906349197) (lf 15906349197)) (node (lf 114912858300615) (lf 8486529211176512684116) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 1153040261258608652) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 102263507877946) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 98962086740020) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 125352647983204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131061) (lf 828744804740546580) (lf 8121131061) (lf 8121131061))) (node (node (lf 221205) (lf 8926494810) (lf 221205) (lf 221205)) (node (lf 8523341879) (lf 123151745499190) (lf 8523341879) (lf 8523341879)) (node (lf 6510256205) (lf 1130517866014703642) (lf 6510256205) (lf 6510256205)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927599102173188) (lf 8412553054010376405022) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023109831) (lf 1026932871938129996) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 1044959922079203408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 1044926379994693664) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 103360401735712) (lf 548875)) (node (lf 2751782949) (lf 927828392979054622) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 954876378217087054) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 7674512144379207122956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 86870344990750) (lf 936856486981271620) (lf 13624369291)) (node (lf 105015240155279) (lf 918829989548884014) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461298454544) (lf 1008923971792142422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 693632410088325134) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813060) (lf 113258623877198) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416614568) (lf 1008905279020679220) (lf 12416614568) (lf 12416614568)) (node (lf 118211661586583) (lf 1022431474018287628) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 828759098391920660) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121431) (lf 126452897874022) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650795946142) (lf 927843783860142138) (lf 139650795946142) (lf 139650795946142)) (node (lf 52232909938767) (lf 16845094944) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 1044917583902130198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3482023) (lf 1044953867785797664) (lf 106501)) (node (lf 8560118009301034123428) (lf 1026907583170691102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 927853687049044106) (lf 1144027563506221134) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108407095464) (lf 855760899175350284) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 96217938911371) (lf 95666438078510) (lf 1153035866433257532) (lf 96217938911371)) (node (lf 11879702673) (lf 963865983809404974) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 123153356161114) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 140747018076174) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 116557158940756) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 1008908577555300406) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 1022401787740766228) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089087) (lf 8560145015501272629268) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 7822203200455068467230) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14161633475) (lf 102262098313274) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1022431476434206768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 6936768489915630878746) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3375485) (lf 936849888703545382) (lf 1630343)) (node (lf 12684976293) (lf 86869741076510) (lf 12684976293) (lf 12684976293)) (node (lf 8707800064226900869260) (lf 963886876812034132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1044936278015803404) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 125353251864630) (lf 8560226107782356140102) (lf 3288604689)) (node (lf 33538661720085) (lf 8486529190285791756334) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 139646433460314) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1153025967741452302) (lf 2023603) (lf 2023603))) (node (node (lf 837756402512576650) (lf 117656804851798) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107765) (lf 1008922871206674486) (lf 8389107765) (lf 8389107765)) (node (lf 6376087579) (lf 1022431474689376278) (lf 6376087579) (lf 6376087579)) (node (lf 2105598) (lf 8559982887014198624278) (lf 2105598) (lf 2105598))) (node (node (lf 270353) (lf 927828389891850270) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 927853680941187148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 140754334220348) (lf 1892579) (lf 1892579)) (node (lf 3260741) (lf 8560181047596826542106) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646737) (lf 126452897726469) (lf 1153029268558086192) (lf 1646737)) (node (lf 1062952877965000844) (lf 963865983540707374) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967695) (lf 1035944470044786772) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501029) (lf 666610812324053006) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 954875280114745420) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 837768492777685044) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721043) (lf 1144039658134405220) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564533) (lf 693635708623208468) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214764557) (lf 1026943869403299936) (lf 2214764557) (lf 2214764557)) (node (lf 34638576148527) (lf 8053801014) (lf 34638576148527) (lf 34638576148527)) (node (lf 794701) (lf 1044959918455324698) (lf 794701) (lf 794701)) (node (lf 3326217) (lf 792716004097916950) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 9371783745845017919518) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 112158508269644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 127558583386206) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 891809487940616224) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 104459913379872) (lf 1335429)) (node (lf 7046766629) (lf 954849989938020382) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 8412679181188222074958) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 675616912067182604) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758472331) (lf 86870345089054) (lf 1044943977549987910) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 927837186790375470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573321) (lf 1026938370301657174) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 7231817309306648477710) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 1026933973664432206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 98964368736308) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068054) (lf 140752723214348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 846777894948012052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52231030448159) (lf 8926494832) (lf 52231030448159) (lf 52231030448159)) (node (lf 4094042145) (lf 954865381624414266) (lf 4094042145) (lf 4094042145)) (node (lf 52232909873183) (lf 1022408385884373028) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211559) (lf 101165404782618) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3473779) (lf 140753058463776) (lf 1155205)) (node (lf 3959775243) (lf 1144001175227154462) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 1044912086343483404) (lf 892971) (lf 892971))) (node (node (lf 7600770206283894702214) (lf 98964972421172) (lf 8560226103384309628990) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 963865985822670894) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 125351842578522) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 7674638246268285353998) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1144030862041055237) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 1144016568389681206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441764553) (lf 124806918995988) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544365527102) (lf 140747421237268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 783713204097630238) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926090784102505085681668) (lf 8412724206189379584058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288929) (lf 104465953480766) (lf 6510288929) (lf 6510288929)) (node (lf 3473723) (lf 846777895350665242) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3473789) (lf 1153040263003439142) (lf 598033)) (node (lf 11879620749) (lf 6862999539014284247086) (lf 11879620749) (lf 11879620749)) (node (lf 1695823) (lf 116555749474388) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 7674692288364302270476) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 8926494774) (lf 1153049061244076102) (lf 11879456911)) (node (lf 11363716799950764670996) (lf 1035923579323858990) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 117112149942421) (lf 1035951067919859808) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 1153030365788028942) (lf 1859795) (lf 1859795))) (node (node (lf 102264984453258) (lf 125351037190149) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685099188) (lf 116556554731574) (lf 12685099188) (lf 12685099188)) (node (lf 8389402715) (lf 124804904779802) (lf 8389402715) (lf 8389402715)) (node (lf 2105568) (lf 846759197344530454) (lf 2105568) (lf 2105568))) (node (node (lf 11208532131) (lf 1035914782559354910) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 1153040262198132762) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379454317793767374980) (lf 837756401169678366) (lf 140749300285488) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1035923578652377134) (lf 34637904994343) (lf 34637904994343)) (node (lf 936862535504150670) (lf 116556554960980) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941709) (lf 666610816484802574) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 1008918475643289676) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 918833286070501428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1144040757646000230) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 693635712783958036) (lf 16443416757) (lf 16443416757))) (node (node (lf 270349) (lf 123152819290119) (lf 270349) (lf 270349)) (node (lf 69823216705567) (lf 123153624596534) (lf 69823216705567) (lf 69823216705567)) (node (lf 1024085) (lf 124805710135328) (lf 1024085) (lf 1024085)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 8265060166213724373022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 1026932872743518284) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 140754334580840) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227993) (lf 140749299908640) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204363) (lf 3539303) (lf 1044942872669356064) (lf 1204363)) (node (lf 12416524455) (lf 963857187716382750) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 963883578277150798) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 828747003226963980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43433863553039) (lf 837765197128482862) (lf 17181376606) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 927837188803641390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229322191048) (lf 1035945570093285462) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129454063665) (lf 792711602964267022) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 711652314142883974) (lf 113258758373454) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 1026919679140855860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 124804099473422) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 101165002637332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 34636696870927) (lf 8926494840) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926021586976) (lf 954865383906115642) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825364418591) (lf 140752723410980) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 891797393312579610) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3375481) (lf 7305757420083579682852) (lf 1105927)) (node (lf 1400971) (lf 8486529181489698734110) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 113258020143182) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 828759097855049740) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 98964972896308) (lf 891820484667686980) (lf 1187857)) (node (lf 12550840499) (lf 1035923578652672046) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 126451354222682) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023669) (lf 855785093800116238) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 117656804606038) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 112158508154934) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 1022431474555158548) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358887615) (lf 828747003898052630) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 104464276209806) (lf 6862999530218191224862) (lf 104464276209806) (lf 104464276209806)) (node (lf 125907840311491) (lf 1026922977944174650) (lf 125907840311491) (lf 125907840311491)) (node (lf 140752589619408) (lf 127558584041576) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375425) (lf 140749837647898) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384583) (lf 3408255) (lf 882806693846089776) (lf 1384583)) (node (lf 15906250893) (lf 8412526041208705155118) (lf 15906250893) (lf 15906250893)) (node (lf 52232104501263) (lf 8412724220483030745172) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 1153029266142167052) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 1153049061915164752) (lf 14027202705)) (node (lf 103915996995749) (lf 95665834098734) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 1144037459111149664) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 140747018584078) (lf 2007157) (lf 2007157))) (node (node (lf 4093911067) (lf 8926396506) (lf 4093911067) (lf 4093911067)) (node (lf 4228341791) (lf 1035945568885194806) (lf 4228341791) (lf 4228341791)) (node (lf 745557) (lf 1130506870898262042) (lf 745557) (lf 745557)) (node (lf 3416479) (lf 936831191234117654) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 7527109338470707314718) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8486466156383682871372) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 1044959921408114758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457359) (lf 101166075904032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597722763) (lf 954849991481524254) (lf 103366441812028) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 7822257252446690033710) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 1144030862041382996) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 6493929531958414721038) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801155093) (lf 112159112429644) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680279) (lf 927840487606960180) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 1022398488668962828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 101165002129428) (lf 8121147495) (lf 8121147495))) (node (node (lf 499733) (lf 125353386180708) (lf 499733) (lf 499733)) (node (lf 105015911243935) (lf 8322416694) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701915) (lf 138001326243872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 846759199626461206) (lf 3326223) (lf 3326223))) (node (node (lf 88859811084653856798556166) (lf 918821193724297246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1035940072535146572) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 7674485122781442850828) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 118759604551712) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 882808885621522464) (lf 548869)) (node (lf 1035923583082487942) (lf 8486430102297896402974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 1144026463994871884) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 1008893186875850782) (lf 104465953439806) (lf 11476787339)) (node (lf 97318524510351) (lf 837765196524503086) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 117655797973078) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 675618015739559950) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 954876379626373198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 963869282344288308) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 124806918930444) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 1044916484389994516) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121435) (lf 1144039658738401380) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796044462) (lf 918836586081779770) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701903) (lf 124808529051680) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408159) (lf 936831192174034966) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3408241) (lf 114355518177312) (lf 1597603)) (node (lf 12416589993) (lf 963857189998084126) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 113257214591054) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 792710503452639244) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723245044590043142) (lf 1026916381478387758) (lf 1153029269363392572) (lf 81605370723245044590043142)) (node (lf 7583703087) (lf 954858786031042606) (lf 7583703087) (lf 7583703087)) (node (lf 1008921229187940496) (lf 1026943867054456922) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312604388730732592) (lf 936826793187606542) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910037) (lf 1026937272199315540) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559979) (lf 1144013269855338548) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882073) (lf 137998239514638) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089211) (lf 8560136008302017871892) (lf 2089211) (lf 2089211))) (node (node (lf 52231030431767) (lf 6641611579735509680158) (lf 52231030431767) (lf 52231030431767)) (node (lf 13624713411) (lf 1008908577555562554) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 140752723427366) (lf 6510338137) (lf 6510338137)) (node (lf 3408183) (lf 140747823382554) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3539321) (lf 1153049058962374692) (lf 1171591)) (node (lf 11879669925) (lf 1035914783767707678) (lf 11879669925) (lf 11879669925)) (node (lf 130305886822541) (lf 8486466160781729382484) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 882806691430170636) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 112159112134710) (lf 1153035866970128452) (lf 2214731789)) (node (lf 837768498751226002) (lf 1008901981559586862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 139646433362010) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 8560136005003482988558) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 117656670568534) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 113257751363638) (lf 68723570860085) (lf 68723570860085)) (node (lf 977398781112287384) (lf 1022401787874983958) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153061709118554302) (lf 7674539171474529533974) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2214846481) (lf 810734802667208734) (lf 2214846481) (lf 2214846481)) (node (lf 7822338331541218279556) (lf 927853679464792140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 1153024869035114522) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 102263507337223) (lf 140749837828144) (lf 1646725)) (node (lf 846773498378748044) (lf 918829986595913774) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912858300559) (lf 1026937270790029396) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 140746884366348) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 1144016568860000314) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 98964368441396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 1144039658134306916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566565) (lf 7674521155976508391444) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093861901) (lf 9060712538) (lf 4093861901) (lf 4093861901)) (node (lf 4228243487) (lf 125351037190198) (lf 4228243487) (lf 4228243487)) (node (lf 8389402709) (lf 1130522264061280282) (lf 8389402709) (lf 8389402709)) (node (lf 3211529) (lf 1153012774138593302) (lf 3211529) (lf 3211529))) (node (node (lf 11342749859) (lf 837756399626174494) (lf 11342749859) (lf 11342749859)) (node (lf 7896134315035445444742) (lf 1035940071327088716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 140754334384208) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260753) (lf 140748628738080) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 1044938474622779424) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9371873817837565493278) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 954876379022393422) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 666609716973174796) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 86870479208478) (lf 140750643200068) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 918829989817319470) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 1008923972597448790) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 6493947546356924235790) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 113258758094926) (lf 1237015) (lf 1237015)) (node (lf 12416614552) (lf 1035926877187555380) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 6936768486617095995412) (lf 17114783975) (lf 17114783975))) (node (node (lf 52229017165847) (lf 126452763689062) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228358193) (lf 927843785873408058) (lf 4228358193) (lf 4228358193)) (node (lf 69825364451415) (lf 127558583386144) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 140747555454998) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3359091) (lf 140751984590880) (lf 172037)) (node (lf 1400875) (lf 86868935524382) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8486511193479468286030) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 882782497342226444) (lf 909421) (lf 909421))) (node (node (lf 113810124955787) (lf 95665833492485) (lf 1153040264479834172) (lf 113810124955787)) (node (lf 97318457376912) (lf 8265105211006091182126) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586627) (lf 123153624596570) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 7305658328797149446158) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 116555749425159) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 1026922976333217846) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297584074776) (lf 124804502126612) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544902529118) (lf 8560226080294565445652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 7895990176750040891422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8338874188302428700867) (lf 102262635184186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1044959919931719728) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 7010555466210603302938) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3391869) (lf 1044936279760633894) (lf 139271)) (node (lf 11476967565) (lf 1144001175227400222) (lf 11476967565) (lf 11476967565)) (node (lf 1062963875027697804) (lf 1008922871206723668) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941675) (lf 140749837533196) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 8926396470) (lf 1153035867104346182) (lf 5436088337)) (node (lf 11363716799950764785700) (lf 1026916380069101614) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5704818709) (lf 8486529217773582450784) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 7305793436785970806798) (lf 2056419) (lf 2056419))) (node (node (lf 86871821664394) (lf 117656066375685) (lf 86871821664394) (lf 86871821664394)) (node (lf 1024061) (lf 1035944469373550646) (lf 1024061) (lf 1024061)) (node (lf 104576584825607806998102042) (lf 1022435872735952918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059040) (lf 1153006177068728342) (lf 17249059040) (lf 17249059040))) (node (node (lf 794657) (lf 954849988058726430) (lf 794657) (lf 794657)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 138001460740158) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 936833391197290522) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 9060614149) (lf 1153030368069730352) (lf 1384601)) (node (lf 1062952877562298508) (lf 95663551856686) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 113813078204559) (lf 1035944470581657684) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 828743704826249230) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 963882479369502796) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 8412553066105004310580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 126452159610982) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 6493947549655459119124) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093911061) (lf 1035951068523839584) (lf 4093911061) (lf 4093911061)) (node (lf 69823216705591) (lf 8322236470) (lf 69823216705591) (lf 69823216705591)) (node (lf 1024097) (lf 140752723329050) (lf 1024097) (lf 1024097)) (node (lf 3178765) (lf 846777895082229782) (lf 3178765) (lf 3178765))) (node (node (lf 12148088997) (lf 7600977379558972555294) (lf 12148088997) (lf 12148088997)) (node (lf 8486466157489704943750) (lf 1144026463994593356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 17181728862) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473751) (lf 936845484885409824) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1044939574134423584) (lf 1597573)) (node (lf 7046832169) (lf 954849990474891294) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 8486466157483194499150) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 6936651388628737638412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758505101) (lf 86870479306782) (lf 140751448506448) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 8265069182209072152622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 1026938370838528086) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 693632414249074702) (lf 16040714415) (lf 16040714415))) (node (node (lf 118207768879251) (lf 113258624057422) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 1144013269855060020) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583272) (lf 855785094202769428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 17044242358287) (lf 8322416647) (lf 17044242358287) (lf 17044242358287)) (node (lf 175926021685296) (lf 8412670162993851039802) (lf 175926021685296) (lf 175926021685296)) (node (lf 69825364451359) (lf 1022420480512458788) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 846761396367786010) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3506547) (lf 828759099465662500) (lf 1220741)) (node (lf 1433771) (lf 8412724190796216795166) (lf 1433771) (lf 1433771)) (node (lf 5436448781) (lf 1026933973060452430) (lf 5436448781) (lf 5436448781)) (node (lf 909411) (lf 140746883858444) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 98964972716084) (lf 8560262132181328658494) (lf 7600842263877932630150)) (node (lf 3557187619) (lf 963865986091106350) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 125352379449434) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 792711606051405838) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 1144030862511161428) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 112156226453558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764505) (lf 1022420479438716948) (lf 119311441764505) (lf 119311441764505)) (node (lf 115457101795695841518534718) (lf 1153049057888632852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 783713204634501150) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 1008908578629353530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510223393) (lf 124807724597316) (lf 6510223393) (lf 6510223393)) (node (lf 3506491) (lf 855785094605422618) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 1153049059096592422) (lf 79791760605869320014184452)) (node (lf 15906250917) (lf 7600869301964008489006) (lf 15906250917) (lf 15906250917)) (node (lf 52232238784583) (lf 116556286345300) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 846753702068322316) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 139646903238710) (lf 1153040265822011472) (lf 14026940559)) (node (lf 103916265447603) (lf 1035923579860729902) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704738771141) (lf 123153624727648) (lf 134704738771141) (lf 134704738771141)) (node (lf 1859763) (lf 8560226076996030562318) (lf 1859763) (lf 1859763))) (node (node (lf 837756402512576650) (lf 125353251864666) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 1144030862041055286) (lf 1564735) (lf 1564735)) (node (lf 794715) (lf 137999044313114) (lf 794715) (lf 794715)) (node (lf 3195139) (lf 855766396733489174) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 86869472100382) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 954875278705459276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 1044919782925385754) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 927828393583034398) (lf 882808893406216252) (lf 1138699)) (node (lf 26941189316623) (lf 95665028251694) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 1144030862041284692) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1026932874152804428) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 918833287546896436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8322482288) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705476960436) (lf 8559982885914686996500) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 499745) (lf 123154228805728) (lf 499745) (lf 499745)) (node (lf 34638307647519) (lf 125352647884854) (lf 34638307647519) (lf 34638307647519)) (node (lf 1024077) (lf 124806381305888) (lf 1024077) (lf 1024077)) (node (lf 3211535) (lf 972878684648833046) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 8412634118803669221406) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1026932873280389196) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 5460875833932270125068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 103366441533472) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 140750642249760) (lf 1335435)) (node (lf 15637749927) (lf 8265105202209998159902) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 9371909873022863589454) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 6936669403027247153164) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 918829990421299246) (lf 140753059119208) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 927837189072076846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8265082710607389065360) (lf 1035945570361720918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 101164599476238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7895918115861830975622) (lf 1144027563976278094) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 1026919679409291316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 137998239006734) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1044936278552674324) (lf 1024123) (lf 1024123))) (node (node (lf 52228882915343) (lf 8322482183) (lf 52228882915343) (lf 52228882915343)) (node (lf 175925887369248) (lf 963872580879171642) (lf 175925887369248) (lf 175925887369248)) (node (lf 69825364353055) (lf 1022413883576811558) (lf 69825364353055) (lf 69825364353055)) (node (lf 3391797) (lf 936833390257373210) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3408249) (lf 7674692301558441803812) (lf 122887)) (node (lf 11745452195) (lf 1026907584512950302) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 1144027563506499662) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 98964972961844) (lf 8560181070686570725444) (lf 1140973581)) (node (lf 12148170915) (lf 95665028546606) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 126451891093594) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 101164599984142) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 1008923973335646294) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 954876376337989686) (lf 4094124085) (lf 4094124085)) (node (lf 123709622493337) (lf 1022435872601735188) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388927) (lf 6936669408524805292054) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 104464276177038) (lf 7600869293167915466782) (lf 104464276177038) (lf 104464276177038)) (node (lf 125908377182403) (lf 1035930177198932026) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101264080) (lf 17181376611) (lf 15101264080) (lf 15101264080)) (node (lf 3408193) (lf 7010609509406131847194) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646727) (lf 3441023) (lf 936849889374634032) (lf 1646727)) (node (lf 12684927117) (lf 8486313017503677579310) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644900102929465414) (lf 8486511196778003169364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 7674737324360576057356) (lf 2056363) (lf 2056363))) (node (node (lf 936845489248256140) (lf 102263507779642) (lf 140751984640088) (lf 936845489248256140)) (node (lf 103915996995733) (lf 1144009971320422446) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070630109380) (lf 1035953266674679908) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389599349) (lf 1153049057485979662) (lf 8389599349) (lf 8389599349))) (node (node (lf 270363) (lf 7516930055) (lf 270363) (lf 270363)) (node (lf 8523341883) (lf 117655261069366) (lf 8523341883) (lf 8523341883)) (node (lf 8389353549) (lf 1130507970409906202) (lf 8389353549) (lf 8389353549)) (node (lf 3514795) (lf 82469680578582) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 7822257243650597011486) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 963882477960216652) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 140752723689542) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490127) (lf 936838887815544864) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10403029131) (lf 963857190602063902) (lf 1044938479991849020) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 837765194242801710) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1008923970718351446) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 828744804337893390) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 112159112495180) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 7896161325630509187124) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1022401787203895308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 846758097832902676) (lf 8121147479) (lf 8121147479))) (node (node (lf 499725) (lf 125353252028516) (lf 499725) (lf 499725)) (node (lf 140200551866543) (lf 8322482230) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034719) (lf 124807320944672) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 1153024868766679062) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 7896134291938117009438) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1035940072803582028) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 5682263784414951669772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440987) (lf 12348801056) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 891816085010481184) (lf 90119)) (node (lf 1035923583015338118) (lf 927828392173748254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 954876376740692046) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 7010429357724455305228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 1026907585519583262) (lf 1044939579503476798) (lf 13624270987)) (node (lf 105015240155303) (lf 918829987535618094) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 117656066408534) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 8559964868217642598414) (lf 8523735087) (lf 8523735087))) (node (node (lf 954846693886673028) (lf 963883578881130574) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 8486466143189543338036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 140747420729364) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165851) (lf 126452763590758) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044446) (lf 918836586618650682) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332689936415) (lf 124809065988128) (lf 53332689936415) (lf 53332689936415)) (node (lf 3522847) (lf 1153035863883120662) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 1044949469739221024) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 9371909846634584522782) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 113257751461966) (lf 13893198019) (lf 13893198019)) (node (lf 1049465172316979368) (lf 101164465258508) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124972175) (lf 1035923580733145134) (lf 1153030368875036732) (lf 113810124972175)) (node (lf 7583703057) (lf 954858786567913518) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 1035951066443415642) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 78071634067470) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1035944471454072916) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 954865381221548086) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 1044959917650018318) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 1153024868632461332) (lf 2056379) (lf 2056379))) (node (node (lf 52231030431759) (lf 7527055295275178770462) (lf 52231030431759) (lf 52231030431759)) (node (lf 13624729795) (lf 1026922976333479994) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 101166881726512) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 1153012774407028762) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3187075) (lf 828759099599880230) (lf 1237127)) (node (lf 12685025451) (lf 1035914784036143134) (lf 12685025451) (lf 12685025451)) (node (lf 1062963875027697860) (lf 963886876006727764) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941731) (lf 936849886958714892) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 116557158711350) (lf 140750642462788) (lf 3288473613)) (node (lf 1482805) (lf 1008901982364893230) (lf 1482805) (lf 1482805)) (node (lf 5973385285) (lf 8322482266) (lf 5973385285) (lf 5973385285)) (node (lf 2023651) (lf 1153024868229808142) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 117656804786262) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107771) (lf 113258019799094) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 124804636344342) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678910) (lf 7969687076654419230742) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6509830175) (lf 9371756724247253647390) (lf 6509830175) (lf 6509830175)) (node (lf 8412634141899923931268) (lf 8265069198701746569292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 138001326522428) (lf 843875) (lf 843875)) (node (lf 3195205) (lf 855768597904474138) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 113258757996549) (lf 1153024870511509552) (lf 1253521)) (node (lf 1062952877965000868) (lf 927837185984872494) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967751) (lf 1026937271326900308) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 1153049057351761932) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 927853682350473292) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 7527109350565335220276) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070629994644) (lf 125352648048740) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 221197) (lf 139646903238746) (lf 221197) (lf 221197)) (node (lf 8523341871) (lf 126450683035702) (lf 8523341871) (lf 8523341871)) (node (lf 794709) (lf 124804905287706) (lf 794709) (lf 794709)) (node (lf 3227913) (lf 828759098526138390) (lf 3227913) (lf 3227913))) (node (node (lf 12148056227) (lf 837756400163045406) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 112157702963276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 124809066037336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342673) (lf 101166881308704) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 140750105313312) (lf 1138821)) (node (lf 7046766631) (lf 954849988461625374) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 963883575995449422) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 8559955859918876213260) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 86870345056286) (lf 972886383511928902) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 7822347324439237607470) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573325) (lf 9371954913417183887446) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 828747003361181710) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 1008919575154917454) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 98963563429940) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068102) (lf 137998105296908) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783959) (lf 8560081965106489327636) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636831121423) (lf 126452897906790) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228358177) (lf 927843786141843514) (lf 4228358177) (lf 4228358177)) (node (lf 52232909938719) (lf 17181728800) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309861) (lf 1153049058022850582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3391859) (lf 127550328913952) (lf 303109)) (node (lf 3959808043) (lf 86869472395294) (lf 3959808043) (lf 3959808043)) (node (lf 5436448843) (lf 1008919573745631310) (lf 5436448843) (lf 5436448843)) (node (lf 893027) (lf 936825693675978764) (lf 893027) (lf 893027))) (node (node (lf 113811198828687) (lf 95666438111278) (lf 140750105591868) (lf 113811198828687)) (node (lf 1466419) (lf 8486466139891008454702) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1144037459110920282) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 1153012773601722382) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 116557159006292) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 102262634922038) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 1022407285298987028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544902529086) (lf 1153035863748902932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421577519247) (lf 783713202621235230) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 102262903619642) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 140752723509296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 8560081968405024210970) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3416479) (lf 140749837746214) (lf 204817)) (node (lf 12684976269) (lf 1144001175227432990) (lf 12684976269) (lf 12684976269)) (node (lf 1062962225558880396) (lf 1026937269984641108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958115) (lf 7010609501709550452748) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 8926462006) (lf 1153040265150922822) (lf 5436219409)) (node (lf 11363716799950764785684) (lf 1026916380605972526) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311307530437) (lf 1026943867859796064) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 7674728318260832927758) (lf 2056403) (lf 2056403))) (node (node (lf 102265185853586) (lf 1144031962022789206) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107765) (lf 116555749425206) (lf 8389107765) (lf 8389107765)) (node (lf 6510305365) (lf 124804636852246) (lf 6510305365) (lf 6510305365)) (node (lf 17249059040) (lf 792716001010778134) (lf 17249059040) (lf 17249059040))) (node (node (lf 6509830161) (lf 963857187447685150) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 927853681746493516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 8560226083593100328986) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 86870344515614) (lf 1153035865627951152) (lf 1646745)) (node (lf 1062952877964951692) (lf 1008901980485500974) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405532684431) (lf 1035944470850093140) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 6936642382528994508814) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 963882479503720524) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 837768494254080052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1144040757645934694) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 828747003763834900) (lf 16443547861) (lf 16443547861))) (node (node (lf 270357) (lf 123152819290117) (lf 270357) (lf 270357)) (node (lf 34638576082975) (lf 139646433181750) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389304397) (lf 140754333941786) (lf 8389304397) (lf 8389304397)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149))) (node (node (lf 15369314469) (lf 7896125284738862252062) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 1008918475039309900) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 17181925470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 96763331870752) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 140750239547424) (lf 1138823)) (node (lf 11342766245) (lf 954849990743326750) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 963883577471844430) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 7969669056758351577100) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918813498284261508) (lf 810743599364210734) (lf 118759604600920) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 8412643134799017001006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1026938371106963542) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 8559982882616152113166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 113258624122958) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 1008905280899776564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270018969750) (lf 1022399588314824718) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1693419988264583256) (lf 882806691967041556) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 34636696870935) (lf 139646903238768) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926021685280) (lf 954865383100809274) (lf 175926021685280) (lf 175926021685280)) (node (lf 69825364418639) (lf 1022431475628900388) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440943) (lf 855768595756744730) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1351813) (lf 3539315) (lf 936849888569327652) (lf 1351813)) (node (lf 1400995) (lf 1008893186271871006) (lf 1400995) (lf 1400995)) (node (lf 5167947789) (lf 1035941172315209806) (lf 5167947789) (lf 5167947789)) (node (lf 909387) (lf 7231862344203410636812) (lf 909387) (lf 909387))) (node (node (lf 7600842271574581174406) (lf 1008905281503756340) (lf 140750239809598) (lf 7600842271574581174406)) (node (lf 3959873587) (lf 1008901980485795886) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 125352647884890) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1144030862041055239) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1035940071326974006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 1022424877485293588) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358953199) (lf 693636808134836246) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 87421510402190) (lf 783713204902936606) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926681115943860034904068) (lf 1008908579434659898) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332287299617) (lf 124807858815046) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 101165405290522) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3359103) (lf 846777896827060272) (lf 1187975)) (node (lf 12685025421) (lf 7896017207143898185774) (lf 12685025421) (lf 12685025421)) (node (lf 44535523106831) (lf 116556554780756) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 8560136003903971360780) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 954865384510095418) (lf 1044949469739335760) (lf 11879456909)) (node (lf 101716973740197) (lf 1035923580129165358) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1144037459111051360) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 1153035863346249742) (lf 1728691) (lf 1728691))) (node (node (lf 2214813717) (lf 125351037190151) (lf 2214813717) (lf 2214813717)) (node (lf 4228341815) (lf 117653784674358) (lf 4228341815) (lf 4228341815)) (node (lf 6107603021) (lf 124806919045146) (lf 6107603021) (lf 6107603021)) (node (lf 3293443) (lf 882787994900365334) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 86869740535838) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 954875279510765644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 140747823890458) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006739467) (lf 927828393717252126) (lf 936852088934760508) (lf 1006739467)) (node (lf 34637904994319) (lf 95665833558062) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656526) (lf 116556555026516) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211047) (lf 5682272792713718054926) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 1026932874287022156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 918833288352202804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 139646433460336) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 1153006176934510612) (lf 2023543) (lf 2023543))) (node (node (lf 4093812749) (lf 1035953267681312868) (lf 4093812749) (lf 4093812749)) (node (lf 69823216672815) (lf 126451891093558) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 15235219488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 101165136855062) (lf 3244303) (lf 3244303))) (node (node (lf 56628540203047) (lf 8486421095098641645598) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1026932873548824652) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 639588115048153100) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 104465953177632) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597579) (lf 3457387) (lf 936857579513495584) (lf 1597579)) (node (lf 11879653541) (lf 8486466131094915432478) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1008919572671840334) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642281) (lf 693631314737446924) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81604190059559036492267526) (lf 927837189676056622) (lf 1153025970828460092) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 7896161322331974303790) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 117656066588758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510992432) (lf 846754799298019342) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 963886877416013908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 1035926878664048692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 1022413881966198798) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 140749837598740) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431771) (lf 139646903238776) (lf 52231030431771) (lf 52231030431771)) (node (lf 1597507) (lf 963872582355566650) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 1022431475763118118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 972862187813208090) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3424633) (lf 8560136017098110894116) (lf 188423)) (node (lf 12550791339) (lf 1026907584781385758) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 963886874530332756) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007659) (lf 1153018271025725452) (lf 1007659) (lf 1007659))) (node (node (lf 2214731791) (lf 98964972994612) (lf 1153030369411907652) (lf 2214731791)) (node (lf 12148170899) (lf 95665565417518) (lf 12148170899) (lf 12148170899)) (node (lf 5973385299) (lf 126452159529050) (lf 5973385299) (lf 5973385299)) (node (lf 2007267) (lf 140749837549582) (lf 2007267) (lf 2007267))) (node (node (lf 3959676955) (lf 1026938371710943318) (lf 3959676955) (lf 3959676955)) (node (lf 499771) (lf 963883575726948406) (lf 499771) (lf 499771)) (node (lf 1008925627905638600) (lf 124804502634516) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1153061709118619886) (lf 7010456384819777716246) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 855771350710796430) (lf 8412526032412612132894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 102262903799866) (lf 117111747322053) (lf 117111747322053)) (node (lf 17181712600) (lf 17181728952) (lf 17181712600) (lf 17181712600)) (node (lf 3440961) (lf 7231970438291049119770) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187973) (lf 3473791) (lf 972878686393663536) (lf 1187973)) (node (lf 15906349221) (lf 810743598491795502) (lf 15906349221) (lf 15906349221)) (node (lf 100949364644900102929432590) (lf 1008922873085821012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1663147) (lf 936825694615896076) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 102263641997370) (lf 1153049062452035672) (lf 1204243)) (node (lf 99517816152213) (lf 1144009971320455214) (lf 99517816152213) (lf 99517816152213)) (node (lf 972894631594852500) (lf 1035953266943115364) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131109) (lf 5682272796012252938260) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812111373) (lf 8053800965) (lf 1812111373) (lf 1812111373)) (node (lf 4228309039) (lf 117655797940278) (lf 4228309039) (lf 4228309039)) (node (lf 745549) (lf 1022424877887946778) (lf 745549) (lf 745549)) (node (lf 3547567) (lf 1044917583901622294) (lf 3547567) (lf 3547567))) (node (node (lf 10773132748219717271556) (lf 837756398149779486) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127007486173379) (lf 963882478765523020) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705543946405) (lf 1022435876628267088) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178833) (lf 1044925280483049504) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11476770955) (lf 963857190736281630) (lf 140750106329148) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 8264979110216524578862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 1026938369496268886) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 6936651389728249266190) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235091) (lf 112159246712908) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 954862083089530932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 124803965255692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 855765297221861396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 125353386246244) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 139646433460278) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001999) (lf 138001460477984) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 855766398881218582) (lf 3227927) (lf 3227927))) (node (node (lf 783718705347707014) (lf 927828390697353246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 112158240014412) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 666609712812425228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 127555697704992) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p29398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e022921ea4371c7490d52198e3a4862400c049100148be058922d810a021c330522b87d217341d486d8a453384c770815f1e6d489e32c824304821b6425bc4b70972009a912c6590cae02348a952238046006c21552218cfe17c290fc0d508ca487604380b2a4371c843918baea4331c8438f8ccaa42f012c28852158b8a171c66f51cb803e10a48e545718ae22f5c2ad8bea9c1b05bc0b98e0ca42738ac0bc8efe9eaf3a2c6fb815f1cd53a8e7518f57032a3e62908c017003205322b8c5710abe315a907c1c1039a28da906c5c70d061c24906520b845e0dc4905520d83ee17c2905c6870e5f1c7439752098dca19ac394c71d0e51481e0af8d52a1c7438c1cb5205845e44c2901c1f723e543b611790eca403091c330512b9e0e38d40af8fa48e5f1ca4895872e8fb720ac3ed51ff8b1a1cb28fed1fb1c52057c7ca51fb82ae05ac70e51f990aa1d7c1ca45018a021b628fbc2b3059947d640b91f385620bfa8f8c27d23df1e643d951ed8416368a8f5c65504d147a681c85d32119479e87b87baa3cb0734818480f9056203a1c4c7250e4e0a2c1c451e38cfe17ba3b3c8390ece01528dec055237a077a8f0c13300e5477e1438200a3bb1fc43bec8470ef920be427882f0d712f4e2a98bd2a3b731342b78be097a715742ac8bd2a3b347642bb85790af630728ecd1d91866162c64751d98b1a164460851d7983e165c63e51d5991215fc61551d38b02161460745638ac6474c5f7855718bd474e2a7855117ad158e6568beb0ac6315a8e8c54b1461473e09a811aa39b336c656858d1919472e1f4847aa3930acc15b8ae4a38f0c0442e87a790821e9a8e2c6eb1063210441886b88f3b213c3ce4773908e1dca8d9d1c52366321a8e2c58d0b2e30a28e1c7ad0f651dbe424876ea3830d2c1a08aec92d725a44b58072a37f01540f091bd8f161d928ddc52f0ed301543b487f48fe71fcc41c87e2a373011414e478d90721e324c2c983130a01ca8dbc0d500e546d6871839482a304ec039414f82a2006c0a751b38b22306a273c31d0f6e153226fc4df0d82139a8d8c3a9074613728d7c06f094546b616182c122b9458e392869322c51ede3db87c510051d06392870d0d161d028d5c72306da45ca8ccc70b23311fae42087ea8fbb202c3ee51a9a18e174c82151a781b601ca42bc7c50f6d205e3d487ad9056205a397c8570f5a1c7c39786b30631469687b884aa34707d48d0c69f233f0a7c14a51318e460d5c898519d86b6439289bc5c7226d466e380867f0e5946660878306a32f0f3c2f751958c0e1a7a8c9c225062546462108446a31f1da402a518d844618a28c5c4ab09f945ee298917aa3131c9c1be8744903f19e43964643903e190a426c70f0e7d06ae0e0810f013a06aa3adc75b1099461e23f86a0a30b05741cc5183847e19828c0c727047e0df434987470d960ce28bfc0af08ed45f61e18446a2f712c428951798d861b5c27051778e4e08fc1be869306621b2c3a347f990b21fe2399c71f0e6545d6426884f0f7945ce3828730a2e303b40a6454381da048a29fc53f00de150a8b7c4b3096a009a28bc72706fe1d1a288c5170d9214428b6c6870e3e1c141bb872ea2d710a42138026a2d31c7c380867f0e5d17ce2e385f2a2cf172c34683e30e22180a8b2c4212289458e1be8740a2c3087410b85e29003172c2e782008ebb1d74400515f909e1fea8aec4250846009a8adc02302990eae04583ab01ea009a8acc2870559455e30385f0a2ab205442e51538b9a173c01351518e06165c396514f88fa11da8a6c84d109e20928a5c62510454516339911a87b3192c2e591450bc60f6435d85fca29319e48a3c71f0e5d45163258421084e178c2f286ef0789450e2b08b10a2830764103513f815e08fc1bd8298a27b08fc14c513b8b9219c488d5139a256215a3cbc797102b210440a430d861a190a89bc3cf0be544d606b82aca2671954322829f04cd44c615b8318a25f08bc15b83208e5b1c7c396512d88fa1a72895c85910951e6641587988ed320843b4512987460f9a17bc037042e074c0f942ed85da1b0c17b51278092086414381fe81d703ac07486d8a24b0aec1985123880e119c24f5121806a04dc03945fb8b9617ec330511f80960e9c21083e4a037447c80d83f9204d447e20083fd203144762028407088d446e39382390cc1446634691178842198288ac049043601ca889c0e7020944461c18693070d443e073813702094436025840b00e5442e819869b205144262e587250e1a1b62883c097220b19cc1335103882a18a23c5c8490f15440610b804903a6080a87fc0490436080c0098072800f012410c82048003002c003800100aa0f443b187d1908e1f4224bc49700e543f638f870506f21cd287dc41500e51d8642587610f5a20b418c863d0d7118be31786330d720c6441888410f6143e634a847aa1ef21643d644a18e3e0adc382832121de1cba24dc49b00d612822f0c5c90bc11f0e43183990ebf1d7c3e141a9821e06a287ac1f121e717241e185e8a1e31c7c39887330d4e18b439450eb86361ab487550ef90b61ebe42787aea1db0acc18c50eb863a18cc394481d882218a23efc773108e1f7a186c84f10390c2e186806d061543a636e866d0e51439e3718716a1cb1c840a2831ca1c71eec312c85910ad188e31180710c49) (ReplayFast.packedGroup 6 0x451a994c6ff0dfa2d82993c76510751ace3598318a64b030405f8feca64704dc1718312a64301e4050531f819a030c74d4f09805a00c40178f08a63b0ffc6f1531b826e0bd26d0cdd71b4217b46f4531180d24c4298cc06900ce0c4a98bc6fb0dba1c54421883d0f5a1d6c2f7862d0e514c560998310a62712dc289531180ce0c42987c22f04f921262028848a61b1f3c42e41df83a2077a985c13902154c2611c8334a60f1a34330530580fa0532981c1951d414c063cf82cea5ff1bb497ec2b125f703f416752f186c24bc297cc2b3067a0c6a97bc06705594bd611f8338a5e71a1c56252f1821e1c2c9765227a44e0cc2977c0ed02394bb61588300a5d7053c7d252e98caa0ce241fc341107d4b9e0ee82d2a5cb1bcc36c52e383ba175a970c68d0e220f8c2fe52df882e18aa96ec37910194b6e1588830a5b3190419052d7868a20ca13fc09d04fd4b5637d8830a5a708d414c52d1846a1982967c69306fa1d1a966c1f105e94b2e1a58396a593107c3448460a58f0ca436c52c5a02e0c9c7d2523d8de248f2952c7430e8a1b2c95252c3891e49fe210868d24fd4b0603d8026a57f1c4430152bd821e147c27e52bb8262046a95cc1f10bc54ade38481f7241a205e40b82fea56b171c3848830a567090c19a52b18c0a17fa87ac6ef21e94abe3e78716a55b197c13552ab856e0c6a577c13502410d3e1a78b2106862efa1a7c34f068e2bba954c7a10d714a9e10d8204a54b195419852a389c2137c950c6ef078d4a7e2b08b68a53b19042a6529b8962138294cc06709494a5e09f831aa52b0aec1785293864e053a948c25f0cc14a3e0f8928d8ce217a2945c7cf0f614a2611c8330a50f0aec36c5285810a02e2941c239224949ee37c927aa4d349a45b4528183ce099a93fc3e308e149f6386868b0e7d49ee1b48730a4f318141e685fca4ef146c3895275a2721ca2939c3a307c949c639491a5063549be345870d0812105c2fe526d8d161c3430185fd24d7087431552698ac22dea933c4b109b9499610e81fea4c7132c799526187661ee402a525f8dbe175292ec8390e26496e3f4883a878319bc1e085e0a4b308fc14e482d8eba20b292bc083016149563ad883ca4a7123c2dd525181da493e099811aa49b1b7c3048714a497107c25588131032457c3ee87ef0a9a11840ca84fea4930a6414d823d0405491e09b8104a48b020c05c52438b920f0c271924181d6041291fc48f0b8148f60f882eea4770f0c26e52398efa1d6291bc6ef0bc148d61e184b10a621bbc26e5233891e45f6210866f22f948c604180b2a45f123c2108470a443087414a51fb8d2621328f1c6930e89477e33786ef078617828e5c0d5016d465e348884ca2e73aac0c58e88a25f03b408d51078aca2dc2876c55916d143ae1138628a0a71a4439f47d98fb21fac27d485981a602da239c65308e5213e82985ed219d21261d183e883570d840d544e78e46139a423c045245d210600b91ca8c6300cc883462f8c6218ba41fc71d21d520e6383919687b31a341ec44a186da128241bc5c7244120d60b691fa90671c8c876482b8b8e478a414c04923bd2086099830890230dac897480d8e3e45ca18ec723063917562e285d48bdf171c2f741e1805e07820efc02f03bd0ed601883b4876700c41d9408f8056023a089c03f0225044601f8110813f00f404f40a3807a028a050c03d0141029601e80a483f701040fd41f9808207e21dbc031076d078e01781e287a7010c1e943d580860f521e8c04307a10f5e02183d68e631c7c39845f18b8e17c2405c84f10191d9642c87648fd3216440847e590b21fa23d1c8590f451e0e42c87828f9720843e5477990421de23eac8210fc91f2641087d48f8b20e43e4477f90721dfa3d5c7c50f551e863e287a08f0f1f143c347ef90161fba321c82b0c85202641588288f9f210441f479f90821e7a3dcc7b90f9d1fde3dc87f68fcf1ee43f347d78f721f5a3cac8090f291e3e404878e8eab21243aa47c790921f1a402c84710091e4642387908d7320dc35c482d906a1ae23b5c8330d711d9641686b880ab1dac02a47638eca01523acc76300a900363ac800c8eaf1d5c00647558eaa00328abc6770b8e455a3fdc85b109e1fec2a643198e460c62190c72306410c6e391831a863f1c8c18f50e98e3a43a239ac71f0e691536390854c8baf17142eb521d808a48728e7c047239d46263499188909b1c944265141809245028b0c5c922c144a60259128a27f1a5489f4543808e150a8a8c68522a144963939124a21f00d48875113806a444a0ffc04903fd080602482008407012410142078092081a1f4c04b07d10fb602583ec87cf012c1f343e580960f921f5c04b07d51d0e39287428e8b1c943a2473f8e4a1cfa3a3c7250e8d0816024820486731c9c19c40978066025a0edc5cf03b50eb62e683ac821300d40844107806a041a082c035020902d602280b48173011405c46038b96180a08ec0470239047e023811e8247011c0914121808e048205bc045016d02c602280b081670114059411b808e046a085c0350215178e2e485e28bcf17242f346018b9618022ffc5cb0bfd17f62e585fc83e700dc0f943c780720f1a1e2c03907890f2e01c83ca879300e41e443318e4e0cc2199c72706650cd63938334866f1c9c19b45e58b9217922f4c5c90bd1)) (q (ReplayFast.packedGroup 6 0x4fee20680d90882129267dc16f02e633ea9fcd3f919fe05740b78cfd279e33ea9fcc17302ce05e46a993cf1a594fc60ae93f0a7ef04ec0398225044209a23c8c7910eb1475e11081f29bcf1cac8ec91d69a9f37646f384f51a9d4fd60a08ba4a7e708a418453f19ad605bc0b98d411a224fbe073807d22a54fb606d84a2a7d719e437c9146a23f1bc488f47698ed214aa9f4c6450c9a0a62162c1d905894f9e33885e0a7cb039408253e3826a141c9ef53e187460f223e5c7cb0fe94f7e20485448a17142c28686d8a7bb086c10153db81ca4f66098811e8c0308641138600a7af1ba43728a5a85ef07cc17b82230bfd4f5616082410661499630192650bf94f4e2f482230bc14f46339826ca79f04e488945d58dbe17529e6c0d701b6112a9e5c4ab0a994abe1b1880d255e21729e4c705228d4f1e2e5871125cb12c497253c590761c5a9e1d2750e5920e62e38838a7831a4428b53bf8ea6465a9dec3e325c24edc28c8603239e087401081fe8507084c141525d8cf6171c306925c826704cc09053bb8fd2212a9dcc85310121a729dbc3e30e22143a8ffc70323fd4ed6338826aa767185438951198b964462931d0c724c643729d8c1451e994ebe42b8863228d43ce37790f2a75b0d8c8a353ab8e26496c2f753a9a28e18e418c53a78f3e1f3c41882cf09861c5a9d2c71527471f3c41343178c7a0c5c41753a1a61a451a9cfc2b3105e4e7641e8714a5534ccc15892a8a7370ac43b2539988220f1a8f3d1e707294e5e30291dea22f19e437c8615222e451a9cac48f232143d633990f4a7270de40d45391821e3d829c7c6cb05dd4c1e983885ea71b199c2b0834d0e521b7455f480b901620929c2d33110b9175e30a85d726db4da438a536b8962151a2eac6150ba94da6405883ca5c7203c97153138c0a4c1e404869ea5731ba41a28728a37f0f0c272511f8ce24ae288bd14b0d39437e24d84a501aa11ea08ac0210036045498950cf87d20f9488f9306a133047c078c0f101de1b6284ac07b01a2025c05980b120e3108434a92d0a0db1a3c14a445182221d62224c4510c9611227c4c2c104820cda75bc5ed03f5287e33885e2909f0f241e2866f222d04463be8791022207e40bf827101611dbe326865f08991db6010801d02a511e61d083b288e711cc23c45ab8d161d1a051c0a323c90a0e020802f03a246fc0fd87910f121d6430b81e0839f4db431440a3814616a40e785a326d2169481641cf839e01bc03882830eda40a488585ab082e40b2141c07100de104c18890992001073e051927d039e15fc2418587050601bc038884f2702288c1888a1f0c1a425420a909c8507073c22980a324fa168c1f582830946036c06a906d08b63ada141c1cf09064e320e7c0a30b46073c21684870ede213c141902920de16b486a87750a8d0a0e2d1938b0505213e0358071055a3fcc83785ad082641c23b7c1cf090e028c9c0938f00de01c41888121270a104c20a84070ede4dac838476f8d261d149c0927d050e1dbc2d690008edf40b486f8f89219e071c427876ea70b40a40e385ad270a43529c7c1cf090e10b405185a305064e2c9c6c5a920514e2e06d84a48507168c7f9906f0b5a129499c9070839f028c0e785a905054e169c0806f02421a4c209840920de43347c3938509f211e44fe52f781b2128a141c5a31fe6035c14190290b5640b497b82ad271301c49b6c06d0a8d4bde93e869327024e143a28eab050e3f9497b93698a8e04ec80052f780de105c20481212066408c7b085ed03461dbe27c8a1e8507035c6c7927d0e4a1dbc75592f70d264e043a2828705063f949ae84a500de10542038413024240cc811902d1ec217b427881a3143d4bde06b8725055a4da412480710d224d74252476f8e4a4e149b4825b04924e2a0e7c76f0176073c7f98e35017a3aac9c282ad044a40023b7c0a326da4e242d48e350ede3aaa3bac06d25ed1dbe03b938d01421dd43b7808ea71b05fc0ce81a31f4a150c7b0538b88ca1a44330538981a64e141568225270f073480053858d260a2c3a253838d761b2427053818d260e043a2537f8c8a194c22652d18ce64b429bed2ab26f743dc3dd83968147028c9b953798d3643828dfc02f0c1e181c8df5375882e18a298ac13b06211db618890950b5e426a051d375054e0a948cb85a3093610b49bb81cd20624c5425180d501b23aac71a8077011e1db43b9809f0b0e028a98ac4070826144498a9000a6ef01c403484a2a13316b484c5375a3f6465c2d1937326d207347f95373839a40c42d39028a6e303b48e7536f87ee1d9a9b6c5a91fe54dae2d68ff2a6d3036c251936780e20ab29b2d2cb22ea4d8e33386e906961ca29b0c8090f814d7e325865f04cd4d7621d84430cc14d6e221849ea6b308a496f5357899e135436c535588d202d29a9c44101b2007c04b535180d218a29a7c0f300fa0ca40a9534d8bba0f229a5c0f30db107560ea81f285bf0b7c0825349842e07fa9a3c5dd0c554d1623483eaa687135c083534181ce041a403c779100d4cfe03e8096a67b1e443c4533b8ce2198412685e2814701dc051533980ce151a059c07b01a202ca357c6af0d6a4cde8a39335a1de0c62999c2b105991dfe0c481272642038c3bb877f02254cc63e78714897712ec36c532f8956129c62b532d8de645bc271532b8c5a) (ReplayFast.packedGroup 6 0x537e3418607272544e6394913925b9537637594db8c2a513aa6cc01d004205323e1c687054a1f0c39953a5a74a1a7aa6bc01d046e50d2a6ac377289e4c349f55275a4ea451aa69ca130b2a314a96bd2b9234a4b5aa68c6072419318e30a8c62a89f1bfc38a53af867e4eba913c727244d490e37792428f970fec3e5484f880a213aa13c3f1289d374602d8dd0a787191ca13400580860012957c6f9255d4cee2e4933aa497164c92552bd8e164af2915c04b245506ae2cc81aaa727199c9c9459f80f2167a95dc6f9278543f62cd90fc822b018408a463f81ca4aea18bc63f062d4dd61149374839f105c0e746af8c6a1abaa65c68b29954f2633c93c8a8e3030ca38544181865102a21c0c3288550fe1fe943ea89b1014a26408f8186023aa18c20b28613ade1078eb6a6b703649ad524d8df64932a5ac135296952a620594a8a65b0404996534382724d0a9a3c223268d177620885dca99f1c3c96741df8416077a2eac6650ba920e63408838a64b030c992531f819e4c7a41bc701106d20ae380882a9053086441448118e462042a57c0d1295d4f8620293e09b5b03446d645ab8e1a16aa947c6f1251d49ce2029272a253101489454cd8d2a02bc14e54cb8e1a4992419c33d054a20caa64c189031a3af2a63c34b054a47e49b15495857e5252a62c16b1e2547de37191f6a9874b4421e826890670d648f38832a98343dc18c54bf83820e5aa5ed47f18994ebe1ae8143275e0c72a5dc62d0c664cdaa5cc4170a9152de5bd8bbf06d62b620a8c22502a152d6284811ea96720bc3d282fea8ef0f14a3b83c8a9631bbc2f3540f8826151226dc33d281d134e26984db0db152be03d80b30d2a02c2a56c03f02521d9aa55c20f0ba607440f054a98bf20f9aa53c64b08ed529611287750621528e0699256a943195432f847aa93f49b4311549d8c8a1954133549b8272152287dc22721f5526604580890cc1525e045842aa8db0364a365495857a009aa49c2270c55524606d849ea693074c9a4449d81aa1272a07c2b31066503c16747cb8f960eca943c727250d523e1a5920924aa4932a46c2bd057e45aaa45c0d3108d52268a686a0a7270a9434f5339880e0f9a60ecc1d144e28342c58a32983b4ce460e859319114ce62cc858f18550a6e035933885270a6c32a829284fb19f413e50fda7261e1c43190fca90f19cc22354858b9a17241e4547f8aaa51faa41cc4d290315cc656525d8e0e147c92e53c38dba4f0a250c22f094151fe2b0855b18bd51f68c787f50a5951ee1e28807074a11c2427d2730746213a9a5c0f5269551e631190f38cde43caa3bc66f0bc507e60e881f8a8eb4d7404b54738032004409c841300e551a620480729f5751a40738fab02ba3fa2a38c079288151be06c801b28db110404b53f3882a19c4315426f82764fca132c2650c9a09baa35c24d0cc14cb600d80190022008499654699e1a05bc7f447cb8f9614aaa33d3e703e5519609d84170a89201e1d184050789150620785408b3f030c22c85a70a960284403859ea8c71c3c8ed407780ee02f4050546181da047aa2fc07b01a2025aa2ec0e5023d516e3488744a8b301f4318536f80864dbaa2bc011003201caa2ac00f002e01ca173c0eb020d0b5e17382d70db1514e1f98455091151461d283c6a89f010c1d09260a89b0e8c42483e528971a342ff544981ea054aa23c2e3221d511603f80810cc117762ee83c6a88711640c880a0a69b10449a6544188ae0282a1fc3a10bda0f4aa1ec1b324ad4d0e0739342811f01dc219808ea5df04d4977543b89621462a1cc46508d61982a16c3f107420f443e9c3b30f8e1f4a8edc6910e8d46d6239842108e24dfc34a942c90670cf41ac883297a70e040ff4bd18dba1ca22b8c70506c646d48a345638ae2158c8ed85650ad22f422b8cbd30ac511be2b885730ac215d45e8428d88da11bc3304285850a0a3433051af80ce46ba9a3c411268d50de033806b0a8900163e4918f000a0f4287dc0db21f520d641a8dfd02b63812a15d42b02e2056c67e543584ce09b406b8096a86713d46a854159bd216b46f551ed8106454a3bfc0bf0efd37266e4815b1ad537460228057053a0ab26e7c69b1b09318e3068c6297ff172c6e7941507622ffc5fdc60717f5373e30a860917f20ec46354d999b9e37441fc8de29b27364c8f68d98a8630b2c0ef4d3d825e04ac69e542f81a250b603d80b0a85735640ac8d06a85300dc019826ca84f196436a85c90b9e1afc135826727de0bc40f9542582620394083531b86164c6c1884d938426083c6c94dcf88020ff46e751bd83a246f2621cc431891508e00b8057012d50861728cd0a83f04dca0ec225062136b603d80b49b474e8c34f4d9d9b3a36b41068da29b3b08541078d9c8f031e04089541b9a7213d4694541982c6354aa0bc15d1acd445e3329116a82b17242e58c712827319c3038c6ca3bb044c8ee852aa823039c08453e5a22601649f751d782624f92668c5c90b9e475a667cccf19a23332667c6090c1a333aa07d0f70f35334630a8cd0a81b006c04b540b8ba63602a04c1270225501e021803f1a9150162668d3ca80705bc69e4c438b92172c62286091885500636386d30a254ffe2e485cb0c454ff62da85b31bbd47d6384835f241a07dc8fa53ef806a4fba3dcc13702150ede02a87b9076d))) (q (q (ReplayFast.packedGroup 6 0x4fc19f956304fd55ae2ad8baeaad307d42ff556788ee106432155658f9e513aab1c7bd0f5e0c729bdc1c126f60c72aafc40f0b795556947911f08220f12aa8c6690cca2fdaaa4cbbf054a2a1296dc48f259b1084226524fa49e27a41ac89b6a49f0d6c1b28a849dc31bc49664ec399c60a9456843358dfe4b6a17cc1911fed09fe1b281c1073103d617c874b04fe0cd439c837d06fe03d476146319cd6068c770442b9d3e3d4c0d1900a85af0e4c73f40f59f520d44941829f04721c9c0e0842b097a4c4482b925701ea3c0c73581a324a23b8207ac179249e006c07680f52a6a18c416b94c982f635e2927d24f260a54d2215cfa9097a5324a12842b268153261a895489d87528c9418ec30562468a215d55f1e190e961d2842aa3471bb407e83492345528e5bd82a514ed0cd625e8fb5066a4604a08830b2a4d4a0e52482a5136d0cd67da830b04fe3b0c11c84bd066a504407e8f149d872c841528a60866b12f419c82c30212549a13fc27f06fa3ed418584bd066a5044a934e7f9d863dec0c88e7e9d8706340c48ec29e1b39f47fe8f5103463a7273ed4c91eee064473e4b1d9f263ff40cc8f5084ff4a0c1bf84bd04fe0c9c58e8f0d294a1dd49a082ed04a6528aa9ecee11e06068c73555359c6237dc0d18e12a9470bb40f8953d2a8e3d9e77d81771c4d3c36193837f097a3d9c82b8f0d1fd205ec77c4f0d864e05bc7865057826e4d02786c1751e193d9e7f3905702da3c2c07393052a692c76941827f064e0dfc25e830b28223d9ca518b1d2a933fd40bd8efa963b0c2c58e8f1b1e2639b40c892fd869227127b3c30b1fce12f4a08830b163a3c2a13fd28306fe1cec39c8239097a3ea41858f670eea042c13f833725fa3bec777815b2a914bf67d4827f06162c747fa905f82c23e4a58ec0fd0382271213fc775097a042c185833b04b209441ca87bf0f3e417c0e0827f01fa3bea13fc3950f7e1f3c3e0879916422c8c5308ae50dc21bfc33e95390e2a1c5c58e86050c1a146c28f85e3163e2c2436093b70bfe2bec0fa827ea0bf292c4e289d70dc24bf27d4c23905760d4419b4f67897a0c2c7d490612ac6042c084930b284a555402c811520be55447b355639e16055c7f355618c1a47d2941cfb5097a0cd4a08956106163c542d58007209203f45308ae503ee2c7a7dac35125050cd611c84bd06720cd415d82c32ac20c2c08482571c87390c78a815f1f6955861859058aabf019ca1e555d883e15328c3c67b230d556e0fb952eaaab55547f355598c1a1a7aaabc48f08ed55567d4818720c1554e3658746aaa313cc512554f99ea5536671860919d9552e30a8cf0888b10f42228660a5eb0df497a5549858604241858f128baf19942eb553da2b654f2aa3c16d02e2380aaa2c6ff264e536aa1ad43500fa09b2405c6650c2a1754405869eaa8710848bf5541874a1982a9fc6450ca6111aa9ec4bd1e261334264907520f2103c1e4553b9e2605bc7fa5539a9b60e543af8844aa4f3c540b78ff69ddb3bb40b79526aa6f19f434f515b803e456aa81c37b2a0554d671d817120ad54ae02a87e70911549e77681631f21484e909816f02e6381a776ceed02ba3be2a8dc60503ba178a8d1c1c1059e0e5c3ce87bca11f156c58a42f986aa546c8d1908f250645dc17c551780960f84013551580e215128d1d51b0e960d4411c8355097a16ac31182f90d264b3c8c086f728220c2c8d18ced19ea338c59080fd0c123c728d1c30b2346339c6788b2301fa181c78e51a3a42a1b84a8a86650c2a1c54421883d0f5a2024a8b86772346455aa8bcb79197e2c7c1589528aa2b337c58e80fd0c1a3c7217cc3550b564854a8a95272a2e1bec30686770dc21c54421883d0f5a20242f8952b2a520be45ba8a770cca465284bcce724ba325a847c55b1995208e23e84488fd31fa44114f75a12e3dd427c908e99c318346705533808e01140de4807900e17842059523a7a618a42f0551baa461d2c8bb951aaa5b54b41af8361136d54c62ad8a30aa5f1bec33b860d0be2496c38a552d93ae0d9453b552386a21d2c1aa85ab2a465454a8b95270c1a156ca95cb13158247d45b655298e4212a4417552795b60d7c5be551baa3654962ad8b6caa4708e433885ab0d264b3c35d951f052a4404a90d1610bc620742f4551f8ce209442f185e92a3b1044875551b86be54662ad8ac0aa2f2b641af8b7aaa2b2b5c1af8b78aa270c44179551196f62df45bc8b6124bb1b8492e550f8f5a17ca8bfc69522fd54361b193c8aa1708fc1bd8338aa131b7ca6d928b25554b8e30a86df0cca4c1c9f5829f10be4b8c133550785fe09eca82c7990f514e3e35d938ea50308dc940437386da0dcc4e65503847e4492a80c2a5260d53fe0538472810b491405c8085066d53f6072811ca7471b94a7d93a329b553ee30a9392a9f31c1431290f7228e18e4898532b8df21b743de87bb0eb618949958728a72719f49c954f78ce6113aa7ac03700c600d4030831105d94c6e98d82eea9e7079c0ed44978932125aa78c6650c2a203c40485d508621a72a77c6f929d93e26a6c8f88a9db1854a75d38527d553a6114862aa60f19e433293eb0c2a4c1aa73c341045e48248d29130a9cb07dc40b86092419538e1a08729109643dc1ae8705226218e493a54c1909618e4a6054e188160f928cac2a52329) (ReplayFast.packedGroup 6 0x2c5aac7c7cf24291abe38f86aeab1b52eca7155878d0e451a9d4c6790cce49d235cc6150baa131c38946af8d5e1ae4418885710ba4ea2357c63d0d5d29fe1b38a7e815702ac0464c33ab0e30cc2ce8595183d30ce65785931865562e0de81b9010602d2ac4cec70322403aac3ca391452164450055859b5a06daac1c35915914d9e0359366a903156ca405581a2ea0e5aabfc239067155f6a3f8a28aaf71c3c28b431d86b60c72abcc13f1f2955de1ab951d108a1d7c1cb55758702476a945d28b23412656a4c8994aae705dc70c55718f461eea945d28b2a3955bea8e883b27371bfc9cd53278e460adc37f93272a3917f634585fcaa6f0a94a9b556d8e1e54a2ab1c2a50cfa1a82aacc039006e17a2aa4c70f0a1d550e0e38361072d54a634983810e8d547637f8716a00b38a4804843320094b562e38681083e190a3b0c5c725a918be1a0871d06ae0adc385862f0ec21ca2a8cd0f70d69544624785bc8fc304fc8d046b58c7a1ad418c47c78f8e1f82a83c66f089506a60e081a8a947123caa154098d12190a9f1c0490096180a9d3c65f04d14df6152867d23464c3c0c18398a6d319dcaac53138ab22eaa95ac361256117ce1e685f2a5630d34a5f45f18cee183437d85f084ff0a9413f52398ce21792182c34d17a10ae61808305057201043c881fa81eb15cc07a52158c1a1bec38a51f78cde17928f3c143067e479a3cac0eb02111d5e3ca8756a3cf46845bf51c98286468e1ac822f063946861ab92aaa33f190418e50b5867a47da6d9c07d02a526569a581528f2f01bc036862a8ddb086c149463b8c7620c2294c15d072d03d607a874a854f1814a2740fb870216aa07ac2a701ea14a44ca80fb19ea2c8c19e82b30dda1c8c1858b7d10660d5c56d8693046a0e042d587471b6633c437b870f1942129c95a94b30f7e136e0fa919f072903ee07a82a70a52265407d8b21067a0acc370872306162dec1ab86ff274e0e5414f84db15b21a4c11a8381052a1d1c6d981f50e1e52cc2538c9e89b71b8407e84da850709ec3cb85f081f703d41538529132a472485a8693046a0e042d587470dee1c3c8d08b1f16f2327419e8283094e1ec407d9130a3431b842e3860d2a5e1c540fa883d299a54a498950b581ea0a9c29489952aaa42d45308a77067a0a0c3d8913101f612a456050b5a3920cfc761499597822efc57889950dc21a4c11a83810b561d1c5de870f2a5e2e8c0fa925d299a2e3a4cacb310dfe1b845df8a852a9219f41af9561177a1a2c38689950c0a513c422875f212f0d241ca499596622a141af82b10bfe07d48f995070f4a18f4a948bae9323199430a8da329b914a6ab5852926f920463cc880904f61a7c0fa92b08a531c8c39284bd0dc214a43498235070216ac3a386f70e1e265490a881119c62dec6768c9f0c120adc2539327289d2046370899106ae2de44088b74932b4a3c88f951d26d1264637086231322337c84b952f03ea53324c8c6e10c2a2644a8c8811094e32724c8c4bd16c2544428f8b47216a02bc2dc81bd27c611ca408c6770c2a1994926952f108607d440491a08a53204419f852902862db2294d5550dc205fc15b86ff234626544c88ad9045e0c643d890f70f4e1f3c3dd82ff06021c5c1ca8397041a038c093851f0a520a8c91c9408a3470adcaaa8ec302862b02761c22f054a479c18c4811aaaa1b8419f8ec315b22dec40882b723453b0eaaa86e11d86528c53b822f23ce0c72aabc605223d530e15e94c29d871bfc95595090f6243dc3e787bb0e2a0e54302911f1d8555561ab835914ed468e37f87b10f4e1f3c17f871503ea07dc3028ced0aaf1a2c38685fe862f1a449bd42a781ea155c1538bc116460acc525835b1646468c52542a7aaaa27a452489c505660cf44eb835705061ec418c80fb095228c2141c357067a4e9c1ca82a710660acc370828281f70d5c19e93a7072a0a9caab86ff10660acc39186e10c7a0c5c35c92a90f4a20f43d080faaaaf20cc19e82b30dc20d5c9d392ab072a1ec415382838f3e1e9c3e791f701f70b3c07d8282aaab0704aaa834906a654e2aaac35315e20cfc0e0953986163fd29d3c6ff067a0acc39187bf0f7a4e9c3d7863d22614e9e37093a685071bfca27828323e54c4e6148c8724ba32fa2abc557053e03d4ab5931314960d6c19f813f03820e643de87af25562df2925c3cf249620e2989c0f50aae55ac14f86e12aae29244eb833f06ae5554a9c83950c6618e451f87c12626447aaabc0f52ad65494a98c13f2a61425e66f9097186955564eb91e7226155060e08f96a9e740bc75481a31ebd530e11b94f284db192c32f826ca6f71084aab45578e4a03d425e937b0d26155c4f48a491496275c1ab833f26d228fca84814314614da611a94c326d1155e2ab937d8ab6331a2abc0f52ad60d6c2ab9269067e04fc9be455781ea4decab586930e4a156c1ad823516da04fc2ab833f2a1232dca61c673046a172494781f12985155e25e855726d31724338928f2a825552273c41f09cd155e9b48cc30aae3002a98c33f06b64df60e0937c847b08f40fe81daa6d354c45f58cb726d22db2a98c6e10952155ca9853698dc20ec4a6d93690ba955162d58622aa632fdc59d95198b8a1c8c15b9544a6f703d4a8c924f2a622efc524822f067e04fc9bd5531a49e55aca9882a5045e)) (q (ReplayFast.packedGroup 6 0x5876b0f86f30ae65872b12c6c10d7614623f6c7ed09fd588e3038a44ac3f587c66356218c464382b0fc6f30ab6158463b561d8ac23152b0dc75322c558663038838a4971c1c9255617854a0d041ac91f924115636382958cac2b03d43a9560f8682468c8d28bd0ac1b1bcc378960f189e1584b0656138816088c31555b3a5c24edcad98634a77b1a349de56118aca5202958d17525614cae9958396ac1f15ccb06c6f10de631a42ad8cb6a70b0dfc3a146b990be217440787cf0d71202e3328615101531c637c9385103d202e34f880b104e131c3e793b298cb3194638860918d5504e6319412ac1731cc63b861518d158264298809272558168a69208abd31cac37980f52bd2581463956078f9e513c5a956058de631dc3788c690c2a199435d91db181a19ec36d85ab0e8e31bc34986fb15520a949d255e98de61bc436d856118a63154333834d0e5221443e795e91691580e39580f499cf18343038ce68d731be435c56018a7e4372affc69108e157f620483e8a30f0a948c355ef8dde0f0c22493d3092d560676d81891f19546e37187148f870d9c3e14ba98ab62ea2a5fc6ef0bc54eb61528398a5f71c149d64bbd977a15845d4528ba61a47fa93bc7db08c146f610591bca11f103c01c804501a605426e0c6e30f3e1f3c999951b2bbd24de1b094be908b0e4484440ab847e02aa3d0d58124111e6e71381791df512fe84786e106160ac449b82b10dc21bfc3cd87a1108a547493b948101ea37046de84bf0ec924de1a492fa926703e427242a7854e12a419f893306ae07341cb87bd0f5e57242b68cca926712a419f893319b50a9e18a82a706160cfc1a9874b20fd24ce36e953106ae0adc293863b8dfe57ccaf887a50f7a20f4183830105fe0e5c1ca944f024e08340e584032bfa24da153c9330b4612a419f863b054e1b7466542a79266168c19f863b251612a46658cb92be2447c41e82a6a51712a466595ef198918ee254863b0dbe1b7467590f518c3157c602463baa620d5c15b85270e461bfcae481430f621ed487b928b0f4e1f3c3ae87bb060e0c0417f944f072e049c201820f039624dc25584f30c7524de24280030ed124ce1ab84a90a4e0cfc4998c61039a0e5c3de87af2b923162499c5270952168c63d833f0952149c49b893306ae0adc37f86dd2be257cc3d287bd107a0c0417f8397072a513c093820d0396100c3b495fd89de18baafdc6052bbd57c61a095f0abf313bc180441d883a190aafbc5212a3957d6255862eabe71b74a8e883d2be31ebc3ad91310c661ca2af7c34129b6495490455a98b9256a2a80c3672a01167e0ce859e822b016408a55cd8e1e1d0aaa8c6672aa144368868073008a11ca228c04108a1570e034862a99cb182467255b1ab16034c0de4e0d9c1a3c0c0bc8e30a38748148e195b0a4f30adc93c92048bfb1c342fe463d8ffa200c41888570c7a0c7aae0c55b190d55de39f91110e854fae05790f8a65f199c938532781e2046a8d5ca470c1a2922293d1ab0a4d49761178318a357156c25480f5264e46ac2b98cc318521b8493e8cbf2ab6497456091fb190d461e3349186a64f12a495fc55b0ae6332a8d5c5270ab615cc25480f50dc212f4665919724fa321c65f932f0a3e171c9934527a9020cfc29386e1039a55da31ac7112b8514a6603857b181112a6ae695c10dc20db437f8529228e1a1433a863522d246ac9f58c3906da0adc3918cc319da12a42c694b3257e327aaf6c4030ed15706ae6852906da4facaf68c732b82330aaf6d5cd0a520db48d593eb2bd7330c2bd8cd498bf317c2bd8c56abd3313ca6d8c52ab9b0d04ae655c9867e5722af3c23703fd14a6431875f10b61ebc1b6833f0a5157961d183c6a5b31ebc8af92d8abc71bbc9f352778dc2149ca8e51dd8dde477c1e1860524ee1372242c12923b90efe242845c860f010401f830682071bcc26e84e1077e040aaebc4e109ca14ec1e352d9a5b21532ae0c36d0dfe46ac8b495d72b815786329844eabbf1b8ca2755dd827e28b29d9c6df27652f2624184871791576e20784e4a57f07d495f4103820601caaecc3af09c9575e2c68c9f096214c49db8cecabab215c43187b50eba12ac2c687350c6e1532ae9c5132ba31c4489455cf8a6216faae6c6ff0dba5632ae5c60d107114a629492aaab8f12c4ae355c982864aaaae3c531276d57162939480ab870f8c28c55c1a7d6451c3428c38a57f0f8c95f55bf8d0a164439a558d856e0db4ac642558b7e503c2e04245848a095433044a18d0e1282a8bc4b722ba545c01343bb8cde45741dd8026a76b08e49da43bb8776111aaded4bb24e956ee09f9270ab73050c51446b98dc21ae2adbc01d299555a6345870d2ad156d601c8033089d49e60fb87b10f4e0bfa20dc41b0d3a49e422e550f81e2048a3f6d50f0fd956ce08b94b8a78b4e6c9e25101a2020a52ad8c1f70be156be30685ee903f1be440f55ad8cf247faad5d49902a556a62e586231be14cde1b88687045e4cdaad3c099053956960fa952e8c7718ec2a65409883e5022ad1c65504d556866d681baaa2f545c1dd83ac943b163450e4ccd8c2a3332acfc7530e81567638786d885b70b6c36c559b8ea61d0aa7ec13129f949961f187110d1a4992ac3c3672b0d5666aa98338ab2f02bc14955958b3631f2ac9c34d067e2edaac8c34d0692) (ReplayFast.packedGroup 6 0x7049b2505786be531a770c3511f520aec770923d21ea415a66cc07d004d32ae66c85611955458e34383670e691ac635b86b10d560d04876c35d185752ecade94c10e512ea60dc80830379202e1748037006a0bca379d1d923a91bc61748063006e00d403095128baf4d841cc42e98de62ea42ac961d0de630ac174960d0de2175c30a954d2c2a49f22ebd61d0de6175c28f86fd101630ac174960d0db61aec38988431012585495e8a490cca54dc4db916321d94af617486f32c2a175c5d48c2b0de2163ca804c4d81ea49f25d4d60717521bcc61582e90d7658846268c2897531bcc2b98ba8a1db27a482ac52713ad2ea6b06961d0de6175c28f84a70dfa202c66193b310761f945188599257a2db2405c6f30ae61aecb0e82e918561bcc405948120aa175cb0686f10db603d49c2927d22662ea430a85272a022db42c58b46a0ab58548294ba98a3e2ea45088b8e9017159c37946758ea649f22ebc6f30bae57ca2a7c54f1461175e61585d70de60ba4b0e960d0d764154add93132c22310433a90ed1016585c37d8bbcac2356ec82a85d70de65874b0686db226658b4af45313a0aa175c379961d26260a948995313a0aa175c379961d054a43b68768527262556ee61586f305d21aecadd510584720d448825055ac2230ac2eb86f305d25874b0686f10d765884b1380f504e21cfc93e91970e864e1432286750c4658ac30a95010a963f64b168327248a202c76e829f04ea4a041039054ac5b1bec37f8b78ac5749f4aa68c391492164ca805627ac4230ac2eb86f305d2587436d961524fa32fc661955b16d958862b986f2ac231bcc2b9961d2652175cb0686db193e57a6332861529d9175eb0885d70de630acb0e86bb2bd22ac45ae91630a4e2e7aaf4cc2b23f62b64af48abcac231bcc17480f52c0f1bccaf9c567290144ce5bd8527177d175e2eb961d2c1a18543798c2b05d21bc435d96152266465c8fd950114ee2b0454e85930a4e26dc9c28a84a2672ad45b091630a4e2e8a2ebc6db2c3a583430a8c2b0de657a417496152be6581c33d86650d7658448fd8c4114da1bfc2938a7d0bae4e941a881dd226558465558b5722c6149c5ce56078d76414c54991fb181d57ceb0886f2abd3156437951bd808246f2addc68b188156ce1a095f2aacb46849d5c35b0dfe0adcadd526b8ea6028a379d26b0de655945c995652c3a4eacb06866b0de60d045e895b318a556ee1808181072d56ceb0e960d10a21f3c36d94db2c6255962b093aa835b06b42a65501a4fa58829d5c6f316a61bcc9d58aa92c3a583437886db0dfe31ccb05866529db0a9433e93a4a7571bcc35d8c2b24d654a45a98b9b2a62285a508c6fd079e1a0450847a1869a07343d0526ba75649ac379856118a506b6401878703594eae3798c7324d75874b0686f30db6199430a926b275654dcb038826a75749acb0e960d0de615849d18b48a4d749ac61586f30d762aa41be91632bd2586a935cc2b0de61aec2b092cf154130ae93586f305d231ec615961d2c1a1b6c1a6920910a21f3c9d554d3868e56ea9d5d44f16a939d60b68e74a55f5594428526b85d24afa63ac65f088d30aeb0e960d0c2a0ba43798c7518561564662512d9786149c5bf4c2b85d25874b06861519ed161e2c38c2a98bf49545e84c4d81ea414a620c0f50e7d302634683e30c6a06bc23d49378ebe24da5a5d12d22fd284630493aa85d30ba4508961d0df2583436d8b6d06c653b466142e98ab60ba2508c57305d11ae637c86790c2a14a4904880b071a53ba294c6f906e74cc442842e986e60ba43798c5f0a52589cb06452990a21f3c1b9961d05d2583437986db0d8214a42bd85910b2a16345088c09188256cc5a586b918b914a61b9961d05d2583437986db0d8231342c485850b02283c2948c3f2b662d2435c8c50981749ac3014373ac5a5874174960d0de60dcc62b85910b2a303450b94a315525404639437386e60ba437992af181619e4a6952af8de60da41b189cc86e71bcc1b9962b18160d9c2b08aa098175834335961d0df21b6c60543738de60ba4a51837306c64abcb1bc561180d4abeb06866b2c3a1be436d868518170d3493a43739692164459e42e986e658b4b1b92af2c1a0ba4b0e86f3181619ac1a692ba981719e4342962b2946302ab1bc2e9255e1bcca3f856d18994abe2b982e898e318546385263a04a16e481842e9ac3a1b6cb1c9637255e146c39586f10de61b0435d963b0a1e4f843a5909b05d2498ab1dd61d2c1a1b6cb1c83632c6e4abc28f86f929da327ab1cd5252c6f587437886f30db6582c6388c72ac6b2ebcb19c4a916d958c63798b48a9e31be41a094f0ac5f12a459d46b98c12513a1b9c3730ab65834b0e83730d7258bc66146b98d72207ab17c57306e553c6904884b0c4a0d74398527b8952275a1b9c6f32c1a587437c94f124f60d1c1b9527ba9e249ec37989dd069a583433586f30db644e45934373a412212c31283730e6153c6379961d24f62e6c971c4a916a549ee379927b2c1a587411c83511f6a0d54639881f0cf24b8c42f867329e22f5ab16c6f308dd58ae33c8687154949ee379927b2c531584507527bac1a49ec42d875b2c4f0d34904527ba4f65872986c6f9103e4c349d9480d942e154c507473386c62032359c7330e6218e4359561f853e0a62a04c22f2811)))) (q (q (q (ReplayFast.packedGroup 6 0x1dec69b8d1b18222d0c6c68cd11ae2084c01785cb0b9e361420080df2c7e361c2288d751b9e35dc06784c90f1a52b46a393dd1ae62fac0ef44c9819e1f8cb1f8d870b621234216843528be33fa228c0df283e35da06fcd8d1b0a100469684c919fe0324a0c80df025a35dc8478d8681bf33446b888011ae607446c68213005e00e490388011ae6034c02285cf0b9a020c8f680271a8e037c22882fd2ca635f2a0cc4c919a21e2632c864704d1132669680450072132409287891a8d13266c284c9019e318e6318d748f1347b4a0c41119afa35c44008d7303a2037c03d80d11a5a351c17e8257022235e43c4943098c734b412b94c88993517c6c68cd11ae2084c0178d850802557c8c787f50ece1f8c2e485cb085a13246bb908f28e2373caa6856d0919132669684010da617242e586bf1b0e13842d884c9091a318c297555f8da6172435f8043007e360c6a3840527c259042704cd199a235daa38cdcf19813346668942105c235e40bd8d2c96872d0c20694851a9e33fc36986bf09c244b40b38d52a24308a48904b43ac7e2d0c69651d3999e32aa6eccde308ae376a670c4530b0a30ca486c6d30b92173435f83cb19c20f1a3bdcd37121a354ca388d4f1b0a474c2168dd91b061dec6c44dd98132193c32b85cb1bb1474e6a78d850132193c32b85c90b9a0f1c202847523a6360aa38cd5302ce33fa8e9c4571789379e2aa95c49bb311dc8944d5f9abe307c2b08c309abf15b42aa8c288ef7067406194710ef61f9c2d394529a9f17242e6840d2c8535268e98de69827378422b8dd89223353c48884f109e63522488cdd709f23532486c90d013234dc32786571b1234b45a184771b0a11642e591291b0634b45a18d851b1205e42d38cff12222a546a384f92abe1b4c35f948509c214c46094a95808e357a488c6c70da62a5448885191abf03b466c4b438b92173420683c708822d0a670c40f09c130b63118dce9827172c60a85c9182630643048d8d1823189c6bb4b4382f233fa486cd8901ce34dc363864f0cae1b4c5a193ef00fa012c90895f328da054c2388d5f0a2e2424486858d19c12d0e67f817d1af2511c6bb4a958d8e172c2e78c111bce30b460f858f19c22804a948a95040e2d0c0fb8d729b032f1c2af8c1e9abf116422d8dd4978b357c5e285751851357e2af8561179d34de6c08d5f1a6e3602b2bc6bf0da61374b2ac6470cae111c23752c18d8e1b4c6e1c047009614526dac045258134deb2a8d3702ea370ca238db4948b04e420985469447291451183cf1411333e2e485cb199d2fbe2b085550abe2fba5f5c2c723ad15ae2b5856d17d5357e0ae8d5eab8b31f42b68c86a25b011489655018b961734a80452d8a5657142964cd98b9e17340198cd8900308641448800acab05bc6c05653851650f2531c36314c5594630486071981345e0c081831a2d33863a58ce0a29b1a7c8a6936093d70d841ab89eaa37315845b74ce18b92172c3118ce08407172c2e78219040531e663c80490c9e19641bd91b918f31b5463c564f86f60d4a896c0350b9e173404180e7004d37c6193835299df44b463d45ed8bda3752672d64f1b0533866f88ce10b92172c6608ce519dd4c7698e84030802377a98ed31d1bd117b66f185ed1b3d593e6b985ed1b1936966d28df0ac9b0b846684ddd82760c4403885489b4b36942f68ddc98f35924a854b5596aa0a9c63c4dd385c60c2a3dcc2e30f71366e6f88dd30ba6366ab25d40b1b1959260a3814922a558ee114963aac8f089ca6056458eb64822313c5c90b9608a4208862698bf317c38a548f8df6523ab21c441078d59062e585cd0a0e0fa2b1fc4d719d1502ea058d7099e70acc1a282cc99c3172c6704ce9881e5212670cce10c2a181c6794ce18b92172c6708ce89b9f36346e78d74a3db03b48f6563d8826128ab1dc415298158e6b188fa502ce38d2b18c15d02e6388ab15d62b1e0e05cc708562b82de58aa8dbc413236d58b62b6947f0ace315ab15c1791c69529e32294a6a1ab16d42d990d4a8f71044a3d50cd9dae116c8665627a1b2434422b8edaac431a44210847aac3b016402e8546ac23181c5de54eb8d161c349f145298812104c238438d8dba199c33c86f90a5253ac1c693a4a9d71b7437c94ea8a53199c36e852917a1175e15285d72ac55836b0685810b1a32a2b06cc8b0af6320ab03c70506c647caa6bc67103d2535aaf9c04700961462aeac36322d156f62478448ab7719cc9ca55b589e213d47c6512387260e4484f4463880e448c24f84630cc151a60259468ab4f0adc1ab870b03ee205e40b9136aa0b197c32695b485034664a828280aabb07d4ad341ad828206b213dc68304f51cbe343872e99eb0c2c8444cc1998233d2a8cc16b1c9d3b260c18ec88643163425595d525b20c8442d86390e6933062b08cc0aa2712acaae5501880e0fa2a71c739269544de3839136a4f31c2493c42c58b961c441f1868d0c6a1b6430180f10589467e1ae858d0e0612ac19f81430a9a57548cf54e18e461ca4429884b2a325022a60c5cb0b92189a99ac6e529c51cbe39794c10d5a4cd2a60d1470d4e1cba9b2c2a507294d86333872890c31d74430880310ae0d74359436b8c0617fc1d394e084f70dac90281f723de09ea989c2c104820ce295ec3bd09c948f60b782cea26f1a0489b51d586c2) (ReplayFast.packedGroup 6 0x147e28f88b7933615644b0451f80c201948fd85452702147c29388b68a3f0184008811f006a00cc46188d910e2147c0878ee71c2e057c7a348b7806a00cc464851f1fa63cc40af8e6290db21acb0a886c916b234c29388e290db235c497886d06aa0e044638879056e24c449583410dba57c433387a50f7a4eac938486d91ae231c03080350066018c1ab83111c8521ae400886b125e0df449886dd069a24ac9b088510f9e48542d5892690d720041be961523c521a641d84c50ec9200649a88d5133e200425f486791aa24d44cf852711c920064cf88d50de20a9c15d88e48fef24fc2c689548eab23b42c688f08b0b1d544a8858512151f3692a871a8f270f9c28c478f91e615ec478478d918222dc2bd88b48eab15ec2c8890e8c3726142cb89128a9724e42cb890a876b0ed42c6858b12390ed64a78591120d0b9e01a80390a62137a14ec049008a197c329829c840752a414385f9004a0802088c0d5022107ee20295e483c7051c161950a8223101c234849e82070ba418540e3a0a649f41f540bba6160ba4173409b8e4e0d4a03cc4d109b21b62029c47d0b75014602890c108ae42ea028c45b08b242e2006c1cb001a351a027d62d009b51fca41400d8c36072c01d83af0cae191c0068d850186346c223945e801b072c0278d5301c6152c30d80bb0da61b54006801901ee2004026841522421e32026c1cb00760ebcb25803b0396186c36986d501ee01346ba80c11a36182c6c183a1003602ec04b842d00a60ebc2e486470b961afc1da87cd0f1e15cc2b68561189e329465884dd272a51cc0598dad0372014410b8ce480a3072c02886590c8e35c413381e3058e593a026cd5304ae1fda006c1cb1aa6186c01980bb0fce346c06080791aea094c0818d71040600340259501080e50040a88d76801b00ec0e58d83074236340268051006235cc67281d1001a1d543eb8793287e026c0fd404f8c36072c01d83af0b92172c0278d85022233643f380490096346c0608d7504a6040cb258ce512ed04460e5861b01ce044468d80c118c5044601d81cb009e36140738d2d099a0ebc35f86d309ca152c363860b1b06362428c84f90ac230fa027c61b0396013c02880bb0221152e30d81cb009e014405d854b10ce3614088c0c3019e346c6ba87e7225a094cb29811090cf186c2a581cb00760ebc36985c90d7e219c0738d2d09ca1334634817b1af20974b25963b1aed219e0e585cb19b21f9c02e80490096263c68d8ce50182591c6ba454b8396354c30d803b075e219c2a593ff2c95219e0e5880184ba1fda2a5c5c9196e152c6c447f782d235e23f3c0330b9e17346da478d839635da30dc61b018e02f406481cb00760ebc32b86470b961e343f395011a8e346c6ba8d831b12040c40084f9086e33942278bda8fcf03240e58d848f1b361436386d31a36182c28c46278cae191c227461b839633fa305c4690a5f172c2e6933887df152c6584103882a591a06fc3a107a100ee1f78d37007658fc06f86271a65037e69b803b19d2172c08188490a62037cb1f8d3f0b5232ac6678d408207037c2978d37007658fc69880cb121a10b432b86471a72182c2268d3b0b6a0fcc30d848d0fc6040c0ba8a951a6a34a40938d330c4e350410a936f2c9a1e3230dc52f1a6e00ecb1f8d310b92172c34d86231a81182e69b803b2c7e353c67d80de8a5f34dc01d963f01be33ec12b83ef02ea34d21f7c16f01bd040e69b803b2c7e040c06f43cb9b3a094c6c9405581a6594a01dc0df02e61b4c35f8d3700aa1034a4284e10076037c0ae817519fa341ca238d0480ab00ec06f805502e6343202ac0df00aa033469b85c90b9a191c01d8657089a0f1c202841107de01bc1e584bd121a14bc0b9815d02ea342467e8d070086444c1758b428a5f037c69b85c90b9a191c01d8657089a0f1c2028071121a14bca15932319a114be896852f02e63422297c6470cae11349fe84f10cae193c23a85bd1a46304c6c040558076037c0b98d0a8077037c69b8d4f007603340658dab04ae05d46e2403b9a6e1b4c35f803b09c2521402e85c927c24ffc6a780df00724fc402a810382ba05bc6954055a80634f436986bf09c24c749fe86c70b92172c54a8515280e01546218573192e32744a6860b0c1251f202ad40302de506a01dc10327fe34dc6a780df0c9e195c688912d26822a549f784bd00964b04a118475085a00ec69384c91bb2242201dc04b152a304498e93fd0a5e17b401d87e70fee12346ef8dd51a9613d4295403b8076172430d86090c2621a402a461b807617242e5897710d6186c02a45ed8b92172c30a860d12ed14be0258a9518224c749fe85ed0fce1fdc2978ddf1a42375c22b84888bdb195c327804b08ea012401d8a9518224c742e58d2f1b3a0154433886d10d62f7c2f64d2f952a304412982571b2601540ba802f1b293446688830b1a22037c1718d1f82ba05d46ac41039a6e00e436985c90b9a1afc037806d00b2019ca4283c70206138407f924727ca344606f8cd182ba355a3f9c3ff09121fcc2954c5d80b653025a1cb431a223434680812f0b66084c3b44c5b8302077a608c12f024e35325f5c4f50ed12f7e34d8d1f08ae36a25a1c02f005634023c6c02d005e34ba3bdcc5d0c12316a264cde92866376a242cbdf0ac22f62228c5732b81077e071848481bf)) (q (ReplayFast.packedGroup 6 0x152c87984490c5611f424785b924c60f9487090431cca3ccc863812b21a2084c06294268a9700d401c84df0a3615d4173851f076a131433c803711fa1b742e8930d0c0a52c447a42e78dde1b6c2ba84c5006a00cc01b803909be0b9c28d854b26c20cec1da855111fa54149e845518dde4c342a888f4876b00cc01c87552b7a0ed22a5c4c510a2212c3e786250a961be49d987f7103d152e2628679129247fc4b044c585f613142b98037125623ec45d90f30ce625e4335861b0a961be4660461b802222a41bb88cc8a971ba400888a90d0e4b5c93a88dd067608e4a1444cb845e1cba262c01100be018c47d82ad0ae624ac01b90f312f21b941748927002222a40198265220a0cec90588dc89871b7437488bc898300440098915128a49944c3438d8562219a187d06b086638fa17dc55d12b50b2603080350072018c26184c106223c5a07ec9251196149c46d401185f6004439580610072018c3a5838d01fa19cc33888fb12f20ec4188908c81fb0e34008872b01fa1d2c11a82fb061e1b7437c871f006600dc1349429053e0cec1648979241221543af887d11990b260308035006e00e403185e5251e181418988bb1e3e1c546de908d20720b24434438d846a004407e830f0dba1be40198037007219e4333838d04d250a414f833b26c249d442988090d3e181430a85e506c6232a1c6c2fb002203f418786dd0ce619c435c82fb01fa15bc47a42fb861e03f417d8011006e00e4495838d0c0a185491c892481fb0044019823501fa2404339803704d2264c33c829f27a20cec2b888d2861f0bec45b892e81fb0bec498899b0dc2004437c871f00c200d4019803900c6234c45a8585117e0c3c07e8e451c06340c26284cb278903f617d8931133622d42c2806300c20c3c45f8035007210dc07e8f168a3f00d401c84b10a62138a17dc51f05f60044395806300ca186c398874b0c561f942ae854a8fcb00cc01c90c9086e399a398c03700721cc230dc0370072186c398c6ef2519186e28f801110e2256c1c689628a97260430a89928a3f0bec2af896085f7147c0088035006600dc01c806300ca0bec47e90f30a9625f217dc51f002200dc01c82fb0aa223d4a5889010c0a23ec36e86790ba31be401a803909be0b9c28d88ed0e264a2c4784551897a1cac030805f006a00cc0148015006e00e4031806521e6137c22482e708fa16e4247862b12f224fc1f2861b1cca498c8708f33218e434409580c50c3e509a17dc51f002200d401980370072018c03285d105f6152e26f844905ce16e4247862b076a46a487043b58e560ed42a542fb8dbe171400886f91182146c29882fb10764ecc47d42fb91da004438f86250fca23c43aa84ab23161cc43b282fb1189147e44785510a3e004444086df0f1e31c447d4551911e22042e8855110e222042e8851f00221cac02f806300ca18ac2528751105700cc01c8e67219210cc86d458585761bc22a8c881111e00442a888c10a3620ac2c2930d12e120ae03080651102223c2a888c10a8e146c36f80110df2174403188c70e26210c41d87ad0c4a20ac4b6862b25c120ae008919b22d220ac41b859506aa0f340fa886d1109231e302860925c225b2460c0350072137a447c51f195623f42b4899a91032204447896891032204447c6ef10dd220628f88f50ad2260243ec3630729147e008872b0e9a00dc87980610072018c28f887d13020c448f4487d8a3e21ac01b90f310fa25a430a897090fb147c43ac86b006e43cc2a9887192b618544aa486b9956266c2a989608a3f00dc031806521e618ac43782e900c2018c187909c86e71b741658c5e802300d401b806300ca147c008899f132e21c4435890321e6260c31586df10ea268444082e9118221f43a48f35208a0b2c1b9920890fb00d4019803910f922064cb899f006e43cc03180650c5621c401a8033007221bc43ec2e709be11242dc848f12ce0ed4870486f80c200d401c806510dd21d628f8011133e1bfc46a486b8a3e004443589a090e3018402f80370072018c03286050c2a52c44c2486f89be4dac272486b8aba259a433c5c5238906a61b081a88023231c433801110d655d444780350072137c433801110d655d4463806100ca146c2a394cf10e221bcad9889290d7018401a803900ca1aec48f4011918e01840088939111e241c08d886f10e22394440917b10fa224c36e95f490cf231c49a893910ea241c173887d1102107c2c584ab10ce1534401885710d524e64729528926b24e44638061006a00e403289351102154c4424939918e018401a803900ca224c49ad56d0a8e137a493c6630cd6199caac8978924700d401c84e4923f1b24387854709c524760ce81951eb9243675381991cf1242e7ed82cb1fe9231e34988e50e7e1d4c03180610622202c0bf8011023600d401c84df120e003c2988155118e0d4c19f8ff520f606347b6480b806a00e4174880b12131b5c2724907a59e239601a803911b31aec36484e4918f0044030817f023a00d401988d9118e230a46bcf9726063d52463c1c1118d23267ee90270ba64062463c10f245121ae438886f067e4682433c143028221c228fc86b0a3e219a43cce051dfa0564778486d815e5284a66451f90d6147c008800f02a5147e435886d0a3e235c4638061002247ec9c0811f123e21e408793b11245) (ReplayFast.packedGroup 6 0x161612f824b05190bce17482f28a97114c6708c330af228ca03cc13900f202ea265c015198e02862af8c02802b15d400a400b8ef21f24050800b07a109ce108827303f1131604b825b2889130e39382bb278d13060359350886702bc34a837b24b1106e36e86e718a90cd6507857314610c3e2cb859d14350bfe1fc840121790bee09c84d101750b9e33d88090fb611fc20d42c98f9e1e9c37f95df05fe1814ab441138106210207ec00f0da246b48c140659e4e05ac72c4063803e008c0a9406185d20d44177405f908a400201cc0d526a900de0418152806704a40894029801e011c8f040158ac22fa2009c03108660fe49304011a40a4694874400f802200a4009800f1149004e00a80110052226c44c82b70066004c1a0866b0dca1744938400f801e00e49474033802a0044014889b06ae2262014c015006e00cc01b80150072003c94788db002653d419d920910aa1d7c42887cf0f4e212c47086e50b8a219438e80290de2230c15786ff06020bfca27951d0eca0e543d08129041a100c27782c905461da201bc0150026003c030803900c60d041ac928f006e1bc418882af24ba215c42a9209101603f201bc039001e4a3c4be801329ce233a019c35f118500562c2800e8027003ca7a835113360ba437888b50dae248c498400f8022004c03184c1001e00cc30280151326240426589810c0e1c7c4c6401580661814008800f09820cd426182e7006e00e400a889d11f6239c9b1866710a62024ab1848311e6017c47a94b10bce179447586bb0c8a310202fc00f002a23ec019861511f900ce0078033002a23ea019c033001e130c01a8015120100d6b04936280670044007889d002b152c1a984c4801f005419a8011001e227c48a867d123219b426182e7006e00e49b182a510a62024350869f090e181448780f5122e2414a7d94b112250056008805f006600e40318015006a0ab41874035866a003c48a801500be0194216849f0982018c34d882b24fa18a200ac335001e2454008889f054a017c0088063055a0cd402f8065085a127c837400f80220bec454847f00be019419a842d093e018401c8063001e0c24845400f8982003c00882fb115211fc33d88af0cda017c0328335085a127c261801300c6005442988090d3a181438f40158cda1ba439484370069003e00882fb115211fc02f8065066a10b424f800f016a00cc00a803907ce01443aa873108b610dc72f473180220bec454847f00be1cc23aac033086e3972398c065066a10b424f800f016a1cc217dc75505f6264a3aac05f00ca0cd4216849f08fe004402f80630eaa0ab4152905c8eab01840318312806b00d401980371c160b2c71c4731806600e476784371bf50cd619a84c185ce265c4d080111162130c9b1885310124e4c3028037007213044c194b1100113061738011116226849b1885310124e4c30a899e866b004419a873111550cd619a82a509811cc626186e309820cd4008801300c60a94457936310a21f3c90a88a703fe2264afd855689830cd414f84c313263304260834b0e62222c3aa88dd0a9623ec95890e88eab130c4c98011115200cc01b92d70cc619b4134950511f51cc64c98cc10986018c03083130982004445488cd0e620dfc46e94e70a4e4b5c4bc892b0dde249a398c8cd00c6004400981ff115241242d581f7130d130600888a906be233219ac4c30022018402f8063055a0cd4457899309820c24469835f20b20dfc41988e289830cd44c98011115e017c03182ad0d22130c03080350066003c01b80390162224c1b284c126f60c4c480866920c240d4785905b1c763ac416584330322175a260c0111126003c02f80b100c60ab44ba81c71d363fbc0d18f4f10423f9a19ac4c306961ba438e801100be018c156845300c2004c1898731198222a46d381ff119a256c823835f03ee0e5426087bf09560cd2398c4c326c621543af806300c20c4c1a5801100be0ab401a80331e1638ec0b5839c8987004401b8039117e225c45d86670cfa0a9445988bd09861bfc9d193a51172181491c472f86ae49e238fc1ff0aad09ee117827a8d7341f41658f1c8c3705e4712455183ee44da028c0511d9e3b4422a8ecc86ef19941b38687232a452c8b442e785ce264c2a882a505ce266c17389930aa2186c4c08377260d186e17389930aa200dc01c86710bd2179436d860529aa234a1bbc37711a517460a188a28aa3004417388ae899700dc01c91f6898b19cc0198037007209b422742e785ce004426285731141131626584c50cce15444618347076915462a884c48997152c2654551854a132c26286670cf200cc01c916d10be202441186a08a97004402f8033006e018c3398239055a09a2265c57305ce15d447543b586e2132a173c2e7098a1cac030805f00c601941da842d094a1d2443786ef0c5620ac2b4855119550ed617383b5098a21bc47e86db0dde23d43c78c70876b0b9c26286790e56018402f8033006e00e4031806521e6112423e83b50e9221bc31586db05d21e342a5886b10ea154630a896a8a97199c01a80370d3a3cd482288250596147e3ad9360876b01941738039006e43cc01a84df0a361cac03187490c56438401b90f305ce1314030805f00c601944358875261a25aa173c4bd006a00cc0148015006e00e403180650aea0b9c28f84df076a))) (q (q (ReplayFast.packedGroup 6 0xd7c1ac8b2e84172a6c5598abf136a082c56a4bdb8cce1b748a64bcd8c92196c2264bb985d208a4884862896873c0477281891ce12a6683f839320011046365841127c622cc1d183bd18152a567348eeb03123b7a53fc1e7113d03060608ea4947318a4a75807294671c9408f873901e1289e34d81731c1528760b78f2c942304eca3043a9a4e60f941d484e493d754a405a4897807e225a4f0cf8f03123b724d0c19103123e2a4cfc19103123ba24cdc1b1239d265e06c84a48e9b06c42a145af8e9a16ba4c9c4090a0e04d42a3474d8b461c943a645878afa161a2d7cde51b2216bc6f7498f836218fa106c98f042a0834826498fa08e083c831498d850e1dd24c5d2b3004d20d643c81711069261e660848709062f32094c30102521c5a3e6c6dd06961f345e8416582c205946ff4879a3fa21e24c2cf3f1f2e062474849839306066c0c281971cf1260e46b818303023a024c0c15902ae384248ec90d123a06040c38e848017116c005490d9302247448649819d163cdc0d18fa092fb25f421a84311cb525f686284371cc125e6b13845908aa3b4a009c3a1002525d61c9907692e30ee4013496d812a01ca4b5c27107050a060fb8599079e0a024b4c623081644a4a91496785b2443a4b1c17d1c6925860b18f068ff305143fc90f7253a43924afc37f2b6629ea4adc8a1228925569e086910d8e45924a8c2350faf1724338866081fb1b5407e42db85d20b6a3d4c4b10a66138a320c0e726090a0604e868923320a043d4864124ed003e022800e8ee31b0c36b84dc825b04b40978efa88eb195c327847487a7091c12c828c8003115c0009440811f0fc41d08457011e0f4c3eb8770929f036c20a849e8bcf0acc19e86e90bcd13f61cb8127025e13f248ec183123925367468f9103123ce2190c143064125260a189e491e701bc08288f2928b2ab42c68ab6927f1c14380870316b522e6a7f88b89273034c0394919923256e44f04919827e4fd22bdc57b123228e4647858f195d24d6024821d00e520de2d18836926719f433d8677153124c619882c3029924be24a849300e5246648c9595145124662ca8a1c92032404715900302ee3bfa480c91902da2402495cfb11fa21a6c7ec4589815e4fa22bdc57b0b12160c2be8c888af715ec5198577144d15ee2c0857b1435249e018802f005638da1b8c3712b062ee21b8ca7f06e20db453746f3a3b21bca41bc8370af616244ff4925a8aa515c0a949239e92062474a46f39a921bcc65742918522487c330491f869215c248cd5191e4102e613885eb03ee4a9c7579245017202dc7d3801b00ce046c7f281811ec9245e3948915a4aa4852489d2d90f49243e3068034920f44a4aa4482f842a1da23b0c6d909ba0ebc01d471386c20ac439084ab021e20bc3d292ec89db1bf440a87cf0ec217bc276871286670b0c0a38332920b039c0a649038dbe4cc2480ceff02e2381a47ec06f253108a6111822905e523ee9f1898a91eb16042c68cac91e7576c27048f1846a579a476c225044209920ffc2ef057a07fa475c4410789239ea22947491cb2fbc5f088c3885a15d446148e386c6438c399471f868a1c7a376c1510dd9150609c84d70a8123861bf92a491bb0cfc90248db843e0bba24ec40708d2127218dc6b70635204611783410cfa0a9433388110f66214c92e87578d5a4d820fcc0410eae07e220ec721083923560ae8169200d234e21183ac919f036424f48cd881a127a465c3591d85231e4cc856112bd231641c915522a11e46338823906a23ea40f88ee1286909ce01780410f2209ca3ecc707079e1a042c5841f09561f6422e48c397de15ac656400f801e46da460c00f18f122fe0079648917b003ca3448bb801e57ba45cc00f221922de00795168777003c1dd4497801e125a45ac00f291922ce007949482a3003c0a848b1801e43ea457c00f27e122ae00793f69153003c91344b7801e12da453c00f24490eae00783aa914b003c8d648a3801e45aa450c00f22b9227e007916e87b3003c1ec489d801e454a44dc00f2229009e007802680e7003c03948998e4e053a44bc12917d5224e135823b0472052a447c6d32bb200ea3d0d5df0f4220ea445c7252b39221636986c90d9e1b04a8742018d261a2c1004881801e104c8d34875a2e606840c78f608fbf11642d381a309121f7c03b40bb827202ea190c703064121c601791bc8de7168c379486f8dbe2842435c72b188121a637f830090cf1c84a0447e58cca1f9217dc6cf05f52196335933490871ba4679456b8aaa15aa41bc72b19c120ae1b189ea86d7194c1b548238e563132055c1490155082e340924a81bf0fc406f4061857601820fcc20b03f12086174929490170ba494342ef85d20bba17ac2e905e90bc617482f08deb0ba437a436f86de4df2400c6e32add1fde1ab95088fcb19dc8ca47e18e1253923e4c71127790efe33d83be8f431b8c9cd478f8dbe53ba3c6c6df29b51e061b194f88ef300c4a134765809237423aacbff007503861ab95c88017068c09280e109f2002c3c047318e62405c81881a71d551cc639890b7031e3b6a398c19303223b2a38fc75b0f5e0acc95c863306311bc61a387e085a319c437783c321e607740f482d11266181e00783c3096a45bc8ae8093089d179e38190ec8ba304bc38b45c5891e48bc23994af26fd) (ReplayFast.packedGroup 6 0x13542d5825f0a7616e429e833b053e547c6ac8fa905e61b2c15f811f0e8e06e434980871a7a35d45ef8bc89ab316ac6a584d52a3e091c12f853b0b7214f428d83532afe0b0cacc811f26fe06e404380cf11ae35f26a5c25f0b72242446c87470caa0ce41a982f304a2186a12fc53b0b72352c12f867104b219cc6ac8df1064e0bcc03183c7121135662d586230c35352e447853b0a7a352c48488d91ae216ac6ac8cdd1ae535c63928df10e760c9c17982db293251226accd4b2bc623642dc89090a7614f428d85ab0e8e0fac349861b04a20bcc6ac92ef010e11246b881c11afb185c4de8a1c9ae335c46ba857519cd356652e95b09a97223c29d853d0e4a133c9398d59268e527c6a58d731be21cec5dc9499082222cc02d881c9ae716ac26090eb04d2022411a832b016a053ca3081bc9ab31354267888f0e4a356439d873919fa26526acd2730bfa1354447853b0b7214f43928d5906a208e419493570e6e1984a30861b2a3e5144216829d010e35ca6bace3302f23c126b9cd710382185c0b78f1c9ae335c4a9a81792a7935c605e88870c2e35042408e331ebe40bc3ef8ea8853b06f4ad880d30539186e6208bef1ff2355c34d861a9ab30d4ca308063029e2ea4a9988b305e609446a74d5797de05e47194d4f988235366688ff8939320ac4e4835d13b131060b78c408967525c1d284b29a971bbc95e4d498dde4af40134a538dde287a14bc693052d29461528a6114a6294452b93d70c5d2956130946a90df3ee40b38e4a8f9b192c9d344b38966139235ccfab0d361ae2105c6a5054a082c43787cd14a90eb6013889f0759351e7fc9081071e41da58dd4670dde07ca52fc72b205e3e8c2cf8ea890df2b6c54e8ad1156a21bc56b490b92163bea52ec13528c1296e58d8a5e94ab082c52d8a5514ba21bc52b4c4198823c2a6a0d0251d4a116c80f4b1b99ce47041a0961094bf297c67346b98d7240fa52fca5f1636214c425880921ee468c5de94df15d92c6e9048bd1163534ae33393b90fb1339e673954b19bd297e52d861514bd1f66374936085972ef45d18b8f0fb22eba021d0371e320b2c83b40418086010401e8eac99bb105c8c6460f9a56253466e40cf8b72146c067402b805a00c40158e08818f1bbca9181e909ca53ac44f40c38186031a17fc60f05fe432c1f890c2824b049477d4d3f9a7e06140c08f689a7f3eb40c58f3893e7121c4f94d3d836e235c30b4d3b8722421a69cc9a11db2064c0c68f80819f033c7fc408781a624e415480b1016e007c0438d3787d257fa680c3b71a0130b62e58c2c9a673e640b38e2c9a533e740b38e2e99bb06dc502861707d63b5486b90cb08b6221a067c1b7140a24344de40c38196030a063c0c3019e031c7174c438c32183c3b3402f805a00bc0158e0093ef27dc0c081871f1527de7a5818d1fa9253648e894d1a521a6c4fb4be188e610245024bdf92662f7a51eca3d17921a6c0b78f28979305bc7954a3da02a1a6c8084a3b97922f820d0cea903423d7a30bcc43147a183451d43f3a1520e3c85941a18342405217fc3f305fd183e30b861d0c1e337251acd331469223e35f888e85fb42047b982fd209534d617e8fe09a6728fc2a98a2a91af261446b4c438c2a588a484c6c312112d0e5a1816f18863a9263ac64d18e934c60938f7281ef03dc44e4d2f93423b12695c9bd123a253434d8d2993423a5a691c05b29d621fc51c91de9a433efc760859f214527ae068807b13d602ca4fbc9f70302061c7c24d11886254aa686c0d100f602cc05a8c5f2a5126a603484c10c561c3434586030dde0ea24d3c2a5135211fc4d34ce187524a34a4f49b59d2606247a049a5a50626943e689b498e3064473b4393a0ee0e4c82e49bd910e11fc4de4a099f223a6c2cf8fee940b1a4423b8a0388e6109c1f449f79f9a06347a249ef807e31c24dec9f913ee27d443789ee910f282c5028a09137a523c501487f911221fc448887710de221a4c1c5ab0d26492246bc8d713063a2c0d08f3697df338478040c181822fba684c181031606347e34c4187223c52608c12b18212f265e48c4103223daa682cf0102c63e72681c3af00760974131824f0bc651443304cfd8e4a1ce419186d899f71cdc9ab40c1819e0302679c2271471338677c869b1e093366785869b1e3933467f3869b1ffd333e78c816b1c8d33362fe8c8f874e0f922e9ce532142031421b83b7805e174c1fe83b6853b0aa41c0829d00e531e60fd83a3219d31c602180411ec5084e1098fda93db00fc4f64c6380920864039440188fa406c20083f3289a40825e4cc411cf521d643a8ecb202e06247c149ed807a39e24c3c9870c3f2f246554125825604947a846198c3e18643088cdc9273011449c4985930626140c7818b1ced032637295f48187030c06280cd1c79030e71280c91fd902f663180c30179121e243848313d9030e06480c31bed02f671780bd1d49318e06280cd017e37ea62fc74b0e7206e2626c89f09ca03dc4b841959f4a3aac0ca8f60952b247454a4c439eb6068c8124c418312063475a4c139dae06247c34c11824e3b8a605c38103792ffe02280d100e5253648e894c97df4c9498f8eb2979318346664987930e18545e44beb836e28cc0dd4be19d363d3c0d18fee8d4b3fc478781571f5d1a8e352862d0d452f7e9278bdb0416)) (q (ReplayFast.packedGroup 6 0x83406090151fbe3fc47f18273202a34d47af46998e4a04d484c415f97923c14719815f1f450bf69a380c6823b1a6c17e811d13a9102620483ea8497092c948460fa6ae11222e7cf9d02be38ba2cfc90d0c2e0ef2226c13514650ef67d190271d52167c81742d582724902163c73b0e4a06dc1c0922d0169052e48686170295080e3ba93670a8d047630689d281d316ac34991008113073430f40758ea6146c29e85b90a7601d426c84d109ae022412b826304ba4a3407482e302020b741a891090c46047410187e7185a047c0db894d0c2e36ea101d1090e4a1b6439c94b51a1a34f415f8202845734ec31190628407188c7ff411d820236ca074c10522260d4c8eb802301d23434abf83e5221206dc67e949f0cae30b4223860e811301d426b84d109b216e408e82e302020b74175928f011208ac3c491090c461c9436c8739296a317c123829d0c2e080c69f42bf8c4634f414ecd3b20c5091e3118d4c845701d408e808909b2134416e910909ae4a3c31185b90a760fac17f82eb02020b8c163853d097a146c12385cf0c9e1b1c3a3811f105200346c9829d008a0b5415f8623115e501c006822a85ab3394b258cdf0ac232c214ec8a7036e023c43f8d171a8a06346b34247a212188c39286d90e7252d462f80871a7a21ba0a5ce3302ce3e8a044c53b09b2134416e910907d60bac1a881010e4a052c0a781530112020c9ec8269037a191c39c86d88297136426882dd2212135c94786230b720bfc175835102020b8c163853b0a7a12f412c82470296173c32786c7225a1d1c05e8153133620a400b94071b26023c14e82bf9b2e367c6988870853b188c457822b839200ec0b984311a01023e01d8ce51a3636146c1808f19fd052e39286d90e6e1ce4a5a866129320a740a5411d89a2136429e810522260d4c074957f27f233f2067cd271bd635ac2cf8de280eb14ec03a825d019e0c2c17482d5023a33842678bb8823b0b541a882e9049e098c12b888f0a761c94170811d19f6113208ed11f0a760ba444785b90a7a146c46c84e513d612d41058beb023a08ac4a68eed10fe185c50e82bf134e024c04a8c4d1136530a15fc297262243fa115cbef121a185c2fd420b80fa5122067c07504ba098c12b888f0a7614f4392872b0416033c17482f30752338436582bf293e27ac08f90f3077a508c459944500fa1a4c39d8beb11ae31042dc8d571a09033e105807504ba093c1318257111e14ec3928353019e1c3434585ab0cc20c8c1b59357043a3384377862a819f223c29d85b90a7a1cac31184c10c521bbc87993d32a42025c99f945f099e0a5c00d8beb19fa047c6b988d71dda269c067420b80ea0974127826304ae223c29d85b90a7a1c9428d82e104160ba488f82f30d960af448482bf269e27ac226811f17d61a4c39d8d3d11ae081c352887f045628f40398095134e0e447fc420b8a7601d4131824f05c2097412b888f0b7214f4392851b06a6082c26784d50bc633f422687370d264d5c4f5832922820b0c0dd822b023e1a644c2887f12da35f234ccbef1ff23f9c34d85fb82c63e8a226c24f088a340a170c7250aae17f464785fa841701d446c89eb06a64b3caf1890904c6095c2dc853d0a360b84abf837f024211344a68eed0c2e287434c820a889b3f9c682869b14bd0b8646c8909111e16e46b88d4e84071a6c067c391210101d6447853b0e4a033c03a826f26ea53a416a870d26ae4a3a03ac0cf0a7616e419d87190616447c1a882e10f9a01d412f83c700c6080c666425f8ce6113203ac53b0b7214f412f80750407348c5e4407585d2139488f83a90bfa0bfc46c8449005e030c28d814f28922844a94807501064a9c18889ef0412080c51387591439097e29d911f199a0ba427284492aa223641d485fd029e5124508952901062ea46ba825f06aa1a6c2eb88c91a822a5a38cc0cf0a7a5072101d55112661c6467389a90d42080c4124719aaa224cc34f88270f9e132c353c7190d4e1c6a5e4c16f02e6383a4d4c6190eb338340e487590ee6510c0b781731be9097e22495511aea339c1ce87bd04071d6c5e88014819f223c29d872517921cec39c80cf0406089c12f82e9075249b40f88671251e0bcc134823b0821097e12f8bc90e761ce40678203111e14ec2dc853d0e4a0d4c1bf823906fa0c8c09093570892333c1119349135228e2667c5b90e4a1cac3e687d70c5601a405b8d731e1a333a6b9c5b91ff224346abc9a71411089e3118cdd0c521bbc338928d0f9a016c13483bd26ae446c11d88b306a5080e447853b0a7a1c94679825104b2091ca49822721d626a415586610dde43cc94682032b6e0e92667ceed134e333a067c0cf04be355a6acc1c10c2d355e2dc8cd9999a348c50e8cd902ae3ee2691ceed144f05bc5134ccd9a0a355c5efc69b1dd9033e5e4873b04be223c29d853d0e4a146c1288259048e19845ef8ccd019d2f7e44782e9223e0bcc51982bf057a2424a2888a1008a015c0db8d23152a05bc48640cf8a762f2439c825f111e16e429e87250a360d4c1bf8323010e04849ab84492bc6033c6be816f15292f2612f853b0b560fac5e4949f19ba18a487586ef0ce24a3402d8bdf04d20ef41a9823b1a9722cc1794bc9979209442dc861a9793097c5e48bdf06a60bcc36587470c8a47aa5efc2392b3219141344bc99a96) (q (ReplayFast.packedGroup 6 0x1d402084d1027251743118051042e343408e42bf8c8e19641354261827203ac16f8078842f444c041912d02a208e4892873910150146311853b0b720004020813928ba136403a87250e56146c06e81b70b3e253430b887f115e014439c80eb00f2041416c820182ea41f2028c72b0b72010409c945d0c4601d4000853b01ba06dc2cf894d0c2e0fcc26b82010a3621fc20484bd042e288c130807300a2024caa8829d0dda1a9c49989a71b4501461048097044210b49af81ed00a1098698882be8403188c02140dda226039c06e807d039208e489281d986fe05320e4c07d02a3039c0a940dd84ca20a406e81ed00e6515428b92110e7254ca000c7530082134426c853b292600042d591090aae076489340018a7616e4020813928ba135c03a800101ae318c1008d0d0e5616e4020813928ba14eca49807509ae000406b8c63040206dc2cf825308120a7c28d8d5913ee372443f807302a20aa449982171446072404995510d3e209c3e786a6839314ec09c8073041216e426b84d9097a1c9404b8221085a194c21181c90e7203ac03c8105057a009a0e4c747271e014644381cb03921de4028421791aa3f2a100c24901ae444c073807d267e24c4a618221114205340a9837f0ec9000629d9493008204e403a800101a624e415480b5010604760488ce7069a023e009807f82e6057470e40139c52059c7ca4001881214eca4985b90082134409c945d09ae01d400981390a76318c4f785b909ae524c25e80bd05fe0244673834d00fe010c0e081c918160ab410f80008027517439580690556004c0db859f008735640484013897a1c9488980e700861cec39c811d029e202ca0e82050cae501c0478e7d0025047602184bd0e4a05fc1bf941d040a27bc0a9808b00270bfc0098091812205cc0ba8e56812338cc0be900c802702f46738619069a01fc0e48001048a00ec6db8dc50026341a000c619124e310c00085d3207900063bb81731ca237e470a8e5509f2000203fc0bd1c523a7c80290091ea61f7c8054043837a3ed40a740418ea601d4392853d0a76010437786710752085c021870d29d61a2c2fe86210c0628e403f826b04ca08ec17e407f8ce2223ca22809529ae209491188f10fad010e29d80410dde19c403a95230786010ca2f878880870104377853b0ce2548c1e1821700ea232402184c119ba025c03f826680870104377853b0ce2548c1e188c92846223c29e804317d62bbc03a94d7042e16e4392872b223e178c12681ef00e60c4c04883a50fae1a4c39d82011ae6235c14e811d1dd9085e29d80410dde0ea4338853d00ea085c38694eb0d1616ac2fe86210c0601cc06b88bb29ae449a10bc6ef0ce243ac2f182530f110796338844d0b5643ac2f1821f024224e40dd4041808614ec2dc853d00ea232402081e524da0ea493983e505d2007c1d3822100d218ac10b4221a90e025a10bceed0aae17ec34d82172632226a10bc9751ff1079602080430b7201d43118eed0bf61a6c673834d12da3c8c0ab8fc080832324124853b2926096c1708253008616e429e888f00ea1cac1768ce70c32010468681b71ab2167a020c34d0cce102406b8c6304b6092414f84bd0e4a1cac0238073055236b44998041042e511433081e5012e10f41aa844d085a1b6c9b0885310aa20243af86a10732033469081c9076e1de481d42178e7606ec57741e583760482021c53b0a7a223c03a8725119201f417a80430dde0ea40f2870d29d617f4310934b00e6209404a94d683cb19c4377807d0a7616e4a9183c328464cfca6b882526221304079c2ed01e605d47d5869b20ed03ce1768bef02f625b2021c53d00ea2324498946105ea01f429d85b9111e1c94021809501e64d7c21e88d90a2e016c110821703ca22849a586db06d6188c13082ed935205d40b78f2484c3339c4cd834d0d3625d44b640f38b721c948a292d1290e053c0a984d529c6562a021c0750a7a232449882f500fa14ec392933f28be21bc034862b04c2010c2d5926d0aae1f9c1f240438a7614f4a3085b90b46146c204886f097a010c079426180fa223c126826103e6198417484b281e703cc98882ec81e701a431589a90d72287498c89bd037a0dfc03183c705fe03ca35cc9a11cea34ba079c125135228745e98041041a275423f8bc4808701a43159551027a339c1a6896d0382185c60581bd26220dfc0318153078e03cc02182f11635010e1768a5b0d72010a4b6cfe90d364022498c07d0caa1cdc39d89eb28c206f4498814e85eb232403e853b0b7214f42d1888f00ea12f4392829f01ae094c124825b18c633cc99f82e1085a43cc204896d28c211144f7890911b20bd40ed89eb0a2e464c02d8209113e1b6436d812505fe266c4d489d593aa033405f8ed493ab3c243b38a1d0fc612240288779212526a6806817b1e09266e3a3835519ce26161a691f926c125b606b933f00fa16e429e87250ca61cdc349873b290e13549a5814d023e562a464c0750f1121c632592ac8a2f01cca2b92110a2e054a437c025003a0084a6c83c702a6236428b48298c8a568a412c89f1a911f9e5e9915a8f131f9c3c4817b02fa37fa3f3c17502de05cc70247899c5205e477e475986fe06f238dcce7099615d438cc6150c1a2fc22fdc5fb02de057477a45fb8bf62fba352d26f05c10496608812484e7) (ReplayFast.packedGroup 6 0x1c94131868b288a50dc04b41f1818e095c08e85b900021c94395816503e2089c05d94250f721ce43868c5f03fe4254115859e844f0474063816503e2098c1278257000216e4392872b044e1cec22295bb048d089e2dc80010e5616ac11342478d4a089e0ff85fa83e3098c127825d0e4a447c50f85e506a61b0c222873b2afd031e08e85b90002031c0b286f50ce20ba435d876f0892177c134815f259e0d4a063c11d0b72000406386cb0e721c3410b81650ede097c22483390846103ca3b83c903e20d4a10bc4170c52084e036854483ff03d4a0940c7823a16e4000872501760594339876f26fe097c96d84490e8e108c207844d079215140368067058e48740638629269a0dac4c68268818f16e4000872b0d4a447ca8f8353018e4b3c0f7c0f5010e26aa0f2c13b2a2a4c520b2c00108dd057e9b387750a890476000853e80a31c94028874681bb093c1318661288a097421180bb1a960d4a063c94d121902f612c9200810f0a947764075a2362652021c83510f20594ab98eea805f0cfc1a689e8805739f448640018e4a000434887530b7214ec01584d909a2135c01795bb2846517c50284770b961c3488488b505a900be01584d709a213643a9853b0a7a1c9403a802f0b961c3488481ff04c20b5416c928d01ba524c2ab402f80ea000401584d70ea6136429d85b90e4a2814061802f0e7207fc02a8623023900be01580010ea616e429d853d00ea281401795ff07d2008c08284d909ae030c311945d1f6a018c0dc80870122010c673834d12d901d63a9853d00561344a2e84d709b2000429d85b90d221c9405e8a050186057c05386cb0e7201d4063810106a2096404395ab18bd029e053807882bf173432b8d36818f1a443a386cb00ea0b8c1a882eb0f9a57fc1f48063048e06e43118d590455030e3389522817b1c942e5870d2212029e16e82d4805700043a985b90d221c94447802b014e48cc0498317084219cc917809522ca41c4a4380450cc2133c26a8849074616ac127824d04924424a1e88b306163bb405e890b06923ecc0ab8f12817b0a945288a590956295a053c02b00021d4c29d85b90d22508ca2f8a0508e611dc38683df0c9610a404b80d7014e4d7c05e944b03a64c44451889f01860bdc17495d68187223c39286ef26960802053c02b00021d4c2dc869128be11dc214809701ae01a432f864b08e614ec50283df0b561c34447872504ba029c2fc862b052e1bbc2f4844d018d029e2dc853b140a16ac386869108ee0f64a28890926220bcc1a982130b7237c41a992cf036e3bb42fd869b1686085c2ba928280571d4c000802b0ce64b6a015c02b0f1101de42488d8805f11b403b8870805700ac022888f0ea614ec2dc853d000200bca30811f004612d406186bb0e1a2bbcaeb83e9014e0794aff807303de1f32061d1db036a2bba017c0010ea614ec2dc853d005e1aec39c870d11b22124aff94512a3e1f3466e81ef03e20c2430d402f8056223c3a9853b0b7214f400086910e4a057c113826d2bfe092c1e983df005e0d4c061939926b2242417940c38fae4a3c11d841126ad00be3928691111e092c017860523b614ec229835127824b3c1938323227609bc9ab862b024a0824aa880c30a36383477682db02de0bf40c681871dbd0bf615289a485b7168c9148d331a5200fc1fc8d1084db192c214846d24da188449c82fd0f99089e875822682bf1d4c000802b111e14ec29e872502be17f41ef944b07a61614136835305d2447caeb86d705e64c4444d426d8b7209b20afc7530002476c015888f0a7616e439282db2bfe0f4c42489092bc648ac1748df106a64f04776815f1ab21a6c1c942db805601143a9853b0b7214f400082db0f9a24e4043822527820e941a942db8852223c39283a906a629fc16d43a98b720944136d1db06a20c9c1858cd8805700043a9853b0b7214f43488a0508e611dc38694eb0c9610a4015887104da087c05e807328960aac9a4402b8ea616e429d8001140a16ac386888f0a7a00ac22682e906a6084e9e08aee80571a4423b84290c9611cc1ef85ab0e1a223c392802b017a1f34a498cf30dde0aac2f480c7899e4d5c67e8212817b4d1c063961280571a4423b84290c9616aca75870d111e1c94a25802b05d20d4445a910900a2227c0db81fd070500ae386944b0b560d543488477017a223c22987251be20d4c967832326924d5c1ec830b036e057c015816f152a0edc1d489be876f185426543a99362531c51f421793f218544fa402b921a00aa100c201042d0e9e2b588e48727173c5f742138d221c941a988b307060114025839280ef57fc239826d043e24e2015c15f042600ac09289ed1eae34cc1fe87670eee01dc71343a5916a0bca1c9c47b036e192c02842f59af205a46a942df884253da165d12503e50afe19f834d0595085e1c98ff884032f7c17641ff84ca0afc13040dd8432318c15581fe80eb444cabf835280a34d2c19395aa8083339c2b6861e80031c9402084d909ae00042e486712bc64f4c2f484170c521c3413040018ea6000403a804109b2134409c945d09ae1c9439585b90a7601442e5870d24da442413080eb07ca09949af8105003e27ac16c822101ba2fac03480950c56085c4a6820105be0b865258561145d0b7e30a8a2b13ea157451f4217877a3fe434d8a0880a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba410993890b82123c2208dad09ca082c0db407b800201ec128407780ee14fa005d0b11d8e403c7938f7d215e429c1e080bf001501ee100807b269e000407b83a986a6097417940f7a7020dfc259875880f7133c000938104021c940db80451b5a01ec07b869108420bf21d2c3a507523c1a1d2c16f0749145e0f485e889f330342ad8c28899f0804a2f8001040212ec99f81b689770a6c06c85c08967516c6d644898c9e4d5c1394487893e170206ec0dd29e511b67b0903103463aaa22bc5750abe2db2226c4132921098613091e310b111163988616887b080c8f1828b0847578c02844118b8214eca484401a52609421efc3df0e850196032900e850f44ac4c082871ded0fe606a849e87ef17041d343f38b820a6a1f2c37f06a50f7e3a286cb25d10f6661b841f197d0f4e333948926c10f260d99244878f05c40b68e1087830ff41fb90be877b3d340c68fd6877747bc9874393a3ea2cea106c1a102de0832028c3bb00a2185c4c3839280a3278402890da877740cc4c39028876f08ac0b981a0875305d479343a582f6403a1bac1490582009a140c37505010e4e609902886673f3c74b84571f950c268ef861705ff3f640ae9032842f105c10b8629044651e2165c17b024a058c7ca42c785960b1c0ae8ef685fb19cc127866085c7291426b844885b705bc0ae81731bf90b2e0b782c792c23e9214bc67304d50a1e0b58e2284e71914af0426f84a648e2043c0870aea09b6043855f14610986145885884a32a64832407f80fe258c807424b8e36092a126c15d02e63882125cfd91cce0564819424789b2029a115ce3f1cce1a6c730420d841a3c42113c92b02ba0682106cf350d363cba100c0012c55076604b82632889065675189b5030606047414189832a076474c81891e9907fe20984a483cb0a9413e41d98306060474441a1a2163fca0b2c88f0c1d04960b7817502ba3bc208ec80b05a903ce2b2854e81bb26841138e86819f3f240c68f42818f06c4977401380fe004c0b4817d1c3101fe0ba807e810f27ec2b089f080eb054c0dc402d9a720682015c6470cae111a012c8a112e20eb2010d3d50666262a000c72b0a36000406381650a7e16e4010813926824c2ca12854505d23ea420b840f24de0f04add81ff1a1a0ef40db89f704550086000853f018e059404a87250e56146c010869126f648bcadd884919d2213c2d59071212a0924a1e80f5010e2a9c554895f14d10086000853f0b72084c0b28673018e024c016802b0042105c10b92df29821c3434585ab00ea00942ec85db26be521a012c725269607644ca40218002079401680c700020594109802b004a1cec03a873903e2033c37a802080eb44d48bb8381029d0086339872527864d2c010935f00e9033e00081650ce614fc2dc80dd0056009439d80c70e4a172406782530492111491c40dd8bfa1a949398c74819f00040b2853f0e4a031c01580250e76049436d821303e200b49e185b90ce61cac28d80cf223603d408e80dd05d9033e049935f03d203cc1dd4025800214fc0b280c7042607c401681e50b561c943958025226a1a4c10640258b5616e4392872b2786009435d8737024a07fc067402581261c943a386550ca65274a4380250bbe07a49a583ba805700040f280010a7e059410980c7012a19cc3958201082e085ca6085450e1a16ac09a89eb058e03d40159629142d0806000853f0426031c016872b0a36091c39c89eb040244d48bb838104562bbc0154201800214fc2dc802d0401091e000853f0b72031c0b2802d0e56146c98482470ca61cdca4389eb081e06ec2a2813511ae08aa123c5ab0e4a1cac106c7470d7604940ff82ec824b4f9c21e933a81ef1b5436980f6804319cc52a802125022282012d487081e0f2401282cb00c500860f981d5004a008425d411d98922e6463b8c552bea2d4206ec60d177a31bcad98b4c819f351c14e8cd0818f00b4000811d0b720594224840f0a8a04e43c44051890e27cc23f8a00805b0004395802d0b9a172c32385c90cae1b1c67495fd042e01443a985b9088e57fca1b81ff267e27ac0674051805a172c2e480010e5601440f881ff018322bc6c64051805a000467486570c8e113c2b1402d8002031c0af80dd04c601442d58a5d042e00b2028c73b0e7237c41748050805b00040f2811d0b56031c000943702be037499f842d049e097412b82130b72168c392872b024a091c84a8317130610241028c41005a1aec39b8a1f088a07fc17f8272805b27bc106812517de3fe4060802d08021d9c13987e30d3612247f784551fd5091e08e8001018e057c2d5943701ba4cfc127825d04ae1c9439581ef088a48e40ff829d1ffd057e09c934081bb000408e81f1018e50dc2dc81650ce61dbc12f92db0892103c455824702be037410b870d0b560a1c1b540dd823a00042dc9437018e07c40b28449081e1dbc33988ab048e094412f842307924dfc88f80dd143d091e224825f08460f24339876f0e4a09a49a385df03d222849a587390c3508ae07a8a15142e2734ad989dc844f063476c421380e2084a0f8c05d00b215120f7c6930e761a44ac540dd9be21aec3a340c780020474a1b8725018e095c127826303e2105ca3282170a8a1c34a75868b0b5604e409a8227223203744f582c723023c3439581ee844f07c40008217018e) (ReplayFast.packedGroup 6 0x9be03e826186a2054a12acdaf1b6208ac0534203911e0bf435e820284970bac05386490cba09a2115c6c70d8a0bf210fc421290d085e86c937920e5084e36886d5014d080e44793fb09ca1b3c17e420189f215ccb1b41c38dde46fa045c0e709ae189c0a980a70116192422741898c56188c034821d20da02d2071d061210a0e447fe40d78e32035a067c0e30256033c84a414b8ada1554560412b825605740b98e1e82573e840b38e30824b4f6c0db411f85560aa4039411382260b2c09281691dd5044e16581251df903de07b8fa102c63c0a07bc15d02de3bca071d4171b11033e6c5815d1ad1031e01580a70c92196c22340b782ea05746ad402d81ce4f3c15d815280170b6c0058e1902f23baa005c16702c637fa000c001001604e401680c680e301c47d28f61033240c203dc0d524ad01c61de8181030e3e32016c071005a002c00090530d8e1a4493e872500f6105c10b84c1019e038cb1c407b80e200b4005800120a61b1c348927d0e4a01ec2098a45091e125407180b7019f044c48240b789ae033a038c001005a002c26b90530d7649f40388001005a516c1bf800b09ae1a449ed927d00f6104c522848f016e06cca2f80ce81af2fec5fa40cfabc6092a05bc84102a206da03dc02d0016000434881390b82151c294842107ed00b6000800b005a14fc09c8254805b002c03d800127b600b405b80cf0c8249f402891df0166047a067c07b0002002c9ed802d016e02cc26b927d00a211342088422816f03dc0e480b680f7002c26b800124fa00b4028813928ba033c20882730e7e1d1406b826123be1704a0e807b22264a4c908938f043e125a06bc4d7082209cc39f86cb0a7604e42e080db18c64e04156867300b6087c06b820101ce06da067c00b09ae000493e802d00a22914171843d2702080a016c001001604e401680c784aa14fa05bd3812b0900b605b802d00161904063802d0016000493e8217016e02cca7e80ce823f0bfc0c48616819f062418440c7800200b41fb8413119d02de016800b00024e046d693db036e1d640e44071882e030c311402d801601c426b800124fa00b410b827308920b8c313849929fa02dc0739211029e53644ad40b7a3be49f4392807b016e487c968402d800249f40168417039e1304243402d800200b4322800b0e8a01c4a7e84d909ae49f41fb8413019e127c98880c7080201ea063d27d018500b6005807109b2135c000927d01ba48dc1db80cf24fa53f403d80e7005a4a4c449402d888a00b4043407bac62052a038c0710ce6000493e807b001604e488984d7018e104c24f84c124fa4a3c38d903302e6399a063c00124fa17040e783b680f701c4339800b00024f6c0db80cf07ed01c600580710c9e000426c84d10e4a01ec08f837f0e7a031c36c896704a1047e00584d700024f6c9c081bd2b16035c1f9407b80e2193c00584d109b21c9403d873d023e1b6416c82d480f7002c26b800124fa136406e93db270206fc06b807a80e300049c0800b09ae49f439f86cb02560c2c9889315254e0404172807100b64e240e18201889e197c0ed88a083870004243412b80021d1408fc37f018e000412840dd882e548c31140c78016000493e8409018d035e06a80cf016a109422740cf88260fe2063c4d706a60404175928f04d21f34311823b046e113c0a983ad00ba015c24f807b8456059c495407788822332005c001001604d493e8077018e414c348842100f614a49178546818f0804000800b019e031c16340cfa3c62bbc52e95a080ef080406780d700ee002a067c00b15de002c09a80010256503c10080cf088223643a1888f0d320ba42098547091e11f493e851b06fe0c2c1a982bf20fd033e0058135040200040958413281e233c82994b528de236203bc135281a047a028c41721d5002e10080cf01ae002c000927d00a2037403b905281bb000493e8051042e084c10080cf001609840e1844101ba49f41378d5908d9070e109800124fa014410b800b019e098406e85c10a7e477c30f81c308d9014610080cf01ae002c000872505ae000493e826100a1084e10080cf01ae002c000927d0426414c03b8201019e035c392800104260b5e82986c70d221312109c201019e002c000927d0426085c17685c10882095c13782d685db00041098201019e095c93e8217001614fc8ef82d78c2e0bb2109c0010016033c130820124fa014622685c10a7e073c1298a5300a106560c8818d1d11033e10080010256033c8298195019e000482986c70d2204ac20982010976002c93e872501c7425410940cf8256104c00082010976038c005927d081202cc24f8a3b085a085c22080dd08da1cc410a80cb019e4a4c16b846c80ef01dc0cac441091e236429f40778b8201dc8da40e38402000493e84bb0256104c0ca840908ce038c23488491082236404b83170a7d065600082010976002c93e87250256104c0ca90530d221b1c84a96210427210404b41958256104c00082010976002c24f8441058e053c1d283270e862364105412b800249f42e081cf0419033e54a891d121a065409580cf099a1de2105c3350ab6158450b413b92f24334b13407b909223649ef400b8402000493e851b2702133c10b80f7027601ec10182570b8211f42478441081236b415f800a827704ec000820101ee133c9c0830b0622)) (q (ReplayFast.packedGroup 6 0x2af2044c2b705662b8a01bc0370112193c3a9884c811317242e587512b5202246c7408b9b4a25da028c2572c5500de0458051006e095c1d3842104bd022e02785350a6600dc05380c7008a022a063c0a7006e1d4c063825701ba5734398830f055103761939111109a0e1a069d03102ba3f5a063c0370ea6095cb1c40a7806e013c29a8533014e01441d380d3008a095c12f811f084a02d2053c051009e1d4c01b80e504ae031c0b282e92c5603749b984d7014e25f4282813b178d059629a91132c55031e12b84b102ca0ba406382e3037a0b6c08c8153084a097a063c25726fe14d4299832704b2097c32d95ab0032031a0b2c53501360d4c8898df106520b8c0b240e5836e080c0dd8047074e013c3a985350a66014401b80c70e4e0c8c123825702c9031e12b811f26fe21341c240bd8bfe1e4a045c11f10b10146145803708264fb404594630e9e031c9c5842101b60cec072846908d6589419a805104b2446c05e951f029e37cc115861681cb104c9f694630e9e4e2c210847d053e21d417f80e500a2477c2228a3520661a8cb02920e81cb104c9f694630e9e21d407243358e22459c300828905590bfe1f1868d08f50a2e01b841327da022c063938b084206f4234846b015e1dd417f8548811700dc209938b27da108404583350e9d022e01b841327da036c10c9167018e114c9c584e901160a2c027805123be4a4c0208f8f20660edc7ec408b806e104c9f680c727161084027808b08d211ac17fd43b0d8a02f2045c037084206dc12b8327011658aa145c28b071211ac12c948a818f00dc20993ed05fe518c3a78135008e220428485070c0222c49c58257018e58aa1bac6dd16210bfe283803708264e2c9f6842105fe0cd41c5803708264fb49c584210a0e0bfc19a82570a1206d423d824b070a0c8c244804e866b1c948cb873b01790bfe14590f8818f1424a1284d9014e477c06342bf833a3a8213dc84520c9089e15f890d124606346384217841a362c6aa819d1a3908360d08d69032234620d0c183030e34920cad1ab149506260c48d8b1aaa067c6bf40f3854a09ea01bc0370ea6363cad491d30b5237b206ecd1502e63642061c0c308d9031e0208df281870654ac04037874e031c09a80c301ba14242818753006e0684106821703fe03ca10bd17d066903ce09a821705d2202cabb80f3264d085e8eb82c6841b1d4c01b822703ff03b498241a1826a14242248bcd09aa4c9a06ec753006e52e40d082170b520704abe40c3874e10b43a980c7132604d42098549097a00dc02384e901ba03649fd92f700e6114c06181ff06ea088c87941ff88a610b425e84e923be4b846ac81fe81bb1d4c063803726e258e2063c3a7041a037401b8753009e135c26c8449018e1b14282909502760aac6af420d874e013c25881c30ea6037417f820d066b4b7c19a862285ff013c25881c30ea600dc06e82ff029e0c9c10692df26b25514034923121361cc418742ff8ea60b1a06ec3a7072200dc06e814f06a24f3a06ec391082604e42a484d909ae1d4c1d484912c72110c06e85e125c2010417f40dd81ba24d48b343b78efe3b721d4c4130ea64bdcb1c4391809e1d4c01b83a708260b1c44c962b27f610ec97b82fd11b2119ca1d43758c464b7c9bb8335843a459a109c21300f10c3e2a58c33106e283217dce7f0855084e3618212859703e416542df828e0dd210cc21922b10afe09e891c853b1c8496a42738b220c3a137c34925fd0986387886a84ab1034475424f8d920bea115cd911ade061c6f741898312061c0c98d5c831337340c28d6881cb0394abe40f39b2237bc2d48c3281cb03cc406405f986620dc2c34037806e374c02f40c3a04650b480e405f8186017c3a984b1006e08341c89358818700dc02f84b1066a4fec08184e480bf377401bc04f0312136426b80e50a661d4c01b805f04561c4413180c301ba010484e422b809e062426c84d7018e0e9a101c509036d017e26c85330962265c21d92f7040611ac234822b04aa14640da805e840713640db85090a0e475c109824b08f6193c97241ffa1a650b486441898ea600dc16340e5874e03940c481390892103c26b854881cb062401b820303fe126c02b80d5036e14240728507114e509426c80a70497194432d847a8407062410184d704960b7c176424b840600dc0c484d70c4e13640db85090496475a101c1890826526a0c4c00b006f1d4c10181b3010609849a781890272039c8898fb5006d0626a2f824f04c60974179809b009e14cc44790f303124464a1c8623041906261768189041909861018083066a04e4130420384e6013c29a820301ce09bc8894203857e09cc02785330ea6080c4cb83f684071d4c02784b1038610846048623041a12c40e184211812188c9fd820311b2119ca1d81b100820a7481942bf84e601f40278535057e0986073826122250afe027853304e64bdc3a982bf0a0e0b5e09d8d5e857f4d3c0de8327075109ce02782bf066a136425882d701ce06f4193815308520e9c045c4d92686022c139850508f50b5e023850905ae022c1d342bf866a013c29a911305d64d0c3a982bf09360fda1c8c1c3074d0cd63a9962a8613017c83242ed81aa58f2171c50903790b6e39392c685af1c9c19488bf0db10afe33987cd089d0aae210953f08e10aa681881731cc9) (ReplayFast.packedGroup 6 0x1e9c37e871d0d161c342d583550d6a186c15b81471061186e2b084ad14d9106e395817f0c560e04a9485ab0d761b24463861b0c7a158465e841b2c2a32d462a923b099518ae0bf862b118e18f42b08cbd157e569c30d463d8ac2309a315c68b0e1a15842568abe8c4300042df461f8ac22d9a30dcb6b168a027c5bb46198ac22afa257c2b7095d183e2b98b50895f12bcad94601ab4e2af2243c56119750a762b08c2484671b7448a9360813f0f3c34087070b8e12ac2c5841f098a1ffc3fe87db0f5a1fac230845d077e20e427d84ff0d2e120430894ad10ce0a743bb8233013d106e37296192be2204a1c2c385083632242b08ca28837106c64391b318361a145d18b6106da1c1424387348bff1584641441b883617f62b08b9c8837158464284a916ad0e1620d8385187a2f0c66584c51006215c8f345fb8ac22ec21c2c561070a332220dc41b0bf62e3c5df8bc10b2e207c42d915f175e12ac20f85b10a9a05a44718b308bf70cfc8d98861233e58cc66345e58c0a447c67142e7901219a423f82e72ac61a3c542441b8836176c33386790bca216c3ad834d0ac22f445d645e5a3fe45445c545db8ac22eaa20dc5db06ba0d1c381856108364ea42f245db8bb60d741a387030ac217e46608c250b2e53c4659857521ea2f9a2fcc6670cf249d437286dd196a43d426545db868e1c0c2ed856106ba022457186e9185517962b98c528bc71edc262c58b0989178687a8bba8bbf181430a91df1971176e38584a9056e0d1c3c0836d0ac252ec42592b9162114fe25581430b1614fa2ecc6730c0d174e3e786e30c2a1c5229fc53f098913be37386e5172912be31795f109de1e9443444ad86b2204218fc2b109d90b3695b82318d5a556a0fcc60d0df6171c39186e30566546c2e9952f107a12b425787af0f3a0c7c1668233046207e22e9c6e3273d139e2c584e68b0f209ca9b439d8b620e722a4c2b711950b2615882c888470d5c31782b7028f56cc27788688083034c020814706fe161c2118cd31f6a32ac30685c7195a1c8464684ab162e1e845b944238b0e32ac020814706fe073c2118fb50a91173e306944e8847108c9b145878082051c1bf959e89db1c2c0fb835f102d051e02084ed176e2dccac98587158e0e040e78cad0286051c401885701c1161e6558cd5238619d466944ed808213b41c0959301a6073c655959f0cce1b74394842390a61eb421144edab260ef40698cab0dba199c394884b21ee161a211c56109d9051e0a38422860707d418145878ac22adc9028b62889719cc52a844a828f051c64643c18ac22ada020c0410781158e1a485298dc64cca211cc8d195a544c61843f989561e82020c22b0082108c7da8fa906a206c43a7852907f2152e8568f7d09e642ba211c0d30e9e08ac393856311820dec21195910cf20e9c83886f30e5a42dc42d83630eb6152c5b945638ac6161c2b08cd516e62c5c2c28ac68b0f158c2c38ca885cf19a417345b182ba15322a0c615120514fe391863c89db31f465395cb183d13160a19512890f43bc070446d8d8e1312233c4ed10a10aae15282218c1a2f6a0e7c75328b5051e656858b18610106020800101a7153c66a4041845601040698fa92b21034e020833b2c3a0a6c1159389028e0524ac8950304720ab41d391050ce64c540f3826b1042228452293430441010614d87492712010406986f32c720b1c5228541027222f4155847280831d249c480412062119c0b7909b26463cca020ccab2c3a08ac1d388bf090e473436e936110a6202424391cd0cce1bcc393853f22ca41c4346846d039e54dc8ef804085570aaca2f411d8e4e04722cfc3530225161e55b8b0b16c61616152891e8a8b02bc2a245638cf24bca2a7c5611951152e3ec85498ac22c2a2a2c695023e4b4a294cc7d0ac23232226c44d1cb1145e2c58c2e81a71d3c06944f99f8a057480744e58c9e540423d437186e2427a259cf9503323d4a0cbc1970966404a26ac4f309e23d62267c4bb1f2e069479b408d84860232262c6bf0daa1b4c3b0440f881e0d041a589ba894312847fd431391da09941728312832f12cc0cb44c189be103495141858982061476444c19f8e063c74a44b3896634247a481931e7d12ee0cc819f1ea90e3e8919067071e41a2259c18503023dfa250d079071e420a24fc99f1ce5126e9ed8112891328dc2b08a28890f583466b446d928a2b22233c749215d08ae1158caa87830f0466d422b84560f042b08ba509522d8a227c6710a2d11360b9900e832f3e840cb8f5c88931b2426e444782ea258a222c0d9267d01ae03595c2888733bc67c443dac5e300a215cbc115b612845be43918722292a211c7030e0a2d62208c6e726c1103e4f4833d1389100611b802687fb435481685b120510fe61a6874f191a336c47a817520610fde3fd95be87e71d742a643c18ac232ba1dec56117490ede0ae8fc4875319b4938422b84562eda145c28b25f10e4693d89e8871315542b682da870b2dbc1538bb08127024c01243358ada0c8e2aa8cc2845708ac66d42ff86ce438cac342e3807610dc2188d0a85b7331cb1a8cca855300ec1fe83f11bb50a2e3d8879f2169091e67c8bc3054e2dfa115c4a916e5080e022804b08e505961bf95cc82772eac55e920516d103960de8327036d03761b18b28818f0d6492e40a7a2da))) (q (q (ReplayFast.packedGroup 6 0x16aca5180af011e125424985b90249023ea9486c90d760e042d580af08e62f8442484dc80eb010404f801500ea0cfc123835d0856549203ac01500a6010404f821f09b600042df809f002a014c020821f2aaa136c00081d7067e076424a8493024a02b4a2f807502a206cc0474075a8be11a40568725000211b423e835300ea1ce40d981b50256002c16e84d303ca188c06e9551049a175c81584d5156901d690993db020201d2092c6911082025c09280632892054c07384c083b3027c00a805309ce01020a8d0031c9e24040ac81511f79075e10f869109b61c3439284e7092a124c0ec846908ca532c301926d03ae1f5a0ecc5cb03b20bdc24d81b685ef11143c485cb01ce56ac222876d08ae19c4174810505ee1dd413241d986a60ba422b81d90249115e23e833f027a2654331845723421ecc4049563151a157c560445788ae2cea273c21f09b600042de44db998610f62af8c008857149c56d8cc101e633c21aecc7715522d4c63791c318e5091e4118aa916a615246394125824a002a04fc04100a6005404f41e5a51e0d4a06ecce72a9d027e04f94a3048e03742af843c813f091c06e809f045e050c343842b26524eba06eccc72c66332a00ac04100a603740f28015043e13fa00ac1e5002a0d721dad55b177900560f28015070254a42d586f7177a0d341da841b098a4eec27343b5970e157c5d6401583ca0d3400a8385076a106e2ba8b84876b1b749b0885110aa1f3c3af878d289e48543028bbd0b56155c1aa9349072a0a945298a8083cb0d1c1da84db2946123c18b85c308361b742ff81e50a4e152454f45c389b60c5c04c848f29460ed41a385cf0dba0b9c94f81e581321cac000936110a61e640f28a692c2a170a0f2c22f06b207922e7c3471982183c2b98357154e08bc33e82a523e2481226dc46f076b087c1da85452a521bdc1c085ab068e005417385750dba2cdc59c84db26c1087e3488725091e0c5c9178203015a087c1d783b9109200ec38685ab036616f49ab84d71166167a1dac3b50a8b15d424243b5802a15d417383b514c90b9e1ab82e6876b0d642b082e716690e162b08b2881bb03742fd80dd00a601041c2857316a90e161c294a30aea15845f64385870a15845614385897a0e1206ec053008203742ed83b529461584277c57517cd0ed62ff8703068e0ed43569337095f158455e43b5868e563494f40dd80a6010406e83b5095e15cc5c844af8e061514257914910be216c404875b09de0d349b044ef8dce1ba42778ae914f6555c9c944af86ce298a1dac0dd076a12bc2a2d4a308dd0d762ba8573170103761ae85fd01ba216c3ad834d09cd03763818679229247fc06e435d868e0ed4381856106ba4ea42fc85e706e90ed61a383b510961e042b08b56876b199c1a383b5271a15842ba94a317b114fe37386dd173113fe2b085731725139e90485610aea2e9c9198b8289b7214c3d684c58cee18342f885ef03ea0f3443644af868e199c1da938d1096189433c870306ba451a243c0af0a8a08d424994cd08e607d42f943858ac2316466296170aea32e49198bec85cf1b74257429d97a22c42118d13704f24b220dfd0f323ba07a42ec4147a5c631da04fca7709522b6a029c041070a051c04f8ba3171e2efc5d7867b000212ac2c5841f00a62a141c095290b561bdc5de8bc101c30f3cae588131032457c3ee87ef0a9a118427f813d013204340df4053883e162c5df867b01c249f45de8b31079e07dc89b88190fba014c22e40e18b1612ac5df872b178258545cd8b3101c22ef411884ec81c30d7c152841f0e1a03841ca839b069216c457887ff0ffa0b9c3e78b890f1a1782070c70d06be1f043df82e70f9e0b245c4878d0bc22bc204fc09f1872327c66184c51006215c0708b7a84670cfc8e4409fa4360a741c086930b56027c6508c87193a2d841ab80e1067e1ecc87b87ad0f7608d426d85f0813f05fc243809f067e139cae588131036457c3d787ab098a2db415b83570465139e65f82ab16f1121e61d8c29186e2d1c25581430b8e1834293833f0abe1e843fb8c0d179e2bec87a8c34813f2664663809f19e10a7614e8ab5067e15245b0429d82fe121c14e8ac1153a22b404f8ad6853b0d6414e44878b560d5414e8a7715822a74155c5e301c10a7619f822f0a922db45a384ab0286139a119d2ab10d204f408681b8828f0e140a385fd0bfe199c1a3829d070216ac20d8bd1109643dc1198c8101c22d6a14ec34705560a7420d848704662aba243c66717a2214c40486dd06b20a94a7093691901106e2b08c8485571a2c38684ad0ac22aaa14ec93318322a441558c14828f0e140a385db069a106c1c085ab177a0a741e78561175a108e30693168837199c1a68561175a29f45948bd106be0a948fc429d8cce2e3436e8916828f01041c28347028e4e0493e862119820a7437e86dd253e121c15b853f0c01051e0a38cc10dfa1b742b08b692be256cc31782b706ae1e94afc4147868e000420d86dd26c2214c42887ad0f4e051c1c085ab0b9e572c211861e8b9f0d1c36e936110a21f3c2b08c230b9e2d020a3c3470dba4d8442590f710a6202433381470c56186c8e495f514cd18ae1a386dd26c221543af88530f5a199c2b095cb15760d6415291852c1d186e5498c230c1a54da0a3c3470dba4d8442590f710a2) (ReplayFast.packedGroup 6 0xdfc2d580e901c22ad46508101993a327c584956116c103861bf85ab095604040708c3916422b64676841f0b1604942a6813d2afe0abc2768b7a824b0f3c344858b083e1ffc40187db0f5a1d7c2308231226e09d484b40e18dfa12ac1bf85ab0e5624cc07a81d7083e162c070841f15ae2c7c63782a5069204943e785d32a36337c30291df041f157c5fe41d795f62a7461b9561168d040625585ab0e562c8c6608c3b15b626644ce8cf101ea0d24499841f0b1604042a6813d2afe0abc2768b7c82030f3c383858b083e12ac3ff87fd10061f6c3d687eb0ebe08c422e83bf226e20e427d84fd0902083c8dd40e9998e32fc6148c871626330c37e860d2b96496ca8d4035815600541bf8fb5002a0104055803522ee4e04a9486f70d7608fc1bf856101d103f63388dc081d316ac0748c8519022c146418b570dba1834957936281d30cec2d5872b01fa2c3c6128cbb1982523c07a83cf1966314c98b951f0c0a03a452940fd81fa040436e936110a621443d6879f0f9e572c5868b6701ea158ca8d94dd18a207743028a53196104065888cbd16d603d49b186e918aa214c42887ad0f3e20e4b0c93330c0a32d40ee8a5281fb1c7457c8c2718462d0437493630cee18341588466806b010400a80ab0ac20dfc2d580351556321464086dd16ae556c641403586fe3ed41bf85ab01fa00d4470833b03ae0a4c36e936110a61eb4ae58b6702022aea149cabf02022daa0ebcabd16d204061af8cf4806b0dfc2d5872b069a040401a8b0f1976330407a948f079e314c6599397262d00d6333803510a61ca49b18374806b1eb440481d72b962aec58680f5006a53ec628860523be32c20ebcb11157e32f407a80350fca315430291df196904061bf85ab03ca214c3d6880902022da455e85511975040608081d72b96461c55d41d7a30e2afa080cbe92b962f9207ec5ab15f22a4c6138c23121e3092055c01503ae0a4c15a837b02023ed46518b250abe30141a484ab13461c845bf870b056202ac3fe879f071a09bc6758c7b19f21b8c16840ab8ce6328c61e858b083e12ac4d1837b03c6153495f813d18f6542c98986c30dae229407e88f30d1e0fac04980ab0049040600a82b5049a0a4c0eb91b30202306c1698b0882030a4c0eb874b095646cc080841f22a2216c8af85b10616400215ac29303ae005415a82f7194630f42c5841f19ee12ac3c88fa919d604f45bf854d0e1633e42a087fc85ef46cc17b8c9f156a0d9c3c88c970f1e328217bc4ab0e060bdc20f8fb51f520d5409e83f685ef2a7461c83670f2230d43c78c3a856b0a4c0eb82b5187a2b7c67b82a5164a0d24651858b083e12ac95f855f18f6301467c86fd0dc604943e785d30e2a4e5c67542b58526075c15a8c1b161246cc169c34905a50ad60eb8293095646cc080841f22a2216c8af854d0b6205a417b8b21056a2dea17bc7c311c629da080c70315f6246c1008bc5187219cc61d95ad0dc621743e785d3020230d2149c56103ad091e1af920284630f3c11841d7802a075c123824d048e332c560836719861e4465b878f198d091e66591b3190e30a4123837b047e2c4c1a48b6d19960d8c1498cc2848f2c4c6658c290d0a07665608b6d1996161466141d7802a075c0ec8247049b0dec7da424795861e4465c91b919924e8c66241e1879e1f6c3d684612aba44da0ecc0150e96075c0ec834d1f6a0d443c88355215e0e742cb885b2c8a31fa0ecc34d1f6a1e441aa837b03b1075e0eb8b1519120bdc5b7870b0ae631646648cc526c6177c12641d78e9600541ae842b06aa0dec1a6839d10b61d6c904824710ba1e7c0eb8b0512762d5c63f86e90ae60ac41688c3e83af0d341ce885b0eb6165c0f081d7161d07861a6839d10b61d6c904824710c61d7c42e87cf0f3e1ba42b987d903c2314c87981dd26662da21cec68522a20e748a3442b88562d5c1b18cf488570d741a6859708562b8c1b190b68857454442d875b10ba1e7c2cb86e90fb22da4158923d11c50d761a68af9181e309438186e906b90e763828b5686ef0d8c5ab41d9981e2a4c61086870cd61b940ec42d396c20ad620f82b10e66238c42e885b0f3e457c2d886ab24790a4e8a8885d0f4e217c3ed87030d0a15c48f9829f03ea41b41498cbf013223141e7869b08bd078655c83670e0632d44ab895321ce425c17f85250a460a8c150816f0ec60b3c169878b056a07821aed3a906c62d0217bc57517d9093692a951a848f0934123846e849b15d45ec4247a2a21c0c42e885b0f3e1f3c3ad821f8aea48245f48af3150e2f8c36e951b05fe1bbc302816f25ce287a0f2c4ef26c615d457941d98e0649d20ebc6790cce4d8c95d8b1082a3475c88980672b1504aeb1593cf2c7104963df87fd0739040687991dd03d2181a04fc4a916d1023e92d921480eb1be43828b5e80a705749d640158082014c00a8075013e1cac0809381011e03d45cd410196622f04542810117361b844118bbd2ab62efa080c21f0201027e00a807500a6010404f94a302032e242af8bae813f005403a8bc3150a01d40208053002a027cab58b9a813f2e8c5d7809f177a157c5c4923317760ddc5df409f975e163425587030d1a458c42e87eb0abe2e24247922f079a13ec28d85bc80eb00540298041013e1cac03a93812946023c07a8c570abe2f5a047d3810702)) (q (ReplayFast.packedGroup 6 0x81e7b38ff4840b12c428a420185be22a20f2c6bb0d82144a0bcc17902ce058c70141799c3605e477741db8ae61584a098c52816b29dc2b08a6c814f14142804069814e1d2a00ec207040a007403480b4821345ec08441b984a608640ed416b86c61c148e392fa82b73bbc0ad8efa825b0d2412340a7806a1c3c05393c10d22518c1a98753025a042408981b326f611ba096c035014e1c3c9e0835328c6078c8eb81b1022504668998c72822b2a0c552852714e9038e30686151595029e05380e30e560792053c03509621c3c0f191d70ea614c4aa480a70b7a137c2d583e1098206c4220800a82173ff40b58e4881c700d4ab6872b0216475c08a81b1035e16ac08c812d06760c2cb0a81d704ae038c62082012a4e3a7410f845b154e2a945518423155104b601a810b022a06c42d591d70ea614c40534119806a1c3c085811503621d1c32a81af23ae011c3a9872b02320cc416f839f037204b42dc830b0692351c83d8eb908b20802096c7890b4613a42de8445088204b20dcc53122f104b6216830b06925854250812d0f9641d208cc10b022a475c01a811904e9045608591d7022a0dfc2cf41519f663c4c0ab8ff4822b00d438781bb13d6002a085c0350e1e078c0a8837f06a60d24084830b2a7504260858109261604520a8c30b006a55b438781b902a206f44f581d684eb0d4c0a9807d0f1107be9ea876c83cb5854581856115fd078e8bd8752814f12c448384de806b00d40f280a706164e1c01a40a7852a029c01a81cd0b4609d40f18725061635dc7fe82930b4e0a6c9e78a5d1ff2075c0f7843b05f90a5601a81cd069254e2149cffd0b4a3fea13ac0a704ea0c2c14983e507be0d4a149c34920fd09d601a85a30ea5087e7f382771d39078e2b58034814f087c0f180a6843f029c10f81e4848f0cfc1a68af0843f029c10f858103e9087e05381cd0692238c2b6855516d9051e0a38b9a841f1b8ca8e41f58b46379a04fc09f175507962b685551625078e2b68555199504f609e817302ba386a09ec13d1f2507860f0816f02ba3bba0f0cf9302c63bea0eccfe702de3c2a0ebc79b02de05cc701413d82ce389a092ce41298a3fd207ec00b064e484a074c01500ea02ae1bf8fb500690286306835f059900d603a8035002a0dfc2d580ab01fa03a49e086cb0d760dfc2d58955251210f410780a10b8e1834092913f0866547c0fa855f17ee54bc3758af6824b1c845308ab507f229da074c37f0b5603f439093c10dee1b2c1bf85ab12aa4a2419d820f01d204945908b7b193e1b8c255813c824b18342af839315ed03a65918b7d01d2330207eccc3198e2c4c0928cbf0dc6569421940ab80ea00d400a837f27821bdc36586bb0b56255494480ab0ac20d340f2885310a21eb43e781d703b21b74926921516d22c3c07e8cb283b3330455f913f0866547c0fa91571969075e65e8abb19762d9c89f878d2a3e32c2055c561069a079442887a70f9e02ac0eb86dd242a2da41238b0e83af2dac66080e9162102ae65d8b6720ae2c3203ac041002a00d405380ab0e963ed43c8835506f6170423e848f03ae01d40ec8ad915b6445c56841d9ab0e217c40484db2aa2558a0ebcc61199504062e38683083902ae053874b008200d400a83511f5217042478445069a1132053c0a7002a040418580750e9602ac6508b0916c21b8c1a482b106c641fc844832706f63eec55a958705fe21740ab930081570c2c84d858d19862c4c5b6867901560762080c0a719462c941a48cf90dfa0c2c5bf9219199612ac67b8cf9097e31ec59286e30e9636f495487a103ba181430a8a5319d503a6152835f03ee0e54ab891f2814f1d2c10f8041002a00d42b080a681570d8c1bd9088814f0d3405380ab161d01d638180748157199c0eb885b0eb60a72053c34d0dd2029c03a83772752320a053c34d0e0603a466081e1014e21743e790e70a3616ec24780aa81d31c0c374834d0cce19e49b193a910a60d544048101047e078c89f84330d2a0a7c3b286a108fa45fc45181fd01d1087e3a58035002a158410f423186be0e5210fccc5162a4d8c428830b1b7a426c64487a70dd21c745b7870b0562087c418843309ee0c0a10fc7cf0f4e1c2c158883109d613dc87392ed06be2b720f0c433294607d40f28b6910a21e9cb0341d7aa1a2b8a09ec5c7056207dc1af94b282030d9c1b18a6c81d324fc33c8667294602bc0f288530f5a2024350847d140601bc243857116cd02ae42e885b0f3e1f3c3ad821f08dd029e38180a72b0e29d201ac01501560dfc7da803481c310248d883ec806b00d4055801506fe16ac07095290d2608fc8bb91810d761bdc09e80e903ae040460d8c9d193e2c245b0867b0dc654bc0fa8295053e547c4c88c9682031c8411f86930b5612ac0808c39164233b45bd841f0b161a0437185c7056207843b5410189561c848c0813d061608fc34985ab0462171c33b860d04ea107c2c5810084eb2bec3d08b46846312ac3908c3707b22c7c5bc858b0dc60ac42a68db91059075e6508cc1187633c4255841f0b1619ec080c1e10ffe1532070c035015600541bf85ab01c2049411881d702022ad20ebc2310616075c61c8b2115b233b418f8b7a83af426c2c581d6846332845918c3b15b633c418f8b7c824b331c65f8ac11626330cab08b6c81c300d40558041002a) (ReplayFast.packedGroup 6 0x2b3c0718acc87bf1584542423b847610020c1c1831e0639ac0ce8eea83070f7c73981831de50f7e0c881871cd10f6621f8439059909ce27a84f3212108369228730832f426c800818d1ef1037610680708093065c06e804883b730740ed8c1d04e616342ca89fc87ab2db46638527175d0f2e174931a878f2f0454283b3166100465a78bd500222e5a1dfca6905ce2a9a15ac67b0cfa0ad21d9c0a117790ec60e0833f2af10e860a0894882b705040ad4011868200421cec9e91496415450b439389625522106d2570185068610681a11b15076e13981da843305040a189e8801b003410c40a7801a029a034c00d00d10e360069240871300342254213801a084a1bbc00d18f10b5600682d486eb00344ad4291801a0a42122c00d04890d9e006888a849f00341274079801a01e205dc00d01750d760068462866b00348b24331801a1e52195c00d20e10c7e006880a86070034a2242ff801a50e2142c00d05090bf6006934a85ef003428540f1801a03c217ac00d21290b8e00692d085bf00349ae42d3801a211a075c00d01d50b360068660857f003436c420d841a355213fcc5304fe2a8215aca791536299c2938a8e813f027c66042a98cf219fc67642a7854e276214dc11919810a560a0813f175d00c635b803080434f5401041f18e2a20bc38b41df90d2077ca8e41db981e166c4ff409f813e33120a8c36110d1023e04786fb02a1072e0e093908337127ca9e4185ac2a31ca0a8c6772b5d0526b0a8b50826312cc0c3818d1e7901260cb8049099e342479f4129ac2a31da06ec193099d035e06b80dd033e064c0d38e8a81bb035c0c28fa103363a9a06bc0d701ba0afc7cb40dd830e064474840d7830a404a060c34d25f9022e04a81508093061c25d403d8dfe04a201dc70b0e2500c638387ec805719bc45d400d80560034181402b80760ebc024862701824fbc15a803b075e00f49ff8d8d01820124313825d281600c4015800d148a00dc04585c90aaa32ca060c03b007a4ffc6c6888f1a5a133417a408b807a4ffc6c6800d23a500f6024803b075e00f4006862701164fbc8e985a9282d022e006888f009d012600683a6807b4ffc4574031801a1b342e485cb08da030414d85670d9a11b417a80c0801b1b1c369803d0092012c14a80dd001a16e4af981f1111e36fca10808a801b168c366846d052a012c024804700760ebc363864f01ae0bf431383cb001a0bd42f684c71b4223ea006c2a9001a00ec0188de91aa20b7c6ed40dd807a00ec1d7802b01ba04c4a1182e2826317242e588ff11f2182447b40dd808a012c23a803b075e00ac14a8de31a4e10c46ec88e881af1b3423682cc8183172c2e48623018100f69ff803d026200ec1d786570c8e172c2e680d7272a052406b849900760ebc31385b9082617242e580dd111e14f49f78dbf2842226c6f68da51ada366c1f740dd8d8e00ec36982f7099a350c09c940f284a146206bc5b90cae104c01d80dd0a62035c21b8d13119e517c27240d781ae56a2098c03d0b96173409895fd0a62076a098d3ff00760ebc01581311b1a361421880d78b96172406b8bf32ca22fe2098d3ff00760ebc015803d0b461b4c2e485cd0d7e076c29895d7097a072c01d813105c610c49f7815d1ac104c632b864f08e200ec1d78d99005617242e581311bc6378406b8bdd1796162c5f34131807617242e5813101ae376c6f583a128a61f1c1d940dd81ba56a2098c03b0b92172c218813117e62fe43f196510f8a11e46ed41db80760ebcb2a41318862123201ec6cd08da168c01d86c70da617242e5862305a60bfc0ed95010a5e182c2748513091e04c406e892f1b1a37a410481cb07f6131c097803c83b70b4c36386d30a1e172c2e486230d9a11b4a12891108a2312c0ed80c081bb17242e580dd05ea1d542b7855917c50bfe01d83af2cad0b4e2e585c90c461b3423682d305ea0302166c04700960a5496082cd0992172417f82fc86070a540258049008e1b1c36985c90b9657ccb0e8911129624f44a089430c12505467242ff8bda1d544bf42fda5820a5402580470b92172c4a3897b1312594426442f7ab520bd62e485cb282617242e58c64807b00ec0188de91a4e00f43b442df898e225a169c2d30075022e01d83af0b92172c6cd808a85a7131ca0242cd8076172447789210762250215acd1f05e90a7602e805709490a6e65594810ef5041e00c8059020d02de05b8d5502d235ea14ac05d18b90a1e31f82868527227c27042599ade05746c841f390520994438913b03e5091e223844c82b7050c4f3412b8256279a0a8c67309224b320a4d11d07cd04ae0a18a2e823b12242aa856d146100860108149004d026e37c93a10e2d01a626c811c806b0c2c01a405182b6054201ac293052a095c034803523ae58aa01ac29300d200d4028829b006b0a4c14a825704b2026c0348035025658e40f28df1048d0a6e03483a4852b01a4800817520fd0a4e14a8069052637c4184429580d240040ae8fba852701a4128406580ca0f1c71a81771e0d0a368d7810481a70cd406942759e2205bc7f94247aa66475ca0880e7279e06f45d484b1113a144428981530d960cac14684b10ec21374ae8851084570e841f887d307a9087e2d995ec843303644734207871208aa092c1252a8e081a0adc15b02da417a085c10b1e35)))) (q (q (q (ReplayFast.packedGroup 6 0x2134047806b0e560464094409987ca19d41f281cf070201ac21e809915b22efc5bd8ced067e1cba04cc3e5039e0e04047806b087a026405780ad0aca322a057c341169e31ac3978aa4815b1b9c253862f220d02665cf8b97176a112428e87532c01023e07d806b087a023c56c8bbf296e2dec04c8cc1015a0adc1a18b21018e1cbc3d882c919d902b60358cd5198210f45df8b7b056e52dc56c80ad08a233b2056c7e10bca4ada04cc06b011e2dec56c843d177e237487b87bb039a0cfca5b8396811f10f4035808f1756026421e806b0835026621e806b011e237c34887250842154c5da937b015a08dcadd889f077200d4074870f07b9023e035808f253e15844ae895908123302047c34100d629d415b83570ada2b1412f8cc1157a2a2436e8143075101ae0358457011d01ae07d80c90d220f1c035809906aa516c3a9825f04f9023e07d80c9097a1a441e3806b013205fc18c80fb01921a441e3806b013202bc1a0866704be03a429884b12b8e55242de81fb08fa499c36d936110a6212c40490f707c21a7431c8677011d03ee9c083810291032634883c700d60264057817f0e560a649c083812ada1d4c07d96150b460d5c0ef8c671892032462a42998d220f1c035829901330a9404c422f88421162057c3c700d608bc152830d053e02bc14cc29906aa05fc395835d0146465c074435d8ea658542d18a6903be2a9a14cc72b28c6516cb0a83bf153d02be3489381070255d405785890b561d4c14c86bb062e201ca50430d845e0a7c377830d070202bc2c4898322c2565a186c4bd045e0a9403583c702fe0c340e7875306aa028c18cca6f1956077e15b83410cce1b7417395f124e21e9441e944f0c3a077a186c5a306ba03a213ec35714da1574532422f845e0d54a2d81498ea6518c1f240fb8e56516cb0a91db0dee01ac33383c70e461a440a480fb061a29a2117c3c700d60d048fc822e81f729a407d8b4c845f1a4404c83410cce2f441f887290d5a08bc31c867706321ecc87b88090f760e6413e86a30c0a0eec8ef84ca87772a9c07d8c6c84fb11f42da8cab0b7a0004ab68531154d08be33383410e521ab43548bd107e21a4404c8725045e08b43eb8421099508be39183190f6643dc40486430f761a8420c842f073211f42da917f19562a9c12f8a8a81330d0433387230cfa08bc1ac827d0e521aa435683bb018e02643d988090c86558c20c914e84fb08bc33e872310a6212c3cc880921ee09f4ab186b5013211f4ab342618682232c1ca86ad0203147c3de408fa26229ca035c45701d20f1c348872b109a55b408093bf04c201aca8884632aa20acc19e846108be12c4465954915b60f34371808e88c71cac348884d2ada04049df826100d65444aa884612b8e12c4aa483cd03f6137436d82e91646023c58f4461825231a45a98aa92c161bfc36f94ec80d714e429b853100d604a45a9845d9552028463743dd85d222cc15f42378ce608dc16641018d22213408087528407011402582032c420a72080c1012ada1a4442683c70e56098422e835d15520284094435d8ce21a44426870f0e4a14c425881e30dde48cc6e1954901e20f742de823b06b9117619f845e82031a44426872b02021d4cb0a845c82030f1cab68a77045e1a444268b6d0ea609845a9923304662cec3d986690201117e22e854915ae571c554445d96f2571c5a944598ce60b321e3c3c708af168c93542838e120a949068283102a18cc2c3444da9a21fa43f243c7889a10f422b83c708b215845d6445988b2158453e4459977a02841c24457887a0f1c93e875301d2571c27f43c7887a2edc22683c710462e6c228d5c701d11136ab680e888974d8c1648850889315dc5d5430d898a205441380af061a4da4116961e887f19bca91430d8b8e19dc30684c510262054186882708322d2a21ec69106fe516cabd83e50ea50d0e1a18b2087e7450c591435d892a0d7218dc41f0682051418d835b109620fc9b087b50d560fca21cc51103ca12c4ae99266886f40047dd818721350da61b48b3280d7459c970806b1269060e1b0835713c906067bd8181201505c6113863f030505b67d08fc302da05c47798e1f0c7e10ce17a8226886318fc20ec1c116390c3e20e850915dd0b7631f81e084f71aec224417382e63fca13ac2dd057d072617e8db282e709d40ae8fb102ea419ca2381731c7e09ec19381c884e709cc7ba405f80be0c3a215c68d22ce0b348b095e68547283c57f82a316910a0e34181f70505108e08a8cc0883b03c48e74411a35e04821b7c34126c2214c42588550f3243dc3af836e88130b9c10f44018ba20e5a1fdc047242d0fe6078812287ef0cfc94b43bb86b20eec063431ba1ee05141ad831b0ff10fc61a0841087df19dc1104379828a244c0a8434b8dba1be49d442a386f21c14374834b05461ca43169147126e218a151c3790e0a214442588550f4e18943af92ed25ba063496542a18f5e1d6c3ab80c6843f0d04117913121ee1eec3d887cf0f4e0adc1ac82310dba56cc293944f007a0a8c150821f072d0fb61bf8fb487d7183469543e78956163c3fc417d82fa05d4a9a425fa47e097c298951084bf097c3a543e58b4603a212fc317091e168c210825f01d250ba1bbd233091e10842e28477294e4474328865506ee54fa1f0c3e12ca22b4c30a8ad487c3) (ReplayFast.packedGroup 6 0x1f441eb85eb01be42943fa87d5019a0b1424582090c22207485841878a1204d46e58187006a0e940d78078830f403c857811d030e4dc47e241358b7e04d4298900f04aa0e920dac45b1d8d01fe1d291d727b642bc6e582e900fe42ac22a81b480ff4f6c1748dcb00fe06d685382f7035f0b6483f407fa01e18fc8578dcb08b63b1c0da81af00fe0a0c1c741d1a01e16a48574111a3ae0ba493340d181a2372c129824904b6410417f8dad129e09c414490b1119a044482890a5214e0744a55933d1d6d0a0ea2f86730876092417f82851b590a06856900f09d20e942d9815d284a3f1425e926700fa14aca3683ff2155099e02d950684ab05749a08fc4846719bc37783c327a6477c881919083db1c3c8bd4125a6a60952047c4b1011d036e0d785428053103406d802880a30144387959a80a3012c02684b103da09c408e870f0e4a099c119831f061601441968281024a50bc03e91711e190a0631f80790a25014621880508467012c119426780964a4c02684b103da09c408e870f07060c7c18582dd083908ce4b581ed846607b42a7423399aa07b61198ac7046607b45db870f2c3508ce0f6870f0782586c1de41ed83da012c18a811d029e08cc1338355068e199c09f856116c60adc93886e50dce3294a5e90f5074d099e09f835b2a8108ce18a804b029e04741a983b083db012c08e813f062a012c3a9920f25d5012e01a956d0e1e012c56281ed050e0c7c56384b1156e1564a5e41ed995655b4537835702fe52040ef8ac6809707b40258bb516e225cc4b78cc1081233520f6c03503da1d4c119404b806a1c3c025831e846749f40b295cd177a2cac1aa8283089a181488f8bb283db0cfc0f690f70f760d649b241eda40a08cc5b1411f823e08d4339829704ce02540f6805680630a040878599079e00c2162c0cd08aa0012156c69106690a8e15183f883b70ddc0ed42a395de18fc9c142a1896a0b0c15f429d8b2a047214cc44b10a2563c5de41c789d214840e3902d15de3d82149c8030f0e06a2147c55f0aea2eba011d4fd15de048c090888509c2137c011806f254100ee5e08b31174627a4578830b0dc636e401d428787be29f2084d1d7021105860b0900a819f033c07b80f902e1066e0cd827f82f60bea0f8c25f17ad07160e281f084bf1584110c04f18ae088462986670b4608dc5c9834118aa2f445a4884b03be43dc12f4221846e08845c9427d86820a8212fc23717260d6c15b83f6849b0dfc944424b849a00d211dcfb519e908de2378c57046e316411d8fb50f220dfc1be8c4f141e0d34904917504fd08ee62b8b4915fe00d450791d518a508de62b8237006a0a8a11bc72b18ae1c9c5a48791189e08dc372866b141e08ec550832b180e16741a6913884773ed4395823704e20e2a11bc791189e316462b834d2412212c312823b17260d44a818236847721945a44237969245b4550422186ae2d22101c67706820882007c3e3001d080632a864d01aa0b4a0dfc2a502e5005e00b81be839b005c11d4021802e00820dbc0170525055600b82008127005c049411f802e047a0a4c0170759009600b80248287005c1ba4107802e24ba07dc0170bb103c600b82d08057005c01540e5802e22da063c017092d02b600b88b28153005c25b4073802e0eaa02ec0171149016e00b88a080b3005c44f4027802e009a02bc01700e5012e258804e808f275c022c56113a100661f68034802f005c05480fb003201d40e640198152073400b80fb006a00540aa8fb4802f02a400c8017015a220c2ad887a8033011400b8047036e02b4083805900ae016c02e8311124a00d4022804701ca208200bc0f10152016402b804b0032005c022804700b601740a494eb1472080c0a981b7111a2244444888310e618340a18333018d080e0a48045008e1d64054811c82931d440a440fb8ada03ea0a4c0f10096011423980f10096011416b40f181e205220e9d3b917a103c6a99805900ae012c022805b00ba074c07884a3053a10840a4803527d6080ca508925064e0ab43a783a500ae091ca2c82e504a1052690881d281e3074c90885a303a6016402b805b00ba24940a4832700ea02b407881070749074e05481d3039b073444a41d3808a011c0db40a982fe011402380a8839f01e417841cd8ac2220a0aac37f0029052602c80570032005c022804700b601740a6875912490466020811c81f715544b240f18b720fea074d0dd2b6a4342064d15f2795031e0238045009611cc43b82270032005c18a8154815b14c41fd40a9a422089a04cc28700e1023e9c1929b09be143c37781fa80d75624857400f80d64b8420b9167043a1c4434693e3011e18d409a8073001e11cca7f80a90f91003e0478635026a4b84a5c87110d1a4f8c20b9167043a01cc248800f25be437c12586ef084e10a415f80f107ba009c16082c4811f4b8425894b9096212e436092e122ce1c4434693e3011e11c493f947b0c96228c0e985e90f2d023e36786c125c2459c346879711fa1084337847b059a0a3c215406ba5c2105c8b3821d0e221a349f195c7245e14e496f892f117201cc238847328f6192c05487c926921b042f44011815a10f43488099109a55b4047806b0e56031c2118cc12c2a0042063c0ad01321a44426956d011e01ac21e872b0ea6585496180af172d02b621e86910132)) (q (ReplayFast.packedGroup 6 0x2c8436e8717107a1d6c874920915ea0f0c58c41098b8e083c41e875b0f3a14a40ee81090e4212ac400410999861b8ca4787290cc652fc65941038002330428d872b169e31ac5808c47030a171c38e88010956088205dc0bb21d6488431440bb882e10542de407ba226075a03cc30b00d300347da40438dbe1bfcaf4402181ea097a006c37f0e721cec1aa8725001a0c9c19680210172010c18580a52a763db483d807902120014279907880870cb4193837f06fa1c9417482fd00d2010c0e781270b7a4d9c3ba807b292100861968327065e0dfc1be83550e4a008203dc0dd020d01a6a6c8142804301ec05c811b00d2008405d819a817318fc0769305017101a6034817502de064473f863f1cdd01eea17807b017202ee03c85bc80d301a42de8021017218fc08d4069a6e201e413f863080430b7c222400d86fe0df439d872500d216f405d80cf020607040978021044e05c431f82cb00160c9400640219f3e16f423e873906aa1c94a1791cb004211a400995110cc63e6c19d812b0bae13c401c412f819e06640b1816702e250bc005863f1c2504ae237802303c5040e1be873906aa1cac07a812b020612bc56c412b8c322b6a081c1c102062aa456081410b1e3e4c55a830b09620c7a081c6dd069a4ac49b040bb80d216f41bf837d06aa02ec4d78561136d02ee23e80bb145a03de2b08a48801b098c00640bb85c20a9433e80bb13ae028452380f7073605d411840f78f7e0b247d489c481771b74047c34d07a501a61bf837d0e721cec392872b011e03d403480bb142626ac089800b054a095c776406986fe1c940348531001603dc00082f5144228b42c58a0703c24dec021408f86fe1ce4392808f00d214c40058aef0865023e39c87250176002c17a822702060782011c63f011e008a093c2bb06a23ea40e78003088a16f2021c37d06164c44a5283511f524cfc0214121880e4d1208fc2e904e9040e081830e81c7070408e40c196ea15845b2405387020dfc1aa8667018229c4596827d2c1e0d043de805281830e041bf835502fe1b7437f811f01820a1c07195f12739030636e80c10769047e39586dd0b560d541bf838124fa1d4cb0a85a303be0a1c15289848223197c12182410291037611288da81234db492f406d8c7e4a6a01ccc830ac2327a001c03900da1d2c223800280cb0d340044039807201b43a580091c9a05dc78f403980da1d2c01c806480db08e4021882902221b2c19b870f0e9a1ce41bf917704a223b498893150b7e037408e40439052044411c8265276a010c19b837f0122263c928912f104201b47c481f2812320a439f811104721d4c13293b500860cdc1bf835522ee4d241358727017201e42de807b0236047c048822327e5047e3028557032a185c2b08a2c823705f417d4043865a0b0c15d81d500da04140214111aaa64a2206bc1bb01ae047207ec147088503be0bf81a102da05c40ab816081c303846128577182d03862bf85791905009e0d8802681bf0f8c007851081a312ac2c78378819b330c2b9822080d716dc03540c58b260c6a060c2a504c102fe0868272817303f43c440a78022011a052c035018101a612780688097012c02040978e4e0a8203fc00f276d013619e81f8807f05fc05c4039826e0c4a019c12b02b604fc5d6402d8236048425c80ef06cd00a63398725062e4b6c00882f4804f14c421c402188d60a4410082fe803f0e84aee8baa8013000c1d24005944a158450d4003a01e42bc2d480051efa403c857818d1b96000c004811d003e12f426b84d909a2429427c8041048e039c03e84e9004e429c1d38153085a234c010942d036606d2013c02d014d007e02680098006403c004853102be0eda004c00901ce13e2004c003001200a426c853b0272041400f8247004e13e200fd0af048e007c2e080d9012e48fc08f80e1007249f403a81da8053000c2e084d7049e403c0ae8fc501ce4f3c123844511a6009e03e80ad0b8201f406c8445004e19cc0e681ef03724a02004c13904aa403a001c5bf000a152c7be900f215e063408e80410a22079480790ad000a3df40c68127007e091c0ae8fc500fa00a4a368405215603341ff852d0fe21fd43b9877d0066000c004918f2886082483f8ec7026e2ffa014d0ad214a499c26394bc800b00140e88029074a53f42df80408053001452e84f8800b403c8578135030e42b42d69481215e403c0c390ad0b5a04d4a5e80050222137a002d0af201e061c85685ad026a13a403f8005085a01ac01490aa80d704bc06694810fe5001600290a7074610148078187215a04bc85785ad026a13a403f81fb078a1bbc25e80a5215603341ff87f30a5a1fc4035945f086a3962052c005214e10141d183c503f61bbc8078187215a04bc09a849d00d61fc4140824680d704d4857900f030e42b42d6806b023a3b1c05f8005214e1434274807f0ee6201499080a50b423f14138872b036205541b84005a01e061c856812f215e16b409a84e900fe0fd429687f10fa2037c85281af215600a40028caa805311041234005835e42ac2748187215a0fd403f900f025e04d485785ad0a5a1fc43e883d1073e037c85283d70fea00a400280cb018a02fc8338e5901a23b1a014c2090c2641fc01490b102e617741089040835f13a403f8187215a0fd4807812f026a42bc2d6852d0fe2) (ReplayFast.packedGroup 6 0x28464f403f8e1e0ab42a2401d807e413c00e8ebe801b1c3c00680af000a08ea05fc00528b502be057836506c229aa057c9ad06be273a03bc077248a0ce2056c5751569029e38781f4814b400439c8ff681373ed41a887390011024664d8ab319821e442268c94806307dc341803081130d4c0044081805216fa03dc0291ef101e60708ca90a2e322a03bc23f250901b6077817f023619040cd4069977e0adc5bd4059826206047e1400f81be003c8b392e1022e16f410e810680a72a4c2b08a9c809b19f41528053069a2f6a022c82b13920d6c1b4403b8ea20022017c3630f1d00a63a580050ea5008e4fc855f145d00861a88064802f3dbc7fb818d210900561b1809a80274dc42df4005800a008400b80131982008c2d18014804f0d0436e82b706ae18ea011d26903060adc37f80230dba0d0417395f10f4a1ef41808397004e04340f6402783822882011d5311491004e00b80210e5603d400285a30026008c0148027007654c4518802f0432157c3fb89fb21ea28fa01dc5a30e5603d400b80130052009c002802100460c2c19f835320f6053c7d9813f23a100a60028021002e004c011802900760132014c0050042008c03c82e900da053c01489d716c22db42c780ce8053004c02980050042005c011807905d201b436e83410cce2f44429884b0f5a202487b939300ee01a40228059005215842ba8b3480b30d6c1a08059167e0f9c5a0405986b6199c39280c508fe29b45ab8b3529a61a4c41c82e3055e2d9c212870d06d644240fe805880ef18e433d8077014e272a03bc13f0639014e3028615223e0302026cae513721b74333835b29a61584044403b80f20cf437182b30076199c5e8885310a2203c3cf8843059e077407c84df075e175406086ef01e2287c036860506e61bf45ab855d090900ee15986e310660cf403c872513ae234453b835b16da1a4c11a8145009a4be41458b790f661ec487b81dd101e1e7c3dd82cf072a03e414f84df22f20ebc11e85d501821bbc3388951036e02041344013804201e40028013000a008400b803b0ac22daca988a2e80772df401195311495009e1a086dd26c221543af884b21ee21443d39565015d005e01080050b46005c00ac0150a62004a011c0790027004439285a3006a0054174870f09620e4c1b3929b24ce44a48d883db015a047c2d5868b004e004c03d85bc802f00840028725002e33045e089e7165e01e48ea83f305d201b41518ba1175a00cc08780a4802f001400b83851661005e00280170bb62efa00bc021000a01e400b82e9004600ec01ec56113bd00ee0108079002e0ba401186dd069a040495a402380421c9403682a3000a27a45d1810f175e0a540524017800a005c36e86e315e1005e0108079000a005c01e8361004607b401d805315d61574573403b975e00ec2c78ba280a70a649b1403d851e276a00bc021000a00a400b89e9081e26ec9b082b110a21e7c3e780f10f1a278a00bc0790dfe005c5d78b8f0b2600ec0f692350c7e2eec26f86650c2a0ebc048401786c2005c41e875b26c6158457540178dfe1e3490a801715da112c5de40218e5603d4002802104be2e6a010c02100a61cac07a8725007a49a44e68b530cce1b741a0872906de212c53490f70d2608841a080c5233a2cf42ae822d045e07c201ec02100a61cac07a80050b4600f4a98839c807b0d5c15b86ff0dba0d0417395b32be21e943de883d10d200f41838395072e513c10a80cb08061da462d932f1251008639580210251014e39580f5000a168c029807719822d445cc80bf18da03cc06a8aa680ef00142d1807701ab55b400a40af86ae077a03bc05302fe1cac07a80050b46035403b80af030901de06d8b4d16a601dc53440db86ae077c22e40d5972e2c9c1d9828680a7004439580f5000a16ac345870d06aa0e0408180d517362e5c29f8b27050e0a9433382b5298e1bfc02193a515d2555c02940d5824213a4395800501ea1a2c38685ab0702040c1aa817f0b46035419f80da81ab03540ef8115125a24a410f4121800a04262d18014820733045cc8129095a2a9a06dc29b16a62e6c2a48aa881ab2d3c2568a68817f2e641a0812881770af4a6181e705de086c1e540a58b1e053c7a4406d80da07b203dd35b060501e6298800080ef0a9410140698cce074a006cfb500690016006806900f6029400291d703790016034807900f601dc05280bb001a16ac8eb93cf2822444c8ad81ed00de0fa405f80048177475c78640a580ee01ec03c80a502fe02ec78640a5801a01ec03c80a50d2644f48bb825703ad0296006807b00f201a401a80a503ae54ec12b81d91882549c9418e9d0ac209dc4d7407780f2078400680690e4a0354abf86c30d960b541c6833123b616f403380770ee1035603c813c817707fc0eb407b817601e403d80d5285e04f206ac069006901ee03c80bb00d200d404180b1285e019c03d40bba99e460406d800d047e1a4c2d580bb22ee0cec96791810106533c03c80692c06040c2de847d0242035408480bf188a311c6258c4915fa19dc1f540bf817e3dd47bb84f11ee10426392938304f6039c1ec88cd00220532081d17706764b3c37b800d0b56533c28d8001279e330408188d9024e49a4873883d10761e743d1852903ba042464c8c9f291e294c649410982124bc401a8a42824f))) (q (q (ReplayFast.packedGroup 6 0x414a008c00d2709003e0088561001d004600f8c8319820044654800f0dba2da400a801d004900460088bab16d2007c6418cc105ce003a008c959003e320c0078cc10dba2da4014834d0022214442588550f4e1f3c31287830ebe01b4662800d0062019c9c28abd184a06ac516401f99822da40158a2d06c2003c1a6895912ba13a400f86dd0dfe004442888550f9e1d7ca2784010e2e550c1ca839708060712015c03b198a00ac5b4800f069a012455e916d10b61d6c00892090dd232cc3c88b0e8093092c015403b8056007c11084b10e1e0c7c01a402b975600ac1a3800e8057007c110809f00ee32a4012884b21ee2eac0078347013e2da409d86f12ada28b2008c01f0442003c9048729196619b40084025803e088400792090ad232cc008c01117cd007e2b9800e8023004487981e901f6070a008c01123be43cc111801f0116015c09c8048803f00448ef841522f900468ef8011082e0122008d0f303d2477c11183c30dde004407d84dd027201340154011a3be43cc111862903d2004487a83c30dde01e401d801f00b600942fa8105028646bc1a78267071209746e3403ba3be43cc11186290bd60f0c21684bd0e1a17dc9ed874f004a434486380ff0456151c074401f81ce03ac04b8035003e35a2012d0f303d20f0c049828d04cd00561a6800e802343cc8ef8223078619bc3778011002a0aec0f584c3046618a466e89690f5210549968111004a0bac133807d066d005600884b121e6477c11183c30dde005427191d700761c44314840b0a2100ee1e184b10dde005427191d70e4e477c9218097057e081403782c1087e17d40a140158e4e48d425890f323be088c1e1866f0dde14cc29a8cdd00ae1c4404b82bf058201740728143279a0254346937f276a0bb4194808c802343d491a834f00220d4c01d4011a3be43cc37783c321ea499c66e87110e4a12c41e186ef03860b54933400f81a600a40088069002a330404d8cf7001e2dea00ac09b19ee30e43428cc116f600542df4011949200440e09030813701a403b809a8023330c0348011187216442c9857919ee292466a8077000e0dfc14d4011998601a40088cf70b2a57ac524802916f63304007c00f01be0aa4040801580d2146c29880150dc231ca007c10d001e16fc154851b02d61ab400a4011998601a40089197149200142be8cd480d32dec034809d1492029467b837f000e0c8c66a40a5993e1cac661858d014a33543a791e4814b1cac04e8a490b4601d2034c0a519ee327c5df836d00d20c8466140a5813a29240088c39177e327c1558cc2813b05fc052809d19ed02966618c9f0b3605040e081a921fa1e1431b80c8813b027464f8cc119aa2924934810f0ea6071a04eca4924d2327c087800706aa02740528bbf00d233040688cc2813b30e464f92691492330c2cc800706aa043c255841f015e0df456c809d035902be255810f177e01a40a292d90f4a054466040ad8e560d3400b405580aa000a053cd8b1ad2056468740a5800a019a050c9c307de270204dc0cd0ab615846394017949e04744eb8005013626dc524927d002d026e136869314920474002884d0002494c08e800500621a4c4268a25013228c44f482ab13ad0266505856113fd01b637e9587069a1b74aea8363289e5474399887d00da1004201821509e6032c15c4083810645c200cc0190ac215cc11b40918ae6097a00cc01904be15cc00cc1470ab6006203bc0052b9d01b61a6932a80cf0034829404d812a015a024c6ef0786113c07d84dc80871c7c42d83450d664694878404181de02e4036403985d20c3a018c37d000d00b6ad986dd06820d5caf887bd0b660e5a003c00523c6001a00cc3d50441001e00295cd00321d0c0038108803300c401680050e82573405f801924d100c601680050e82573405f8041007200c42b08c38806300c42b08cec8073158456c4031807200c49344041805a03da00cc019145900b600295cd0c41006e004816902ea3e9200ccc83157a30940188cba802f291c0508a4a801b005c00280070b7e006c1bf870f00020df4006870d00321c3c00b8005000e16fc0008cc10dba0dfc9348aef0a360df41aa800d0e1a1bdc01689b314860d34a8e81f7013620ec4e187a323e500b60e592688033006424784da8037005c00285c0803349a45248ad9187200c46764007802e00148c4801b002e001400c86cb017e01dc386802d000e422475f904f200254b413c818f007f15844d7402d802e0014184801b9f6a0c2a00bc70f002e04640bf803f0e4a038c1a6801b06aa1ce40049031258a0c9c0ce809905ea3aaa00dc17f00360124014945b23c6083200dc70f0d961aec01681230a86019c00d92f50162035a01fc01716e6003438780410232043c9078361014a04cc7b087391ea9007692a95f6802f15b400680290032483c818858301462922006c0a7001a1c3c020811d04722d64365801d06c21ce47da83390616150c00b401d814e0034655870f16b21c3408e836104760df45568043191500360029189007e1c3c3868005001a0d541bf80ad012200745b08b5d298e0134570401d8086288460b8c99013a07dc00e40438142010c64e8c91298e1e4458340ad8e1e00143108ab0807f1c3c1568485015a1c3c386803f012332845af8cc10122415c1f9403f8e1e1c3401f8b61193a) (ReplayFast.packedGroup 5 0x548eb8017000a0064004841c8033005c0028003002a475c1858f0c802f000c01a4015800600d400283550616004c00c80170346005405c81e08033000c01a830b0e4e0bd40048178802f39b40b1817b1d1e37c475c40159dc6058c0bd8f3b1be23db2009c003061600d400287271ffa004c0c7818b1d7a3ddc17a91d70215004e001830b002600d40029085064e002402040139ffa00d4002841d1f6e475c0ab8f1a80130c9c39382f500a9000e01483510576000c06e801280070d440078239224a3ea43938173000600241bd800505ea07fc0614009800e0e2c152800880270f2c1298246802300a411d400d806a053c1a98113006a001409691d700b100160078015000a00340038011138e1ba41a6936310a21e7c4ec933303ba1f3c52684bf29ba513c50c8a410c0a294a008c015000a0d34170834b0df20d8c00889b9002a199c170830510a21f3c01490e70a3616fa008c015069a199c33c82e125760d2c1b1829d13a1003601480150026001600a8005007a003400a4005802a0d34008801d062a001408e401180320054008834d2b1a005a00cc01d00220c5400a834d13720acc00f804513b21ac42f380430d5e273c380801913a612c403f80990b22274200fc11d002a0d3400e8315000b0014044401d8416007487a8086803b00440238015056e0d5c25e8315069a00743359271006600b4013401d803a0052008c0150dce1b7450a80150dca004400ec5611455004600880150dba43d401140118022005200bc2a705c100560078015147e275c00b802f1495005600f89d70f2219c44e28349002a1e7c1378a170dde37045254015802e0d8c42e93c9001d004e1a9806480231b7437483f2801300d41a88009006a00440078a770f222b440178ada8023001c56f8035001b0d44004c02900c9001e014918900121cac0088021005246240048025016a003400a8053000e004400e80130b7d00960a583c1158d008601f8016803b003c00e8ac100ca47541938fa914b100762b08141083e164c55a8293279500260148009006a00940338021003a09c4395802b001e00040068743006201c420883fc8063150c01840258012008400e80ab023a0c2c0cb8543086d002615d800d063e0074007827106a23ea405d8009049a150c03980ad004a1a440df8727294a09140304025810a030a010c01d0c42003a00ec00f04e20034395919702ca0094003801d0b7e0d543458013002e0b8405682a5298e00840504013802601c4018c3c90185004e2818013063e0c2c21b402b801e19f400b82e101321b7424182a5011d009600780a300a1007e1c88016803b00144264015800a)) (q (ReplayFast.packedGroup 3 0x156c07e4005800a00243938725070e0622004c0110102001400482270072000c0064009800a002c31f800880170bd40054011800600341748011002618fc02784e125362212009c003001a0ba4008830f000a085c39280130166017c0534013802611a400a80e31b15005639286cf0d8a15ec287800f006e02da009c7250cb6194439380110b5e24646b48d630af6017c274845308e2141c6b28d55118601aa008c005001300a40384003802e00240018013002a00441858005034a01ea00ac01300060c2c0048015000a00640cf819301063e4a00cc00900210056002801505f23aea00ac1a703263a72004c0030616) (q (ReplayFast.packedGroup 2 0x24006815f2c560e9412e807d088a4d3c092800b0006530cadd80c700c607246d980a90452194407680bc801b0b1c00d82590425002e209815f2c560e949a7800a8013001cae7870f0011002e06c889b05e500260018008800f003400384570015003600182068017081c0258005829e0012004c09105b6) (ReplayFast.packedGroup 1 0x3c01480010b82001a000c00100060012000c0070b4616fc004800100e9002600385bf082600d417495cf0a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29398 : (runProg 6 (evenMask 217) (s29398,get4 s29398 0) p29398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29398 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R (R Z7443 u28 28) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z966,Z5005,Z966,Z966⟩,⟨(R u4 Z1837 4),(R (R Z5703 u120 120) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6734,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),(R Z4090 u109 109),(R Z7699 u28 28),(R u65 Z208 65)⟩,⟨Z1155,Z5229,Z1155,Z1155⟩,⟨Z2036,(R Z5791 u109 109),Z2036,Z2036⟩,⟨(R u53 Z2818 53),Z6908,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z476,(R Z4506 u126 126),Z476,Z476⟩,⟨(R Z1364 u28 28),(R Z5378 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R Z7076 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z706,(R Z4686 u126 126),Z706,Z706⟩,⟨Z1599,Z5522,Z1599,Z1599⟩,⟨Z2407,(R Z6318 u80 80),Z2407,Z2407⟩,⟨Z3427,Z7263,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7472 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5025 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5726 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2696,Z6777,Z2696,Z2696⟩⟩,⟨⟨Z303,Z4214,Z7742,Z303⟩,⟨(R u32 Z1187 32),(R Z5269 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2080 u120 120),(R (R Z5814 u124 124) u126 126),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2883 u64 64),(R Z6937 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4556,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1473,(R (R Z5413 u120 120) u126 126),Z1473,Z1473⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7128,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z722,(R Z4730 u126 126),Z722,Z722⟩,⟨(R u1 Z1663 1),(R Z5556 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,Z6430,Z2426,Z2426⟩,⟨Z3570,(R (R Z7304 u80 80) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R Z7530 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5046,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z5754,Z1963,Z1963⟩,⟨(R u53 Z2735 53),(R Z6829 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R Z7805 u111 111),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z5290 u109 109) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2138,Z2138⟩,⟨(R u121 Z2933 121),Z6993,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4600,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u32 Z1504 32),(R (R Z5456 u91 91) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2290,Z6162,Z2290,Z2290⟩,⟨Z3259,Z7180,Z3259,Z3259⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4947,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1750,(R (R Z5584 u124 124) u126 126),Z1750,Z1750⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R Z6531 u28 28) u64 64),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3617,Z7356,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,(R (R Z7640 u28 28) u111 111),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),(R Z5206 u126 126),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2003,Z5773,Z2003,Z2003⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4410 u124 124),(R (R Z7852 u64 64) u111 111),(R u1 Z389 1)⟩,⟨Z1325,(R Z5318 u91 91),Z1325,Z1325⟩,⟨(R Z2185 u110 110),Z5856,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2949 57),(R Z7038 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4638 u109 109) u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1559 32),(R (R Z5479 u91 91) u126 126),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6270,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3341,(R (R Z7201 u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z887 u22 22),Z4972,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1805,(R Z5680 u109 109),Z1805,Z1805⟩,⟨Z2607,(R Z6662 u111 111),Z2607,Z2607⟩,⟨Z3690,(R (R Z7412 u28 28) u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7447 u80 80),(R u1 Z12 1)⟩,⟨Z970,(R Z5009 u124 124),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5710,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6740,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z4104,(R (R Z7704 u28 28) u64 64),(R u65 Z218 65)⟩,⟨Z1161,(R Z5254 u120 120),Z1161,Z1161⟩,⟨Z2052,(R Z5795 u109 109),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R Z6916 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4520,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5388 u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u57 Z3014 57),Z7087,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z710,(R Z4696 u120 120),Z710,Z710⟩,⟨(R Z1603 u96 96),(R Z5530 u126 126),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2411,(R (R Z6338 u80 80) u111 111),Z2411,Z2411⟩,⟨Z3488,(R Z7286 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7478 u64 64) u80 80),Z35⟩,⟨(R u68 Z1016 68),(R Z5029 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R (R Z5730 u109 109) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6783 u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z317,(R Z4238 u120 120),Z7757,Z317⟩,⟨(R u86 Z1209 86),(R Z5275 u126 126),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2089 57),(R (R Z5819 u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),(R Z6944 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4573 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R (R Z5423 u91 91) u109 109),Z1479,Z1479⟩,⟨Z2256,Z6102,Z2256,Z2256⟩,⟨(R Z3180 u64 64),Z7139,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z728,Z4926,Z728,Z728⟩,⟨(R u65 Z1700 65),(R Z5561 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2458 46),Z6466,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3577,(R Z7332 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R Z7579 u28 28),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),(R (R Z5052 u120 120) u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1972 u110 110),(R Z5758 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2739 117),(R (R Z6836 u28 28) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4334 u91 91),(R Z7817 u64 64),(R u4 Z347 4)⟩,⟨Z1296,Z5297,Z1296,Z1296⟩,⟨(R u46 Z2149 46),(R (R Z5836 u109 109) u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2937 121),(R Z7006 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z639,(R Z4610 u124 124),Z639,Z639⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5465 u91 91) u109 109),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R Z2294 u124 124),Z6206,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7185 u111 111),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z4952 u91 91),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1762,Z5657,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6562,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3635,(R Z7380 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3950,(R Z7659 u64 64),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),(R Z5212 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2010,(R Z5777 u126 126),Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z6885,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4472,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,Z5330,Z1330,Z1330⟩,⟨Z2189,(R Z5861 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z7050 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4650,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 Z1563 32),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2362 46),(R Z6284 u111 111),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3355,Z7229,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z897 86),(R Z4977 u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1815,(R (R Z5684 u109 109) u124 124),Z1815,Z1815⟩,⟨Z2611,Z6682,Z2611,Z2611⟩,⟨Z3716,(R Z7424 u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7455 u80 80),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5014,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5718,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,(R Z6747 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u86 Z257 86),(R Z4112 u124 124),(R (R Z7715 u28 28) u111 111),(R u86 Z257 86)⟩,⟨Z1169,Z5259,Z1169,Z1169⟩,⟨Z2060,Z5802,Z2060,Z2060⟩,⟨(R u117 Z2846 117),Z6923,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z514,Z4528,Z514,Z514⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5394 u109 109) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2237 u111 111),Z6022,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7117 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z714,(R (R Z4713 u120 120) u126 126),Z714,Z714⟩,⟨(R u32 Z1614 32),Z5542,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2415,(R (R Z6348 u64 64) u80 80),Z2415,Z2415⟩,⟨Z3498,(R Z7295 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R (R (R Z7487 u64 64) u80 80) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5034 u109 109) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1935 46),(R Z5736 u126 126),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2723 53),(R (R Z6790 u80 80) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z328,Z4250,(R Z7768 u64 64),Z328⟩,⟨(R u57 Z1239 57),(R Z5281 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z5823 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),(R Z6971 u28 28),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4582 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,(R (R Z5429 u91 91) u126 126),Z1495,Z1495⟩,⟨Z2269,Z6122,Z2269,Z2269⟩,⟨(R Z3234 u64 64),(R Z7166 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z743,Z4931,Z743,Z743⟩,⟨Z1729,(R Z5565 u109 109),Z1729,Z1729⟩,⟨(R u46 Z2465 46),(R Z6492 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3593,(R Z7342 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,(R Z7596 u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1113 86),(R Z5193 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1976 u110 110),(R Z5763 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2743 117),Z6841,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4361 u91 91) u126 126),(R (R Z7831 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1313,(R Z5301 u126 126),Z1313,Z1313⟩,⟨Z2166,(R Z5843 u120 120),Z2166,Z2166⟩,⟨(R u121 Z2941 121),(R Z7013 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4622 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u86 Z1531 86),(R (R Z5470 u91 91) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u46 Z2350 46),Z6226,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7191 u28 28) u80 80),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4958 u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5664 u109 109),Z1787,Z1787⟩,⟨Z2560,Z6622,Z2560,Z2560⟩,⟨Z3642,(R Z7387 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4066,(R Z7681 u64 64),(R u68 Z173 68)⟩,⟨Z1129,(R Z5216 u91 91),Z1129,Z1129⟩,⟨(R Z2024 u111 111),(R (R Z5783 u120 120) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6895,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4482 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R Z5338 u126 126),Z1337,Z1337⟩,⟨Z2194,(R (R Z5866 u124 124) u126 126),Z2194,Z2194⟩,⟨(R u121 Z2981 121),Z7058,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4658 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1568,(R (R Z5490 u91 91) u120 120),Z1568,Z1568⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z6294 u80 80),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3380,(R Z7241 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u86 Z908 86),(R Z4994 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z5693,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z6710 u64 64),Z2635,Z2635⟩,⟨Z3725,(R Z7432 u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R Z7462 u80 80),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5020,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5722 u124 124),Z1871,Z1871⟩,⟨Z2679,(R Z6764 u80 80),Z2679,Z2679⟩⟩,⟨⟨Z281,(R Z4194 u91 91),(R (R Z7726 u28 28) u64 64),Z281⟩,⟨Z1179,Z5263,Z1179,Z1179⟩,⟨Z2071,(R Z5807 u120 120),Z2071,Z2071⟩,⟨Z2875,(R Z6931 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z532,(R Z4546 u126 126),Z532,Z532⟩,⟨Z1469,(R Z5404 u120 120),Z1469,Z1469⟩,⟨(R Z2241 u111 111),Z6040,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7122 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z718,(R (R Z4721 u124 124) u126 126),Z718,Z718⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5548 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2419,Z6394,Z2419,Z2419⟩,⟨Z3540,(R Z7299 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R (R Z7521 u28 28) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5041,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1951,(R (R Z5748 u120 120) u126 126),Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z6800,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z333,Z4290,Z7797,Z333⟩,⟨(R u57 Z1250 57),(R Z5286 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),(R Z5827 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z6982 u28 28),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4590 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R (R Z5450 u91 91) u120 120),Z1499,Z1499⟩,⟨Z2275,Z6142,Z2275,Z2275⟩,⟨Z3244,Z7176,Z3244,Z3244⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4937 u91 91),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1743,Z5571,Z1743,Z1743⟩,⟨Z2497,(R (R Z6521 u28 28) u111 111),Z2497,Z2497⟩,⟨Z3613,(R Z7351 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R Z7634 u28 28),(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),(R Z5200 u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1986,(R Z5767 u109 109),Z1986,Z1986⟩,⟨(R u117 Z2748 117),(R Z6847 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R (R Z7841 u64 64) u111 111),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5308 u120 120) u126 126),Z1317,Z1317⟩,⟨Z2178,(R (R Z5850 u124 124) u126 126),Z2178,Z2178⟩,⟨(R u121 Z2945 121),(R Z7034 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4633 u109 109) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1555 32),(R Z5474 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2354 46),Z6254,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3327,(R Z7195 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),(R Z4965 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R Z5672 u109 109),Z1797,Z1797⟩,⟨Z2600,(R Z6642 u111 111),Z2600,Z2600⟩,⟨Z3683,(R Z7397 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4082,(R Z7692 u28 28),(R u1 Z186 1)⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨(R Z2028 u111 111),(R Z5787 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2808 53),(R Z6902 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z4496,Z440,Z440⟩,⟨Z1352,(R Z5365 u109 109),Z1352,Z1352⟩,⟨Z2207,(R (R Z5872 u124 124) u126 126),Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R Z7070 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4678 u120 120),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1572,(R (R Z5501 u91 91) u126 126),Z1572,Z1572⟩,⟨Z2403,(R Z6310 u80 80),Z2403,Z2403⟩,⟨Z3386,(R (R Z7247 u28 28) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z938,(R Z4999 u124 124),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z5698 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6721,Z2649,Z2649⟩,⟨Z3733,(R (R Z7438 u28 28) u80 80),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R Z7444 u80 80),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5006,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5705 u124 124) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6737 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z212 65),(R Z4092 u109 109),(R Z7700 u28 28),(R u65 Z212 65)⟩,⟨Z1157,(R Z5231 u120 120),Z1157,Z1157⟩,⟨Z2038,(R (R Z5792 u109 109) u120 120),Z2038,Z2038⟩,⟨(R u53 Z2819 53),Z6909,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z482,Z4510,Z482,Z482⟩,⟨(R Z1365 u28 28),(R Z5380 u126 126),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,(R Z5985 u28 28),Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z7079 u80 80) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z707,Z4690,Z707,Z707⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5524 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2408,(R Z6322 u80 80),Z2408,Z2408⟩,⟨Z3460,(R Z7264 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R (R Z7473 u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z5026 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5727 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6778 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z304,(R Z4222 u109 109),(R Z7745 u111 111),Z304⟩,⟨(R u32 Z1190 32),Z5272,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2081 u120 120),(R Z5816 u126 126),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2884 u64 64),(R Z6938 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4558 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1474,(R (R Z5415 u124 124) u126 126),Z1474,Z1474⟩,⟨Z2250,(R Z6090 u111 111),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7131,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z723,(R Z4732 u126 126),Z723,Z723⟩,⟨(R u65 Z1689 65),(R Z5557 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3572,(R Z7305 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3862,(R (R Z7565 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5047 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5755,Z1966,Z1966⟩,⟨(R u53 Z2736 53),(R Z6830 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4314 u91 91),Z7806,(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5291 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,(R (R (R Z5833 u109 109) u120 120) u126 126),Z2140,Z2140⟩,⟨(R u121 Z2934 121),(R Z6998 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4604,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1506 14),(R Z5457 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2291 u124 124),(R Z6166 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3260 u111 111),Z7181,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4948 u120 120),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1755,(R Z5586 u126 126),Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u111 111),Z6538,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3619,(R Z7359 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R Z7641 u28 28),(R u68 Z166 68)⟩,⟨(R u86 Z1122 86),(R Z5208 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2004,Z5774,Z2004,Z2004⟩,⟨Z2753,(R Z6877 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),(R Z4414 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5319 u91 91) u109 109),Z1326,Z1326⟩,⟨Z2186,(R (R Z5858 u120 120) u126 126),Z2186,Z2186⟩,⟨(R u57 Z2950 57),(R Z7042 u28 28),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4642 u109 109) u126 126),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u32 Z1560 32),(R (R Z5481 u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2359 46),Z6272,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R Z890 u22 22),Z4973,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1808,(R Z5681 u109 109),Z1808,Z1808⟩,⟨Z2608,Z6666,Z2608,Z2608⟩,⟨Z3691,(R Z7421 u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R (R Z7450 u80 80) u111 111),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5010 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z5713 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),(R Z4106 u120 120),(R Z7706 u28 28),(R u65 Z219 65)⟩,⟨Z1163,(R Z5255 u124 124),Z1163,Z1163⟩,⟨Z2055,(R Z5798 u120 120),Z2055,Z2055⟩,⟨(R u117 Z2843 117),(R Z6917 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4522 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5390 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R Z7107 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z711,(R Z4700 u124 124),Z711,Z711⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5534 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2412,(R (R Z6340 u80 80) u111 111),Z2412,Z2412⟩,⟨Z3489,(R Z7290 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R Z7481 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z5030 u109 109),Z1018,Z1018⟩,⟨(R Z1919 u109 109),(R Z5731 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6784 u80 80),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z321,(R Z4242 u124 124),(R Z7758 u64 64),Z321⟩,⟨(R u86 Z1211 86),(R Z5277 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u57 Z2095 57),(R (R Z5820 u109 109) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R (R Z6945 u64 64) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4574 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1481,(R Z5424 u91 91),Z1481,Z1481⟩,⟨Z2264,Z6106,Z2264,Z2264⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩,⟨⟨Z730,Z4927,Z730,Z730⟩,⟨(R u65 Z1703 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6470,Z2459,Z2459⟩,⟨Z3579,Z7333,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R Z7582 u28 28),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1107 86),(R (R Z5054 u124 124) u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1973,(R Z5759 u126 126),Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z6837 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4346 u91 91),Z7821,(R u4 Z351 4)⟩,⟨Z1305,Z5298,Z1305,Z1305⟩,⟨Z2151,(R (R Z5837 u109 109) u126 126),Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z7008 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4612 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1513 32),(R Z5466 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2299 46),Z6210,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),Z7186,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4955 u91 91),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1763,(R Z5659 u120 120),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3637,Z7381,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3954,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),(R Z5213 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2013,(R Z5779 u120 120),Z2013,Z2013⟩,⟨(R u53 Z2758 53),(R Z6886 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5332 u109 109),Z1331,Z1331⟩,⟨Z2190,(R Z5862 u126 126),Z2190,Z2190⟩,⟨(R u57 Z2955 57),(R Z7053 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4652,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1564,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1564,Z1564⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6286,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3359,(R Z7235 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z899,Z4978,Z899,Z899⟩,⟨Z1816,(R (R Z5685 u109 109) u126 126),Z1816,Z1816⟩,⟨Z2613,(R Z6702 u111 111),Z2613,Z2613⟩,⟨Z3719,(R Z7427 u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R (R Z7458 u80 80) u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z5017 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5719,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6749 u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u86 Z264 86),(R Z4114 u126 126),(R Z7716 u28 28),(R u86 Z264 86)⟩,⟨Z1176,(R Z5260 u109 109),Z1176,Z1176⟩,⟨Z2061,(R Z5803 u120 120),Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6924,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,Z4530,Z515,Z515⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5395 u109 109) u126 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R Z6026 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),(R Z7118 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z715,(R (R Z4714 u120 120) u126 126),Z715,Z715⟩,⟨(R u32 Z1620 32),(R Z5543 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2416,Z6350,Z2416,Z2416⟩,⟨Z3500,(R (R Z7296 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3839,(R (R Z7488 u64 64) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5035 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R Z6791 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z329,(R Z4254 u91 91),Z7785,Z329⟩,⟨(R u57 Z1242 57),(R Z5282 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z5824 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2922 57),Z6976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4585,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1496,(R Z5430 u91 91),Z1496,Z1496⟩,⟨Z2270,(R Z6126 u28 28),Z2270,Z2270⟩,⟨(R Z3235 u64 64),(R (R Z7171 u64 64) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z745,(R Z4933 u120 120),Z745,Z745⟩,⟨Z1734,Z5566,Z1734,Z1734⟩,⟨(R u46 Z2467 46),(R Z6497 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3594,(R Z7343 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R Z7626 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1114 86),Z5194,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1977,(R (R Z5764 u109 109) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6842,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4362 u91 91) u126 126),(R Z7832 u64 64),(R u68 Z366 68)⟩,⟨(R Z1314 u28 28),(R Z5303 u120 120),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2171,(R Z5845 u126 126),Z2171,Z2171⟩,⟨(R u121 Z2942 121),(R Z7021 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4625 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5471 u91 91) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u46 Z2351 46),(R Z6234 u80 80),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7192 u80 80),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4961 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩,⟨Z3644,(R Z7391 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4068,(R (R Z7686 u64 64) u111 111),(R u68 Z174 68)⟩,⟨Z1134,(R Z5217 u91 91),Z1134,Z1134⟩,⟨(R Z2025 u111 111),(R (R Z5784 u120 120) u126 126),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6898 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z5355 u109 109),Z1338,Z1338⟩,⟨Z2196,(R Z5867 u124 124),Z2196,Z2196⟩,⟨(R u121 Z2982 121),(R Z7065 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4659 u120 120),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1569,(R (R Z5492 u91 91) u126 126),Z1569,Z1569⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z6298 u80 80),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3382,(R Z7242 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z914,Z4995,Z914,Z914⟩,⟨(R u4 Z1825 4),(R Z5694 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R Z6712 u64 64),Z2639,Z2639⟩,⟨Z3727,(R (R Z7433 u64 64) u80 80),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3792,(R Z7466 u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5021 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5723 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,(R Z6768 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z291,Z4198,(R (R (R Z7731 u28 28) u64 64) u111 111),Z291⟩,⟨Z1180,(R Z5265 u124 124),Z1180,Z1180⟩,⟨(R Z2077 u120 120),(R Z5808 u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2878,(R Z6934 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z540 u91 91),(R Z4548 u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1470,(R Z5405 u124 124),Z1470,Z1470⟩,⟨Z2242,(R Z6042 u80 80),Z2242,Z2242⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7125 u28 28) u111 111),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z719,(R (R Z4722 u124 124) u126 126),Z719,Z719⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5549 u126 126),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2420,(R Z6398 u64 64),Z2420,Z2420⟩,⟨Z3563,(R Z7300 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z7524,Z88⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5042,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1954,(R (R Z5750 u124 124) u126 126),Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R Z6818 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,(R Z4298 u120 120),(R Z7800 u111 111),Z334⟩,⟨(R u121 Z1268 121),(R Z5287 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),(R (R Z5828 u109 109) u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2930 121),(R Z6983 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4592 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R (R Z5452 u91 91) u126 126),Z1500,Z1500⟩,⟨Z2279,Z6146,Z2279,Z2279⟩,⟨Z3246,(R Z7177 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4938,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1744,(R Z5575 u126 126),Z1744,Z1744⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6526 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3614,(R (R Z7352 u28 28) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R Z7635 u28 28),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),Z5202,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1995,Z5768,Z1995,Z1995⟩,⟨(R u117 Z2749 117),(R Z6862 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R Z7842 u64 64),(R u68 Z379 68)⟩,⟨Z1319,(R (R Z5310 u124 124) u126 126),Z1319,Z1319⟩,⟨Z2182,(R Z5852 u126 126),Z2182,Z2182⟩,⟨Z2946,(R (R Z7035 u64 64) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4634 u109 109) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u32 Z1556 32),(R Z5476 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6256,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3331,(R Z7196 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z859,Z4967,Z859,Z859⟩,⟨Z1799,Z5675,Z1799,Z1799⟩,⟨Z2601,Z6646,Z2601,Z2601⟩,⟨Z3684,(R (R Z7400 u28 28) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4084,(R (R Z7694 u28 28) u111 111),(R u65 Z202 65)⟩,⟨Z1151,Z5225,Z1151,Z1151⟩,⟨(R Z2029 u111 111),(R Z5788 u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),Z6905,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z456,(R Z4498 u120 120),Z456,Z456⟩,⟨Z1353,(R Z5371 u126 126),Z1353,Z1353⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R (R Z7071 u28 28) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4680 u120 120),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1593,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1593,Z1593⟩,⟨Z2404,(R Z6312 u80 80),Z2404,Z2404⟩,⟨Z3390,(R Z7254 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z940,(R Z5000 u126 126),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5699 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨Z3735,(R (R Z7439 u28 28) u80 80),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R Z7445 u80 80),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),Z5007,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5707 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6738,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z4094,(R (R Z7702 u28 28) u111 111),(R u65 Z213 65)⟩,⟨Z1158,(R Z5233 u126 126),Z1158,Z1158⟩,⟨Z2040,(R (R Z5793 u109 109) u124 124),Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R Z6914 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4514,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1366 u28 28),(R Z5382 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2223,(R Z5986 u28 28),Z2223,Z2223⟩,⟨(R u57 Z3012 57),(R Z7080 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5528 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2409,(R Z6326 u80 80),Z2409,Z2409⟩,⟨Z3462,(R Z7280 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R (R Z7476 u80 80) u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z5027 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6781 u80 80),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z306,Z4230,(R Z7747 u64 64),Z306⟩,⟨(R u32 Z1191 32),(R Z5273 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2082 u120 120),(R Z5817 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2885 u64 64),(R Z6940 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4566,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1475,(R Z5417 u126 126),Z1475,Z1475⟩,⟨Z2252,(R Z6092 u111 111),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7135,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z724,Z4921,Z724,Z724⟩,⟨(R u65 Z1692 65),(R Z5559 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2455 46),(R Z6446 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3574,(R (R Z7306 u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3864,(R Z7566 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5048 u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,⟨(R u117 Z2737 117),(R Z6831 u28 28),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4322 u91 91),(R Z7807 u64 64),(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),(R Z5294 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,(R (R Z5834 u109 109) u120 120),Z2145,Z2145⟩,⟨(R u121 Z2935 121),Z6999,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z615,(R Z4606 u120 120),Z615,Z615⟩,⟨Z1507,(R (R Z5461 u91 91) u124 124),Z1507,Z1507⟩,⟨(R Z2292 u124 124),Z6170,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3261 u111 111),Z7182,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4950 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1760,(R Z5655 u109 109),Z1760,Z1760⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,(R Z7361 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3919,(R (R Z7642 u28 28) u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1123 86),(R Z5210 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2007,(R Z5775 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R (R Z5325 u91 91) u126 126),Z1328,Z1328⟩,⟨(R Z2187 u110 110),(R Z5859 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4644 u109 109) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1561 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2360 46),Z6276,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3352,(R Z7226 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z891 86),(R Z4975 u120 120),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1813,(R Z5682 u109 109),Z1813,Z1813⟩,⟨Z2609,(R Z6672 u64 64),Z2609,Z2609⟩,⟨Z3692,(R (R Z7422 u64 64) u80 80),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7451 u80 80),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5011,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z5715 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z6745 u111 111),Z2671,Z2671⟩⟩,⟨⟨Z225,(R Z4108 u120 120),(R (R Z7711 u28 28) u64 64),Z225⟩,⟨Z1165,(R Z5256 u126 126),Z1165,Z1165⟩,⟨Z2056,(R Z5800 u126 126),Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z6920,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z4524 u109 109),Z493,Z493⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5392 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z7108,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z712,(R Z4702 u126 126),Z712,Z712⟩,⟨(R u32 Z1608 32),(R Z5539 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2413,(R Z6342 u80 80),Z2413,Z2413⟩,⟨Z3491,(R (R Z7291 u64 64) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R (R Z7482 u64 64) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z5032 u109 109) u120 120),Z1023,Z1023⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R Z6785 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z322,(R Z4245 u126 126),(R Z7762 u64 64),Z322⟩,⟨(R (R Z1233 u96 96) u120 120),Z5278,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5821 u109 109) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6964,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4575 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5425 u91 91),Z1485,Z1485⟩,⟨Z2267,(R Z6110 u80 80),Z2267,Z2267⟩,⟨(R Z3232 u64 64),Z7161,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z731,Z4928,Z731,Z731⟩,⟨Z1706,(R (R Z5563 u109 109) u124 124),Z1706,Z1706⟩,⟨Z2461,Z6486,Z2461,Z2461⟩,⟨Z3589,Z7334,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,(R Z7586 u28 28),(R u4 Z144 4)⟩,⟨(R u86 Z1108 86),(R Z5055 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1974 u110 110),(R Z5761 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2741 117),(R (R Z6838 u28 28) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4354 u91 91) u120 120),(R Z7822 u64 64),(R u4 Z352 4)⟩,⟨(R Z1310 u28 28),(R Z5299 u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u46 Z2154 46),Z5838,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2939 121),Z7009,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4613 u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5468 u91 91),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2321,Z6214,Z2321,Z2321⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z7187 u64 64),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4956 u91 91),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1765,(R Z5660 u124 124),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6592 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,(R Z7385 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3958 u120 120),(R Z7672 u64 64),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),(R (R Z5214 u91 91) u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2016,(R Z5780 u124 124),Z2016,Z2016⟩,⟨(R u53 Z2761 53),(R Z6890 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z5334,Z1335,Z1335⟩,⟨Z2191,(R (R Z5864 u120 120) u126 126),Z2191,Z2191⟩,⟨(R u57 Z2956 57),Z7056,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4654,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1566,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1566,Z1566⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6290 u64 64),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3372,(R Z7238 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z901 86),Z4991,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1817,(R Z5686 u109 109),Z1817,Z1817⟩,⟨Z2623,(R (R Z6706 u64 64) u111 111),Z2623,Z2623⟩,⟨Z3721,(R Z7428 u80 80),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R Z7459 u80 80),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5018 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5720,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6754,Z2677,Z2677⟩⟩,⟨⟨(R u86 Z270 86),(R Z4116 u126 126),(R (R Z7722 u28 28) u64 64),(R u86 Z270 86)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨Z2065,(R Z5804 u124 124),Z2065,Z2065⟩,⟨(R u117 Z2848 117),(R Z6929 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z523,(R Z4538 u120 120),Z523,Z523⟩,⟨Z1447,(R Z5396 u109 109),Z1447,Z1447⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7119 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z716,(R (R Z4715 u120 120) u126 126),Z716,Z716⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5545,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2417,Z6362,Z2417,Z2417⟩,⟨Z3505,(R Z7297 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3840,(R Z7501 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5036,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u46 Z1939 46),(R Z5741 u126 126),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2726 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,(R Z4282 u109 109),Z7789,Z330⟩,⟨(R u57 Z1244 57),(R Z5283 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z5825 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),(R Z6979 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4586,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R (R Z5446 u91 91) u109 109),Z1497,Z1497⟩,⟨Z2272,Z6130,Z2272,Z2272⟩,⟨Z3237,(R Z7172 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z748,(R Z4934 u124 124),Z748,Z748⟩,⟨Z1735,(R Z5568 u120 120),Z1735,Z1735⟩,⟨(R u46 Z2469 46),(R Z6502 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3595,(R Z7344 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R Z7632 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1115 86),Z5197,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1982,(R (R Z5765 u109 109) u124 124),Z1982,Z1982⟩,⟨(R u117 Z2745 117),(R Z6845 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R Z7836 u64 64),(R u68 Z367 68)⟩,⟨Z1315,(R Z5304 u124 124),Z1315,Z1315⟩,⟨Z2176,(R (R Z5848 u120 120) u126 126),Z2176,Z2176⟩,⟨(R u121 Z2943 121),Z7025,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4626 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1553,(R Z5472 u91 91),Z1553,Z1553⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z6236 u80 80),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3319,(R Z7193 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4963 u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5668 u120 120),Z1789,Z1789⟩,⟨Z2581,Z6630,Z2581,Z2581⟩,⟨Z3647,(R Z7395 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z175,Z4078,(R Z7689 u28 28),Z175⟩,⟨Z1135,(R (R Z5218 u91 91) u120 120),Z1135,Z1135⟩,⟨Z2026,(R Z5785 u120 120),Z2026,Z2026⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z5359 u120 120),Z1339,Z1339⟩,⟨Z2198,(R (R (R Z5869 u120 120) u124 124) u126 126),Z2198,Z2198⟩,⟨(R (R Z2998 u124 124) u126 126),Z7066,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4666 u126 126),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1570,(R (R Z5497 u91 91) u126 126),Z1570,Z1570⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z6302 u80 80),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3384,(R Z7243 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z917,Z4996,Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5695 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3729,(R (R Z7434 u28 28) u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R (R Z7467 u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5022,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5724,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,Z6769,Z2683,Z2683⟩⟩,⟨⟨Z301,Z4206,(R (R Z7732 u28 28) u64 64),Z301⟩,⟨Z1181,(R Z5266 u126 126),Z1181,Z1181⟩,⟨Z2078,(R Z5809 u126 126),Z2078,Z2078⟩,⟨(R Z2880 u64 64),(R (R Z6935 u28 28) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z541,Z4550,Z541,Z541⟩,⟨Z1471,(R Z5406 u126 126),Z1471,Z1471⟩,⟨Z2243,(R Z6044 u80 80),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7126 u28 28),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z720,(R (R Z4723 u124 124) u126 126),Z720,Z720⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5551 u109 109),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2421,Z6402,Z2421,Z2421⟩,⟨Z3564,(R Z7301 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3859,Z7525,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5044 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R Z5752 u126 126),Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4302 u124 124),Z7801,(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z5288 u109 109) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R (R Z5829 u109 109) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2931 121),(R (R Z6989 u28 28) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z599,Z4596,Z599,Z599⟩,⟨(R u32 Z1501 32),(R Z5454 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2281,Z6150,Z2281,Z2281⟩,⟨Z3255,Z7178,Z3255,Z3255⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4941,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1746,(R Z5579 u126 126),Z1746,Z1746⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R Z6529 u28 28) u64 64),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3615,Z7353,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R Z7637 u28 28),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),Z5203,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1998,Z5769,Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z6863,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4406 u120 120),(R (R Z7847 u64 64) u111 111),(R Z384 u80 80)⟩,⟨Z1320,(R Z5311 u124 124),Z1320,Z1320⟩,⟨(R Z2183 u110 110),(R Z5854 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7036 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4635 u109 109) u120 120),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u32 Z1557 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2356 46),Z6260,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3337,(R (R Z7199 u80 80) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z864,Z4969,Z864,Z864⟩,⟨Z1802,(R Z5676 u120 120),Z1802,Z1802⟩,⟨Z2602,(R Z6650 u64 64),Z2602,Z2602⟩,⟨Z3686,(R Z7405 u80 80),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4086,(R Z7695 u28 28),(R u65 Z206 65)⟩,⟨Z1153,(R Z5227 u109 109),Z1153,Z1153⟩,⟨Z2030,(R Z5789 u109 109),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z6906 u28 28),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4502 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R u57 Z3002 57),(R Z7072 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4682 u124 124),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1594,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1594,Z1594⟩,⟨Z2405,(R Z6314 u80 80),Z2405,Z2405⟩,⟨Z3422,(R Z7256 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z956,Z5003,Z956,Z956⟩,⟨(R u4 Z1834 4),(R Z5700 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6732,Z2660,Z2660⟩,⟨Z3737,(R (R (R Z7441 u28 28) u80 80) u111 111),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,(R Z7446 u80 80),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z5008 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5709 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6739,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z4100,(R Z7703 u28 28),(R u65 Z214 65)⟩,⟨Z1160,(R Z5250 u109 109),Z1160,Z1160⟩,⟨Z2044,(R (R Z5794 u109 109) u126 126),Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z6915,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z488 u78 78),Z4518,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1367,Z5385,Z1367,Z1367⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R (R Z7081 u64 64) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z709,(R Z4694 u120 120),Z709,Z709⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5529 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2410,(R Z6330 u80 80),Z2410,Z2410⟩,⟨Z3467,(R Z7282 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7477 u80 80),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5028,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R (R Z5729 u109 109) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2716 u124 124),(R (R Z6782 u28 28) u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z316,Z4234,(R Z7753 u64 64),Z316⟩,⟨(R u32 Z1202 32),(R Z5274 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),(R Z5818 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),(R (R Z6943 u80 80) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4570,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,(R Z5421 u91 91),Z1476,Z1476⟩,⟨Z2254,Z6094,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z725,Z4925,Z725,Z725⟩,⟨(R u65 Z1698 65),(R Z5560 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2456 46),(R Z6449 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3575,(R Z7331 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R Z7567 u28 28),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1104 86),(R Z5049 u126 126),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1971 u110 110),(R Z5757 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2738 117),(R Z6833 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4330 u91 91),(R (R Z7816 u64 64) u111 111),(R u4 Z346 4)⟩,⟨Z1288,(R Z5296 u126 126),Z1288,Z1288⟩,⟨(R u46 Z2147 46),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2936 121),(R Z7000 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z637,(R Z4608 u120 120),Z637,Z637⟩,⟨(R u14 Z1510 14),(R (R Z5462 u91 91) u126 126),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2293 u124 124),(R Z6174 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3263 u111 111),Z7183,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u32 Z768 32),Z4951,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1761,Z5656,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6560 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3633,(R Z7367 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3930,(R Z7651 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),(R Z5211 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2009,(R Z5776 u124 124),Z2009,Z2009⟩,⟨(R u53 Z2755 53),(R Z6883 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4470,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,Z5328,Z1329,Z1329⟩,⟨(R Z2188 u110 110),(R (R Z5860 u124 124) u126 126),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4646 u109 109),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1562 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z6282 u111 111),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3353,(R Z7227 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z895 86),(R Z4976 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1814,(R (R Z5683 u109 109) u120 120),Z1814,Z1814⟩,⟨Z2610,(R Z6678 u111 111),Z2610,Z2610⟩,⟨Z3696,(R (R Z7423 u28 28) u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R (R Z7452 u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5013 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5717 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z6746,Z2672,Z2672⟩⟩,⟨⟨(R Z251 u22 22),(R Z4110 u124 124),(R Z7713 u28 28),(R Z251 u22 22)⟩,⟨Z1167,Z5258,Z1167,Z1167⟩,⟨Z2058,Z5801,Z2058,Z2058⟩,⟨(R u117 Z2845 117),(R Z6921 u28 28),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5393 u109 109) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2236 u111 111),(R Z6020 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3037 121),Z7116,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z713,(R Z4704 u126 126),Z713,Z713⟩,⟨(R u32 Z1609 32),(R Z5540 u126 126),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2414,(R (R Z6346 u64 64) u80 80),Z2414,Z2414⟩,⟨Z3495,(R Z7292 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R (R Z7486 u80 80) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5033 u109 109) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1926 46),(R Z5734 u120 120),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2722 53),(R Z6787 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z327,(R Z4246 u126 126),(R (R Z7767 u64 64) u111 111),Z327⟩,⟨Z1235,Z5280,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z5822 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R Z6970 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4578 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1487,(R (R Z5428 u91 91) u124 124),Z1487,Z1487⟩,⟨Z2268,Z6114,Z2268,Z2268⟩,⟨(R Z3233 u64 64),(R Z7162 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z742,(R Z4929 u109 109),Z742,Z742⟩,⟨Z1712,(R (R Z5564 u109 109) u126 126),Z1712,Z1712⟩,⟨Z2463,(R Z6490 u64 64),Z2463,Z2463⟩,⟨Z3591,Z7341,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,(R (R Z7587 u28 28) u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1110 86),(R Z5056 u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1975 u110 110),(R Z5762 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2742 117),Z6839,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4358 u91 91) u124 124),(R Z7826 u64 64),(R u4 Z353 4)⟩,⟨(R Z1311 u28 28),(R Z5300 u124 124),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2164,(R Z5839 u120 120),Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z7010,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4618,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u14 Z1519 14),(R (R Z5469 u91 91) u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2349 46),(R Z6222 u111 111),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7190 u80 80),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4957 u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1782,(R Z5661 u126 126),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7386,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4062 u91 91),(R Z7677 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),(R Z5215 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2022,(R Z5781 u126 126),Z2022,Z2022⟩,⟨(R u117 Z2785 117),Z6891,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4480,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z5336 u120 120),Z1336,Z1336⟩,⟨Z2193,(R Z5865 u120 120),Z2193,Z2193⟩,⟨(R u121 Z2980 121),(R Z7057 u28 28),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4657 u120 120),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1567,(R (R Z5487 u91 91) u109 109),Z1567,Z1567⟩,⟨(R u46 Z2365 46),(R Z6292 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3373,(R Z7239 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z903 86),Z4993,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1818,(R Z5691 u126 126),Z1818,Z1818⟩,⟨Z2634,(R (R Z6708 u64 64) u111 111),Z2634,Z2634⟩,⟨Z3722,(R (R Z7431 u80 80) u111 111),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R (R Z7460 u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5019 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5721 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6759,Z2678,Z2678⟩⟩,⟨⟨(R Z276 u78 78),Z4190,(R (R Z7724 u28 28) u111 111),(R Z276 u78 78)⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨Z2067,(R Z5805 u126 126),Z2067,Z2067⟩,⟨Z2871,Z6930,Z2871,Z2871⟩⟩,⟨⟨Z526,(R Z4542 u124 124),Z526,Z526⟩,⟨Z1464,(R Z5401 u126 126),Z1464,Z1464⟩,⟨(R Z2240 u111 111),Z6034,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7120 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z717,(R Z4718 u120 120),Z717,Z717⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5547 u120 120),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2418,Z6378,Z2418,Z2418⟩,⟨Z3539,(R Z7298 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R Z7516 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5040 u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u46 Z1942 46),(R Z5745 u126 126),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2728 53),Z6798,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z332,Z4286,(R (R Z7795 u64 64) u111 111),Z332⟩,⟨(R u57 Z1248 57),(R Z5285 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5826 u109 109) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4587,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5449 u91 91),Z1498,Z1498⟩,⟨Z2273,Z6138,Z2273,Z2273⟩,⟨Z3242,(R Z7173 u80 80),Z3242,Z3242⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4935 u126 126),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1738,(R Z5570 u126 126),Z1738,Z1738⟩,⟨Z2472,(R Z6506 u28 28),Z2472,Z2472⟩,⟨Z3596,(R (R Z7350 u28 28) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R Z7633 u28 28),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),Z5199,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1984,(R (R Z5766 u109 109) u126 126),Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6846,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4382,(R Z7840 u111 111),(R u68 Z372 68)⟩,⟨Z1316,(R Z5305 u126 126),Z1316,Z1316⟩,⟨Z2177,(R Z5849 u120 120),Z2177,Z2177⟩,⟨(R u121 Z2944 121),(R Z7026 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4627 u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1554 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2353 46),(R Z6250 u28 28),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3325,(R Z7194 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4964 u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5670 u126 126),Z1790,Z1790⟩,⟨Z2582,Z6634,Z2582,Z2582⟩,⟨Z3651,(R (R Z7396 u64 64) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4080,(R Z7691 u28 28),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z5220 u91 91) u126 126),Z1137,Z1137⟩,⟨(R Z2027 u111 111),(R (R Z5786 u124 124) u126 126),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2807 53),Z6901,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨Z1340,(R Z5361 u126 126),Z1340,Z1340⟩,⟨Z2202,(R (R Z5871 u120 120) u126 126),Z2202,Z2202⟩,⟨Z2999,(R Z7067 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z669 14),Z4676,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1571,(R (R Z5500 u91 91) u124 124),Z1571,Z1571⟩,⟨Z2402,(R (R Z6306 u28 28) u80 80),Z2402,Z2402⟩,⟨Z3385,(R (R Z7245 u28 28) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z935,Z4997,Z935,Z935⟩,⟨(R u4 Z1828 4),(R Z5696 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,(R Z6716 u80 80),Z2647,Z2647⟩,⟨Z3732,(R (R Z7435 u28 28) u80 80),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3806,(R Z7468 u80 80),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5024,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5725 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2684,(R Z6776 u111 111),Z2684,Z2684⟩⟩,⟨⟨Z302,Z4210,(R Z7740 u64 64),Z302⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨(R Z2079 u120 120),(R (R Z5812 u120 120) u126 126),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2881 u64 64),(R Z6936 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4554,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R Z5410 u126 126),Z1472,Z1472⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7127 u28 28) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z721,(R Z4726 u124 124),Z721,Z721⟩,⟨Z1659,(R Z5555 u120 120),Z1659,Z1659⟩,⟨Z2425,Z6426,Z2425,Z2425⟩,⟨Z3566,(R Z7302 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,Z7529,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5045 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,(R Z5753 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2734 53),(R Z6828 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4306 u126 126),(R Z7802 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5289 u109 109) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2137 46),(R (R Z5830 u109 109) u126 126),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2932 121),(R (R Z6991 u28 28) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4598,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5455 u91 91),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z2289 u124 124),(R Z6158 u111 111),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3258 u111 111),Z7179,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z757 u111 111),Z4946,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1749,(R (R Z5582 u120 120) u126 126),Z1749,Z1749⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R Z6530 u28 28) u64 64),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3616,Z7354,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R Z7638 u28 28),(R u68 Z164 68)⟩,⟨(R u86 Z1120 86),(R Z5205 u124 124),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2002,(R Z5772 u126 126),Z2002,Z2002⟩,⟨(R u117 Z2751 117),(R Z6871 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,(R Z4408 u120 120),(R Z7848 u64 64),Z387⟩,⟨Z1322,(R Z5312 u126 126),Z1322,Z1322⟩,⟨(R Z2184 u110 110),(R Z5855 u126 126),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2948 57),Z7037,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4637 u109 109) u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1558 32),(R (R Z5478 u91 91) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6262,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3339,(R Z7200 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z885 u22 22),(R Z4971 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1803,(R Z5678 u126 126),Z1803,Z1803⟩,⟨Z2606,Z6654,Z2606,Z2606⟩,⟨Z3689,(R Z7409 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4088,(R (R Z7696 u28 28) u64 64),(R u65 Z207 65)⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z2033,(R Z5790 u109 109),Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z6907,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z470,(R Z4504 u124 124),Z470,Z470⟩,⟨(R Z1363 u28 28),(R Z5374 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,(R Z5970 u80 80),Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R Z7073 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z705,(R Z4684 u124 124),Z705,Z705⟩,⟨Z1595,(R (R Z5508 u91 91) u126 126),Z1595,Z1595⟩,⟨Z2406,(R Z6316 u80 80),Z2406,Z2406⟩,⟨Z3425,(R Z7262 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z964 u91 91),(R Z5004 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5702 u120 120) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R Z6733 u80 80),Z2661,Z2661⟩,⟨Z3738,(R (R Z7442 u28 28) u80 80),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29398 ok29398)
