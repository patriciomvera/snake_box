import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33339 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10604306462) (lf 7231871362397781671968) (lf 90117)) (node (lf 3959791659) (lf 918821190637289502) (lf 3959791659) (lf 3959791659)) (node (lf 100949364581849158054887438) (lf 1008908577555464250) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 11476770955) (lf 1135019265209892940) (lf 120957419634726) (lf 11476770955)) (node (lf 1369121227842879504) (lf 8043618180232095678508) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 1135026961187029070) (lf 1761367) (lf 1761367)) (node (lf 2072801) (lf 101164599672846) (lf 2072801) (lf 2072801))) (node (node (lf 46732801187861) (lf 1135001672419213340) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 8043735274921919152174) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053766861) (lf 124809469067276) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178809) (lf 6789194534027151147028) (lf 3178809) (lf 3178809))) (node (node (lf 88521357582479) (lf 126458467663900) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342723) (lf 9298167918430513791028) (lf 112713432342723) (lf 112713432342723)) (node (lf 909387) (lf 972865487086747680) (lf 909387) (lf 909387)) (node (lf 3391859) (lf 120956345892886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 846764695037116448) (lf 1138823)) (node (lf 33538393350181) (lf 8043735266125826129950) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329734800) (lf 119859250413626) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443416757) (lf 14765096972) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828891447050372) (lf 981902375571374166) (lf 122057602351152) (lf 918828891447050372)) (node (lf 12550824083) (lf 116559775957036) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 8265123246295321624660) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 990888684574605326) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 112155286749212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570810909) (lf 139649654702126) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 1022405086275698708) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195205) (lf 999902481301864468) (lf 3195205) (lf 3195205))) (node (node (lf 87046200935750735069642768) (lf 6862963501421172195358) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466154191170060422) (lf 112155421147190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 1022431475763118118) (lf 2056395) (lf 2056395)) (node (lf 3506557) (lf 14765260832) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1220741) (lf 954862085975212084) (lf 122060555943968) (lf 1220741)) (node (lf 130304007577741) (lf 9371927861033094037534) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 126457528041548) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 7969786150348663422988) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 16912523388) (lf 999913478834225208) (lf 1187857)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 1035951073959608406) (lf 6510288921) (lf 6510288921)) (node (lf 3490077) (lf 122060555796494) (lf 3490077) (lf 3490077))) (node (node (lf 2214797333) (lf 12482723868) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 918833285265195060) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321437) (lf 124809334931478) (lf 15101321437) (lf 15101321437)) (node (lf 3391829) (lf 14899396630) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 9297942726354516951070) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 1008922871206674486) (lf 13758980235) (lf 13758980235)) (node (lf 909391) (lf 124809469427768) (lf 909391) (lf 909391)) (node (lf 3624108037) (lf 14899609648) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 1253511) (lf 139647037456438) (lf 999906880422182948) (lf 1253511)) (node (lf 34637770743823) (lf 7822230229749414133804) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510599237829) (lf 138552156323916) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980484317) (lf 990906276626694156) (lf 16980484317) (lf 16980484317))) (node (node (lf 11879456909) (lf 963857187447488540) (lf 122059749982270) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 11677384750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 190223699632202) (lf 9372081016405773746266) (lf 190223699632202) (lf 190223699632202)) (node (lf 3457325) (lf 6051252713483388846100) (lf 3457325) (lf 3457325))) (node (node (lf 7969822190145161576596) (lf 138546787237916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450145) (lf 8265096207105371308084) (lf 1450145) (lf 1450145)) (node (lf 811075) (lf 15235481688) (lf 811075) (lf 811075)) (node (lf 3375457) (lf 999890386807996438) (lf 3375457) (lf 3375457))) (node (node (lf 127005338443943) (lf 963857187447685150) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 1144037459110920246) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 120960775381080) (lf 958515) (lf 958515)) (node (lf 783713199668314119) (lf 14899789894) (lf 783713199668314119) (lf 783713199668314119))))) (node (node (node (node (lf 155655) (lf 1144001175697211422) (lf 792721499508572192) (lf 155655)) (node (lf 11745468587) (lf 1035940075085070366) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 7896161328929044070458) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 6493929530858903093260) (lf 1859763) (lf 1859763))) (node (node (lf 909820592747806859) (lf 1089614) (lf 990910676418101286) (lf 909820592747806859)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 103367511405016791359471638) (lf 1135030259721961550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 118756785979406) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840616371656237060) (lf 1135002771930857500) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 137451571470506) (lf 9371900848231422787630) (lf 137451571470506) (lf 137451571470506)) (node (lf 1135030266232520916) (lf 1022405085873045518) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3359035) (lf 7674638249566820237332) (lf 3359035) (lf 3359035))) (node (node (lf 87971601760398) (lf 126458870366236) (lf 87971601760398) (lf 87971601760398)) (node (lf 7822338331541218279556) (lf 139650057355316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 614443) (lf 124809335013408) (lf 614443) (lf 614443)) (node (lf 3375481) (lf 990906277297782806) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204363) (lf 95666437537838) (lf 999902482107170848) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 9298113863140357341214) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 1035951072080560186) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 720652910354235404) (lf 974935) (lf 974935))) (node (node (lf 43432789794827) (lf 1135024762902249558) (lf 999917876343930928) (lf 43432789794827)) (node (lf 33538930286613) (lf 8265105209906579554348) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 9371954912317672259668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 846754799432466446) (lf 3195157) (lf 3195157))) (node (node (lf 118208171548823) (lf 119852807667740) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 918833285130797108) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479582) (lf 846758100450377748) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211591) (lf 990906277163565076) (lf 3211591) (lf 3211591))) (node (node (lf 10805829777) (lf 94568603549726) (lf 10805829777) (lf 10805829777)) (node (lf 14027399367) (lf 1135019264605519926) (lf 14027399367) (lf 14027399367)) (node (lf 1024109) (lf 1022425978875985968) (lf 1024109) (lf 1024109)) (node (lf 3408255) (lf 14899511332) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 102263507337270) (lf 7969786163542802956324) (lf 188423)) (node (lf 130304812884109) (lf 15436333086) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 9371900864724097204300) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072827) (lf 7231952416195958210572) (lf 2072827) (lf 2072827))) (node (node (lf 5435957263) (lf 17046683655) (lf 972880879511126076) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 6862999539014284247086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 138552827412566) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211553) (lf 7969669061156398088212) (lf 3211553) (lf 3211553))) (node (node (lf 5972959257) (lf 963882476215304220) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672799) (lf 1035940076561465396) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321425) (lf 15235055652) (lf 15101321425) (lf 15101321425)) (node (lf 3408215) (lf 7674566193072293806102) (lf 3408215) (lf 3408215))) (node (node (lf 1315079681447600132) (lf 7527082316872943042590) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 981902372551442486) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 124807723647038) (lf 7449731119) (lf 7449731119)) (node (lf 116557158711324) (lf 14765457464) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1253509) (lf 963872583899070522) (lf 990910676283883556) (lf 1253509)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307415701) (lf 963886874261880910) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 6493920524759159963662) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 126454440640540) (lf 999913479639531588) (lf 14027202705)) (node (lf 3825655861) (lf 8043618181331607306286) (lf 3825655861) (lf 3825655861)) (node (lf 122610379350219) (lf 1135033564967960672) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178801) (lf 720657308400746516) (lf 3178801) (lf 3178801))) (node (node (lf 33537050976269) (lf 14227767324) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 8265105214304626065460) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1859806) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 7674638250666331865110) (lf 3490145) (lf 3490145))) (node (node (lf 1035920284480454790) (lf 126454440837150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 138553901154358) (lf 130306960629957) (lf 130306960629957)) (node (lf 811091) (lf 122060287205464) (lf 811091) (lf 811091)) (node (lf 86865042718725) (lf 14765719640) (lf 86865042718725) (lf 86865042718725))))) (node (node (node (node (lf 286731) (lf 810742499852582956) (lf 990888685782564896) (lf 286731)) (node (lf 11745452195) (lf 963857187447881758) (lf 11745452195) (lf 11745452195)) (node (lf 6510223437) (lf 9298113878533520130106) (lf 6510223437) (lf 6510223437)) (node (lf 1024117) (lf 87970325725196) (lf 1024117) (lf 1024117))) (node (node (lf 42334217805837) (lf 138547525812302) (lf 7674674293757002055728) (lf 42334217805837)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 17046683726) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178761) (lf 7674566188674247294990) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 918833285130780700) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064504365) (lf 1035947772740321326) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 1022418280012775438) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506491) (lf 7231952420594004721684) (lf 3506491) (lf 3506491))) (node (node (lf 999887088878010510) (lf 16912449564) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630279) (lf 102259816349750) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707)) (node (lf 3539321) (lf 122060555862038) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 837765192095219719) (lf 990899680899006496) (lf 1597587)) (node (lf 97318390292621) (lf 117658348077086) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 138550948364346) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575))) (node (node (lf 96216999387275) (lf 14630838362) (lf 990895284463042616) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 8265123224305089069100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1135033564162654292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 972855590743687182) (lf 3162391) (lf 3162391))) (node (node (lf 963853893275631750) (lf 138546787041308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091061) (lf 12080037940) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 1022431474555158548) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375437) (lf 87970996813846) (lf 3375437) (lf 3375437))) (node (node (lf 2617548835) (lf 783713200205316126) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 119852807864374) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 138003474677808) (lf 8389500973) (lf 8389500973)) (node (lf 3539327) (lf 14765309990) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 9060335670) (lf 990893084097576996) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1144040759793532958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623764) (lf 9298122895628379537484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072701) (lf 7674692288364302270476) (lf 2072701) (lf 2072701))) (node (node (lf 3288604689) (lf 1144052852877934716) (lf 990906279847919676) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 9297969756748374245422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8265118743802991411352) (lf 1035951074228043866) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3195173) (lf 96766955749396) (lf 3195173) (lf 3195173))) (node (node (lf 12416393367) (lf 1135019264605519900) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 963869282075787316) (lf 12685090977) (lf 12685090977)) (node (lf 15101305041) (lf 15235219512) (lf 15101305041) (lf 15101305041)) (node (lf 3277145) (lf 6789140491931134230550) (lf 3277145) (lf 3277145))) (node (node (lf 6641602578041397330052) (lf 98966650126366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124496039062568972) (lf 1135024762163740726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139654017630382) (lf 15235514430) (lf 139654017630382) (lf 139654017630382)) (node (lf 229383) (lf 118759872987196) (lf 229383) (lf 229383)))) (node (node (node (lf 1384593) (lf 12482723847) (lf 6936804525309719674918) (lf 1384593)) (node (lf 792729753094504590) (lf 94563234922540) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134705007206549) (lf 1135023662652096590) (lf 134705007206549) (lf 134705007206549)) (node (lf 1720444884832075838) (lf 5903633721598635327502) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013707411) (lf 94561624227868) (lf 122060556255302) (lf 12013707411)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051466) (lf 139654889193596) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3309873) (lf 990879888884105236) (lf 3309873) (lf 3309873))) (node (node (lf 1279055281468375052) (lf 981902372551442460) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14161600707) (lf 9371909858729212428340) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 1022413883174158368) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539307) (lf 990893083158052886) (lf 3539307) (lf 3539307))) (node (node (lf 11879653543) (lf 837756397344473118) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 8043699252721969889338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669)) (node (lf 86870478929950) (lf 6493992592248802672672) (lf 86870478929950) (lf 86870478929950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857687928700972) (lf 7674674284960909033504) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 126454441033758) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 117660227125306) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 103363488743436) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835723) (lf 1008922871206674439) (lf 990895283926171696) (lf 112711552835723)) (node (lf 12550840499) (lf 1008900880974069804) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 117661971955796) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 990883187016384526) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 12080021532) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1035951071275253806) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 124809334865934) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 846758097967349780) (lf 3277119) (lf 3277119))) (node (node (lf 53328528793617) (lf 1144052852273938460) (lf 53328528793617) (lf 53328528793617)) (node (lf 127008023060679) (lf 1008908577555300406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 124809335046180) (lf 1958091) (lf 1958091)) (node (lf 3391869) (lf 103364830920736) (lf 3391869) (lf 3391869)))) (node (node (node (lf 172037) (lf 11678031918) (lf 990906277968871456) (lf 172037)) (node (lf 97318390243469) (lf 8265123216608507674654) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 963882476215320652) (lf 14295916691) (lf 14295916691)) (node (lf 7986683961) (lf 999889286625263628) (lf 7986683961) (lf 7986683961))) (node (node (lf 711647915559436422) (lf 1135030260326170720) (lf 122058139222072) (lf 711647915559436422)) (node (lf 103915996995749) (lf 123156845821996) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288983) (lf 119861129461846) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 990900779202691086) (lf 3293463) (lf 3293463))) (node (node (lf 1677910037) (lf 954865381221548060) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 8043618184630142189620) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 1022405086409916438) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408207) (lf 10066837526) (lf 3408207) (lf 3408207))) (node (node (lf 11476983971) (lf 7822203200455068467230) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 138546787237942) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 1022431476971077688) (lf 15906480301) (lf 15906480301)) (node (lf 95666437472284) (lf 11811668016) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 204807) (lf 123154228576310) (lf 990895283120865316) (lf 204807)) (node (lf 26941189349391) (lf 9371729710346070769708) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 123158993305676) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436586065690684) (lf 936825693676224524) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805715087) (lf 837756396002066460) (lf 122060556173372) (lf 10805715087)) (node (lf 34638441930775) (lf 95662746550318) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627771322520) (lf 138553095848026) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162407) (lf 114359142055956) (lf 3162407) (lf 3162407))) (node (node (lf 14563877013) (lf 119852807864348) (lf 14563877013) (lf 14563877013)) (node (lf 1548449) (lf 126455917428788) (lf 1548449) (lf 1548449)) (node (lf 123709622460577) (lf 1859646) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473755) (lf 6936723451720333836310) (lf 3473755) (lf 3473755))) (node (node (lf 810742502202318980) (lf 837756396002263070) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849541) (lf 1144034160575987766) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385143260282928) (lf 972891875365814352) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 139646432673799) (lf 14496235582) (lf 139646432673799) (lf 139646432673799)))) (node (node (node (lf 1646761) (lf 1144016568994218042) (lf 7674692302657953431590) (lf 1646761)) (node (lf 1071953480082833550) (lf 1144008871808253996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002018649834406036) (lf 14362001486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718431) (lf 999881590177972238) (lf 17114718431) (lf 17114718431))) (node (node (lf 945853788350218387) (lf 963864884028997660) (lf 122060556402776) (lf 945853788350218387)) (node (lf 94905178124558541550665770) (lf 1008901980485697582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 1022407284762116108) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522869) (lf 7231862348601457147924) (lf 3522869) (lf 3522869))) (node (node (lf 34636831121423) (lf 1135024762163740700) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953868503918561476612) (lf 9298140896832749518900) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 893027) (lf 124805307678752) (lf 893027) (lf 893027)) (node (lf 3457393) (lf 7969840199041750106134) (lf 3457393) (lf 3457393))) (node (node (lf 12416589993) (lf 8264979101420431556638) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219)) (node (lf 981871586225405959) (lf 7674584212968361459744) (lf 981871586225405959) (lf 981871586225405959)))))) (node (node (node (node (node (lf 155653) (lf 126454441500702) (lf 990883188224344096) (lf 155653)) (node (lf 3959808043) (lf 7896125284738862252062) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 12482887738) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 1135019265344110668) (lf 122056931262502) (lf 13624254603)) (node (lf 11879702701) (lf 8264979109117012951084) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1144034160575987790) (lf 48934106488855) (lf 48934106488855)) (node (lf 17047716064) (lf 103363622961166) (lf 17047716064) (lf 17047716064))) (node (node (lf 83417800140907063963435012) (lf 1144008871808172060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648939) (lf 8265096203806836424750) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890928845) (lf 138003608600588) (lf 123709890928845) (lf 123709890928845)) (node (lf 3211577) (lf 6936768486617095995412) (lf 3211577) (lf 3211577))) (node (node (lf 122606352326807) (lf 1135026961187029020) (lf 122606352326807) (lf 122606352326807)) (node (lf 117111478853827) (lf 9371954894725486215220) (lf 117111478853827) (lf 117111478853827)) (node (lf 909355) (lf 1022435873407041568) (lf 909355) (lf 909355)) (node (lf 3424627) (lf 7969876227838769135638) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204359) (lf 1135001673158066220) (lf 7231970441589584003104) (lf 1204359)) (node (lf 26941055082509) (lf 8265096195010743402526) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329702032) (lf 9298140900131284402234) (lf 123159329702032) (lf 123159329702032)) (node (lf 138554908508340) (lf 14899314700) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 918828891648401540) (lf 14362386518) (lf 990906279042613296) (lf 918828891648401540)) (node (lf 837768498751226002) (lf 9298113870836938735660) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 119860995244116) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 999895883829346318) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546404981246148614) (lf 5234933788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570745373) (lf 1135033561612517422) (lf 68723570745373) (lf 68723570745373)) (node (lf 1144037465621479638) (lf 1022407285298987028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227973) (lf 936830091722735636) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884619280) (lf 774706002561171486) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575462789254) (lf 981896874993221686) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 124809335062566) (lf 2056363) (lf 2056363)) (node (lf 3539325) (lf 14899478560) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1351813) (lf 12080685108) (lf 6789194542823244169252) (lf 1351813)) (node (lf 103915460010125) (lf 123155906297886) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1135019264605536332) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 990888684440387596) (lf 1040507) (lf 1040507))) (node (node (lf 1140973581) (lf 16912539772) (lf 990910677626060856) (lf 1140973581)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438565912) (lf 9298167937122211463254) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3359007) (lf 5903633724897170210836) (lf 3359007) (lf 3359007))) (node (node (lf 3825410069) (lf 1135009369000722460) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705567) (lf 8043699249423435006004) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025212065) (lf 124809469149206) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424597) (lf 6125039690877872898070) (lf 3424597) (lf 3424597))) (node (node (lf 10773132750418740527108) (lf 9371729702649489375262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 14227767350) (lf 14698504387) (lf 14698504387)) (node (lf 909359) (lf 1022431477239513148) (lf 909359) (lf 909359)) (node (lf 8925921308) (lf 103366441533496) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 1384583) (lf 102263507501114) (lf 999907979933827108) (lf 1384583)) (node (lf 34637770711055) (lf 8043591158634331406380) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 139651667968076) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980484285) (lf 999917873928011788) (lf 16980484285) (lf 16980484285))) (node (node (lf 14026940557) (lf 981871586225405980) (lf 120960775290942) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1135002771930923054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558312547387064394) (lf 15436873824) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 139646433083420) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366442483872) (lf 116560312827956) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892579) (lf 1802339) (lf 1892579) (lf 1892579)) (node (lf 3408225) (lf 6789194535126662774806) (lf 3408225) (lf 3408225))) (node (node (lf 127005338427555) (lf 981871586225602590) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306960662733) (lf 1884214) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 124809335472216) (lf 974947) (lf 974947)) (node (lf 783713205641134110) (lf 118761215164496) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 286727) (lf 1144001175831429150) (lf 7231916398394055458848) (lf 286727)) (node (lf 11611234467) (lf 9298077834343338311710) (lf 11611234467) (lf 11611234467)) (node (lf 5436465229) (lf 8043735281518988918842) (lf 5436465229) (lf 5436465229)) (node (lf 1728691) (lf 6936651388628737638412) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1105998) (lf 122060555993126) (lf 1155085)) (node (lf 11879686289) (lf 918828887218683948) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1144037459110920270) (lf 122610110882003) (lf 122610110882003)) (node (lf 3416479) (lf 14765113358) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283283) (lf 1144009971319816220) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126003273486450858) (lf 8265105211006091182126) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520908) (lf 1022407284896333838) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391803) (lf 990888684977258516) (lf 3391803) (lf 3391803))) (node (node (lf 999887088878010510) (lf 1135030259721961500) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 918844288368394372) (lf 1135033562015170612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 124809469231136) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408249) (lf 999913476552523798) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 95661135872007) (lf 936836688792502304) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 9371900839435329765406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 9298167921729048674362) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 7674566187574735667212) (lf 974903) (lf 974903))) (node (node (lf 43433863667727) (lf 1144031962157006934) (lf 122060556075056) (lf 43433863667727)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 15436775508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227925) (lf 7674692289463813898254) (lf 3227925) (lf 3227925))) (node (node (lf 118208171532435) (lf 123151745204252) (lf 118208171532435) (lf 118208171532435)) (node (lf 139100906021045) (lf 98961281433652) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621446814) (lf 1022420479438716948) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260743) (lf 990910675210141716) (lf 3260743) (lf 3260743))) (node (node (lf 15100813471) (lf 9297933719155262193694) (lf 15100813471) (lf 15100813471)) (node (lf 14564270279) (lf 1144026463994478646) (lf 14564270279) (lf 14564270279)) (node (lf 893005) (lf 1022431476434206768) (lf 893005) (lf 893005)) (node (lf 3441023) (lf 96768163708966) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 102258474139655) (lf 999895885305741348) (lf 319495)) (node (lf 6936768500368374268044) (lf 138549069316126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 8043744298613848326220) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 7674674273965792755724) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 17046757502) (lf 120958896029756) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 7822230230848925761582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622493385) (lf 139652339056726) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 87970862596116) (lf 3244321) (lf 3244321))) (node (node (lf 5973155865) (lf 981896874993221660) (lf 5973155865) (lf 5973155865)) (node (lf 69823216607263) (lf 9298077846437966217268) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101321377) (lf 15235072038) (lf 15101321377) (lf 15101321377)) (node (lf 3424599) (lf 7969714098252183502870) (lf 3424599) (lf 3424599))) (node (node (lf 99517145063587) (lf 810734799580200990) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388872717) (lf 1008923970718318646) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 124808529051710) (lf 17114718439) (lf 17114718439)) (node (lf 123154228576284) (lf 14899675192) (lf 123154228576284) (lf 123154228576284)))) (node (node (node (lf 1384581) (lf 981886982408585274) (lf 6936768496512700645414) (lf 1384581)) (node (lf 131403519221903) (lf 9371756731943835041836) (lf 131403519221903) (lf 131403519221903)) (node (lf 134704738771093) (lf 981901273039798350) (lf 134704738771093) (lf 134704738771093)) (node (lf 1720444884832141422) (lf 7231790287708884205582) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1204243) (lf 1134993975837704220) (lf 990906280519008326) (lf 1204243)) (node (lf 3825655833) (lf 8264979110216524578862) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 9372081019704308629600) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211569) (lf 7231844334202947633172) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 126458064961564) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 117659824472116) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 2056414) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 999895884366217238) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583082487942) (lf 1134993975837900830) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793800333) (lf 139653412798518) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 15235530972) (lf 811059) (lf 811059)) (node (lf 86865042718727) (lf 14899937368) (lf 86865042718727) (lf 86865042718727))))) (node (node (node (node (lf 548875) (lf 94566925910060) (lf 999895885037305888) (lf 548875)) (node (lf 12550791339) (lf 981871586225799198) (lf 12550791339) (lf 12550791339)) (node (lf 5436448785) (lf 9371900854828492554298) (lf 5436448785) (lf 5436448785)) (node (lf 958549) (lf 91268860657676) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 139646433083399) (lf 846773491130138672) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 9371864818334892130348) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 139653412798542) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 990879888481452046) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 98961281417244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064504349) (lf 9298140893534214635566) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195679) (lf 1022425976594284558) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522875) (lf 7674674278363839266836) (lf 3522875) (lf 3522875))) (node (node (lf 122056462221454) (lf 17046683676) (lf 122056462221454) (lf 122056462221454)) (node (lf 1468220762288046086) (lf 954865381221548086) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1941675) (lf 1022420480512458788) (lf 1941675) (lf 1941675)) (node (lf 3187075) (lf 91270202834976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 95666571952174) (lf 990900780410650656) (lf 1597603)) (node (lf 95119232770189) (lf 1035945572643291166) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 139650460008506) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 7231862344203410636812) (lf 17114783975) (lf 17114783975))) (node (node (lf 96217938927759) (lf 1144034161180262490) (lf 999902483717783608) (lf 96217938927759)) (node (lf 93091568025196665124454420) (lf 119858310889516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1144040763417411668) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 120955809021966) (lf 3211543) (lf 3211543))) (node (node (lf 963857191877664902) (lf 139646432886812) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16980091053) (lf 1144013269854765108) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 120956211978260) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391821) (lf 91269531746326) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 6862972508620426952734) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 123151745400886) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315497005) (lf 846777891659677752) (lf 7315497005) (lf 7315497005)) (node (lf 86870344319004) (lf 14899527718) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 1368199) (lf 116553870131205) (lf 846766894060372004) (lf 1368199)) (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 9371909871923351961676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065756268) (lf 7969840193544191967244) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436088337) (lf 783713199668314140) (lf 999913479102660668) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 9371756733043346669614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905638552) (lf 9298167939321234718810) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227941) (lf 101165002326036) (lf 3227941) (lf 3227941))) (node (node (lf 14563877015) (lf 1144026463994478620) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 981883680853704756) (lf 1548473) (lf 1548473)) (node (lf 123709890896033) (lf 12617277500) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359067) (lf 6936714444521079078934) (lf 3359067) (lf 3359067))) (node (node (lf 774711505958748292) (lf 1035926880945340446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124497688531337228) (lf 1008926169741606966) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449747505) (lf 16846143550) (lf 7449747505) (lf 7449747505)) (node (lf 1105948) (lf 14765490236) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1646737) (lf 1135009369605242938) (lf 7674674288259443916838) (lf 1646737)) (node (lf 1071953480082866342) (lf 1008900880973873196) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 134704470204565) (lf 1144030862041055310) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161191059) (lf 837764092583575580) (lf 990910679236673616) (lf 14161191059)) (node (lf 12416622745) (lf 918829986730311726) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241098) (lf 1144052859253276796) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375413) (lf 999887088138846228) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 1008923970718318620) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 8265123228703135580212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 1022418281220735008) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3285391) (lf 999900282412793878) (lf 3285391) (lf 3285391))) (node (node (lf 12416524455) (lf 7822257243650597011486) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 8265060181606887161914) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056437) (lf 81373255860236) (lf 2056437) (lf 2056437)) (node (lf 954849991481524254) (lf 6789140497428692369440) (lf 954849991481524254) (lf 954849991481524254))))) (node (node (node (node (lf 1138821) (lf 1008900883457245228) (lf 7969822190140798730272) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1134993975838097438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329734856) (lf 9298122885732774887482) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 9395748876) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552868493) (lf 14228168788) (lf 999902483180912688) (lf 112711552868493)) (node (lf 12148170915) (lf 11543363628) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1035945576267169876) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 999890386271125518) (lf 3326217) (lf 3326217))) (node (node (lf 30238650327059) (lf 1135006070465789980) (lf 30238650327059) (lf 30238650327059)) (node (lf 68723570860061) (lf 9298167915131978907694) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 122055320952846) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309887) (lf 7674692292762348781588) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 6420241643651337650206) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 12482723894) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 124809469263908) (lf 1958059) (lf 1958059)) (node (lf 3416479) (lf 10737926176) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 1144009971319816199) (lf 999913477223612448) (lf 303109)) (node (lf 130304007577765) (lf 119857371365406) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 981896874993238092) (lf 14698602707) (lf 14698602707)) (node (lf 7852466233) (lf 6789194529629104635916) (lf 7852466233) (lf 7852466233))) (node (node (lf 783705509597364358) (lf 1884165) (lf 990899682509619256) (lf 783705509597364358)) (node (lf 103915996995733) (lf 9298167914032467279916) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288981) (lf 9298140915524447191126) (lf 6510288981) (lf 6510288981)) (node (lf 3326231) (lf 990906276760911886) (lf 3326231) (lf 3326231))) (node (node (lf 2214797335) (lf 963872580610506780) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148511) (lf 8264979113515059462196) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401054597152) (lf 1022413882503069718) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457359) (lf 114359276273686) (lf 3457359) (lf 3457359))) (node (node (lf 12013854883) (lf 8043564129339985739806) (lf 12013854883) (lf 12013854883)) (node (lf 6107553867) (lf 139646433083446) (lf 6107553867) (lf 6107553867)) (node (lf 138554371571884) (lf 120958627897400) (lf 138554371571884) (lf 138554371571884)) (node (lf 95666571690012) (lf 114361021104176) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 204817) (lf 1089590) (lf 999902482375606308) (lf 204817)) (node (lf 34637904994343) (lf 810742494550982700) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330785989) (lf 9298167931624653324364) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020088513050675347516) (lf 122055186432012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456911) (lf 918821190502694940) (lf 120959567183934) (lf 11879456911)) (node (lf 31339772698647) (lf 954858784151748654) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 139652607492186) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 118757188632596) (lf 3227943) (lf 3227943))) (node (node (lf 12416458905) (lf 123151745400860) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 1135006070466002996) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 15235317828) (lf 15101272225) (lf 15101272225)) (node (lf 3490139) (lf 7305658333195195957270) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 918821190502891550) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 15033172022) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 120960238510160) (lf 974965) (lf 974965)) (node (lf 774706006386376734) (lf 1802302) (lf 774706006386376734) (lf 774706006386376734)))) (node (node (node (lf 7379454317793767374980) (lf 112159246368844) (lf 990895283255083046) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 7527109346167288709164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 1135024762163740750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678942) (lf 87970459942926) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 981879282806915100) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091634) (lf 126455514775598) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218715) (lf 1022413881831981068) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359031) (lf 7674584206371291693076) (lf 3359031) (lf 3359031))) (node (node (lf 34636696838159) (lf 1144031961552699420) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459208065340948484) (lf 9371927873127721943092) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 893003) (lf 1022424878290599968) (lf 893003) (lf 893003)) (node (lf 3482023) (lf 990895282181341206) (lf 3482023) (lf 3482023))) (node (node (lf 828759099802173604) (lf 102265185058846) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8707854109071898083468) (lf 954865381221711930) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439)) (node (lf 981871589245796382) (lf 990882088712699936) (lf 981871589245796382) (lf 981871589245796382)))))) (node (node (node (node (node (lf 286725) (lf 1134993976442454046) (lf 6789194540624220913696) (lf 286725)) (node (lf 3959775267) (lf 8043699237328807100446) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758518798) (lf 1135009369000886330) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056371) (lf 990873291277369356) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 1144026463994478599) (lf 990906278371524646) (lf 11476787339)) (node (lf 11879702697) (lf 102266124582956) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 15033172046) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162371) (lf 9529966606) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 95661135872028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450858) (lf 116559910174766) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053717709) (lf 1022399588314824718) (lf 139103053717709) (lf 139103053717709)) (node (lf 3227961) (lf 792714902438805524) (lf 3227961) (lf 3227961))) (node (node (lf 122606352326799) (lf 1144034160575987740) (lf 122606352326799) (lf 122606352326799)) (node (lf 117111747289283) (lf 15436513332) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 1130522264463933472) (lf 811083) (lf 811083)) (node (lf 3506547) (lf 990900779739562006) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335431) (lf 1144008872412823596) (lf 7674692299359418548256) (lf 1335431)) (node (lf 33538393350157) (lf 116558836432926) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008921229187940496) (lf 9371927876426256826426) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 126458199195655) (lf 999913478297354288) (lf 1171471)) (node (lf 1482805) (lf 9371900847131911159852) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9371927890719907987540) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 6936804512115580141582) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279848181766) (lf 116553870131228) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708973726) (lf 1022413882368851988) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293509) (lf 122055723302932) (lf 3293509) (lf 3293509))) (node (node (lf 10625756950164750401552) (lf 7895981169550786134046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035945575395639430) (lf 1008918473160097846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147)) (node (lf 3359103) (lf 103365099356196) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1613957) (lf 1135006071070359604) (lf 6936768495413189017636) (lf 1613957)) (node (lf 130304812884133) (lf 9298167906335885885470) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1144026463994495052) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 999895883695128588) (lf 1007707) (lf 1007707))) (node (node (lf 2214731791) (lf 17046683653) (lf 122060556140600) (lf 2214731791)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 9371954913417183887446) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522847) (lf 6789077440436839301140) (lf 3522847) (lf 3522847))) (node (node (lf 5972893717) (lf 1144016568389681180) (lf 5972893717) (lf 5972893717)) (node (lf 34638307647519) (lf 8265060178308352278580) (lf 34638307647519) (lf 34638307647519)) (node (lf 123710025179345) (lf 138003608682518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 6493974572352735019030) (lf 3490133) (lf 3490133))) (node (node (lf 1315075282931302404) (lf 810734797969588254) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14698504331) (lf 126458064961590) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 1022435875286089788) (lf 8523735119) (lf 8523735119)) (node (lf 3624108039) (lf 12348538936) (lf 3624108039) (lf 3624108039)))) (node (node (node (lf 1646727) (lf 102263641718842) (lf 990906278237306916) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 8264952087519248678956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 1144040762880540748) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980353213) (lf 122060555780108) (lf 16980353213) (lf 16980353213))) (node (node (lf 11879587985) (lf 1008893184392282140) (lf 122060286918718) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 1144009971319881774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064394) (lf 138553498501216) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3457327) (lf 6789122476433113088020) (lf 3457327) (lf 3457327))) (node (node (lf 33537319477269) (lf 963886874261880860) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 9371900851529957670964) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1859804) (lf 1859779) (lf 1859779)) (node (lf 3440993) (lf 6936768487716607623190) (lf 3440993) (lf 3440993))) (node (node (lf 783718705347707014) (lf 1008893184392478750) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301325) (lf 16912449590) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 122060287008856) (lf 974931) (lf 974931)) (node (lf 810734797835190279) (lf 14765654096) (lf 810734797835190279) (lf 810734797835190279))))) (node (node (node (node (lf 548871) (lf 783720902088310828) (lf 7674638256163890004000) (lf 548871)) (node (lf 12550774955) (lf 9371864810638310735902) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 8265096210403906191418) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056518695862450) (lf 7674521151578461880332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42333143932939) (lf 15436144718) (lf 6936804530807277813808) (lf 42333143932939)) (node (lf 797232803100295312) (lf 8265060173910305767468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 1884238) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 14899331086) (lf 3514795) (lf 3514795))) (node (node (lf 117110136316053) (lf 98959670804508) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451504287914) (lf 8265123225404600696878) (lf 137451504287914) (lf 137451504287914)) (node (lf 1135028616763703500) (lf 1022408384407977998) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3440955) (lf 6936804515414115024916) (lf 3440955) (lf 3440955))) (node (node (lf 122056529404054) (lf 1144037459110920220) (lf 122056529404054) (lf 122056529404054)) (node (lf 954873085387358340) (lf 9372080995515052818484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958125) (lf 138003608764448) (lf 1958125) (lf 1958125)) (node (lf 3424633) (lf 990910675344359446) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 95666571755566) (lf 120957016981536) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 8043744273325080887326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 9371954898024021098554) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 990879888347234316) (lf 8523800663) (lf 8523800663))) (node (node (lf 81604190059559036492267526) (lf 14630821978) (lf 846777889176649784) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 9298122878036193493036) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 138552693194836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277077) (lf 990895281644470286) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 442396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100906021037) (lf 963869282075590708) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144036915530088606) (lf 1022424877485293588) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293511) (lf 999917874464882708) (lf 3293511) (lf 3293511))) (node (node (lf 15100813457) (lf 9371720695450234617886) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 116553870327862) (lf 14027399365) (lf 14027399365)) (node (lf 892973) (lf 1022435874480783408) (lf 892973) (lf 892973)) (node (lf 3473791) (lf 11140579366) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 8926117942) (lf 828752495550857252) (lf 581639)) (node (lf 8707709976289488486564) (lf 139648580960286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327403610133) (lf 117661435084876) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056411) (lf 999900281741705228) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 138553901244540) (lf 122058407657532) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622493337) (lf 9372081014206750490710) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277089) (lf 90169885884436) (lf 3277089) (lf 3277089))) (node (node (lf 10268893333) (lf 1008918473160097820) (lf 10268893333) (lf 10268893333)) (node (lf 11732696719070832476190) (lf 9371864822732938641460) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709890961617) (lf 15235153968) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490135) (lf 990879889018322966) (lf 3490135) (lf 3490135))) (node (node (lf 99517413499043) (lf 8043591150937750011934) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386436) (lf 14362001462) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 118753900298302) (lf 16040911023) (lf 16040911023)) (node (lf 229381) (lf 12616974396) (lf 229381) (lf 229381)))) (node (node (node (lf 1646725) (lf 1008908580038639674) (lf 990888686185218086) (lf 1646725)) (node (lf 96218744414351) (lf 837764092583657516) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 14227767374) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093884496544902529086) (lf 7674512145478718750734) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 1144001175226662940) (lf 999913479773749318) (lf 1543675923)) (node (lf 3825639449) (lf 102266258800686) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675210) (lf 16913318012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 7674566191972782178324) (lf 3244337) (lf 3244337))) (node (node (lf 1279055281669775380) (lf 1135023662652096540) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 14161584323) (lf 1035945574119686196) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 1022407286104293408) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 6936804516513626652694) (lf 3359083) (lf 3359083))) (node (node (lf 1035923583015338118) (lf 1144001175226859550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 1144052852273938486) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 5903597691702104670220) (lf 679987) (lf 679987)) (node (lf 837756401169678366) (lf 1818844) (lf 837756401169678366) (lf 837756401169678366))))) (node (node (node (node (lf 286739) (lf 94567060127788) (lf 6936804522011184791584) (lf 286739)) (node (lf 11745452171) (lf 1008893184392675358) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 8043744288718243676218) (lf 6510223377) (lf 6510223377)) (node (lf 958517) (lf 96766418878476) (lf 958517) (lf 958517))) (node (node (lf 81000833945388945089052676) (lf 963886877550231636) (lf 7674692308155511570480) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 963864884029276204) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1144052852273938510) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 6936723447322287325198) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 981883680853491740) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570860085) (lf 9371927869829187059758) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 1022431474152505358) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162431) (lf 7969822183543728963604) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 138553901154332) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 963872580610506806) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958115) (lf 1022425978070679588) (lf 1958115) (lf 1958115)) (node (lf 3219847) (lf 96767761055776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 954858787440328750) (lf 999907979665391648) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 9298122870339612098590) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 9372080998813587701818) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 7674584201973245181964) (lf 17114783959) (lf 17114783959))) (node (node (lf 96217938911371) (lf 15033475168) (lf 936849882932035640) (lf 96217938911371)) (node (lf 101716973740197) (lf 9298140892434703007788) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 9372081013107238862932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 122055320649742) (lf 3227927) (lf 3227927))) (node (node (lf 963857191810515078) (lf 918836583665713180) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100905971885) (lf 837768491972378676) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556769312) (lf 122055723606036) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457357) (lf 96767089967126) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 7527055295275178770462) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 639030) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1022420481854636088) (lf 16980484301) (lf 16980484301)) (node (lf 86870478536732) (lf 101166881374256) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1630343) (lf 116557158711350) (lf 7674692301558441803812) (lf 1630343)) (node (lf 8707709976289488437388) (lf 783720896786710572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237843) (lf 9298140910026889052236) (lf 121510599237843) (lf 121510599237843)) (node (lf 14020088513050675347516) (lf 990895281510252556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5436219409) (lf 810734797835190300) (lf 990910677894496316) (lf 5436219409)) (node (lf 31339772796951) (lf 837765192095285294) (lf 31339772796951) (lf 31339772796951)) (node (lf 977398781112287384) (lf 9371954915616207143002) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260709) (lf 103364025614356) (lf 3260709) (lf 3260709))) (node (node (lf 10805780629) (lf 116553870327836) (lf 10805780629) (lf 10805780629)) (node (lf 12685025441) (lf 1008905279020580916) (lf 12685025441) (lf 12685025441)) (node (lf 15101304993) (lf 15235252284) (lf 15101304993) (lf 15101304993)) (node (lf 3391835) (lf 7674584207470803320854) (lf 3391835) (lf 3391835))) (node (node (lf 810740302977712260) (lf 9297969747952281223198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 14630469686) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315529777) (lf 124809335324742) (lf 7315529777) (lf 7315529777)) (node (lf 138547391594524) (lf 14899707964) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 1384601) (lf 1135009369739460666) (lf 990893084231794726) (lf 1384601)) (node (lf 8781442908838841073806) (lf 11543167020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406084) (lf 981902372551442510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783983) (lf 7305586271203111387150) (lf 17114783983) (lf 17114783983))) (node (node (lf 12013723795) (lf 918828887084204060) (lf 999917878491414608) (lf 12013723795)) (node (lf 101716906541208) (lf 8265060175009817395246) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331868874) (lf 15234859020) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391797) (lf 6493992585651732906004) (lf 3391797) (lf 3391797))) (node (node (lf 18144022421519) (lf 14362001436) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 119858847760436) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1130504672277626912) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 846759197478977558) (lf 3375473) (lf 3375473))) (node (node (lf 11879653541) (lf 7896044219945569435678) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 112162668904506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267)) (node (lf 963857190736281630) (lf 6936714450018637217824) (lf 963857190736281630) (lf 963857190736281630))))) (node (node (node (node (lf 1204357) (lf 11543814188) (lf 990893083829141536) (lf 1204357)) (node (lf 1417261) (lf 1144001175227056158) (lf 1417261) (lf 1417261)) (node (lf 1008921229187940496) (lf 9371909862027747311674) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549845) (lf 114358605185036) (lf 16980549845) (lf 16980549845))) (node (node (lf 774698310208405636) (lf 14228185172) (lf 936845484885524528) (lf 774698310208405636)) (node (lf 12148170899) (lf 1135001672419491884) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 9298122900026426048596) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 6936768483318561112078) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 1144013269854748700) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661785629) (lf 9371954891426951331886) (lf 33538661785629) (lf 33538661785629)) (node (lf 122610245099679) (lf 124809469083662) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 7969840197942238478356) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777233) (lf 6641602572536254922782) (lf 53328528777233) (lf 53328528777233)) (node (lf 963880284776317062) (lf 1135009369000722486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 138003608797220) (lf 1859787) (lf 1859787)) (node (lf 3441021) (lf 114359947362336) (lf 3441021) (lf 3441021)))) (node (node (node (lf 565253) (lf 1144009971924451374) (lf 990910676015448096) (lf 565253)) (node (lf 103915728511117) (lf 1035947771666579486) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1008918473160114252) (lf 14430134467) (lf 14430134467)) (node (lf 729145) (lf 792710504392294412) (lf 729145) (lf 729145))) (node (node (lf 783713206245908614) (lf 1884293) (lf 7674737348549831868472) (lf 783713206245908614)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 9371927891819419615318) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 990910674807488526) (lf 3375389) (lf 3375389))) (node (node (lf 3825410071) (lf 981886979388424220) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 9297996781644673400884) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 1022425977131155478) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490127) (lf 118757322850326) (lf 3490127) (lf 3490127))) (node (node (lf 12013887651) (lf 8264925058224903012382) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 963886874261880886) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 124809335210040) (lf 1957999) (lf 1957999)) (node (lf 98964972404764) (lf 118759067680816) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1188963496839135236) (lf 138547391594550) (lf 122056797044772) (lf 1188963496839135236)) (node (lf 26941189316623) (lf 6862999537914772619308) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 9371954907919625748556) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549853) (lf 7969876222341210996748) (lf 16980549853) (lf 16980549853))) (node (node (lf 14026940559) (lf 86866653331484) (lf 122059078811710) (lf 14026940559)) (node (lf 30239992635415) (lf 981880382318624814) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558312547387064394) (lf 1135033564565307482) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260711) (lf 14765162516) (lf 3260711) (lf 3260711))) (node (node (lf 14563942553) (lf 639004) (lf 14563942553) (lf 14563942553)) (node (lf 1515697) (lf 1144013269854961716) (lf 1515697) (lf 1515697)) (node (lf 15101206689) (lf 15235334214) (lf 15101206689) (lf 15101206689)) (node (lf 3539291) (lf 7674593214670058078230) (lf 3539291) (lf 3539291))) (node (node (lf 10846928735012479320070) (lf 86866653528094) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849485) (lf 126458870366262) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 124809335406672) (lf 958563) (lf 958563)) (node (lf 783713199668314117) (lf 1818686) (lf 783713199668314117) (lf 783713199668314117)))) (node (node (node (lf 1006739467) (lf 963882479503720524) (lf 999902482509824038) (lf 1006739467)) (node (lf 1450033) (lf 837764093925867564) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1144031961552699470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089213) (lf 91268994875406) (lf 2089213) (lf 2089213))) (node (node (lf 29139004465171) (lf 1008900880973791260) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751533025091626) (lf 1144009971320078382) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733455565) (lf 828739303894351884) (lf 121510733455565) (lf 121510733455565)) (node (lf 3408183) (lf 990882087907393556) (lf 3408183) (lf 3408183))) (node (node (lf 1288063580436160534) (lf 1008926169741606940) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1459212463387459588) (lf 123157382692916) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971)) (node (lf 3539313) (lf 999902481436082198) (lf 3539313) (lf 3539313))) (node (node (lf 1400875) (lf 9297996769550045495326) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 963872580610670650) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 6936642381429482881036) (lf 2023651) (lf 2023651)) (node (lf 10604290078) (lf 999889287967440928) (lf 10604290078) (lf 10604290078)))))) (node (node (node (node (node (lf 90119) (lf 1134993976576671774) (lf 6936768493214165762080) (lf 90119)) (node (lf 3959775243) (lf 112160789856286) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 1144016568389845050) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 999880490532110348) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 117656804573262) (lf 999913477626265638) (lf 13624270987)) (node (lf 11879702673) (lf 9297996777246626889772) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 126458870366286) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227907) (lf 114358739402766) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 11677319196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 137451571470514) (lf 1035944474205388846) (lf 137451571470514) (lf 137451571470514)) (node (lf 1008927827197329612) (lf 15234875406) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309881) (lf 7231916391796985692180) (lf 3309881) (lf 3309881))) (node (node (lf 122606218043535) (lf 15033171996) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 138550545711156) (lf 117111747322053) (lf 117111747322053)) (node (lf 811051) (lf 120957017284640) (lf 811051) (lf 811051)) (node (lf 3252619) (lf 999907978994302998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 810743599364210734) (lf 990895282852429856) (lf 1597575)) (node (lf 33538124849165) (lf 1035944473131647006) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 6936696424625011425292) (lf 1040503) (lf 1040503))) (node (node (lf 43432789811215) (lf 126458199597142) (lf 990910677089189936) (lf 43432789811215)) (node (lf 33538930286629) (lf 8043744281021662281772) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 123159530176596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260687) (lf 7305739393590442262542) (lf 3260687) (lf 3260687))) (node (node (lf 118207768879251) (lf 117653515976732) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 837768490630168628) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161194654) (lf 1022418280415428628) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3342661) (lf 7305793440084505690132) (lf 3342661) (lf 3342661))) (node (node (lf 10805829785) (lf 8043555122140730982430) (lf 10805829785) (lf 10805829785)) (node (lf 13490512069) (lf 13690830902) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 1022420481317765168) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3383707) (lf 14765293604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 102258474139653) (lf 7674638258362913259556) (lf 122887)) (node (lf 130303739076749) (lf 9371954882630858309662) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 116561923440716) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 6936804511016068513804) (lf 1007675) (lf 1007675))) (node (node (lf 3288473615) (lf 17046741118) (lf 936852081955291196) (lf 3288473615)) (node (lf 103915996881045) (lf 810743594062610478) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441764553) (lf 15436791894) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 7674521155976508391444) (lf 3178785) (lf 3178785))) (node (node (lf 3825475609) (lf 112155421147164) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 112162266251316) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321433) (lf 15235022880) (lf 15101321433) (lf 15101321433)) (node (lf 3359063) (lf 6789122477532624715798) (lf 3359063) (lf 3359063))) (node (node (lf 1315079680977813508) (lf 6862999530218191224862) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981896882577490058) (lf 1144030862041055286) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735087) (lf 124809469460540) (lf 8523735087) (lf 8523735087)) (node (lf 9060335644) (lf 114361557975096) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1187973) (lf 954865384510095418) (lf 999913477492047908) (lf 1187973)) (node (lf 97318524510351) (lf 98967589650476) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771141) (lf 9372081008709192351820) (lf 134704738771141) (lf 134704738771141)) (node (lf 9335178535360133824700) (lf 6051198666989325418510) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14027071633) (lf 10603446300) (lf 14899970110) (lf 14027071633)) (node (lf 1515577) (lf 837765193437495342) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 139653010145376) (lf 122610379350227) (lf 122610379350227)) (node (lf 3506479) (lf 6936696429023057936404) (lf 3506479) (lf 3506479))) (node (node (lf 33537319477261) (lf 1008922871206674460) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 8043744285419708792884) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 2056412) (lf 1859747) (lf 1859747)) (node (lf 3473761) (lf 7231916392896497319958) (lf 3473761) (lf 3473761))) (node (node (lf 8486285992611741450374) (lf 10603642910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 17046683702) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 124809469689944) (lf 974899) (lf 974899)) (node (lf 810734803405406238) (lf 14899871824) (lf 810734803405406238) (lf 810734803405406238))))) (node (node (node (node (lf 155659) (lf 783720902222528556) (lf 7969786161343779700768) (lf 155659)) (node (lf 11611234443) (lf 954849988058923038) (lf 11611234443) (lf 11611234443)) (node (lf 5436465169) (lf 116560715481146) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 999881590043754508) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 138547391594574) (lf 828759092620623920) (lf 42333143965709)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 16912449614) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707))) (node (node (lf 810731505810817156) (lf 837768490630152220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 119858445107246) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 1022413881966198798) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473723) (lf 828743699457835028) (lf 3473723) (lf 3473723))) (node (node (lf 122056529404046) (lf 1884188) (lf 122056529404046) (lf 122056529404046)) (node (lf 954875284410613892) (lf 918836583665713206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941731) (lf 1022413883442593828) (lf 1941731) (lf 1941731)) (node (lf 3449251) (lf 999917874599100438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 837765197128482862) (lf 122056528609312) (lf 1335443)) (node (lf 97318390292645) (lf 8265105202209998159902) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 15436562490) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 999887087601975308) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370651179753903570950) (lf 14630469639) (lf 7674692312553558081592) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 139652204838996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293461) (lf 999902480899211278) (lf 3293461) (lf 3293461))) (node (node (lf 7895918115861830975622) (lf 15435481116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 1008905279020384308) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1022425976996937748) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 122060555845652) (lf 3342663) (lf 3342663))) (node (node (lf 1008894837821472912) (lf 6641611579735509680158) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564270277) (lf 117653516173366) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 124809335144496) (lf 8389501005) (lf 8389501005)) (node (lf 3506559) (lf 118758396592166) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1171591) (lf 5234933767) (lf 7674674287159932289060) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1135033560538775582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 1035945575730298956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056379) (lf 846753699920838668) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 1144052852743716988) (lf 7969930291925018607676) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1035926882019082286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638600) (lf 123159932829786) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178789) (lf 91269397528596) (lf 3178789) (lf 3178789))) (node (node (lf 10805780631) (lf 13690830876) (lf 10805780631) (lf 10805780631)) (node (lf 11732696719070564040734) (lf 954862082686828596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305049) (lf 16845766704) (lf 15101305049) (lf 15101305049)) (node (lf 3227993) (lf 999887088273063958) (lf 3227993) (lf 3227993))) (node (node (lf 99517413531813) (lf 8264952079822667284510) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386380) (lf 126458199195702) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718383) (lf 14764761150) (lf 17114718383) (lf 17114718383)) (node (lf 1089564) (lf 114361826410556) (lf 1089564) (lf 1089564)))) (node (node (node (lf 1253521) (lf 12483338298) (lf 999895885439959078) (lf 1253521)) (node (lf 131403384938639) (lf 918828887084285996) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 126458064961614) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832141374) (lf 82472901722126) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10134659219) (lf 810742494416699420) (lf 999917877820325958) (lf 10134659219)) (node (lf 1405154423445291032) (lf 9297996778346138517550) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1126021967399051474) (lf 17047535742) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260721) (lf 7969714097152671875092) (lf 3260721) (lf 3260721))) (node (node (lf 1279055281669775372) (lf 1144030862041055260) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 13624729795) (lf 9298122882434240004148) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 1022408385615937568) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 7674674279463350894614) (lf 3457387) (lf 3457387))) (node (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 918836583800078394) (lf 130306960629901) (lf 130306960629901)) (node (lf 111830139851395718072385586) (lf 6493893502061884063756) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 918821194462494750) (lf 6125057710773940551712) (lf 918821194462494750) (lf 918821194462494750))))) (node (node (node (node (lf 548899) (lf 837764097751072812) (lf 828750296527601696) (lf 548899)) (node (lf 12550758563) (lf 10603839518) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556937) (lf 8265105217603160948794) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 101164465455116) (lf 8389566549) (lf 8389566549))) (node (node (lf 112709673787531) (lf 1008922871206674437) (lf 7969840213335401267248) (lf 112709673787531)) (node (lf 3959840787) (lf 981879282807193644) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 8043744303011894837332) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 7305658328797149446158) (lf 3260681) (lf 3260681))) (node (node (lf 954862087250813060) (lf 1008905279020367900) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064438813) (lf 123156980039726) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 1022435872199081998) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 990893083023835156) (lf 3244351) (lf 3244351))) (node (node (lf 53328528793629) (lf 139653412798492) (lf 53328528793629) (lf 53328528793629)) (node (lf 118210990497987) (lf 981886979388424246) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056431) (lf 1022431475628900388) (lf 2056431) (lf 2056431)) (node (lf 3375485) (lf 101165807632416) (lf 3375485) (lf 3375485)))) (node (node (node (lf 106501) (lf 981880385338818606) (lf 7969930276531855818784) (lf 106501)) (node (lf 103915728511141) (lf 9371909846634584522782) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 954875276826361932) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7969732107153134878732) (lf 16577781975) (lf 16577781975))) (node (node (lf 6420178585566483398790) (lf 15033491552) (lf 120958627594296) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 9371927868729675431980) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 8265123247394833252438) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 7969885230639977381902) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 102259816349724) (lf 1253401) (lf 1253401)) (node (lf 1135011022429913260) (lf 7896044232040197341236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556703776) (lf 15234940950) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359055) (lf 103364159832086) (lf 3359055) (lf 3359055))) (node (node (lf 12013838499) (lf 783713201815928862) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 15435677750) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 1022425979412856888) (lf 16980484269) (lf 16980484269)) (node (lf 94566925828124) (lf 103365904662576) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 139271) (lf 119852807667717) (lf 7969840206738331500580) (lf 139271)) (node (lf 1433647) (lf 6862972516317008347180) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 9371927886321861476428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065756220) (lf 999902480764993548) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 9731956877) (lf 86865042718748) (lf 999917877149237308) (lf 9731956877)) (node (lf 34638441930791) (lf 918829986595913774) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 15436824666) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3309861) (lf 9932619796) (lf 3309861) (lf 3309861))) (node (node (lf 12416393365) (lf 117653516173340) (lf 12416393365) (lf 12416393365)) (node (lf 1548465) (lf 12080234548) (lf 1548465) (lf 1548465)) (node (lf 15101272273) (lf 811070) (lf 15101272273) (lf 15101272273)) (node (lf 3440987) (lf 999889287296352278) (lf 3440987) (lf 3440987))) (node (node (lf 810742502000967812) (lf 9371756724247253647390) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 1135026961187029046) (lf 114912724082829) (lf 114912724082829)) (node (lf 663601) (lf 124809469542470) (lf 663601) (lf 663601)) (node (lf 139646432673797) (lf 13959299134) (lf 139646432673797) (lf 139646432673797)))) (node (node (node (lf 1646745) (lf 1144016568389681159) (lf 846767993571999782) (lf 1646745)) (node (lf 1071953480082866318) (lf 1135001672419295276) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8117540287063797563540) (lf 1008923970718318670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783967) (lf 7674521152677973508110) (lf 17114783967) (lf 17114783967))) (node (node (lf 14161207443) (lf 94563234840604) (lf 122060556337232) (lf 14161207443)) (node (lf 1531963) (lf 9371864819434403758126) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1022405085738827788) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424565) (lf 738671706910261268) (lf 3424565) (lf 3424565))) (node (node (lf 34636831121431) (lf 126458199195676) (lf 34636831121431) (lf 34636831121431)) (node (lf 46734412128323) (lf 1035947773142974516) (lf 46734412128323) (lf 46734412128323)) (node (lf 909421) (lf 1022420480244023328) (lf 909421) (lf 909421)) (node (lf 3408241) (lf 7674692293861860409366) (lf 3408241) (lf 3408241))) (node (node (lf 12416524453) (lf 8043618172535514284062) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 9298077849736501100602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251)) (node (lf 981871586225405957) (lf 738678303980027936) (lf 981871586225405957) (lf 981871586225405957))))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 999900283083882528) (lf 1335429)) (node (lf 26941055131661) (lf 7896161313535881281566) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912656949392) (lf 8265123232001670463546) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549813) (lf 118756651761676) (lf 16980549813) (lf 16980549813))) (node (node (lf 918813498284261508) (lf 1135023663256404052) (lf 120958090723376) (lf 918813498284261508)) (node (lf 12550824099) (lf 1144008871808450604) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 9371909876321398472788) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 7674638246268285353998) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 102258474139676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570810925) (lf 138550143057966) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 15234924564) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 990895282047123476) (lf 3547567) (lf 3547567))) (node (node (lf 10625473221738958618640) (lf 774706000950558750) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035937878814244998) (lf 1144016568389681206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 1022424878693253158) (lf 1859755) (lf 1859755)) (node (lf 3473789) (lf 118757993938976) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1155205) (lf 837768495663366196) (lf 999917875270189088) (lf 1155205)) (node (lf 130304812916909) (lf 9298140884738121613342) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 13690847308) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862694456) (lf 7674638245168773726220) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 783713206178758790) (lf 1884295) (lf 990906279579484216) (lf 783713206178758790)) (node (lf 103916265447573) (lf 15436447788) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385241) (lf 123159664394326) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 999917874062229518) (lf 3440925) (lf 3440925))) (node (node (lf 5972893719) (lf 1008908577555300380) (lf 5972893719) (lf 5972893719)) (node (lf 34638576082975) (lf 9371783757939645825076) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025212113) (lf 1022431474689376278) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 14765178902) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 1035923582410407966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 981901273039798326) (lf 14698520779) (lf 14698520779)) (node (lf 1040495) (lf 120958628094008) (lf 1040495) (lf 1040495)) (node (lf 98965106622492) (lf 14765391920) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1187975) (lf 139646432886791) (lf 990899681167441956) (lf 1187975)) (node (lf 34637904994319) (lf 810742496161595436) (lf 34637904994319) (lf 34637904994319)) (node (lf 117112149942421) (lf 15436709964) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549821) (lf 999907978323214348) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805715085) (lf 954849988058529820) (lf 120960238354494) (lf 10805715085)) (node (lf 34638307581975) (lf 1008901980485500974) (lf 34638307581975) (lf 34638307581975)) (node (lf 190223699632210) (lf 1144040763820064858) (lf 190223699632210) (lf 190223699632210)) (node (lf 3309863) (lf 14899380244) (lf 3309863) (lf 3309863))) (node (node (lf 14564139161) (lf 15435677724) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 7896161325630509187124) (lf 1515681) (lf 1515681)) (node (lf 8302034753247350751392) (lf 15235416144) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3318163) (lf 990883187553255446) (lf 3318163) (lf 3318163))) (node (node (lf 1324087979878400006) (lf 954849988058726430) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 121510062301381) (lf 1135030259721961526) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 124809469624400) (lf 958547) (lf 958547)) (node (lf 783713205506916382) (lf 14765572166) (lf 783713205506916382) (lf 783713205506916382)))) (node (node (node (lf 9597722763) (lf 13691297868) (lf 936839987327385638) (lf 9597722763)) (node (lf 3288719405) (lf 7822257251347178405932) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834291348) (lf 14630469710) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089185) (lf 96766553096206) (lf 2089185) (lf 2089185))) (node (node (lf 29139004497941) (lf 11543085084) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446281258) (lf 7896161322331974303790) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053766869) (lf 1022420478901846028) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424567) (lf 6494001592850987663380) (lf 3424567) (lf 3424567))) (node (node (lf 1288063580368977934) (lf 14630469660) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1459212463857246212) (lf 1035951071677906996) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 909411) (lf 1022431475360464928) (lf 909411) (lf 909411)) (node (lf 3359091) (lf 936831191234363414) (lf 3359091) (lf 3359091))) (node (node (lf 3154485291) (lf 9371783745845017919518) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 981886979388588090) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 666609714825691148) (lf 2023635) (lf 2023635)) (node (lf 10603446279) (lf 6494001599448057430048) (lf 10603446279) (lf 10603446279)))))))
set_option maxRecDepth 524288 in
private def p33339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19143218ce0a46b159c2cf81d5049d48ce1db8409080548c6219847aa45f0eac1d78372a45b058c710522b9e5e058c732501f9ffa3bcc155901ea35f3ad487083fd21b9196e320865a8f3346bc3cc466d8c8219b232ac6410ca948a670c8ed48dc31dec37052278776442232bc6410cad445e1019116a2ff10b426f466d8caa45fc336473b8ef61cea70ccf990e13058c70c465b8cb61c22912c2a30c19488e323820306720be28a2d1450bdd488608087d48ea71d4c3d387610a651a563c3869500b9484e02e921303851ac63c986b08f031e6c3c085ee8d531e5435441a58d96069290fc0ed024148760a9812c8dff1e3c37f47838f1e1e0c2f746f58f361bd290dc6c70d431e4c350521983421d3e3a787870d95485e19c8bec8d3b1e5434e4861867a0d04571483d90c221e419c883c916322c4456807aa42b1cfc22852138da21a4a34bc05d0d2e1d42369c7870da5484646388cb00f5483e06e807a8ca7057c03d44e5a212185c2bd865288ff0bf490384e488ef11dc2fb847ea41b065c29b520b86e20da423a520985420a7c8d852078e261c7c3ae52058c8e0cf433752038a6e44e689c875285cb18c4172474b8f1e1d2a87dc43521f548063b5873ca293191c8a451ff8e3e1c4a8fec28304e547ee1418276a323191c19e91908f4b191c14a833b05f119b63d287090c8619b42f382f8a3f345043cb51f78c8e13828d7c79b0ec50c3632785cf0b4e0f141e191af06191cde3cb87a70e6d47d606d80b8a35f0a7c8d751f38b3a181c27942e5823a0b928d6c769235947c62fc829f08ea0e1401a51ef8b66024489b51ed877e10d427e84f2a203193c87f830b22020a7c15091b489bb10b426e51eb8d9a47a634b805ca1ff193c2d28217043243fa382c7870e091c1e3af8706a3cf10b424351878b7e461a8f2c68f0cd5478e2df866a8edf1dbc2c551b38c9e182c14f82a1236613d28f0c44100691a2e3458798a297102c2ec468f8c8a1e943d4868f0d161e5c3aa914aa33f19141dc85af233d477e32782130611477610985a6a3b7193c10985cf0cf6180418651878c8a1da48c391aca38b47143a551d98bf2182c23c51878ea619ac34785db230d475e3d38752a35b191427084df0b0246b2338c6430ce147560398077035d1cce399868b23a71d8c29b51d18b8a19c2895c64f225519be317866e8ed319043d287a90d1e1a2c3cb875523a11a363468768a3a3138426f857b0bbe194a8e7c5bf0c5e19aa8e6c6690d05470e30e847889a716c48e1866a899f133c03b84d2a39710dc21c8034a393193c18644af8c9e46a2254c4af0bfe12a28e3c5c70c8618bc1a3866ca38b1e3c3d551c3a32a19628e0c5630ace079a3b6c68f0eda162a3adc68d0eb546fe2d791bd8c8646e432991bb8f2e1a3c3a987a5224d46e61dd85c50c86176c2ef866b084213728dbc79b0ea946d61e291b3878600d28d8c3c1077a00d2210c4210ea946be1508034a35b179433551ab8aca159c01a51a98876147427a51a78c5a19aa8d2d1a123471e7c39ac77b0e6946862d6840b076e02441e74775a20e1dd28b0c5b922c1467e3d4868b0eaa1e9434787970ca6177c26e519d8b7e466e321866ca33306ec0f65197842609da8cad17f0f49464e2c587590ef61dba8c8c29505f1463e2be85890bb20964201518d84060a54180518b8b52462632086528cd7190c33551878f2e194a8c1c4dd079e460c3a951858f4a460e3d38730a3031d4c8bfc7a70f2d1b963bd86e4a2fb07942e681e8a2f7014c0f285cd22a11a5e3b98696a2f30da41cf42d3808607bc0d981d485930b242fc82d2813b00fc11e809ca2ef1aa43ca86c8a2eb10ec27751738196067a8b8c0f301e21832182c299060945be1d4841ea2db180430584a6a2d7122c248860ca2d3158c2b485a6a2cf06cc0e9516580aa0dbc1ce51638372086a8b0c64f041a169a8adc05322b5457e02981f300f5457610485b9077e169a8adc1e900660e8224cc49f093218328acc3a90845455e2b1864b0c6618328aad153013e16e41265153807e0272368c7950da145460f78053036607a28a7c41700f5196e34787970cb5453632087090e221a3c34687970eb6452e26f84e10bbe15ec32d514985fe17b42715147a28e196c3cb868f0e121dfc17c85870bdd451e2bc857d0bde0be48a2c7830f1e1c3289ec0ef0229448e3218343227a448a8a1c43b0c9a13d41e1839ea2831e9c384513f8c860a543178301227b446c336513ba24214ca89cc7a70ec1108634587a88837106c0398420a26f10241db83cea1fb43f427a5135881214da899c64f041a0c9c184470b8c861c2c388868b0d1a1ea43ad866b0b021382116c5b3045944c62db833304a144be14c82d0a25b12d4299512b860e0c242fc85930ccd44a632683bf09e5449e32185c5077619ac2f284dca24b19242da83bf0cce17dc27951238c860d0c18b820105f944868838760a23f18642d8831f0ca94476321866f0ce2176c2bb8654a2371ea488cc79b0e1508b6048822ca22f0a4c17c5115881214ca889c6430ea61d54347868b0f2e1ea432985770cd5444610184df0bda0c02887c1970a69443630885af0ca9442e14a82fea213191421584dca20f1e9c3d251058c3a199a881c68d0f5d4406279860b061505be048816ea1ff13cc87ec441088600d287dc4ff09d9) (ReplayFast.packedGroup 6 0x186432b52f38e5e18fa132c0ab0b920992978c13501ea0c1a977c6990f2d47ae8f5819ea5db01e403a84d8a5d70da423d52778c5649da974c0ab0b9248ca973c61124bd4b962d28250a5c70eec05585c908054b860a98132a5bf07cc0f552dd80e201d40d752db82b606bc03882f4a5b301cc1c552d7874e0e2a96ac38508e94b4e0378424a5a30a6416652cfa4f219ea966c14f02594b0e2e291d108124b0c91952cb8d521a42964c06f09b1139631384e4a58f448429a52c5841a0c2a961c1790a6d4b0614c860ca57f189c3089112a57b021405f52bb841a4a8a95cc217256f08648e552b58102454a959c1cd04994ac621584e4a3070efc8c152afa55e14d2951c3250609444e88984e30af6160495152ab8c361e0a272c61709ca444c27187a925554abe3b187610d16441c8c485770cd54ab688384e32557160433552a987221212953c3910ad94a963ad84dea54719ac950c7a90d16462294fc43508e94a768ca8654a53717342b65299836e074294bc7450f414a562dd85a6a5270da41ce5291a4be10248f8d1f10f414a3e32a91f905f51d363a685eea51b172c31983ab0ad94a2e2e586330ad902c610a80b104ed4a260968029017d4a1e3d09188a50b0c8432a52838c2e497a940c37924ff1c7402e527d82a204b293dc031073d49e62cd8308a4ef184425d84e50f1618fa93ac27704f208440f452738e961d5a378c6f10d2549c60ab810ea4df084c185526d85260bea935d171021d49a68c08654a4cf16c432a5261832e4982272d1b70d161392932c1230d621a22143c287050a01ea931c4fd086a13b20b7c19702dd498626f91390a69497e2d79188a4bb460432b525b8c2249662d7918f24af46048c4525581ba02f28bfc3bb22fe4422929c73b0eb1494625d8532a493039c0d7521f891e135a8f8c68d0a65463e216918d8772138a8c1c4f909d945fe3ac873b08054556282838ca29307d40ec51478776138a8a1c28b051201ea89fc7270ead445e1dc84e0a22310ec276510b81b602f287ec6850d111e9e15091f0861b084c186447f8c8e11fa3cdc5c9231d1e56322918289a719042694793867e44423c7c641228d1e3602792488f0f0ee48a444e58c8213923c2c64d21f91dfe01f91548ef701548a14779867a44fa384c1650e111dce32391168ee3012490f476f8c8645fa26ec64509b91dae19c918c8cdf190c3374117807e045a17ec64705f9040e01c8102838b00ec0e241c78076071a0e1c03b03850dee01e837a86f300f41bc437d807a0df2049c0370125025601b809482470124091412180920482092c0490249047e024811e820f00e408340ad808e02b2057c047015d077e02581de83bb012c0ee4109807204221bfc03d06fd072601d81c8820b00e408247478c8e442a1c9c04d07250e5602683948e831e6c3a046998f4e1a62395c7a70e8d1bee3d386fa8d871e9c36140198ee6006236ec7730db91b563b986d48ddf1dcc37746a78ee61a9a391c7730e551a1e3c386868e3f1e1c39146db8f0e1b6a35ac7870d691aae3c386aa8df31c7c37c46e38e3e1b8a362c71f0d891d363b5874c8e8b1dac3a246c18ed61b023afc77b0edd1d0e3bd87788e5f1e3c3c646f78f1e1bda393c78f0e851c7638e87268e431c74397471b8ebe1c6a378c75f0de11b7e3af86de8daf1d7c36b47158f2a1c82342c7930d091b663c987148d371e4c36c45ef8f0a17ba34cc77f0bdd162e3b8858a80bb1a6c02e46938d320172348c69300b91a26348805c80331a2400c46878d0e0062389c7130e3e1ec48cd524f86860bec2f6864305fa16242f3858323361d563d4879b0eaa138a8e8c64323a10be632382f88603191c18042fb8c8e0bea17fc64705fd19663208658a21b190488644e18c8a138226fc64509bd138e32284e2a47f015491f523d809e48f2917c565245d4876028921ca3eb013c8fa519980a646628bdc1ef22f545f6029917c813b038404e51058c9244128bcc05522f149362e291a6a35319348d451758c9a45d2182c64f0609459e0f7916683cb014c0f241e780a6079a0f4c05303d107b602981ec874301541d043a580aa0e921cfc055073d0e7602a839c874701541d1467b8c9619ea0f5c05303d5074e02181d289e3193427844ef8c9a13ba27ac64d09e913b632684ec89e7193427950fb8c9a43ea892c5012249028601f80a0813f00fc04f41bf8ace06fa1b9c56506e50456020811482230104088410f8082043a05dc04f017502fe02780be8aeb158c2ba513d808244f2097c051025d04c60288130826b014409a413380a204ca05ec04f017902de02780b68173013c05c40a3807e028a089c041022504b6028812ca497010408b45738ac615ca2b8c5630ae115be2b1856e8adb158c2b641d1808607420ecc04303b1075602181d483af010c0eb438b808a0e2a1c4c04507110e3e022838e871b01141c643078c9e0c1a184c64f06110c2e327830aa23f190488f46678c92199a920c04f248148e63209238a46f190491b51ed8c9a47b28f9c64d23e5470602991c08d0b1a1400c5249816e0214923c0870b4d49161d0856506e21832921c59f0432085c3069103887a10fc01a473d8b3e167404491aa8ce7190c2e284030ce6440c39e524181ba48f291fc36f073d48f604380b8a477013c0298274a47319143238c22a46f)) (q (ReplayFast.packedGroup 6 0x199ca5c8551297652f61f2841a9a5b00e401e8d2ca977167c1ae8250a9730d74a4e82c1066652b6a5894ad1a4a52940b285d71b4d52de010805f013d52d6160949ca967012c0238d0ca96335fc2eb8d70a95f01fc05d47bd87561ef2692c5d71a4952b66e18d3102ca52926c5cd8b1bbe14c46f354ab8ebe1c3c17f54a99bba175c6d754a78ac6331aa52c563131d528e0aa924aa9431b043885467829a519aa4fc6a1015952762b39476a93718f46f1549987e2525e014809e9a9335446a482ab1a3d525609d81209a7b01340248d3ca927158c64d54918bfa181c2b18565073e12b2a47c2ff291b1624271513fa27e1142a45c42d09bd1efe2b2846107191ef62b18565091e0e823ddc7bd0f7e01ea3dcc7b90f7601eaa44c3df075a0e2aa43c5210e3b0ec49c7437f82ae492a02ec05d0e3a0dfaa42c3ad01c60f8421254838f52446417d548183d209ca9dfc0e3277d518e34a9462a8ff1bc4140547d85a609caa3dc0e3083951e634d8688a8ef07dc0ea4d219ae635b41558d209baf375c6f384831a8551d62329360a8e70eec270547181d2108a34bc697098551be349946d8e0e0bbaa35c58d0b2609daa34c1bb05454e6e0a9939aa8cf03bc0875465893a129430654638d96068aa30c1f303d1517e077814d026151760d981d0a8b703848a9506b84c641aa9bec42d26f95166169856ea8af05540874af38822103457954558b72094aa29ce5720b6088c84d545189764f9e31393e70a69513e028804f032551368d99446a8971a2c92f51e18b4a085c8f084eca8930efc27c84f0a88f51148e451b38c1646caa22c5a5042e08643c252f3a5e61eaaa21c62f233551061df84eca87f07dc0ec543d8c6e490aa1dc5630c6e4ccaa1cc47b07d611e2999c433266550de3c4863ea86b4a743355433885a50c287fc60b09ce43fc8e45431a31246048a35139a2724942a17d2f30ec950b61dd85a923121e5c8eb84e0a50f1d6c2d49286a857146c33d54298d161df2a13c633106150960a88132a36713d41e291b2a84710ec25341a58d2a0692a10d2a12499507e25785a5239150762829104a83713fc8825419877e46a2a0bc32f059550562889174a30714448c154138d3e024a375c0cd0502024c34e86eaa823441c9fd46f58dea1e2aa07d19b0b060be2a06c6f70e5e1e0c15884470c7d502e31b856ca8130a4434c54078f5a501639d83fea80712ac37f811905c550068a3875b0f4219629ffc20105f14ff63ad87af27f716fc9fcc6270cd54fde12682530516027a95bc60b27aa4adc18553f5877e0f0c1c553f3870a0dca9f8c60105954fbe14c912f0596055c088477d8b524c3a371c6e30ef94fb612a8251039a083c01a53eb863619629f4c619062a19529f3d1210cd51dd63ba866aa7cb16a430c9188a7c7104429952438c9e490a9b6c6172311049e0178029024e4db29e8d17127a14f8609893df81ee03d430653dd8422078c9edc5cd04e54f662c6859907e90fee1fd859107e54f5e1f783dd0b4d4f5614f821706154f4e08186af85de1c1c35753d182aa04429e7c6d70e494f3613793b4a79705440f982f4a7930b7c0ef53c78d621a6c08f81dd02e6095c05b4721819600dc02480ed0d221aa439053c58b2616941fb472182c6041235dc7210d7520ee02680491f0d20c62e5867a905720ec418833d10554f0e03a84d6a78303a421253bf87ca10929dec0e308454eee08f801503b9498e1df9262a77317c42ff8478a76f16342cc83f6a76b16e499053b382ba135a9d8c07900e2108a9d7c5910b4a09329d6c5b72757187c33343e787ae0f9c2d353a987ce107a233c45708ce18329d3c29d05e94e962ab84d6a74703b408253a1836e07529cfc2bd021d4e760f781e4a7371254098539981ba107a9cbc07d015e0254351c69d0d454e562ab841ca7270da41c6539188ca04429c7c423271b01bc26b538b80fe035c05c53898bc617ac9c3d19b270b446c17c53838102038c04f538183ea07529bfc43b09554df631484b909094dee31091cb08f54de62f382f8a6ef031c062900ca6eb034c0648e8ea6e700e401e803b1df14dc601c803d1cd54dbe80890a70a62428a9b6d10309554dae300860b09554da611c81d2a6cf19c48908536a6cb0c8c9b1c5b10cb14d860ac924aa6bf0834184535da32a19629add1950cad4d6625a810126af10a4228535581be028a9a9c14f02654d4606c80bca69f1aa4359534d8dee0ac29a5c2912693040415853478c22195a9a2c32324cd4d0e214930aa4cf185c9335341842647221e8c3b907a14cfe8eb86bca67b189c8ce533b8bca1604271533985220b8a132c1ff04c94cde3d787a10ce246742bb85db23114cd6313931aa6671884306532b8eba1d6c8ff87af26554cc60378110a65f0d24337532d86964672995c3430ce246742c185e70601139621584e4a6530c543b95327864e4b12992c33f04061d748ff8300a647082413b53218412169a98fc42b09bd490e14c9243060947168e291e6a63b1084270531ba31246548ce53198e821ea298bc6370c194c562c284e2a62701fc01a53118b9e19ea987c61123114a1630c9284a61b0c6c8a6924ea6170474984c4b7090d4c1e25b844ea60b053409653038c6e15ba980c299060d4bfe10c8308a5fb0c042c491f6a5f709f413252f984264a8a97bc32125eb) (ReplayFast.packedGroup 6 0x16042f2847ea30710ec8c1555581420204184529da53a466a994d3e923f24ca2a90c2932a414ffe149831127fd1e9e30587a6a54316a495055518bf24c9aa98c5512a614b5e21992d6a3c308648f053d382864f4a985c6312615491602a92448f2b0ee43ca47938c8e1e4aaa7c62f2aa152ce09d94b2aa3b189ca8e412780d2049a390c13b0e414c160779304a71315fc9c453438c624d0a91ac58f2469551e14a954ea9ab0324a6a55238786548a9c8c0db27214e5e0619396a753038c9d448318c6620c2a96c1532a8d0cae195952ca9db0574a76551b8782546a00ec10b0039536e0fb94daa9af1514a6b54e38ab2538a6c8c58f1b214da60fa9368a6ef03249bb537581aa4dd23b8c1390ee11dae323876a822f055408b54d180fe53429e4c0db27914e4e1d39392a95f035ca5747bf875e1efaa0ec5b52839554e1d4923ea2f706cc8bd5179874e45e28b3c04322cd554619e87132321553e100833d05f14a869509442aa6b0a74a9a554d841209caaa5c4e10842466a2bbc5770afa4e1a418c5211061194e0fc8652aa9307d40e85547892e04c2162c15724960b14161468981aa1a22aa2c0e30145117e22f84730c19550e31b8572aa8300bc098553f81b602ec9e49246aa7b08541379246aa7700f438f8695001a0de2a9cc58d0b360932377c6ef0d9954de06e80ba87c3038c1f05535853600d29cec1b3273954ce06e841caa63106c2828682a5af4ee423b92d7095954be2d783b907994b0632792c0a71b036c3c652ef876e0f3263bd28505224bba57dc3a9073d09e6039938c84e309e42cd8270942b173c2e58afa8a33146450a852118ed146628c8515142154b6182861f0b26199aa95c209050651ac12855298f6219c2a93c4f109e610ec2955515aa2a0fc2a92c319127d0fce9c983f2aa471104279552186260beaa23c60b21fe511aa8fc5a927d154763089434aa370264a8cc20f0111545e0808f1ca1df080c3bc4ebf9d7e43d41fe90eeaa2b16e48a983faa223147488853a382724e8aa89c1112876043aa85c0312a1508ce11985a6802f0dec00b81c4aa2306c40ee550f875601eaa75c0d929d554360c181ae87c30f8404f54bf81c652fa12ac0dd0171092e125859304a9542e24a839ca6f701bc17a401d8052008c00e802f26f51aee84682d92125048e09186bb072554260ae93acaa0f00a48a9550582be0bd2a81c3a9073954061f5809ea9ff037c04f54fd820645dc0cf54fb81b202e2a7cc0df22a553de1b483a7071153d621a84f28d731c1c35c54f387560e72a78c07f01ae027aa77c0ef0261202e21a84ee9013202c404807aa9db0ec42ac84d6a9d70074011807aa9d306dc15142c3a2e2044215ac2c3056a1832a73c06f00e6135c21984d8a9cb4f7ca6454e387625386073841ca9bf0dac1c554dd809a0d9c94054db856a0752a6cc0810106169aa6bc3b102a6124c268545d83de5172a6ac3fd015d534e03a8132839300e40e454d181ae454aa67c43309614eb601f80df00f54e561d893948e531c543944335866a4eb2a65c36d071d099e133826b0b4d1d3e0d0874f098553260a98493025d5316025946ea9871b7c0ef54b980e601c41c6803303a952ce16c82eea8c700b405d41c78362071a9e7c0d128c54f26042826701754a4e1d39292a72309a40f3802b01754e0601e91e89be70b14238837e8e131c246f94d559aaa059c67a515583aa09326e4cd610a62357a6c8c59f1b91348e6918d911b6a0ab46934d15818a34526e4c2531a4a09426dcc4651a55367e09c80ed023d35ee16b82ee9a97158c5c24d2d802a070a0e4d1e90d5a0412002cd4b000a34b40e44d5981ae01fc05b41c98b6e0ccc2fa86671a9a175ca608d5e800b0014a5c85b70bea0ccc333859f04a20724a524d51808600fc1294d4b80ee01cc00294b90b6e17d419986670b3e529468f8d511a5a09446a68d4b013e00a408884652989352e1f285d71abd34b61998005294a52e42db85f50cce07266aa8d511a3e18242fa816719ea08e41659475298900160e480049a4b159c9c040058aca16dc2fa83330cce53248aa854f000a3484696860929720b342cf856704a209340ea82d300e201d426c941d013e01fc6a894c11a4a352c6d385d71b85352e0a194b3055235346a58d59299a530a690c15908ca1362002c5b70bea0ccc33394c92972167c304856700e601dc03c800503920944126809f03aa00a49c882cc83930d846a34005a9920eac03c85650b6e17d4199866722aa52e42cf86090ace0f2400282cd03aa09341b08d7b1afa34846b68367043a07249e7837a800b019403685650b6e17d41998667299245542ce83b107ea02648d580eb0a9e141426783ab00f201dc03994b90c12159ca3a8d2b05964da46dc85fd0c0e12c424085630ace07a41b181af030a05cc6a68d3d299a533c09e812129961ae401e80050dbe37249e48d9ea99f175c69f54cd81aa031c68a54cba3d2175c35b81211a7d45561d79155071535ce1b08d72a99352e4a63cd51298b18f46b04d259a4a34c2a61c2d728dd36e66d285d71b7135ce6b9863d1b0534ae0a680ef0221348ea618d2b054e348aa61c2a90556364aa60c551277d52fe1f2809ea42706c49094d1f9aaa059468f54b986be52e2a5dc6910d520422a5cc5b70666167ca5c835d049952e62db85f50666))) (q (q (ReplayFast.packedGroup 6 0x1e3e309878f17c2593e313961b8b5246243cb8c29a20e478a3c7c44506760cf43c78a4695634f7c09a478f8a3a1c4e21d84f5185245d217ec71306010b5616a82fd15621a0c91c8bdd131233a418d878f198148e621d942b0a3655ea614c3bf0a1d2ac632384450d06509c28d851f099e2ac45ef923919852ac6a13851f0a36184c614892b15621e74b0b4c298c260a542d48c2906364a3a614c445099e191c4b9874d11c90b56614964f182e30ac30982d50b9618ccb0d918a85ab1114b2784cf1856305c5cc8641185a0b54600564f85fa30a4341851b284d5936a04943685ab12dc214862b249a1eac3a5872f1b9a0b54243564b82a204c2b0ac5bf254137363098dccab13454413952398e9a29126e7c79d17ba2ac6a1385cb0c66146c2428bca85fb48e430984450a12373cac48ab108560bf431587830e1a1d5c3ce948d231630aaa46d48d06012ac6ac484450a12334c60f897d17a6585418d8ab121960cbc1a98b7305d242daac4c6132c96562417ecbdf12560bf45cc564b983e0a545e95649a40a57b43d5857f0f05591e2d49645a3124c563ce87970f06475c98a561584020c64b0a91f905f156263098295185616a48c4879723ae5622b21c1152c830a8418342d585aa55fa939c6f30561479e08e91e724e6137a888c3bf0a024442ac6c3b72b19373621484b71b9a1e0ab1ed63d228b138c2c48585228a0c02a0fc51d2366507ab1fc51f28991d3614a84b7085218ac309833b261637343a6563d86760a54acd476f8ede10848d3563b8b7e469aaf6c6450cd61eacaf687a8ac730cfc3b942b385260acaaf7c5b52bdd58de3149632a70f0d042e38203270d58d61a19483233558ce3098429096e1a6490a56318f061d5c271562f8b4a09dab16c5c9076e1db2addc3bb2b7518e621581010c260a4c189863909c616242c2914505fd58ae30984bf0c7e051c09e817c8033006436656298b360942b13c5b12a3958963ce872708a1556eaac955b09d9588e3cb91072282503ab10d1890cae16c4532832111f9587e2e2866a85fb0c6c17e561d92e623f448b911f13121e742e58484ac3712143ce56198c262dfc66081012b3918e614986130eae1d743ad87270dee47fc22882b105fe18e42c385eeac2f0c6c32b44858c5212dc214874b254e1212758c33f01563ac2b0ac31924cd584e8c0931eac2355fc660539183e24e42b07c33f265158260f8828c98b7316c2058c88968b58245a2560d836e1832a65c7ab0cdd0e3e1c794cb09e9582e2d283c3078a354401a560988162d52b03c0a1010613cab02c6350c19580e28d9174ac0314748ba55ff84021e92afec045008242eaafdc7270f3a497aafcc2b90c1957de21d851b09e957d6021804105a157ce2e7942b8c6a50aaab0c14d2ac14cae99584de85fb195c17e8796abe3108491355ef8a02199aaf6c783236e4c52ad6d1f32b5a13caaf5c797220e4cf2af4c70d0f56503a9c4c5872711579e210931eabcb0ebc26c55e38bee12c2af0c64b0b9e4772aefc64b0b9e4572aeed257244d14668eb8518ab13307c9138c00996f147cac44519996e489c28c55ad8882110cad685a68a3305cc28c55db82d23842aecd57d0ad944e62069139244d50263159408abaf172c2b653218b6e001499055d5a19e199487955d38c6a173cae8c5210cf5573e31a84a6ab9b03643c655cb80be00d2acec4292b3957262149308ab8f536405055c5a36a570e2ce860c8f1f0a5430b878ea36b0a6c8da55c1aa6a18323c7c4290f1d56fe0f19566ab7b489c60355bb8b921d7a3c7c6310f1d0bf68a091d708560bf2adcc05300aa15d2adbc5a5049d1b760ee86dd0d6d56d603c81e6a81b18aca0655b387720f3aa06c291281956c686c855121a5486e90d85550aa240ea90dd0f70aba41026ddc2911b75068690d81a088a700e401e8452a92f01bca4b55afa2e20452912c03100664892ad6c215042200d2ad5c40b25dd56a607d8450ab4f112c81e47458e8a17ba6ddcdbb281956962e08c9085fb138c2c482fcaaff184cabf530788524c1aa47d1d72282523aad1c02902211b8e37185d8ab43144ca245575841255dcaba917b0499567e2e586330add567625b8450ab37191c3ab875d0f0647fc2c38300a81b184ca0642538b22169412955998422078c0df43f387f60e9c1f95597808600fc125559583b615ba984c629261108ae04885b30455564e0fa81d2ab233c7c72a8163204d563e25b8cccab1b16cc3af558b82d2409a1b5c36b078d452e2e0914aa88b51148d9830aab1347242cd85a50cf617fc27a558787b60fb42d34789a9b2027a37dc2e30df61e22ac2c0e10145560e2c6859907e10e3e1b5838eab0325ecabfc629096e18faabec055073600d2abdc59909e955e60a9812e9b7f36fc6dd8698a177430c78b844b217555de12894f104e155d612894f1264555ce028804f032155c630584f2aadf09cc8fa827aaadb0a7c8e4556b8c8a10ac3c055698a2651322c5c3b90b161d7c8ff87590f0d1d568d3842d0ea94fc62f893f0a567082c95955678b9a15baab2c2130609558e05f808506155586077812ea84b5094099814d0599557e1df84f0a36b182c14e91b509e9557627784f10886556e1e28034aab311041e184ecaaaf0dc4945514f8832453a3d2c65523f21e92a55c647295511fe338919d0b06) (ReplayFast.packedGroup 6 0x301226ac62b2562308225fc215016a09da257cc25186a184c2d491890f2e475cade426584fe0992220c2d5088a527c37d93d525fe590425795ff25e212fcb1088d1119e26645298ccd006a0d1408e84b708820f0c59292f9171a045417481011d8a3b240af922f09a912feaff83492b621e3c51a44af8df6220c25782d50a220d2425f8805100e511225fc5bf068e0d2425782d52306184c2d484bf0f6646243cf879d0e6a1cec3a186f72692274c4e489af011a272a3d9c3470692144421d964125fe4f5448387b50f6649bc01a955b0c02153c253839b11d112fe25782d523061444b2092ff0c264be495d8305136a1f8c48387e10fbe1f74050899b03fa478492f8323012215542a7879f1c4e394c37084bf279e08aa37dc2d51102587467895ff0c2616a48c4879d0dee1d2cac093430df556062d4861323121e74397874b0e4e57fc315829925f2332c21484b70f2255fc07d82e705920b349ce85f1149a33bc08e8573072212229a1d34916e24d0c4eb46fb8c56184c476897b123a047417482910df65602b10c5a92bfe184c8c4879d0e9629349a18ccaac3b0b54440888385aa144446588c72889220644095ff2c2233246998a4a91035874b0891830a224cf43d687351102486c64748819102220ca22561dac222642b0cc637095558463099614895f12bc2d28308abff144c0d595732c8251340c680690261527e61995b1186102361db840b2342452c1e7808f011a502414083910dd2527c20055b18c26593aaced4110f2d486e2d583b708160f3cad8816724354ce61749338ab3715dc94e55958f2e160c8a09190a28b566c8a254cb8a3a4c5e32691b5262d4d263099348a8171e748c553178ac64c5aa04c5cd28154d2e205895aa68b0ba4080831305614c0614a86452c794a9e07a81348cb7196c17c5109863257fa847c59904e936ee0ed82e09a674d0c3a594ca9617172c3199594945f579c33542d585aa2f6a3c8c6132b391be6192930085ab0b5430984450c56502433e9619061e0c945178b8113160ba4148810105621bcc37c850919a619142158d328df3502433e8a2f19d20b54b0c8325281219f45178b8105d2184c148830f1316040415886f90f22509c28d9650945f5024517942705aa58641938325061e184cb10879d16fe1bdc30982e905220ac40808988945f0b54b0c94090cfa28bc22285090c820c9c192830f0c260d4cb10879d0f2e475c585931f16e52c2e31582e91b7528be16a9619064e0c9418794090a3e146c9538a2f16161e74320862b0c2619549a2857914ca23f4554829122112c2e30986f70e962dfcb0e82e9269528be16a9619064e0c94a0486130b9618cc1ab83532c421e742428b69155228bc585827f05d20d1484752a7a8120b54b0c8327064a4a9c28d86132c421e743978b7f05d25842953d4090b9e0b5428d9619064e0c9431992a6ac330b548999618acaf1634b2b51fb8b9e47eab2bd3b707f20eb42115345a23e4d1448b561d91ca4d0c4b95619acb20b54a04867d2c321114b2185092c3a2aec5c0898b02020c7478f561dac320b543158613060e0a3cb2b8cceac330b54a04867d088a5864287957186120c1c2d29570ac330b54b2c94090cfa0efc18483072bee166c3008ce50c265884671965b0f394a9eb0e92a70f3a1c9cb0c965b890a32fab2cd30105a9595e21596478c8a591aa04d40919cd5956037828ca813502489982d4a8131a0ca049654aad746dc21584e30b0a55aab2ac2d5088a0ca4b219657162e0d1c4c38b7d2caa2ae2b2bc2d50652477ab2ac101063a3c62a04c2d50d0636fe19493009a6750246df837f1a654d26174829106424d220adc15b035d594e028804f03115946abf8cc2a69b4d343ce52a7a5ee2df216ad2a705aa19f467356498b6e553a953cbdb184e0a5419e933d0f5216fc95386270c26333cb19d56b0ef3161c3bc55e988560a543239648a54f4a9c5ed531788764c5aa06c40b17654e261df85012bde17dc27652a7a54e309c9c48313130d4e26174833d052a189c32395e927125032af8c225079d4a9e9538b7caaeb0c5caa352a7984e0b5430f83312bde4a9c55c85b72a9e0cf414a933d0f522c5c88c82030601553e1419574a54f309c1008987062e49ce2df954ea2130404b194c898252069c0c6469982021a649394a458816300251cd5f127f51e3e21493fb2cb21eaa28cc3b7254e0ffa16ac61305aa309c3c7851917be594c5e9451985aa309c19d83390a322c6c6748a452212574c66185cf0f1e334c2158633090a32243ab91468a330b54613833b22121e3c51c85192ca2574c22284cf052a18ac32386132cb61e746608429096e1e0c2848de08a33184c41894270b9618cc2d491890f3a1e5c24285189473184c51c96538b52584c8c451098f1e44245ef8bd309ca2f82884c78f0c2618ac19e8ceb19aa594c21582950c8e373e3ce87970f06475c2c291088f1f184c341878f17be373cb2a478f8d061e3c19d9657148a147ca138ce8acaf595c28f94270c26191c14a862b2cb61e743cb914113120c6c66084290f06161c3a3565b8c26585c4c45657867628bc21496570f3a59663a5872f261355fc16c9308acaf184cb0b88e4acab585c4955653ac2e26323c7c78f17be0cec19e8339148a33acae98b1a8f1f1e3caf9942b0b962f74b28c3391631)) (q (ReplayFast.packedGroup 6 0x336c98491448913029c0ed84890852332a244c61303b618ac14a86471b9e462c3ce87970e4e1cbc3c1914108a60ddc25b957f05d6196c2c3852f0aa2153c2aa8dd90912360232dc58708a614bc6f085570ab6376c6c3848981a612243ec81a489130c6c3a3437783b6029c665417d809a012424440a782fa029c32d851b088a19fc389417d8cfa029a08dc67f05a9029e0538683023616ac05386e70c26076c0be829519e2293418d833b251d02362e0808c82fb05cc08d85ab014e1b9c30981db19e20c6cb0b879f0f2e1cd439d87432282488c5908c910b820234677411b8cb6460c0ed8c62814f1b9c34082d50dea029c8f840a980e64b22053c62b082216ac25d81db052a293446288c90676065c29d8c910ece1d943b187610b820edc39a873b0e5e44643619233079a58ac180817d0152029c1bb8205023643f237ac6e703b61a0416a84bb0dea2e2432d81db0c3e232a9d5c0a1078a46a2465c8cb118e532c67751f18c26196c0ed868105aa12ec63181db0a0216d48f8925186624eaa8f8c62b19222e2420682e91ac750bc2994b1180de107a373c1db1325196e3738613088a358c92882d50976520c284865b1fb60cec51f8a132c2e10348f848058ec614ca32dd4831ac61b9c40295d31062196c19c8b108cb7184c14a8b110406196c66e548da3f2488aa41c67d1009358e373897e8cb70c6c2d4865a8dcf10ac4028613088a18ac14a864724a24c04aa586e70cfa1424a418d632919552eaa5862b100a184c21593010cfa520c47552518cfe201217dc29506760bea402c1db24a2336a37ac6130c560ba440286f50c7d4946aa5925095a70ce456952519b9e0b5431581db052a184cab58763192210349285201a44e258a6e7c1db0d0233c2373c42b0c8e373cb0b4405880a480437355678c9618d430684b122da054caadd3df0259552e309862b0856191c14a954b0af25912aa5c42b2a8f1e0ca05548d8856184c3c18757244e286aa41c521284e33b2980c33b2601488e14a9222a62f080c17c514b8b56452a87dd0fb0b224412650cca10972325a939c20b03c9486e1b4838aa21f44648db948c98c312e464e4b87881a176258fc5ab152126d62e2958c91a314cc25c8978918719342b185cd22b91ed629786828f67103429b41db83b614bc46891cc8ce7101c29944d58dde067a220c15f06c50b9619e961483b7234433486830e16076a0fec62108ea11e41c3921a83b70cf4a4f87b308822e1c4688cd9052a0cf499e87a922320c0426a87ab0dfe23444da862b09ee548c58f82830f6a292c8f6862b267a1eb43d5862109ee10d464788c30b1207f437f873b0b7e3184939840b021619cc1ff9317014a0e442c68ced04ea50240ed82e519911ece220833d267a1ea488c87ad0e861cd4468910f130610d427b896109e60efc3d9510f867a4cf43d4911911a255d45604b8791a22e1c19e933d13221ea488c9520970f23445c34441867a1104a4f88d12906184c887548391a232b419e933d0f5216fc31582952c65110619e88d1136a0bdc2209483293f1844b0a548391a232b298bc24d039a582c279527388f211f4265838a8f6b06ac28994490f69443e6568969161f0c6c3f049d18b320fe2468c70b13a225fc19e933d0f524464aba89b511a250744e88ab32c921dac58748d191a21c2e19e862b0e15234646889d119451c2e14a870b24e5234634089d105aa12ec309862b067a4cf43d7868d2bd2234463f49d1936a274461fc43509fe2d1e882859109e5274634089b513a22d1c8928c3e9b9b10449064c3f867a25a4653910f267a1ebc346920d14492d1e4da9125067a4cf43d4911913a21a044da862b052a25a4aba8c3f0c3e2d1c65384b91b99443e2068411186d373644e889b1932147498b8caa968f4cf43d7868d0f5244643d68735194e311c55096491b9a2d1a61fc33d267a1ea488c89692aea26d43158295154259245b18313168f4e1c58249d18d022d1c16a89b509760cf499e87af0d1a184c31587ab0e5e18fc17489d10c3e57bc61f4dcd8b56520c2c4830093a3246488789d0968f26d45a3861f2bde1a046e682d4a907104429d8167079d373619e933d0f5e1a3425d8c3f8a662dae2068411187d2d062088b40968f1a0416a84bb0c260cf431582950c8e4cf43d5872f0c7e0ba4a418b472222133c6e68b6aa9070cf425d933d279f1ebc34693e2a6f71ebc34688d0a68b0c5c48c51458c8e184c2159144a6870ebc23e52738602160c2c4954aa49f0474556521b821a01ea8f0c37508f9220698e8880a237082412650ef897214ca23fd24f223611fa764d17908f51f8631587e09b774b2c08347e18c221f82699c4ff10152726289880a936b0c3c19e82951337520c99e48d1881a14ca467c20124e5220e31587e0910317148cd48058c260a549a247e1852a0cf42bb86552b2a566a3efc31315a11f7631b95668f1f01c49bd47798c6e0e64253422f845e08ec2d346fb878a027a220c66908821de437d8cd88ef30b5433484410f1e0cf414a86430c56184c37d85bf267a1eac66484290ef21e0a3dac2832a9e08241b1858d04e60b9c6dd478f8df6323c19e933d0f5a1cd48c185110f1d1ece4a889010b56102c1db914b2be2551a3c7c9912436318237dc33d2c2113562e390ee895f0d246994441888212bc26a8c231472) (q (ReplayFast.packedGroup 6 0x58feb1f965d8eb6445a34cc6450856186c34c565b82c6393ab2cd2ff016d4b262db92c8aca30404795422b8b56170c13f86e304550e861d483a0ac8b18b48cd55c1823619342ce83c52b81570e32695c309e9571608d864d0876146c31a95c52bed4aae21592aaab2b1e5c32c5385ab2a1e5a336c66d2c8a17849c25645a336176c336540f8c5e503ab1fc3190b62080438887a10caa178417f46e18dc21e7c32c51fd841247f2b1ec11b273a07940f982caac67536404e562b86521a0a8fec5cf23f91aae3558654a87b046c14c95f5287958864fa80a713c10b1608d82cb058a0b428fcd1670add1aae8fc82fe8d0f1aac3438059020558762909546ac2f27dc05389e2ac2b2f440538c1aaaf70a0437686d30d2a002c0e152138096484a3aed57b0cf51b1617f85ed09bd05fe271875d0d8a05fab09c0a717b158460538bbaac1755ac29a55ff986a029c5f655f187224a2aaf4c14f0955575eac08c2eab7b0d044e055b1a5f226faacdcbb103b62ffaacad107238d2f0660681db1781563661181db17ad56060ed8be8a55b475c9564421a44e1084b0f557f83b62ef2ab6cbfb03b62eb2ab5c4bb05a9552e1dc87549753076c5d454fd86960d1c46b54db862e29daa05c1db12614de60ed89eaa6af26dc97c89f0a32746543385189896a4d5a83dd0991d5a097483d512d8ce246742c19378960b147c98847418e821d8a2f3c31b253a179c94743d388260f4c06685d893f718b4958489da326489a310c40d26da1e64896461fac264db2202c14129f9046e310811b080a32bc30f860f0c42046c4fd8b0517861e961a39614880b046c3108bc313f62c1430f85f10b521e9495d92a3154219fc2cd8ca7113a28941a28cab0ada0e4463685c3015609942068404913b188444e889b0c3e183cb1f91888f4b187c08d86210b52183c3d28a2528164626651918918d9502e08d86210a3e509c65547a58c42046c4fd8b05181e080c5e1861f0b52183ca0587a4a31346243cb91d71b9e32ac4188c988f27475c8a08792a8170c6c4b449fb8c42046c5e189fb023618845e185f12816328c97c93110cfe303c28f851b194e133c5128c990676531625c8fd893f727ec657540b8c42046ca05879723ae2842a05c61f0c1e462a508c4e1077631b24fdc1db25f2303a08dc61f2b62046a242ca7523422ed208dd40b02365604abf94db0c3e5314a0589fb014e552c5ea85cb0be2146c28f8a31090a1e7450888e6aa975314a0594db2afe5604aa5956d13f5552e30f9581298a502ca6d957f13f617c428d80a70976172caa5956b0a69552e3b28763090a1a2c508897493f712ec2e585f11842146c28f8c1913f612143b2954b0a69562e1df84f4ab035314a13940aaaff187cb0995758b524db2a05d4db281555b60538bd4aad7065c49654c5a98a029c5f1554b832e2502aa3d2a30b3619eaa62c5f9298a30ba6eccdd909e9520e27c9128995b124c267461f8c3e1884656948329b717e4a62c325060d520e5f280a7186150be4e0827f1355502e5f380a718654f8e2e085c315f94f3e49e80a712514eee9e793faa55f185c25d8627255d495e2d785e50bb6495c8c65337a33e4cdc8ce875b0bca46323cac5b301221e52990c41b21ed4c2e28f9262a61310342d485330f324622276c43509ee13b289fd227020210ac89f52c98666506a954d195250548ae2058fe6a3e3142c87b51778bbe462236dc3bf2bed1ad635a86db2775457603e80aca28b028410c830aa23700a4037810ea21312e494850fd8f3e497a6f0c0e107f5376604180a09b9f10b48a349c989ee27226c3d1410e8d36068bb810898ef03b40e44b1187721d7a23fc34308fd284630b9616938719348ae48cb82c6562a10bc2172ad9049e03081268f0719249904781836e536a3a6c61918ed1bd601d94c48d230a0c88d458784460aba2bcc5b722091586189831714d5137691590408913021c1b5444f8676270a1bdc3b108390dde3ab875d0f0647fc2c382fe833b16c4884417d80ee2c42053c19d02fa10a41bb80a70c2619fc16a84bb06f6113c28f84892c2e0c6c3cb87a122821a3417d8533081a2842244c0a702fa10a44ba444f82fa10a41bb80a7284e331a1bdc0a702fa10a42158cb885d706e40f6419d82fa10a4053874d06ed05f6309862b052a13743288377014e111437a82d5099e12ec3c085870af215846f091890a1e1e743cb87a107921c9c3a5872f22821a34229844f0c7e0bac1bd8715091205f43738691131e067420a853a891312244ba47818c26191caa344dd8f020ddc05384450dea0b5426784bb0cfa137466447818c560ddc32382950c261e043a480a70e9a19f498587830eae4c7c6768a4b118b33642e586330a3e19ea3a6c67d19911bd633f837689bb16141bb864719da172c3198de5090a1d343ab8a4b09ba147c66c46e78c664aa4aeb448986360bfa1bbc48908520dda361c5010cb716d492844898c2618ac14a864709121e0ca0586c28913122422282d50976029c267865b03b6318c208841b1bb1196e24482d50976029c22284cf0d063784280858506ee076c32d8cdb236e1372361c1db19e2122416a84bb0c2618ac32382950f061d940ed86c327c6318a361c2950c26191c315878106ee122416a865b8976184c315878b0c7e0ba43a481db052a2e2430f83312bde) (ReplayFast.packedGroup 6 0x70a2b4c269272215a4a9f455984ba0a02268d17d264607921bcd36102360b0a1aac45908d618320efc2d512cd071611892b482430ba493b405b8a1e562c2844015813a016c69c80151a7e03541b08d3a802b048400a94bd0389071e2c7969a838b016c6a04121813a016c69c80151ab60dd42ce858f0aba34fc0648d0529e215541f8405b838a071c2ae8015038e016caa283e529a20d542ac405b8ca6071c0e28015007e356c1ba86070c12159c2fa81df0d9e0ec40ae84d108fa016c9b4823d22860b2c011810e80b7077c2688445038a0304367815d035e05cc0e3801500b653b424086d702421acc38a8afb038e07146ad85fd0c0e12c40c286d529c60d9c1e483788daf03ac09185588dab36a40638d1289a3071406086cf02ba06bc0e383b103be17f430384d106c2156457d818509611b3e0ef81c71ab60dd430385f508ea06c41d08de31baa5ae4ab5949283bf00140e381c5002a03046ad83750c0e17d41f2809f0a1e00a4a71847b03be0554197810e83bf001400a81c707ca143c060809f005218242fa860729e2194c0e28d5b06ea159c23d8155021e0b2c9b486530d9e031c0ef46cf9b5a18f46d2465386be07122accdaf018e34620e3c1c706ab0d840e241c7838e071400a803f06a25b049c541c7838a005406086090bea071c1aa802922a61564a519417002a07140e38355018200a48a98559000a163c2ce8d5b06ea027c1f881550ace4da41a885550bfa181c30485f50a1206bc0c295c28ab3163c2ce8d5b06ea03041aa8029013e0fc48a981550a0606bc1b080050bfa16541a8818506b719ec341435582aa18242b385f50246043c1a8936906aa0b2a0e3c1c5002a071c091835b06a3533468780c91b55071ea5a81c5002a03042cf802906a20d6c3bf41c5813a351a091c03f0ace1594989401599ea00540668d4c802b02742ac80152d260d6c69c8d791add00562ac8cf50186027400a91c106b6342200ac559038e07140d883a1013a016c6ad865306b6360c6b78d7d06ce120c1c981230e5a0054a6146538ab202741ad8d388ab3071404e8d72836317f430381b10959071e0e38cf4838b33d40e281c7819e02746bf80cd06c236aa0e2c3b1038a030421141c599ea02740e281c70ab215346c441c7819e02742ad8d7e838b33d4067809d0bfa181c0e284ad09562bec2a58d7e838b02740e281c70d9e194c69c85531a811b3e6c185531bc5194e04e85630aba35f42418cc6838f33d4067809d1afe37742a18dde838b158c2b283a483630ea4a48410382aa06ba04ec0cb19ea034c2b38d5f26d2071c6cb8d15238236840d8804f007e01fc8d580eb013a370c02d8dcb038a1b3c36a86ad0ca634fcb528d1f1a620ab4081465380b6030416f93c6838b06c40e2821d28b5071e0629489038e357c1ae81dfad86345a0e3c0c52912357c01f80c10ac60ec40e38d052d26343445f86531a220b6c5f141c78762356c062948915f6344c1b38d5f0ace4da4685803f018201440a9865300f634440f88d0d038e1c941be844529ae34720e3c1b10dbe1b5c0ef82e9038d2bee2b1856515f5522603f94bf1ac91b7636e811e9abf034406996952d9636ac03f94bf1b5d356e6ad8d5f0f7e35926afcd651ab6531ca448d5f0bae0d746a641dd80220772b66c563117d5a9602896a48ddf1bbc14056cb81a2032c67d56c989061a5a68ac0d31a295b1e49381db12755b166918d4aad8718f46884d7985be35e2b60c5670aca013c03f80350c0e18240c080f8ad7f1574b5ec0e7084531de09c8c76ad77145429081aead73378c2418d40ad6f0c6432a56b58a865432b59c15d035d5ac606f81aead5f1504332850a8d471a8c0495313809e4c4ab56c4ff0d055aae0ac96a98762135ab53c56319c55a9607791aaab47568c8a956a388ca1422b50c5fd0c0e14a4291969f830e12b2b4ec3e52a895a6e2fa83590ccd0e862b1856507415a66ab584c2a38307c413491c0ad2f1b2c36486a9028600e4155810300121a5211bc6090bea08dc1668d24813b01fc04e44d581a213541405695818a034468756938ac6159c0f881e8a597042402692caad235a3c5c68b3f06362472b47d68f06420c4c61a568f93320c544a2568dad12240aaffd5ff196952262b2948895a72b4c59f568b975631240538bf8ad135a2461a832312895a2618c83171331572e2b395929ae335c41108d7699ef33dc6b882231ad934de2b3856500ce572a683cd371a0e05d46a3568786ea11ea649c5c119250abe1498315055d5a162088abcad07158c67742378ace08dcac9505985520aac82c568186425472b3fc0a92cfb0ec421155f5971a26640808cb4a487046cafa9242acf7032c0a08163033d59e616a8ca8a41f0ec490756778b5246f23ddc31f06461eeaa1bc6270c2655ac9569436aceb55ac31f56738866470ab38c219017606229a6d34d0ca94afe21692bea1e343dc76083fd21e15106280843b288156e631a843b2cd9201640291b70d1646342ef925ea6f74decaaec5c527f155662e586332b71542eaac955ca7370eaca85939aacdf4e74125566d80a201542584cb789ee202a3aeccb70c02182c3ae550f80aa543ab35c0d90f1e0d8ab34c5010d0557be19495ef0bf20c2ab33c5b70ccd59960808f2cacc714bc204841b21e9598632294010bd256eab2fc5c70cd9))))) (q (q (q (ReplayFast.packedGroup 6 0x45eca9c48358036181490491dc905f15542834829827e04f48614827948e279419e89f8903b104452248198e2247fc3ad87a309c615ec32c4813842609ca408c5b700db092c12881b503a901ae16c8d9e807f3aec1319084803f00f41e59280803700fc00d801f00d601b445e480d8b4a0fd23e7c5a92c1d1f262d487c386724ca23dcc2ab1fe1162e0b18e1480db0794acf4069820212ec795403f807e231a033c6450b15010e1dd889c80833c1471e8163201100fe020806d0f86006c0348067007e010c035885b05ea1f2414687b906522074421827f05d2423482182271c751f2642d81db00da16dc1998d51041a21ba020c04110b61ee60ed886e8f4b16e41fa406d80da230236fc2ad0556391a328c11b225d0b96149938680db01b4308801b0ca220bc17288288ca31e94036c83f0f92006c02086510dbe209c18f806c8dbf20fc3e480410ca21ee441f87c900821b7c328c6510b5216fc00d880d10262064408862f068e185c3e7929c8f73194444d883924cd01b6328801b00da20d44208619108901b600d806900ce01ac03686170cae1e7437b88451052209c9a487b8908b195c41cc797220e471c42d47c9807e010c106832728a91f0e00d88388f4b19443e188671092185c3d247c38b520d043db831b0ca21f242df861725421f0a40fc1010f211ede1a087b68ca3207c32891cc907f1eec43f481f91721eeeace92e68f6f080cb2f466d863219b2020c0410086046c192912e8ddf16fc1a492a08daf45048838343225901160248c7680370114ace801a808b011436b85b1261d1b7e034806700d601b43dd46d78dbe006c36b88190dde219c0ed88548daf011436b92f90dde20443db92f70f3a1bdc9a488128f9f0c843db46d790de006c0ed885a8d4716fc224c5a92869011602288c0865b441caae4045808a1b7c43f889b065a210c00d806900ce01ac036885b0dae0ba410995ef11621a042159436865b4be436b4045808a1124034806b10b61b5c97c832d05ea210c40e82e90f9e010401f8091020237ea224c6df1135011636f889f0c26006c31383c90c8601a4020803f008a01ac42e881f25f2211417a86a3109a20fc7248dfb19fa1124225964c909b1b7c034806d09b2143cafe483f8dbe227c40f92f90d4601ac03482f5108a0104022884d107e010402290bb0796155c85f484d8dbe227c40f92f90d4601ac03482f5108a21341e5804124421544789484d8082011441fd2211e211b7e68b8d3110de21b436f84f711123444b1f88ac8dbf222468885b31a3a183c08d8d31107e1e5c883886d0dbe213241fd11f0caa0c6441f484d8036213492688a2909b213400d4d31842634742fc91c89a3b21b46988d1d1a2e22b400d92bf1145345e68b88c09a6301040228433098a11ea68ec041008a10d427b847c911321b4444881d007e010c1048283049e16444568d19886a13dc27948898036345c68888c1237e222268bc68110d934562df954a9a2321b445cc8b910fd343e23d84350a1534360249264916b55748ca92e690c74454890955c909b218c0ed884c90db21b400d866900d2019c020804300d601b443f88b5084a104442d81db10de4be442182f505d2413c78982ad0d060ca4857486d803619a443686829a171714a1a48b9808200fc022850308ee223e2ab83fa90db01a4020803f008a01b430e850508ee11f41fd84332749006e00d806900ce01ac03692108ffb0894825401b8cfe22d433e88c10c22006c3fe4859897218a431f481b8c224c223fec7fd2ba6222445187d589724c223e5c42d2801006e00d806900ce05cc29781af00da108c3e78197008200fc7658e111f3a05a470c85d706ae3e520ced28b24e9006e0b985cf00ce006c0ce82130f960d5c05c82768f97477c0ce46ef864e1bba0cec7d502e619fc3e5806900ce06bc328801b10da0c6c447819d066e082405c91fa833b01a403381730cfe06bc3e5886d0faa0c6c447832f10361f5433f8611033a2162447c041007e48a23eac7d50cfe19f445c47d58cfa1f540cb806900ce05cc29781af00da223c211840d1f391b168fb85890d8934267f982ad20293416305847c99eb17c42ff847c92cf182c23d46218b52188245fd0312b4e3bc2439c1471e2920ee31a937e903f217405388728daf216c053886e865b0cb436b472d873a4a2a351c85d05d2211203ec07d01861a8c8ae4725873e12c2377c2832b2d1b7e0208045098a11da36bc2090b6e3542359c053009e16942cc827a8387012c0238f611cf21acc36b8e0f0386459c7ab85691ed6088c40f456981b6582211fc0dd22dd070e41d81c3075215a20e1c23f0b72011c73c81c327323e2a36bc6b3008e52bc73c46d58dde068a367c3a724351ace41d804b1ec2011c73c82691ed608fc2eb8f8b01ba0ea420f83e31f2108fe0238e79047e03742b4c1c31f1508fe0238e7900963d8441d8d45047e15a20e1c1c30bae3daa2b4c0bb005a00ac042808722d256d41cf423f808e39e40258f6104d23dac41d85d71f160ea421185511f21070e0258f61008e39e46a18d45107615a40258f61008e39e413481f101b60a340e1835d1ee5070e1208e0f047e3df40238e79043a001c02b81c30da61a7c049816706c23d3a329c0dd0752518c1cf41c380963d8441d800b1a8a350c2b4821d047e08ec7be8f57054e) (ReplayFast.packedGroup 6 0x19fc55c4abf8cfa2b0430891e715562a6c55f85cb285650b455951e78cfa2b0430884b926122a6a8f0c5d721dd477621d8dcaa39b02fc05e802b00e20792897c3c3225d1e6629b87990cb1472e31a9310a37f103454d50c7a2f2573a82dc60d08ea36ce1ba8d5a9ac70c7454442298df208a433e8b889a53184cb3a4ca987721044624c197240613825a3cb4718ba10346224b478822102c6454aa59e420aac82d4a93ad0a2a4a34fd0af218e0b5c83c46999dd2059c6ff44fb85d218ac31f4229a26608a433e8cdb09f61a7c14882e90c5619f41948993063a2a944c982a5195e040434c8d2906fe36ca552c67d06521a04a0e8ce718c610440ff91df164113ee33e8ac284530ca427d82290dc710d45a34229865213ec11485b72aa2199a114c67d195e19f419484fb04521b8c4128e3c8dc74494631899302020c740488f1f1cba395227dc4fb09fe19f4371850104520ca48998ca9189210444b78aa501220c74aaa822b883639420ffc1ff04551b8e280867d18c613ec16a956b04521a7c31582e90c3610446b1469f8cfa2f9a114d1c1237e19f43409679082216ac8e68b6525f22c2434f896f0b86472c0e08aa5012207fc13f86e30451473633e8993239646fc34091c10cfa59e4208956b0df229ac29987670e6a47bc5ae51cb841a19f41948305171147061948c3ea37f19f48df86f9169946fe33e86c317111a7e19496410d3d370e2da85b71b86551433090d09b87198472a4d7f89fe0cd26a1c07725a52b4e9a18478822753d427980f302251a1e569833d068e2b22006c20924e5002e006800b0012001c0b186872825291e18a8a468aff16042bf96308dbb16442cc83dd29b253fa35ad2a523691a962ed85e51b8519c61928d7e802346d48ce86710eb64cea007c6b50d4a02b400780110db9068606181a11a8546d63d7933ca3670ea4a9951b1891e148a8d5c14b28dd46562858dda8dc3187423d422d8b5e0c8c370822ca32706a40d3807a96231914588518f877a0dca72ec0a1014600a49984e49806e00f4724863d1cb93be601b803b007a00e477e8df707d63be23a2c8010c361d128bdc5a926ba58ea159c61905651d162148744a2e7528417f46bf8b5e1afa35ec7ad0e762122229c03700721af422981708d7f00dc01e83d0856700ec01c83150565114e35f842b0e4e114a35ec5e10bbe00dc01c8171291e1af28b7d2e70e6e4ba28afc033036a561c1c5486f8076012ca3c886e8d731ae4177515d83d607b403c8033073d006e00d96a4a29f006c907514380365712897c01b2b8144b600d950ea22b006ca8541fd803607f2881c01b2bb1440600d94caa1ff006ca2650db8036511285dc01b283d412e00d95aca02b006cabe4ff3803655a27c3c01b229d3e1600d91b49ee7006ca9a4f618036511a7abc01b21fd3d3e00d93ec9e2b006c95c4f1180364ada782c01b23653b0600d9102850f006c1434eb3803648d239ec01b0e793a8600d91429d33006c90447a780361e9a186c01b061938f600d91009c77006c8d84e198036472a70ac01b23551e1600d87849c23006c8af4035803600d203dc01b00f5383e09f96c89bf708941108e349bc729f454e831b11ed375630391e11ab5372e32596049b87497426f4dad84f24e526d5c6070bfe180c2fb8ab09b53464c32b41e78b9e172c0f34da58a5e50da6d0c3c92cc5367e06d966a8d0f00e43434d978c6a58726c1c64525551a9e0ae86a68ab3031c2ac437982b20de26bfc299248532de2888cb69afb00ec9094bc185aa2f026bcc6172bb9345e3188d169093102c42442af8c320aba6b9c5b12d6d35be0a7950c9abf053cb5a4d518b3215ba6a6c613260d15a613485689077146c41d4d458b7e4f8a6a1c0c322b934fe08d92d09a77046c96042cb82360b2a168c11b05a10b3608d82cc8c47046c31141c38092070a69cc51b2b7134c610495768e9b19043a64d1d8b32595a68bc42d23cd3446322931499fb046ca124ca1aad632824dac643136918e6322863898ef1914add4b63807a537234fc11b27dd0f2e2d595aa812b08248fd4013879654ec34f8095000e004c00f4b0b86460c7c48e4a478d16446414993e90afa0be2522d38524bd22de18d82fa9003186c9ac47c78f8e200242dc05500a6550a3e3c8b70f8e103442d87c6918f05e40bd8f488de31bc42ac48b18be217dc256485b809e216a3e3c8b7004e0194458838b10f61fc4030805f035e1f1ca5b81971c5a40e41e59030916322c41df952690b73aec02a804f00a2231c1fe885b1f09231e02a804f00a23e2442dc17b10b523060a481470c7d22f62418ebe916314a445848b99f0e0ff47c548b19162013c02887f11d823e440bd90e69163015402790f0859f046c16748ad89264b82451d2192d31227eab58a230972287a44ec151025a04cc25193de91370fe41fb83ad0e47037421146a7a3aa135a1aac15906aa0de21cac1430196058cb4b9172815f1a9c39180af00260e52444c44b16c521fe2d48be490df096ca88437d86ce0df2436c1830259219e1f094bf08ed217632782992875216e86d8eb307fa437a42ad44929e121361d893c08a33170439d840b0a310b8637f862b05d22c2c1704849876e17041ff48458d720492421c25f04ba4202420cea11d32096c759483f8822463c8eb876121dd20e6141932304e2)) (q (ReplayFast.packedGroup 6 0x113c5724c3d839e0bc416441f983ea07e4164441386e24a2a207c4150826103c61e4def9bde032c0698e3e9bdf3894067900c818737bc74780c31c4937b66f88ded1d21504e208840d140137b606780c91bd93a4671580c31d2137c606580d3018a37c2a07d09105b24272a00c0451e89231e463902aa6ef05d47515375828e04ec7624eff809e035c03d4e9fa6ee4dd474f4def819603146f74e699dfe098c7344a8b95322a2a736ceed1d8e05d473652478b4a0dca904c04f010a06d470c4af5842a491c13a4af395e6482457a53ef818e3a429f6c055074e01ea9f4c02902614f8e70682251eed4f1e74381751e754f0690d915105a14e967018ec71e4600dc024813b02ee47aa15ac11b1baa057c02981b31c322b4c15a84d70c6e45429ccc141033d4b2e01c80d102824b2a73ac0471ce94e56111868ea723031c0668dec86e34a4c1ce837108f94e1e98880ba9c1f012470753858ace18240e982ce9b0305046c0967aa6ff054c0985359a77e52141d8847aa69f128409a46af82861abc084477189ae136424084450ee24d3c9d14495875612540a984d6a69714bc32586490d054d163fe8a5695bb0cf41a08adca687192c3268526a677163c2ce83f4857b046c15e860ca09b0aa4156904c9b57126c6d5529ba816250a696d12d25351c0e29f83e31a851c0613481f183e20792368c267295d047e16c94b30e021c0c35886d11a5a047a35cc13905b21ae40355331a5fe00d26d2c42b1b491c2691481670e114c7631b84aca6374c749fc531981220f4298ac40d17414c4e79c8f9b02ea3a12007c25d001d1d4e25c87531b9d4c3e0538954a60f24b496081db0cfa264a969c6130aff10ac2bf95eca5a30e1401a52c18532250295cc6110fa94abea138c2e936b1844b0d4971853225c44a04161825205824b8c9b5255e18043e089b50cfe4ae4ae9892d160a261c308862b0c020a3c4b8895912ae10b4b2349718c2216a4960929b07221cdc96889708e6f10342e083bb07fe1cdc8c552d18c2250cc4bf52c18b5218444c0943312ed4ae64968339120d4ade71d83f4a55f19f44c84425875a1092955d41d0d054a962db8682a54304c40c449b5925a0cf44c9493d865e553a269c5c50b5e0c6410084d30cb2178c4da879e91a71844b2747c1927a1f044698343253b0cec49948d391da0cf446b47c1927a234c94e87c1254219f447552a1867619f4498529da53a19fc472529d867619fc49548d391a60cfc19d890491a7234c19c88d68f8324f415286010b9e19ec3e08611253a238428d88e3285a237294ec61109724c2446e47c186761f043e28611253a249c31484b90c22462c3ce87a10e5e1a34877863f0a6a10540a3946ea53b146c494942d124524f614c860111b2247c1a28349120e251433f93110cfa24fc4a18611127a24ec25c9309126d24f628d893d285a24da54dca9b2ab9458671d9160906b182441a466d840219b2940d141220e0a5419e940ea4ef046cafc47838b9a1e0a939c433098e11ea8a7c04f229d499e09e80ed0552041a932c1450292052c772525d88ba14223a7c1490e9d490e03a9654a46b39fc7ca81751e692b2e530827f15951e562058794a31358ec98c9188a44318c449951359dae3e6c0b18e1a94b300ac89a4a5794b2295a90dc1bb03d148664908953067a24d2909c33912652aa6539811d155148467d081751d15419e83382ab2181483e7e58edf05563ea254cc41115312a2619c83411755295e52b8a8882c3069c0b04e4d819a03440638e2b030a37c271cce071c9a0aac71c513580520a8a779c73523413ba6148862f2bd939168db91169bf737ec89a48ff82d2059c77947fda8a61ff411082271c891ff63fe8e388d331a64714902102d23ba234cc8ff02ca1a62904c40b15f140a69a5894c86030a5410083009e430d1c4834a9988162a62719ce571e42058c8144827904e0d0c71951fb930a24f419e8928a3df1a3c1889344a3cf089c34751bf8d0e2c9a89fc07300f20a3240ec81d17e610345f75135a0aa088c7284e538446394a033c31700cd38ce5f0833b18592ace5598ac706962712559c347069226ba52bca57068e29b252ccab314b12c7601e803b006e38ca575caeb185a2f8419c8b1c95d744d45758347173144d61a0833d15bd414e78c8b9f0696276280bcaf113660d2456a444f867a113a78cc34106720cfc4f64d8384b626c21bdc54d06f52b0680b8ff705563ba255fc60b054604ac25645b39e8205d47464067840216cc0334ab995920d2c4e34a5994f20ce452c4ab386820cf452a4aaba23246dc3624aa18af6177c2714a9b8f5e1a3489a4a8f8c320c544414a8586260b9253ac61b227d26a682990ad05563c6247fd65b1e3120860cb94508d1f23fc3478ac114ea2afc56181db150a0ca42df882115664fe43d491b7222e2a3ca0e931f154120863478ac10d022ae453a8abf15862aac4d48197265e1ebc34691bf0a6d1a3e53a8abf1586208454d8ab903b61844542868f15663fcc37789a895372a6c3478ab2953723fc55f8ac314ea18bc3088aab13520d240cb931b255e16bc55091ed151d299e14d81d28d1f29d455f8ac303b62a1431786f914ce23fc190868f2c3e2a6a555ca75157e2b0c0ed8a850c5e208485d86f91556299c54d84b90c2a0ba4979955c8eaf360c3ab4abf957e) (q (ReplayFast.packedGroup 6 0x169a642d0291eba24ba097c245025e11ac0ac867f09ae4a3440596671dc92dae5b58c8516d6102c62c54898b1e167c128539f82b245c49cf835486e340a47ae892c825f19fc13c967d048a04bca44928d2516135c1b89293073a01d408d802d00660dbc0ea948f0495522609782452912057c0ae8362a91319fc097824509ae0ebc67a94992912524aa4cc67f09ae0ebc67a8d05025e09e4b3e824529321a9c1af82cd032619ec12c9538a9335264a50c18b1b4e2922a4cc18f25c1524e702867a825f509c1b0867f048a04bc26b8153168a5224a48412f86c209141d78cf5025e4e1ca48412f848a19fc1b09491048204bc5a254919196263aa47d515013d52267bf864b29e24e1ca57867519ea0f6c9da54459f6e175c8695007a00e175c81252e58b224b92702c58d2c51232e70288cb1de13816ac8816702ca3812465c8cb1c59091632582450a8e19dc13c967d288a11ac234815909ae01e4197810f005245c42c7859d07e2027c1ab8eb2a88b09142a382790cf2192c7bf9445049208d4a6c85a7013e0efc9ba83331dc9503e7df85d71fc94dd6946940e82734dd409c544586665112244c1890a3e1222a40c20f017551e6325946382a64f82814d029082210344a35445848a151ca31928d288a1494a91872ca88b0914a31835906ae511410e81890a8e4a3426b813704f259f46f7928b25260e7401680bb04ae3efc70085d705021bb479d80490d29518e122854706b2511413c94631cd62d12a31c24528a7147c77243a387560e8aa26c19719c5511e23383faa88b09142a38357065e125412c928b20aa53d4772543582b249aaa0fd4270b9e5622122c67f065e0d64a1382450492507ca33818d284b4e2c5a2541f825e06349c59427168904be13c815309ae50dc1d78cf5270e19ec0c78599293204ba122c67f284e0d641978279048a0564087946700520634a1a42458cfe509c1ab8353065e09e412285ff283d091633f832f06b20d4c1ab942504f22b4c23e84d702a6511c122818d0846509ca2283f7289348f45a05447884641549d29445831a509c1c5802d286b02e45a25425a84e09e42f8941f8cf616342cd967d049e0b4c12c900ca82f082495e540f8c96567c945916522d14e962dc83f6a59706d40eb4c938b7e324a90fd21f25154116822908d05563c0a5a4c02b010a520256fcadf169610445c04adf969210445b9925b16d12b5e56b841115bd14e63b38538a43f123ca1350bd9656103459750b5854200d283fd40f1ed11aee35d8f64848f3db485682df20e108ce1238232a0ab1644adb504f94b21832823c457244a0e2a80cd4e9233207ea773c0351c320dca772cced0b5218446638cd72866323212cc15309ae01e4aa081d4843f087c12c807c9dc34e1c0c74d099a123b8477282a71dcd401656685d89d8740647618f1b055641523dccee30f72401280ccec305520a9c77d4f6399c610345ab4f479e1242441559046963f16a42d68b1e959b2b3479ac27f0d1d1abe85186af217a4b2c80c4ec3a09e3c4c15690ae9d2f013402580471d2d380601c803d006e3802712c1d52742505a6d6c5571b5937be6f78e249ceb013473a4e91891e09e48ac413982723b0c09e8ee480273ee40bb8f3480173d8c00580129cd7149491e94f4968b06245a0ce7b14911c865a281c9881a2d02005c5d70e424e940e48e6b0556088c0058f468027004c7484413a51a104a83ac3751ab6537c94a4f63a86a04ec0a385d71ec53d0e02580491e8537be0688dee9c4b37bc06a80cd1c5537de01c803b006e37da207c40f1c4940367b78ce29e93175c81d4da7a46a363e2eb8fe699ef33dc3474cfb849633ec6d391e71b1d103e7a4840f284938967ad900d283e38927b3cf67202541ce1d5921e9eff17d46ea4f6f97c63d742068c8c9ebb3d7485a8f7f05b641fa7aed0731ede0b5c7ae507385b20b7c8394e8f85b20b7c83a4e7b9d1e39ea704cdf91c1134162fc8d04a86f0ec49de54358276051c7b75401854e047a70ac0f91c2948962b29224a7df44fc92184d6a70f035c03f9386a747035c03f954d01753d162eb8f4482134e8c0844e73809239ca7a9c0491ea53a7e0688e9ea6ef509c2e792749cdf3d447374e7b9f3639ec0bd8f309eb73d6c77653139e9250047714df99bf23a7a7a8c1771fb904267a881089ed718d4a138f6a9cdf4c4c0bc8e6ea6eb05049ba4f6ba2f212c27b3d3771ed53d262eb8e099e9201147764df981aa4fba009c4071bf20114704804500263d9aa12c0c1019a1094715541f819e5002a0bc5670c193fd6503841114853d6e2eb8ee29eab175c80247219ede3c4c3908e4a8393051c0e447178e0a1c5a02ec03b00b907267aa8efb1c6a012407680cb03913d4e026804b1eb539ce02580471ce5349669281f52c1a07527a8cf531ea20ab47b64d099a120aa41558ff49ea70aa41558f52a60310b498053c79f7205ec79a487b8822103443d50a98a6242a2738c0451e8e011c7385397808a3d1c0238e769e8f00e4a5d4873a4ca21ca783cf3d02ee3f62763cf2302ee3b1a775cb6b19c5231e9e388c71cf504e60a1814102723d1a748cf09008a3da2735c0451c1937e67848df91e023a4478341a18342004c73541a18342103420893969d23051c0094df59dda3b947618df51dd604f40094e8fa62605e40bb8e6e9be3) (ReplayFast.packedGroup 6 0x1694a7a852503123a4624a8e75a5163b92715cf7f0cf219dc32583af08ce0c0c83a4e258b1e16741f84e158b1e16741fc4dd594ce0b326d3ce3b25a23b9a035c06b1eb536466ea94469abb4f54b20933094cf299c1644d2fa07243440b38e609a4f098c8364d258c12181c70a4ac19ee60b3246ac67f099d2136a2f818c8f93454490d82ca8f7b411415682a920851e9616d800e813b19fc04e4781809239d229dcda711d111069088f3e8463363c7e0409d813a133a117cf1302c6392a0f3ce3f02c63c220e6c1b303cd04beb3e83fa820f48b476e409d813a04bc2a787c108c6119422a810726b20734117835f06ba52b2117c5fd0c12192c1668e252d8907360e685b9013a04bc22a84630c9608c42cd86750c1a08bc1ae8781049908be0978107039a0f7422a84610462172c1d183730a9e08bc33a93870c96118c3068099013a14eca9c8361088114ee3e082391c4a0d8c7b98065276508c6117812f039a041c1ee809d0a9e1f04232864b27ae08cc118867b0c0218cc1689505025e153c23181cd0a0a041c04e846508aa4d642598363032a1e94676877d0f421a3429d8ce28f4b263ca228ced06423d8a117c12f020e07341ee80990a9e1f0413c846108aa118c32586770cf218349eb820b045e057c9d384d7225a0194773422f825e153c08382310a0a13f404e836327664a3477241cd813a04bc2a7827908c61154083864b29e2027c014822f0ac617f4002850b039a147c7fc94c9168908be083812f0a9e09e404f808308aa08bc27a87c8845f041c097854f04f2027c041820f29e20274231864b0cee19e42d382410b6e142c28f8ff929ca0d8c0af84d7251a2d1204ec12f0a9e0d4c1ac8463020e092411a823d08ca11549ac8445045e0f241ee884d0b2a17f46ad94b10cf602743de87a502822d8c6ae484d8c96169c33a85cb0cf24e1c220c18f25c22d12117c12f0a9e19941ac8107049208d413c845529e2142c04f8029078a13d428f94c926ea2d120e6d4b70a1613d4ae185910b4a020c7c293f7013e01c47124107820e509c0978107039a11045608dad109a153c94684d702a6057c9d985cb0ac6119433e864b0a160a0c28f84e92052442c1178ec3118e0b2446a4ac18a9e4a3423085b915820fd4748928a95834594945484d839a04bc2a78107251a4ecc23286ac8f9319f428547099dda05a47154441839a04bc2a78441020d1ab638492292bb63b2a0e6c12f020e0cbc19381cc8b17162c76842539c2e058c76941cda51a1154231928b0c66192c912839c820f041c097825308ca0734384898e839b07341298fa284b305940b38e0284a704bc2a787c10cfa0734083846506c253b41af824b1c0a19ec8a88601264e0b340ea8259036a09442dc8eeb1eba434c598892d046f0c4c1908b9c839b04bc230854f020e115423184650c9619e433e82790d5a0d841ae82830f9213f412982c9059a08dc0e6829d045e38ecb29852484a716e433b864b1a4a094cb3e83f48f930d8433c86770a9e192c426850b09d2147c05e87c9059208dc11747c99b223baca7288c714911ab6097854f0f8219f433b8461020e11542318465088a192ca4492e5049618343c08e25053a0d8c9e08ff92766060c032922f0d5a16e47a747c180f24f0a356c54f0a16147c7fc83a308363d4c35687090f8240a47eb46ad827237bc7008f5b262647a49148f9d1e621ab49338f54820f0d5c19781068f4b356c6978d27028e2d8a083c12f0a9e09e4b3e87a5025e041c230854f0cca0c9c1a985b907ea169482a82d3283e09643e44107865e4e3a076c58d0b36165493b824e80d704e47aa8f45009203b48f486ad0d6e041c0358ac0a71f04bc2a784550cca1e94285827906b213d49c7825920a94e3e0c6944909e91e96097866508c2115423184650a9e192c33b938f00f20ec41ac832f06a60d5c71290550f4a142c28f94c2a71f04bc2a7938f0cee04bc230864b298e16e41fa835708aa118c2ce860d0b4a16e42a7824f24ee06dc9e181d4a98f0cbca634dbb827237bc7008f5b1e6201246dd54c7825e153c332850b0a3e0d6433b845508c6119432584d706a60d5c03a8e252987263ca61944da89a2922a61cf9d0e42175c3dc54bb86aa0aeca1a54b39492338ca4cc1971f45514e0b38e20a747245c4c58315127d4e7e80885d72071210e42188409ff3156c3534f6f82161cf277dd22d1db137762eb8fbe9b7703b46dd4b6b9eba2712402c41b16d63772122cefb1ff2058c71a423b8b3e0932097c12f0a8e08ec23582450cee192c402852523da53d48f985910b4a0f149cf93f6962f338c4c78a491dd6065c81c4805825e151c122857904760ad60ac90732516514a11dc12f0a8e091411d82b508834a349d9844109ad0ad60978547048a15e415a94530d4d1f265f18f6f162e339461387c916f90ad611d812f0a8e091413c867906c6057c26b807929220ad44028525086a2b4c08d82f4900b01e433b864b100a062215ac64b295e01fc9d182090efe0ad4169480586c63dfc17a86fb82364f8211dcf7f025e151c122857904f259f433c864b09660d841ae82830df652bc885953f1196147c11d85b9059240a4761891b1222245c40289148df704bc2a382450af20d8437d928d251612541ce81892a46149237dc279131e3b9446591ed0df653d2a49c2310482)))) (q (q (ReplayFast.packedGroup 6 0x11a411743af83ce042433f82791a3a19ea084c1e70016151c08441e783ce056433f84d7251a002c2328dad1ff22c5a1b8cfa128a63f4a0f3c00b03ce4b846d68ff9096619f433f8279251653cc01680b91cf63fd478588da83cf19fc6d6800b1ff201ac1528445096609e40f38455075e0dc4207835d0cfa142c97086ad2052236c22c923d09e911666f78e091cda05049cb440f875e1f04035809d1ba90dc61d781e70f8209e46d6800b1ff201ac08d864b096619dc33c852509fe1ab481488e511b6231c9e080b9017a0dc41ae8b48875f1f046d6800b1ff201ac1a992e1048a0dc47758f0a83cf002c7fc949106a6002c1d7806b023611f421a852525c233d43e082791b5a3fe404e83572622091405e81e719090ebe3e0806b013a0ebc26b815f1baa01ac3e083af09ae057c122867d00164b8423083a31b5a3fe4152844509660d5c22c84dd2052236c2078f5d0d5e3b1a22cc3af08c2002c2929523071509168a8921b059d002e122800b08d21194117c8dd07f5002e122822f1c56002c2a7888e801708bc9468e2b0b9618cc03582a5088a027413c87c109ae4eccb3e815f02a647e46ea83571bde36ec00584578b160ad62eb8f0a845f19fc13c967d048a24441d784d72766054c0c683af276609e4b3e809d00d609143e084d702be37541ab8153026e0dd46ad845708c20e8c08d82a50c9619dc6c892772436263c7a98def08264e7c6fb85d70d2608bc7ae946c848b19fc122815908ca36b413c87c1225a4a2c22c82b506be263c7758d2e856b091422c815904f21f04896928b08ca36b404e86fb06c60ad4a7781910ad23bac7ae8d2f12591bee12284590cfa056426b806504f21f04896928b08ca36b4035809d06c20ad437d82cb0536445477246fb82b253bc13c87c1225a4a2c8a881d3036a507c7758f5d125a33b43478ae1174e0c8c0ff42b5848a19f415a4459848a05641ac845929de063222cc06b0236091415d846508b2192c33b88050c19091633f824488273b2c808424580d602743e088ad048a104c6ea815f0df618045ee82d08df7192c33d818d0b2a1bea209c24500d622b43e0809d06a64e142098601059e2f760e9802f2a5a0632209c11b0c96518c0c6424580d622b46d68173054a111428f82450cfa142c4659029082625c4166815f09ae4a34285949088273c8c8158d811cb1091628f867700d622b46d696af06a60d5c08d84130c963dfc0b9811b28c637743e082a5088a09146dd8efb131d09167bf845708ce49dc90d8245190922b63e0809d06be0d646ea406b8cfe01aca33845908d6056408780f122ae11a423288dd07f622b4014827901723fe45a248dd8aae5aaa456c67f115a01aca33818d00d605643e08dad08b211ac08780f122ae00bca33835f03d24032456c06b08b211ac0ac810f01e2455c46e43958f825412035c39500d619f4a1392631dc901ae035867f072a04268f6852480d737ec33f806b021212549458bdc834319dc9f041099bf6063403581731bf619fc3e08395088a027433b86ad115a118c22a84612a0a1f0432582792cfa4cec306929906c64fbc12b81390c9619a44c7928b2b3e53cc2b492251bda0bdc6fa819f0d8e1b2436c86a9069a04246ff81a11e4537d66f681391bea342473848ad872a19fc6fd806b0d5a09e4b3e83fb1c56263a035cdfb0cfe09e4b3e867d072a0274325833700d6054c26b83af07f64cec23193e10cee22b2735d427131d01ae6fd835300d619fc13c967d06ae37bc04e87c1072a11144c78e2b07f6118c22a91572532002c989406b813a19f419b8dfb0cfe09e4456867d0cfe147c7488dfb0cfe09e4b3e8357013a0d4c0b987c1072a111446e8e2b1c020fec231845522ae4a647858def0bae162c0354e2ba5264a2a46ec51f11b937ee33f867d072a09e4b3e93b3075e4a341fd84fd1dc924461fd84fd11bb19f477243958cfe0e5448888dd284e2f76356898e922323746d6809d06c2244256fc7fd0d1d24469d9928d0f820764775868f1bf63eea46ec3950f8209e46d6809d061e0d6446e86650a160cdc1a9891100a243fa0f3d42703ce3d9c2eb8f5d2076065c5ee41e79fea3d7481d81e71227267c13f89b092231d748ed80bd1cd5237613c8359061e0e543e08dad013a19f41a98357066e244497088dc922309e44564245848a4e7a46ed1db042e377405e8e7b1c5522b68ed818f031a02ec0a993e8872b1f046d6809d0c9612cc33b867d072a22b4231850b0a3e1a9c356902911b62394a8288dd06c52396a5294e491bb39ec8fa856900563d74aa48ec3121922b61ca867d1b5a027425988ad119640a456f836322923b0c48889171226341448d48db91d6239446e88db1a0b18449484adf82be135c9469490915b0e5433e86790f8209e46d6836127661a9c1af8d6f030a0ebc946851f1a0a0c1c93a81eb190a3f9456f8af3103a0c4c83d43958cfa19e43e082791b5a0274187833706b20d4c1ab83950a16147c4568eed017a02e40168b4929e64a2a785cf9d1db2058c70e4eeda32e39ae10b8e7b1fea38ae0f28f5d13b6235c4d881ff133d0e561ac809d0cfa0cdc13c8e2b1cd6061c1ca8d0526824724244c21901750e5633b8f7f0cf20274325846709120c0c94a4245848a08bc79483951cc13b2e72181631e1538ae1ac809d0cfa0cdc7158d052392) (ReplayFast.packedGroup 6 0x5abca12933a9a6f19941ad444f889e0d1c80b48c7876204bc02286070c1234dc4638d2101f134de022812f0cca17f42ca849306b5231e1d8859f0846231c69b4df7a78e39fa1c9c963126e076c491436786ce0e4a697d27729d116ce2d98fa2968b1c4c2844045825e0114332868306b2487cb3f8f0108c610cc5a29487031d2d163418b4509261254ab34b178a420632022c12f008a199434192390a1519d6a688192808b04bc33286830c6a011424981530cf6115c9ec8675092a124c246805b08c6559a22bc4612bc9011609786650d0618d43258b170916123c28d8679008a0fac1f783dd27ae14244e8837308c6017c30683031a5d011609786650d062c5c290851b243e2924097866506b21424222846508b2115c0224b17825e1994341921f0c6a2c5c9c3835916892c5e09786650d0618d433d93d908c23dac21d85088ee3356c1ba93bd1c2a106a392d17128d113be21d9128825f13bc8f9812f06b213bc2fe85950ee2131c392867b092632b42b1859d0b1e39ec780938b11362c5a392cf7f0ac617f430385650d060cc4a3387248ee31dc42774cad8ac62922463cf01277a042420d4771acfe52a2277c8c7025e0d64b0186831bee198c1998cad0ee210ec32694f509de44a42cc84930922106cae394bb020e40ae8148ff99f3a3cec0bb8fd68ee304bc46383592c061a0c6fb8663066632b426484c70876193409794f509de44a42cc849108363fd4ae394bb0ee132b6b01843b1ff202a42779527195a48f473d4ff9acfe10ec8948a239fea3f92022c459002603442eb8ed9008a3cea46cc2d51445235e47688d903b6235a463d40f2cfe3fe409783592076192c31a94371e02106c81585f9118e19ec2498e7aa05718d432584c9205540eeb3f8ff9025e0d646fb86830c9213247808e7b092e556a815d55b1cf53fe60978ff90d06487c524500da276478a7fcc67d0a523fb26d4c5bf1b51382696f8e0890e705044394e4d81aa3932227c339089d0c0619d83009ddb02147764c3d865e30f236ec1552d6116862d086dc9a7334e48a141cd83de07323aec51f0eb902362d5808c8de3012c37845e7807655ea1e9c3430bcd033e2d583d2803f033c00f4ff78c324d327b3c63722053d8e326904a9ebf046c880499b8686266a75cc34b0686405a392c5290e492746a6c89d09b1f0ccc0514597809a011c75c412f825e165c33ac3591eb61a0c2e794af1e2d165e09783590666534478b412f9b1e04bc7b1846b1ebe3d6c34185970b2a19d4a5d4f5f86b219242358f5f295252ea7b1c3591ec6363c695818d0a421a0a7b1cd8f06624d827afc4911d9504be20d812f1b1d3d1e32c86172c4904be1d88f5f08d204bc0738f469ebf056426c4f4591e6076c4784d8f86b2363c7a2810720523f923b8c10709263ca43b88f889b1f0d646c74f5b8d063d5631a95d09b1f3d1408393b71b1e12442478f498ada263a7a3c0dd1e2d3d167988f011e2d3cc61d896bc9e470dcc6d84f178312124c0c74f138be2578a784cbc12cf13c0606e967c9c5338a41118ff68007000ca4a4efd8b7241541fc4efb85b20b5c7af45fb8bfa17ec4e8c9d122a53bd6b17904a9ddb09b48b14ee583b62f52765c3311d8f519c0c64d8f9b1e42aa74fc58d0b2609ca748cf4920253a1e06980d11f7539d6a2f818a9ce354b40c54e6f9dba3f4c0b28fa09cdb051c09d8f709c574c1c1664e09a73a07b414d82ca9bff53a415181bd049937ee78f8f17054e3bf26fcc1411e2d37de32f86829beb519c0c44ded8a4647b420d41bb80a606ec6d34db19ee60cdc10b90b48eeb1dd42ec4daf8b5a1a3a1aacdb11b5e0d526eed6410df2043a6eacdd503b136ee01581b90efd36b689992b506113646750945a9b0310d427a4d2f812e026c7b983369a4f30ac1898b80918f16542338463118d24462d485ab12a1030e48880c299eb153420d4c85a7c2062a5eec81d04062bca3dec7bd208903b62cd858d049e03b4a74445588aa40aa569c1b903c9299e1df852493a316e411a85a68b17162c7ca47bd8f7a3c041538ef4922303449c848e582d2387246eca672a363dca46dc5b904a12356105824e918f16344e848ad9d3e37e2447cf091e8e424435c909c90870aac35c43afa1460ebc0638eba90833cec743817b1fad20362e780bc900b254420589608f4b52dc7509584875f0ebc851471da8be062237dc46b29751abe04f824929b108f611e9584820f041c7d0456990862104693909e8a773bec81c44599f3a175c7ca44559cb2058c791440fa73a0b3a1d7cf89217e421475d8231827a1e92117c5931019079e1fd802d0719057613b946b101904261e080888017002c46a409da51607a2005c67f001501ae14c91448017002c04e827900d6454c01694f30052534494581091ff255e47d194b31cde23a2084c10902ba04c40c94109a6fe062a035c5470016027413c80a323da1494035941d22a600b4a798e7480d709e48a9802929a20d649bf818880170424a13823100d6002c1d781e7045e118497093d90a9e1f0413c846502123fe404e8dd506ba19ec30082d103a600ac05c86ad0a7508c61d7810906ae08c21d7c5570e3908be0f3822f075e18cc0058ff9292219fc0f393c5045e0ebc30085ff00d6046c569863300164b840848ff904f2135c0af82cf06ae507c05e94a0845f)) (q (ReplayFast.packedGroup 6 0x2d824a6cb6916e650cc5aa492b982e363c600491791fa147ca138ce291fb316447e898d1256470419481df283a253247ec92b0df231644c589171256299489988fd0b6226344b986190c5a342c4ad437786ee138a495c92b18b3309c62c8229184e1be462c8ceb272e2af42d88ef3198a2e0c9c88cd5250a1e5c8eb8dcf19151d36318874ca72347b4b3c4ef398b2309c1148c5d19d629947798c8aa21b468439a879f268d3bce88691330f3e3bcc55e52d5886e4b5272bce650cca395a62cccbf271e4e443418c270b7e0ca4a0e8ccf085a469c3d491b7231a31629cbd133184d4e4661391c10d051ace1e283c30d6547068e0938f85aa329a359c6b30069416ea2790fe9d9750345d24647852618541bbc64706ed15e619985789ceb17f482d4d8fa866307a129c2531f2d08b610081c104593216194912a82a7133c13c8153190a507432d8333031a063ca3394d12389321613c84cf02a6321473a94f11d960dc2642ce6f1b1e47120a9c61d08ca141433286ad29e232140a9818a94cb44cc37c8a649bdb2d1c6f68fe4a6ff359484353799a3e35da8e2c1070cca1ab28bec60127c139c60f093da9c6747fc3d19346823304648e24c858c92141404f80a329e200a40028e7119092a9655290b29c0f1404aaf48ff9c6623fc71781651c0d08c60638230a0df097c131906e816345f405850fb89fe43ea9bac0bb03254d7684685d7215d4d662d4935c8d5f4d6435780a2a6b30fbc4e8534da3920cda99dc64d0b2216641df8788a66b12ec634533183e64f0417a4ab182362ac22fac5f50c0e5a1c6ad53139ab60dd499d4ffba03a3bc41558ffa98c312ec63042bda9120af41254dfd807200dc6fe505b8bea1824303905aa60f12e46344b6789722d9a718cd090a623b0a36fcdfd0dbe38c2979c4b9181134be7ed8d2f1d154b4679490bf05524342963c4bb097210346345251897612e45af50e3a3be59626d9c5b9276a36cc1fa4f079e0e3e7a70acd5b06ea385284bc20928f92e065c08f9e9d133a247ec817b1e7941f60bc8fa09bd737ac7d14ec5827e05140a58ec4a0a70d148294c119822438a757d09b1d5e097483e4f8584b651fa7a8d34b27ad38f67ee81791d1937ae7a88f4097033f640bc8e88858b0b145c085231bd52e068f982c5858a3fb24a6c973129a34544be4a659702299484b4abb9f0a0b32162c2c51c7a148a162c2c5184d29965c08321064629924fcc9f915760c8c18d8a8295772aec18b8c2a9a4f07b42b44a99a746349c9d1831b06422cea546ca9915192fce5f98c5d03b62e92922d24306c527e64c5952511f9209e4138c2d13f20d245cc521b86ba0b2a84bc917063e23f25c0cabb13160c745c04ebd8c320a4c35542c5858a3fb24b2c4b912c9394e071921b2a89089e11390571ca6425a75dcebb1d79486e95a83e6a3df0d1c8dcd1df120d3d261ae90c4858b0b142914ebb9d7614c47494d518bfe11d2371d0c50c7a43e2162cd510d064494371921b0d061b8c8928d510c9a4b1c8138f4906ba4dbc48491b924a225c42c6859109e617fc16291f9131d46e6a1f894f08221a3c11090649e93409c3718e3d0c9a47bc08d92511c5646e42c68591260e13cc2ff82c323f201dc9228f48a3df47bc4a052c7a24a106a94cc43523da581a188c94312360c444804d518c9a1a0c89296670b6e4b2419a85f10bee13cc2d28599078a4fdc1698d51131e39bc1b8924b00de1e22824c07720914a561a48343123d4a366ff860c91db241ca7e88eca4cf23cc19e88f0a49f18b4916c62f124d48a62d485ad1201487e4cc8b0b120541260378422a02f0efc20d4e418626301271bd68f167e0c6c5c64237846e2c9a53bd24f14ed089e71b8e41044e412271bc225044238da6f8cdf1202d304675e81792079287eb108a1e95ff12ec25c8afe91db23b41a2893295472a8c18b8c10a43739bc72e8370a42f00ac0e95211875a0ea41b941cb83960b2a8ddc5b10d1d46e616593f10c1644bc279427583c609d28c3c34306922e728b2c0a717d1458e1918a5c97ef0c647a2490f86320c7c4874ba997522fda848d0911285242687190df0a6240b21a5c909069627f28abc61126690d2e1a58aee92130d0cade47df92121f7c57751498b7e1dba8a2c4bb10c51d063a08532a28755ac25c8c9e905339b44148f4ca04f4354813853121a1440e8819040a277082c01a5103a1ee14c487c49b993fe27b40538a2a936726e44d880a7136536569bc89fc80bb356c02e8b631b2944065929217186942d6963955ca13f315c84ecbf103b62e8a613cce7184e076c5ed5091a8162662843c6fb26c1421662e8091157924fe8428fa29257263449581db127d39f6852908704b6438257bcaf704b6097c73e4af79d0a09747d64a8995ee2a245fc50859dbe058c711507b92de251405389329a5f05ec79f48d5854634bc46a50758b6208043554e439f423cfc0bb8fda9c5b390c80880cd1c59390e06880cb1c8541b6ac68ce0a097189c30a932f05d24bca822c59d2351410e8ff952886070c0c30650098b5e10243cc4e299c524022550c6591542195a81dd1b92376195a7b5d107224d3d6e95687609a6f48f413348c7878202ea3dfc5990b1a0fdc9ec84610a1104be2d49186808b0d5c02288c706b2158c09787bf0cca17f42ca859d1a6e124c7ad86832bee) (q (ReplayFast.packedGroup 6 0x28420d86ad06be0d8476192c7044e2a2a276c1ff176613b43738b5116de2db4a13851f0c221d2caf887368dcf13b45d981ff0dce2d6c5c594270a3e312c5bc46e783fe4ae4373474b96ce206a373c4ed176607fc5ac94270a3e2d4c3148611097210b48c5879d0e961b9a276c8c509da332227dc757244d13b65d988c518f207fc27692f70f2e475ca3944ed9972147ca138bcf06421d7461788a511764bdc3cb91410f3a1cbc3cf87430e6a186427d80a72446130464d84ed2616313a462cbb3181630c40ff8c4b118a33b23a0c4b50e81312e2068752986307fc60592f70f421a34607c40d21dd302e6478bb3181607fc97b879d0f2e475c3a583210c32303c63f857b26fa30861c8928b185d303e28f942725ee1e743978619097213ec5db4c0b8eba4bdc3cb91d7291631fa5e8c61122112eee1dd931a97671ed40ff4ba18682410c98b4a759826309425a8a7496ef522c6414b73883647c23a0c74110012dc61f18f0a96c310b46884b55862630ba5a1c61509f52cde18b8aaa965b2cdc0538b2c967b4fec3d491b7263e326258fcee518412c4e18d9162960315846b14aef8c4e4ab490a4ae39cc63cb4332816921ad2b265718aee950b2a146054aaf8c222a9e2d48654953b309441f8bf88fbf1f7c190831b159117ae54b85eb16792a5e18e831306422a1a54ace450f5129ae54b8b0b064229aa224cc2508922f62531c5b91ea2094252fc0a12236028a3cac8fd0d0207fa3aac18d28ce47120ffc8fd0cfe08b437c88fd045a07fcad091330f2a298c52f8a950776170454b875516252a5e5c6831d15892a565ad831d1539297e19183210b5229ac8de8a5e94c723f4116913303fe56843ca8a6319922a5481d8cca952b4d1c3cb910727f631f2531ca6319e258ec3d491b71b9e323a531c5a9268e1f2c3cb91072c7632423cac79514c62ad418e8b7894c70c8c1908a628f2b336c59c8cd883ff08b437c88fd045a44cc0d58a9703fe477c3568ddd02ae49120ffc1ab22662a5cb298ff3061e0d4c0ff8795199a31f45b88c53155e469497a4795954e189c3ca903b2c3e314458a8aac8f2b2d4461c8a95175e02445b041ff86a60d5c18781ab2ca63fcc0ff8b01085a2c7c5a187cb158a1e546334b43992a496c6224b018c5a10b42df91a723ca1ea48db918d1b9e310a54bc0a101465344014806f254107fe58f8b0116aa07fc109898b26821734a788601152e49343d687a90a321a2c62a92f716852a5e5a98a9717622d861748e1696272dbc18e8aac954f32ec553832316252d566708c8318ae443455b498b8b9a09da0ffc1ff163e262a589ccbb18ea2a9c8868c4a952f30ec0488a969603324c58041ff956a2c4c64081ff18a92c0666f8b772d0233721bbcbc9014e325a033c3b900ce0c5c1bb4a85950a2c025a6c0a7176129be0ed8a6e8aef2d946528c73062615da58ad18523412c3e2f4918c845b23f4340822c8bbb076c59545778c5215da0ffc40b03fd0dde2ee837695fb18a46228c570aee2d32572d615193909d6108827490c321848804a69831e06346958855226917ae189831714d10dde2f485e30bd60dda571c1db15c529c60ed8ba093934d64aae493d814e2b92495c2931255220eb088c728edf2bf40ed8ad8845b23f433f822c8c63468c1e5422d8c6208b46774631845a30bc1169581045a324c61785a906365472116c8fd045a18c43b78ccd183a32f43f0c5a90636184432a44018b82102c1e5837d08011dbe3b785a90fc230548de8bfc8fc30c6c3f0903b161e2f223f0c31b0fc22eba318cccb0c621dbe60d81db17a118c660c831b139255fc30b8883179908b611688fc8893488c58a44298b52455a11bc429233908b611682370ede33c211bc2371866112411bc631046e18445b98c028edf076c6184577885a191c6e74449814e32442248cae89db16a41db840b229646841e7808f28fd112618d85a90f96272466d4429a8521ea211bc29506364a0419e85772b2908b65f28237045a2f9c5aa8b91249a1ea43459575172508b65f3822d172249343d491b70d16373c5cb851324c64b9c5c7422d863616a42df87b70ede08b49ac924c845b2ec40d5851309da13dc93195730b220f141e1911515b22e8449e8f7314e208b4acc4237846e11242148b3f18260c845b04429846e11242144b69a52e1e42214c31b0b522ccc2148bc6889318442248b6912e62dce2d4942096d318445b4935b24992da659a8b6117f5112618d862d0c222da42e2844896d32eb45958b618b5210a62148101096e3d1a495c1012c6d08de11b8b9f046e0c6c4e4892b17b108de11b8b3896ab0c6c59cc5a9131716fca8e497d8c2e303a4b9c32106362cd24adc321129b0c6c59c492b8b524d1c3e587971776441cb1d4237863608da47ec585131223f433e858512b6262c47e94270a3e25f42d48973085a1844a184917a2a241522c2c5850cfa23f2170c29105c115ee32a857b09c1161616a8ca70b0a33a42c288fd122e1d745b0458591fa245c3ae85630c6655643a6858519c91d369518f151a7516162d48611129a4bdc3cb91d7199e32fc21684e31b9e16145aa874d1765245e67289170c2216a45b4831b12552da62d48611125616a43088ccf0cab19543cb91d709c2137c2c485ed0d552d862d4861119a23304a198c8694cb042c07c498d85aa) (ReplayFast.packedGroup 6 0x1efe7db8e4d0f7d115ea0e8309060e08bc300860b08ae4e4c25647bf9f8637f417482ed0f7d2b662068ad88dbf1b7c1118fa48f7f3b5479b80fd1a1913b678d87bf09d92a7654e8fce95c73f3c7ce81671c392b5e0d98dba95a338c43ca4acf95f64c4a555c23120f12a767ce81651db129d68ef967106111efe0b18e50839b416478f40ed80d248e40e6867f01da19f428487be918b0b5458140ed80d248e40e680ed0f7f01a431a8521031a063ca339387020d1d5e0c694671cdd03b603481cd0cfa19fc418850b0eae0d5c58b812b28ce03b431a85210cf6166c0c791c9270e17e44528f010f7d22962198ec92b9d03b628586350a4219ecae98337031e10cc2ca86350c964e1c076860d08c611b4ae7865327b11d5e03486350a4207340c694671dc21ab23a5d46728ea12aa3a2c04d008e3a9a093d24b022a4d8409341cd80d2574c3ab88310cfe19f40d4836106b21d1456792390a1201a431a85210cf6574c3a581810ad207340f581ed276236ec7f28d1d0e411d2e03486350a4219ec2cc858d03264e1c44d841b0e423f923a2c0690c6a148433d859b06b20d840d4867d0cfe20c43ab864b0e9604aca339239061223143a28f31114a2dfc0e48b72918b0d6403486350a4219ec2cd8757106219fc33e95d303520d7c1b0874b0612519c09584332cda165446284c708c6464c80c8dca918b48e431a867b0b360c2421995cf072245e48ae847b0c1e45645be9445118a256c20687371cfa2b424adc97316b523164ad8b788e971d2c03448018c3a5074823475780d2574c31a8521106219ec2cd85990cfe19f41af836106b21d5c028812b28ce0604afb830916aa200428490b121963c7c84c8ead0202097c1748ada900301a441895d30c6a148433d859b06122d540d4864b100242c43a28f31114a4b4486590991d5a097c1748ad6914b16542cd93b72b062294233480180d210cc31a85210cf6166c18485992bee06a42ca850b10023cc423187bf1b96229652c94e90efd200603486350a4219ec418859b06122d5440093b128892006034883108661484ae786350cf6166c1848b5523260ea4a2246f1818e1bc23cacf1d0556415a3abc35906be01a4290867d0cfe18d433d859b061206a40348521191220c431a8b550e96528c3ab8509087620ec2588765a5da44b23abd0b121963dec78f82d902022f123a5c6350a4220c4ae98433299e12ac1d5839f005a4dd23a2c433218e11da00fd023204a389c7a1801e8e8341ac74e46e3a9d251520e2c0e1038a4f5a1f6c6e307de0fb423b46e7a07a3a4c12f8afe801f3a947b6800f20e11b8ea1c94d90dc653e2036c5b900d91b8e70c820b0b4e17d41ee8673ab0e11da276d0390cca409226dc4b9207912d620685370ec61d848db8f6a82a72aac3d4406989b613b433e815300d212d43398b5118d24cd463e8c750c2a04042158aee8ce7054c29780690a461b8c27680690a5e054c824924b096a148c33984cf0e820f943738ae28e8314bc26790f90dcf328459e91428dc710342e0852f099e43d46508bbb2285054e276852f00d219cc33e941d0a0a148c1ac835302a61b8a339c4ed096a01a433e85770a5e148c297841b1fcd191e29b94110ec101a603484db89da1a042c24069896a13b426d806924a22d7c5a8937b04522cb2034c4ed0cfa14bc26d84cf096a13b43238c690dce2ff499a83130ce657542088c390a022a2c03446738a5e412420d924b0a0201a2323c40d0a5e136c26784b509da191c2808a8b190a01a4604957f193d191e26d852f096a106c32384bb1931191e29784cf1fc5136e25a91ed09b615de20684111871136e29784ed23da106c2bb44b589da19f43ca84b509b610348778761220e55745c4457789fe3f9225ac4ed0cfa13b426d87950e8a191c2978523099e12e43148de90ce608a453a8293096a15da339c4b92aba1eac3d487270e5e46dc4008b431b9e2efa323c4ed0f2a14bc3a284cf09b612e432382290e8214045458069081a43cc33987650e5e2d0c5e347418a5e106c206874121e6304c33288a48e8b1e5429787450a4613b426d84b90eae106c3a58229153a0c4c57e840921ee199486947578f2a14bc29184ed283a14141ac90f902a7148c0a9474b89724dea3a2c4ed09fe1e5429791ed0836136c3238c63081237b487b46478f2a12e49bd84da896b12d46f287448bbb172c3198518890743ac2418f8889b713b433e8b570bba13b43a591490c5210b426d8c0716ee0c4c323474ba29208a22eec4ed0bba1e54297874b0a0a50741ac84b923da148c0a990f88e9713b42ee874b0f2a12e429788c5259213fc21a96070eae4eec495ca7117dd1d5e20d8c45153e2d1c3ab48c599064eec61d4757812239822eec74b0f2a14bc26788bb0bba1d5c2918c6b17fe37a46f2892a8bbb2d742ee8b348eaf1e5427687570a022a2c45d852f099e59444624a8b822a110c89448c598e62fec189963b21aa1ebc1ab868d23c2429a3abc7950eae13b245dc4b5260d1d5e3ab8c45186e185408091888eaf14bc20d84cf0eae104445d963b0f5e1a3487748bb980e12e4452c313219d1d5e297841b0cca104429784cf0e824c1c879474b89da0ca43a58c3f18fd1d2e5ab84ed0652590c3ca852f099e1b9c2918c6b096a5992373c4ed0652590c29784cf27aa44cc97f912503ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2420685370ec61d848db910706ca489c25a8b6486cb4fec5bd42ed80d2145c0768683283a26341af8a9d15aa42f420681db16b901b600780690a2e03b403687212d5e106c5718195034e05746ee8285850a0b7e5c18b2f03b62cea142c5370ec2441c14291cf17110a16599955d165505760ae8fce80db003c034851701da01b41b083570d5a519c0c480db14ea0a14a0e898d2496412457190bd081a2d740ed8b3480db01a428b80ed15a201b2158cfd91f5e0b7c79e406d850a5074158800f00d2145c4c680ed06c60654a5181830e1201b479886b7081a0572036c0ed00d2145c0078285283a0ac41b181950e1206a40c18185131a103429b87670e8601b489991df09d901b6a0e898d05620d8c0ca8709081a528c176806d07be05764728ed880db50741588363032a26340ae84072762456429b83650ec21794036910723c6158459f415da83a0d8c0ca87092946263411793d906e644c40ae840d1fc63eec76c844715950bb635b83df22b20bb2384c98d16ba2d3c2df956b27cd1ade7e18fcd1f9e42f416c8f3686cb50741588363032a26341b98407276214dc3b3806d0e860d94276cdaf1a8a40121b9d41d131a08bc9ec913102ba0dcc7f18fbb09762b2a1b9d0bd081a1a1c5ae86b516a50bb67db82ed276201b45668365a8122e12176cfcd27b23f3c0ae868721790ac61af837f0d590a16034851704d703b4341425981ba4562092c313063a29b200fc4ed04b21c22007c0690a2e003c28384330a16197432496af05620d8400f94f101c256140c4809f1b5a0014251904e803f0ac41b0835d00d2145c00785070866142c32e86610c92106cb5780ed02e61ab4571946728ea11bc5a3818901b64f2453a881d0626076c42b826b016a0a147e182ed003e127c91283c70b4e35546bb401f84d2111424096a11ea6099c1e3803306ca075400f8b1d01a647a436686b7034604942988f78856301a428b800f0a16197433096af056253c41b98a7d0c920d8c0d494ff26aa36b40148081000a0934a74916a94fb0d7c78b4373801e0ac4a7880690a2e141c285865d0cc21924b5780ed06e6203c1b149a9a15e3ddc84a8aab1d55215e5a38aef1039203e28b85070866142c32481a929fe4d546d6808114b2020c00287bfaa9e169c30686370ba10dce1af89a90312519c2fa42b180d2145c00785070866142c33096af01da0ac42488493236251d423086ad030a0d7c3df913327aa477cb20830903ae166c2d282190f7a15b41b9803503da0a9c57b831d101d1efe35681950836215c1898a7d103a553c1258b3d1f751bce3df8fb6856301a428b800f0a0e10cc285865d2d5e0ac437983632c820c1c0c194570c0211ec36784ac8de701a428b800f2d5e0ac4379836295df189c18982e515e51bce0348517001e142cb57865d0a0e10cc15886610c9203b40ca818503061bcc58b831314fa00145778637185d29f618e8313160229f454084b515052c5e28b88579f6e106c3dfc5d71f9d1bce0348517083612043798313103a3b0c7dd88572c922d42379c41b0f7d0ac620d80ed05ce0d7c3568ae301f649c45a396410c2a189c40e831305260ac461486f2960700d4760837294ff0c741898b0114fe36945404aefa2e24a32007c0690a2e03b40078ad18cca1a0a007c0690a2e03b40078ad1209254c49254ad1801e51d4a3380690a2e03b422981890d0650741bf9643249604541b1806f005202ec1418f0928b62b8c35d8abf86260c745ab4781a9a20a0ca5746bb957e3e62229d2ab2945003e034851701da003c9d883e507be1ab47008185030606a41af83611e621a0c8ac8781102237543de82a7063a114c35d80c728fe03fc7628eda854f1ef436f868e801f01a428b80ed15de0f741f7800f0d06197454e8ad106260c7456a836301c236b45ab82391a12059476982a71d992b56034851701da1a0c324835d15aa26a4a6894af22661e0c6174ad59a3e52c2568c0690a2e03b4341941d0c924de456a83631f8603846d686d10a2e3c5c0c4812b0936128c784860d29d22b4256ad37900d2145c0768683283a19241ae89a929a252bc8998209049a07dc7849505200e2afe2988fd093533c5c0c481290942126c251878f05ea18346d681f7157e29640de877e801f2bbc034851701da06140c180df06be0d846d68683283a3c2400788531d863eec42b883916a1215e189939d0f2a3d7456a4853863a0c4c5ab883916061e543de939d162d1e5635d939d15ed1aee229825f209a3bdc1538f0e88a73a0415482a71ccd003e03480ed0a2e2bbc1af8683283a197432483611f9e01a428b80df1b5a060c0c283ef07d612040b98b59043a20e43ca939d001e3c0c74e8f650d7600e407e80ff01923432007ce7301aa003c22988479d523dd4118907688a70bb41748b5f10a6211c22988568f2b08749b987bd1352093406a820b0f2a39cc00782ed16bf51fc7c28b5b84be3a523cac1e525da1e525acc06929f200ac52c81d71a4645ac3ca400f9e1a091c07f800e8f2b4d7431e879496af2bf45414aef80d2145c07686ad030a060c0d3835f06c21a0ca0e84571e122bbc1898b2d1d863eec59e952b16a351741384b3da73a3d7457b8ad4965b0c741898afd2a56092c9ce8b0315ee2c5e7dc8fb5055239a2581c40d15cd2bf62068a7c95df01a435681830902) (ReplayFast.packedGroup 6 0x5e036800f002e12ec1518357074f03846d642a385460d4c3c78dac85470d8c19382a28503013402387450c7a3ada0b1d26f258a0a32091c3e907b20da41d39169073d045e76d81631c3d020e76781631c25005e036800f022e12ec00b82830d0d005e0348083097604a408b806d001e190c00b824306c5005e034800f00da045c041812b025212ec321946701da1a0c2a7852f02e6063c06b807f29e2048ca8083dd0a063be434380170cea3f1c74385ea802f095c1b9821d002e1b540d186cb0d2a012c6a793cd1f55005e12b83c906e608742fd93cd002e3ffc7f887b91af9005e140947f0dda012c369871f1fde005c80045fb9aea18f46c241bf846a048c03f916d0bf606fc58145fba9e201fc06b826f279a17ec30184a68d0f52bc0c7467581aa034c8078ee30f722224805464386a61e3c17a818f03ee01fc3bf8209295d12ee041806d001e12ea2f5c63d206d0dce439926506e515860258f848977519c49f4457a2f2190c1fa8073247d109e0f681eb005601c405d4381911e3da208bc06d001e045c151d4d1031d045e03683370106519c00788fe81d717ac54b8b128107003c0c6806d81da15541b083590d061984075806d07ca51ec9c194bf2a8a01e4126802b03a901b60758359035236b4075855500d203b400783590d06198432e80830a0e0f741f581170c920d841af81950546014409581811e1201b42b18637070202646ff88390c1a109c760848d041609345318365036616f422b885306263eec3ca8ae715d212d4578445788ae12eca8b44578c2a115c2b08eaf1dd22b6a2b0c4530d3e2f1a22bcca50c4e2a121c0cf09022e0654a7c802b03ae0d943438aa480db01443248381000a02646ff883928ca17442d3820b00d90e067848195288a1a1c1b242a38aaa01a4076800f06b21a0c330865d01d6020c28381a90cea02641ee819305461e0c05d42a381da01a41ac85550d06198432e80eb010606541c0806901da003c1ac85550d06198432e80eb01060a8c2598507032606a47848675013200141ee8649032a02ec9da85bd1f9e4f9c229c40d07bf220c60342a381da01a41ac85550d06198432e80eb01060654151838196aa0d92151c00f01da0d642aa868306be0d842b085d72135020e3248433283a53fc9aa802b005202040419133000a0a8c3df42ed90ae1c820e4d393095103ae2aa835906c20d7c0078069289e03ac09581c90a0e0bb49ea913323be0c246ae83071d324b2c2cd8219087a3d9c8cc81fb23260e04908822e85db01a407580ed03921554784850703021a0c32e866106b20d84007845307aa0f7c176845704e251747ea86870ffa297453080a714b51a1e09282e914fd0bb6a27812b0e7a1924898951b041637fc1768ec128ca463a22bc00f01da115c007849586b23f52229c0eb01da07242aa818128ce0d641b0835f032a003c7ea8fe71e122cb434341c981d60604007944f00d204ac39e80ed0aaa1a0c32e86610c920d641b08433283a0724a9694e308c2125430684530612491c6ae44539bfe114a0e4c35901da1554341941d00d210cc07594670cba003c23d81c9060e1096367916c839315540d4835901da1a0ca0e80eb28ce1974034843308f6109400781c92c92114a276cfe709132afc39041c98aaa06a41ac80ed0d06507407594670cba01a4219847b084a04ac00783611faa115c8988e050416083c7b38ce303923f9a22bc4891fb903ae007944f01da155434183590352069c03480eb0a0e13b46ae830708ae10f43009159096113b60078555034e06a41af80eb2946141c0c980ed0d060d641b081951e1213b4976914f102237547f386d1054f0a9c35b44ed80d23c2425491591faa13b47f386d1957e1a1e20687088c87231c1fa44898912295a276d131272608ba244c317063a46fa075c00f03260d640d480eb23be122418440eb81da15543418661001e0d64a0e81a906c2064c07591312a9e5202075c0eb01da1554341800f06b25074a7184539fce0a163908abf1fa9072642b81c881d701a4007835f06b203b42aa86830cc2064ca0e84330cba12a425591b30c0218dc183845308de515c018802f050a553c075864309da30bc18981db1661190e864863d215913b68668c2f06262e22075c02f03da0d7c1b080ed0aaa1a0c007806906b212045758e4909da03ac7ae85610c862b1c1a08b268c870c4c5cd40eb81d61a1c2088b2881d700bc0f680eb062610445fa40eb81d63edc32182e9048d190e06a8f7d216604f468644ed81da13b47ae8561173e0c4c59944ed95121044575428580d2003c21984ab0c6e12a407685550d060d64a0e91b306c20e7c03c81e909da03b42aa868306b20d7c0ca8f5d0ac204941424561abaa18f485744ed8e422afca22445380d210cc25586371d9212a21b9d01b0286051c77742ed832604aca8c803480db00d4760918e801f01b417694f100d2145c20d96af001e1c8407683730312519c54e43738a2e142c32e86612d5e203a176c06d00d2145c07682ed28ce0dcc0c494d1295e0a0c568836325560dfa1b9c35908a50bb603683ef07ba0f9400780690a2e03b434186490cca1974a0e898d06ca065468f8a9d05da126c25190bd081a18345ae8b53169e0a3c321862f25a50bb607680690a2e1a0ca0e83651a3e065432482ed06c61b440c44365931a)) (q (ReplayFast.packedGroup 6 0x12b473d83ef001e026411d85f528724f5c2fc820b01f24054524423ba4e237cc01780f10c1a51dc11d45798f1e027a234c469008a13b433c8469066e0d5c00786350c96092421985791cea03f4a6c836508ee519c256836f078e0f5ca074579866e4e2c12496af07ba026c4e885630bea1586a338b4088d3003c2bc84910926132426384ed0c9619e49c593bd06c61e942b08e6f08d611a4712926a8af313b432586350cf20d8c2bc94671cde17d40e2850a8af30384007938b086612b48ac856104733f4c007938b1cf603ac54c812b043a08e4484840d217e419481c8f89105250022b0c00f1cf6142c65681c489db003c29441bf837e1d0225dd6131849127ea1c850a875b519c9b0924b00ee0732106c20d2569091e1d682471eea0b6c83b449b8866126c97584a8891b10340954117822e3e7a245c7250c1911f62fb86030bfe181c21995ae87b71dbc57343d9893e12648b888d4871303841c44127824e1d2a1d7ce1702d23b4a1d6c24705b20b5c7ac403b807a00ec82f4389838a1e221b5c43308f90a8e925811500de541a036c3af054601b21b2c3db06d50bb62489434854f3a3c77d8f708287050c0a38df8828740740a18ef085474dbc75d85311f1a422411890c2850b2b24592426b875a3f220ecc0d10da9073621d84a9095618dc3bd41278866049a0e4cf9702ce385a0e3c433095906fe12d8b5a831742b4423909281db17d423d85f329b101a60a581431e3900e60df9092801f01a4007960100d2003c28e803901da0d841ab818d28ce1ab2076c00f00d246a401c818b06b24b9428e905b2832000420d80ed0d0613fca518fd5091205720c5c039000203b40c59475238a1a0a0c5c069001e147482d94190002106c01c80ed031613fc3328ae307b23c220dfcf650f7a3c0c35c908c836f5924176418b800209aa01cc00f00d200e406f91a90b3a4cea095c9731c82256a092cd9106c500e60078069000203b4341911129e214740c7400180d2003cb008069001e14740d5818d024a003c034854f0aa21a0428e81ab230632dc297864d02e601440959467208a46a454e86ad0b2216942cc83c3078a215499d95c727ee00d403980c105161e3c0d981b722be0dcc311845928ca068c74b86c70d961b343508695270200e4000937129aa3c9a092c00f00d214740d5818d00d204ac340800f0a3a416c19b83570356049410491a9031e1664359885504e6078c48b412583560d4c2a7946706e601a4340800f0a3a416c19b821d06ae15448c18cb714d246a40c785910b4a0f0c1e288550176093c6f7858b00e60b4c1c48e010ac2020e0418f9281fb08d412485a6801f06fc07e835902aa3774034810f01e20d7c0d58361005e528c2199467001e03b40b986830c92071ca0e8579220a1874306841b0b1a164c31b818b030a09dc0f682ed1eba26a40928b84828b10fc15080f881fb06fc07682a306b21a0c007806901fa0724248848b190a07343248144839b0a8c0768683001e06fc0e48c8501fa3cc40c2835906c20d7c0ca8f0906ca4b444298fd2839303f400781bf01da0a8c1ac868306be01a479881c903b210cc263941d0af2441430e859308fa0e2c3678033299e075c300830b1fce13b47e481cd0e4107660e482a3037e03f4798800f01da0d64341836106be06a40d3806909b24bb41d58f130cce599c2da80a303b2321427682a683930a8c0df80fd1e62003c07683590d0619241b0835f032a01a409581812a5a12346428643028b131c30e880108f903f60df80ed05460d641b0835f03521a0c0ca800f00d21204b3981c9030a060c64282851e120d9496888531e3e4354858909921963dec01c814501fa035425d4285883645642da88b10ccd0726034800f054603b43419673050a01a433a81c8850b01a400782a301da1a0c0df81a906b2197423b86750936199cb3385930b6a0c241428fe48ceb01a400782a301da1a0c0df81a906b219741b0835f032a060464286439e120d9432192d08cbb106c8ac85b50cce17c42fb84a68c87214c86c449b8be217dc25543ad9e7e3a2c7df82311f6106fe00780690c8606fc24d9467075a3c040c443ada8ce37d406e91592092108c087924b075a10fc25685f108e9126e0df8643001e041c071967d001e06fc076849b020e39bca6883330d05128eb4f84a6893706fc321800f020e038c73780ed00d20d4c7e4818f0312126c25186830c920ccc194865f22a62964a4d860c87c33a4c8199031117e031c5b141bf801e01a428b875700d2145c763800f00d2145c08386430aae1a041ab835302c20634b29818f0256534403f94f1226608d412183e1082e3e1c1eb95371ce206fc252849d073e19746b392248cbb041c03f88670c45190e00786430cba0dc473794670f02062232ec3570c87003ca0745fb85aa225c44c86968bd714c47f445079e56430c83488431f1912ee16c8d0c8007012436386cb0d62000c34a42a380d2145c0c5c00f1fd901b674990031e9a40741189010802f3d347fd901d1de21ae4816400f80d2005c2a880ed0d061974151800f00da154403491c528ce51d40c5825909510a8e1f2947b297e52142838d430052043c9394017802e01b4151800f0ea90f661ec8fa2854701b400782a30f02063a1ecc5311fd50a8e034806d002e19940078363031e0634a6881290c85) (ReplayFast.packedGroup 6 0x3ce006815f09ce13a4078851b0c9a19f433b867906c60c3c19b811708fa03cc8fe82091b66425c287824f08e2163c24540f3a8ea519c1878337022e003c1698e7b091e47b4925811500ea00bc26889b315ee03ca247d475001e12267fa84911f8d11f600680f10a36094c005823a88d73fd419f8af286f7146c0054117801e101c9d8904908360dec75991ed1386492c89a8117113e11a463081970b521e62234c2d5118a0cfc60642d3817e446c05e415f801a03c428d864d001e47cc33e86770cf20d8c187833702be4e2c23480fd012a0ed4533800f1f7e3f9440e872105263fd45798bdd0ba6175419f8d572955057e1b191f30c9a041c843815f078a405c82a846b05a647f2235c10728ce415400780bf00db4e7473d806c88d3193480b80fd1ca50dee267827923da0dea0afd1f30c9a53d427985f72b5d03c6006800f08d24b742358683224a03c406f9355013e16dc015808122a903c6234800d01e211ac341800f23aa4494a708c3f08fa057c2478489092318f47f144898912175c7db448f801e4b74408447d81525aca23ac2ab0bcd11ce1a0834b06422ae2236cba918cd11ae1ac846888cf12442334469801a003c29580f10d0647141b1843b0cca0ccc277960688c7504c46c44599f6e3e540b28ed087db14c47de4365805a0e2a079d235113e3ef2078c00d0d0603c41ac8c3f294503c634183ed28ce0034007836306661994331865f1f923efc0788115249600a4079806f09e648f42d2859904ee0d92078cfbf1f92003ca9194670c9a10d4a7a8599078a405c29587c701e211d41b28ef525b248f21b2c0bf1cf609ec13f836487db0034341850123da2a2a1f2c1971f310f661ea92c90666449408a9497249501b62b4806d13790f5652f91ed05450f1e022800a8783039408143af9fa23e7c0b38e1e86cb26c417489ae85db4c4c0d88d07113e358213dc9a1135a076c4cf42499efe19ca0f5c0df02b50036007800d0a4903e60078cad01c3090407093430f12299ca4940e78bea14246b240699c3200d4a1c85f901f10036007800d06b24b741b0835f00d2123c24996b301ce0364276867d0cf24a2c93a81eb047308d43794069801a0d7c1b0835909da19f433c823900d2003c0a791d52d7a4b74007812d005e075412440698472003c8ea96bd00d24d44a7d821504e60924105d09728b901a611c800f23aa5af4034827b001e4754b5e8095041509ee981939d0493092c105c0eb0de501a631a800f25ba4754b5e848124ea07ac7398235048e4d7413d81af01820bb41058dfd1f6e3f447e78069088a0922176c47d021e49ec256427b9ce6003c8ea96bd026e05541058dfd1f6e3f447e7844501aa092657b8ad90d2d08e600791d52d7a1b7406f8d6f0472142c04f802d25ae082a11cc00f01be5aec0308d6f04724e2c12480df25ba567c56b81e484d72b5c26842398c6a192c11c4249812a09dc10a94f88473003c96e91d527161b74b5e927503d6082c21984ad072245e41cf8477006608d412382390bea00b410d93d68473026469283ed0c1e2f546768ce30e6e2ed211ac00f153204ac5aa840d10822daa105c509281d057e1d78fc2801b003c006867d0a5103c6248937e81db27bc0ed89da818726cc4dc83470682276201dd271005215e2006c00f001a142401d8371020e3f6c187835328ce3f2479f8e4305b2277c4ec89c513d6278c30d8aa680770034284800f01860d4c1ab8337046a087412182490d06192c33c938b01da3594a6c80fd008a0d9401d8fdb02863efc9c5801708360f1c7f288ad06de20742cb947f067e3fd200bcfdb1aca050c7df848107920f9c7f288ad002e12841f085eb11b217ec60840179c86005c283853111b103b6a3381152496390c017807509a209aa061c00d0a1239bca33837f24964d84824823906c5003621980ed001a0d4c1b886ad0a16519c93894751be603c434186351b962b3c256400d81da10cc007800d06ae0dc4356850b28ce51d423784710d06192c31a8679095a2b3c9358dcb22e201d40379049045e030c146815f14b247d20afd46904f5030e237822f08e245c4371400d81da10cc007800d06e2041c19b94670d06192c31a867902be385437d80c30959057e20d8e431445030e73a80c327624124087926b005e11cc0ea8efc81874e941fd905528b245e2006c363008a003c0768363066e1a0c33c864b0a1616e40af94670942094c2c591350bea0dcc10593230782030c9d883d50b4e00340418af705ae2b82061c0c305da162a1e0c6350c9616e4219846d1b964f7c46a42ed8b72087470083f520aa0b4c74b8af728fd057e0768363066e1a0c31a864b0a1610cc256815f04a608ee31e8116841716e4a0b824f0b4e0b4c1e0956f017d06f62eb858a82bf2b3c2dc843308e20f62076c433001e11a41a980ed0922123c24984c709da192c33c938b1cf6057c737846b1aca0bb20afc15f0a1651d423183ef041603ac9bc93d70c1a536495a81bd00e2017c9d38da68417057c007809b1c2215d452440ed88d20d4c1ae84330d06192c31a867901da39bc73a946724e245c4256802f005211cca3b823b0416106ca07423b81d63f4a105c09b275e4564a4740ed801e142c1f280ed09424f2c2ba944d08b103b6007938b08660fac1f780ed04161e3c8a940ed805249c4076420b8866))) (q (q (ReplayFast.packedGroup 6 0x175c22c42b1801a4d7c092c0970652003204bc12501ca00348998dad012e5552127c0df1b59074618e89d4824b1a0c09280e5001a193c19381d114be0a8c22e84710cf219dc18193d683a30034341821701ca0494193864f001e4e2c1ac835306ae19e433b919705620f74357807103ca093c092800f01ca0034327938b0d060c9c10b835906a60d5c33c919705620f74357807103a23be40f2806f2d3a22b473d83c702660dcc5c084810a3612842848e97088a1a5c0cb863d1f2d0ac6b4e850b0146146c038806f03a207940998e7b1fea3d744898380824b0ac4072800d069a36b404bc07300be01bc04b80df0f1e04921a6c2b101ca0034899955485630394006864f064e1a0c33c83571ca6503a11ac52909de14aa072c0e502271824006859f23910396072800d001e085c08992dd046a477c183830903ca18042cd824f8ade292211ac35902270034899864f0226477c35683070bf21804150926b046749c49224113801a44cc072864f05ee003c19486830cee0d5c1a986790cd208cc127825704264d048cb82730bf2517493595af00de04dc91e95e102263f247e2846f0e060d3458e8def0e361ffc3494113849e0034194868306ae19e48cb800f0c9e08cc33b93410bf249ac037923d2bc2519c1098273026e56bc899945d04ae0394843866905ee08d408982b108de1c0c1ca8fbb081a277417489ca872b37bc58e8395075e0f541a682d90db21a2479d43d59bde2c741ea8e2928fd0f562988fd6875f3f641a682d90e324e047c14395801e279a158c35705ee3f6c7168f3f069a0b6438d82ab8fd21a4a127c0e5001a44cc19482330d060d4c33b864f210e0d5c10b824f1f6a0034194868306a608cca3382170c9e19dc0729133061e003c1ab908701f6093c7e482ab00ea0794a1789130b520ac4186845d08e218341478ff7133a09fc4d7424fa8ce003c12782ab00ea07941bf89130c7a3ef21bfc37f05b20b5c799437f9e720b6c7d6430d913e146c28442aba49611c4935424f9f7e3f6c79f82d9122508ce00683290d0619a433c835306ae085c89980e505ee003c08382530b1644d408983c706e603e412b8213268248ec127834d0bf2182c13586d91c0211ec3448b710a1d03e607c808305ae360a07cc1ed03ca4a2c038915905690396072800d01f2055408782a106b20c1a07cc0e528ce003400780f923be39ec6cf965881f30394a33800d0c9e003c07c8e7b0cee0d5c11993410bf249ac037923d2bc20aac38180130bae3fe2155d4671c8508ce07294671cf6003c16940f9ac560032072c00f05564b74006830d27aa477c0f292db0c9e44cc183830903a20a842c9859b259a57340728df701f208cc347831d15990396072828c861b0d64155c00d0d5a0ca4341823b86a6094c1e3823a84d7041c1f485ba849f0c3441a850a847312e44f0423593ca0ba44e74233848e2b1c36f8a54829704f40a58f4a82271fac17487e48027004c7ca40fd8c56189c4f640f995ee37da079c32106462672070d06905563caa020c6770d0500ee2eb804080733f3407e8f98801b003c006803901c2519c01d83c101f20f540798c3f224a492c08a8d4300522b8c23191f51cf503ce006803901c200ec07c800f07820f5407983af28ce1a0c28d811323da492c08a889f00de00a405c8e7a822703ac20d8fcf0e42207408981b7897215da089ca8d18b608042d48ebc81f300e400780e10782519c006828302260f646ac86831cf6146c33c80f8822700e41458283001a038401d800f078203cc1ae9467075e044c9258115005202dc73d889f107641243418ae3224a3fd2089c00f0782519c8f680bd083639ec24440f3a8ea4d84079837105164a62079c15928ea0dc48f9933b0225038601c8361001a193401c800f007603cc3568e6f0cfa146c33c94bd153a08d49bc80e1038a5612079c00d007200ec3568e6f01e659a4ac240f3801a00e401d86ad1cde0a0c3419125297a08cc54e403b86ae00e6006800f007203cc0f581b706fe47b401d41b781e600e4006864d001e1e3c0db80a3256a47b41a98e6f224a03ac9bc93d70b7a19e478483e504f626e4b138d94836f00e412180f3001a003c0db851b072a4e2c04a83530cfa39bc22c94c104722a720dbc039048603cc00683531cde4efc3418a9d224a06da121c07700f20bd211cc23323da08d47e68e831fa2097c57f88c4846b123454c4233801e2074390846b06263f320afcf3702ea3a0a0abc46911b1045e1ba8d5b04f2119c05440f380720034326835f06a603cc0ab83711be6045c33b926b293a3554a448cf6822f00e4079835f06a60dc41bf96ad001903f60bb8f3681e70d4c1af86ac81e338dc23987de8073003400780f10a3603cc96e91d527665af407e86dd01be4e2c6b783590cfa19dc33c811729f24d54075802b23da074401c411781be35bc007938b0dba4754b5e851b27664b74326826b022e13a42b7823502be08cc2b381d482bf00e48f68eeb1082292208bc00f271609ac326952323e60e7499d82330aea53d411a8039822e175c6fb8038822f210444f90ce81fb003407880f30a360d6433e86770cf203f4075800f23aa5af437940fd801e092c84b935123aa5af49a9939d0ade08e2079c00d01e21934007815f09d203cc9c583630cfa19e419b80fd0486158c2b08d491a95) (ReplayFast.packedGroup 6 0x4ec40738351058e006c69582810112111405183c900ba52c207cd45f270901a600683310d060d4c060801700d2146c249930501cd01760cd805c81830d5c006801706620cbc07c81230d06148428f8353024a356c1ba859d0b1e0a940c480e729a20b1c1fa96af018104962b180150bfa18242b387c1099e074c0f4938508ca36246d18e6d1ba235041aa8dbd1b320b6c437412381f2005c2b1944d296103e600b80150ac6003419783311ab600f42b382a508364ec457d83c903a634f409181e906a61a0c290851f0b0a0624a6880c119ee14240cd844501f22d8c6db4123802e159c006832f2762412420d85630b2a167c0f4827306a649549c281250362048cb3f4125ad5214948f991ed2d3a0bb2091c3b108ca1dc207cc37f28dd01a6ab0832f0c12159c16794d303a5010669584d90361005e1ac8017001a0cc407c4017801a005c15d833100d2003408d804080d30d5c0068017058e0afc1988125054a01a4341852128be03060c494d1018101a61ab800d002e0b1c15d82bf00d20c94198812502364c1434186790cee52ec306812329a2394c73d827702864ccc09c414384ee149421a813991b226cc9b7890904be3aea091c00d260a0a9406040f98c961a0a060cfbf1f923f6c7218f3f027a3e847108fa70446047a054c345067e2e62036cd9514a5005e1ab824f0c9602a4092800d0662005c28f852100d201b4060824f0c9602a4092800d0662005c28f852100d201b4a6881890b0a046c7df86790cee394c13b8fe528f2242412480f880db161428580a32a8a3f9413c85eb09b615da00bc357002e02a4127864b00d201b4060c67927ad01b6006801701520494b4e824f29a201a4198850b0146028428d8279005a00ac01481351cf60d4c33c827701823fd47f18f5d0472279200bc357049e192c054812502460f24a688069001a0c9408d8fbf06a619e4ac38e5304ee3f94036836b02863f6c0ab83c7002e17ac15c849907c101b6034812501525344127800d0c96048c33c82771ca60d4c533852509e653d43058dab099e01b41674123849e049405494d100d20034192823d2a8a3f9433c8277103a11ac7ed411793e2076c50e40f98bd61b9a054c35306ae003419881070152093c28f85090a1614843258069024a19e433b858b022e062407c8273016a459c00682cf053a06ec12c82b4822f003408d811681f3094c89a866902e60a940c4813901f2020c1bf825b1af61c5c1a740f98c96046c9ce8427059e4a2c305829b024611ec3e081e4818307940f680790e5902a60068331020e030428480a908661492054c00d0662041c1a980c10a12142c09280690d060d5c33c86770152013c325811b0c1a0a6c14e8e3b0b4e0fa41e3847a81830034092833100d2041c34183570cf2162c325811b09ce13a42d380c107c60ad2060c50f078e09ac23d40a98b16094c325811b04ee02a42858509021203040288dab27be4d3c306829b1b4d030612991351cf603e4489829b081e0dfa054c64b226a046c273851b0c1a2ac414d8e7b01f1021608d917c80d3049404292b500de168ca688069001a0cc408d8683031214840d0408586ae02a42d1800d0662046c04282bb0083025c020860c810b0d4c0068331015201a4127851f0a12142c29081250b16594c2d285a30b26046c33b80c105360a7408b8189010a36c46d3838504b20fd208bd3e120920ad2060c6770a3e142c29085090b4a168c2c9800d02360b3c306920908b606241fa904927c102a6034824f0a4216142d285a30b26003408d8107057619dca5d80c11a56117c1fc80a8818316142d285930312226c054c41b1fca06dc7f440698b36168c2c9800d0662049408d80c11ca64ad4ae3806f00d20aec05480970c1a19dc12740a98b4a168c2c983f1046a19dc22f82c280d3049406092b500de017c2d185930b3653640068331023601a412780a9113a052c14e812c8153003419880c1024a166c2d185932b8e01a41f5824f022e4ad402f8e5329a258cca6c8e7b01520d4c0a5c677029502a600683310236182ca1c830d11b23f8c2eb80a88297168c08d82cf0c1a06d42738e190a11045e09292b500de017c039859b0b26168ca6c85a5001a046c26b94e720e63c8c8b540a987da403a034c12501824ad403785a3001a046c0a580690cee556a034c125001a0cc42d1859b0b260304a6c92b52b8e394c2d283f1064a58cc0a580a900be01c4a688e7b06a619dc034829b1b62086c1b4819c80d3166c2d18e531fca164c2d295c707e24ad402f94d902361834167836d036a01a476088d9113e17ac81e40a980be02a408b83851b61052e2c9859b0b4608d4ae340c186ae0034192823b049e168c98282bb057e0cc4092811b054a19dca5d860d012e3f240a581b9010a3bb4060837f05de1c1c79f8e4300920aaa0dcc5a3260a003408d860d012e3efc73d81b904e20dfc48941b98b46003408d860d012e16942cd859300a606e41b98f63042a3b0429243738b46003408d860d22e22b4c175807900ea4a2caab9513073908ee11d824e869b1194267414b828e052a060c0c101710ac6014813485472114177424f801a0cc43414125865e0032089c8bb2669039670c8478812f139c92e400d8226049404b80e50562003452f941d0545003600680e5024a025c158824f074e44acb4e8a9d0607)) (q (ReplayFast.packedGroup 6 0x3ec286823701861df43cb90ff220e4a54140423791d6238446f8b690ef9049605c85b2800300ec695850d0a5e049411b8ff3000208b441d8f5f17d630bc0538cb2846f049401d85411a56143411b843b107612ac31b8deb14a108de092803b0a8234ac11b8deb0cfe294a11bc1250076150469580fb0cfe37ac5068a3714562da4941412580761504695818d00761504695850d024a10ec1d684ab0c6e37ac527861123161e5c8838a0913d208e452295b0824b00ec2a08d2b1bd603ec0928a29146a1e4439f9107249a286a092c50d01f643fc09241bd93e6076c4ef4125824a287c3cb91070f3a1c9c3c8924d141d00ee01d850d0cfe15040de90ff20f506f6286803b0cfe15040de8ff311a64a6a0fbc239125d06f615c823c818725b44bc84af126100ee28685410076030c7f980010cfe57fc0de88ff2d160c3c19793470f3e0f7c39a91a1158506f62d4968b01160f7c1db840b079e1cd43cf8124818700ec2a0867f018607dc0de89b8818706f406141d787222122061c9d7145627b4529823b0642040414885a91fed00ee28685410a5e075c0618ff300023d7c11b8047275600ec127826b17d1093e127826b867a30ba127cb39063609aa023c283065e30f49e08046846f14347af8669046d08e69028c2e824b04949a34237887619348d482ab0ba216441978274818706f406141fb8cd23ae20dec2390379030e0eb80c30a1a10ec0de82ab09ea53c414185992645030e33480fd018619a407e850d03ae10ec0fb81fb13d627544e082e905220d1c8e38a4f0f5618dca0141fb8cd203f44da41d78a1a07fc31381fb21fe08dc0eb834906862e545c98b8f255258ea0ebc5bf03ae093c2f0963512f908de8c382b483f719a411b825705da365450f81fb060609ec19193630f2e441c926935703b62772058c0a32b0a01c40584303865e20e49c581bc83f7189c2df81fa85db189c2df92f903f707ec33542378c4e19a415c80c39b2a030c11b42b9a1fe14320fbc3250532194416681f7264e4f540e941fb8f561ea4393868b0efa07ea15ac23900750aae6ec81bd8d5a3c2c1ab81bc80771a6422a835700750a062df919d2c8a48b213ac0050d5a2a741c4830284e7112c87442498b7e19bc124919a84d70c8c536424f863625f40eb42498c5a2782120d219267908f646b929b252a10a211dc9d705d227b211cd4f1037108d628890fe843706e49c5893e816353c405080a304e200ac05841fb93aa28d440f8a2883af57ac8c541bb941a102c50e41b99c7a3e8a035d2bb00d506deac78cb4836b286c2058a0a83634a744a241a58482561209cc13b027106862e38ba0833b0bdc43041178276045a0cdd2a719f9061e0b99052807b01dc01e41758b9a09d20abc5451e0105568cf925723c5023612b808c8287237416641238292228a08fcb4924e9045e0bb811e808f3a7c69840418cf2063201ec0791a5900562d8866c800b3594b66804106c2045c0208015008e0014ae5819d2d3a00f2020c123002a061c2b38047000a050c0aa819b02ea055c0e9807929c2141469580410742375ca534175808e00140918143022e052c0ba819b002a061c2b39313105e055c0e981d700f24b7408596a70aca4c4c2fe86070ac61cf41cf8181094e375c2bb8dde82af045c0a18047002a0014091814b0079050e0238665000a0674b4e819b024600540a194b502ad06760cd8015030e362cb53419b824600540c385fd0c0e0d3469083ab1b7212c20bac0150b3a181c27a41579b8218f46f341238246055c0cd8046828733ec0ba814283370014304856706be0b340eb96c4808f00540c3804682af0d64091c123022f061c00a8665008f17f42ca835a802b00541b094a5030e00340d080150c12159c08b9369243500560c381b1034a005400281870cca011c0a5867d2d060d7c0ca86090ace0b2c0e985bf25ba061439e96a7021651440ce414b82aa037c9aa941d2b45011e00a81a5008e0014b4e866506c652d40ab4047830e069400a8665000a011c690815908ca01ccad1819a808f06d4a584015834a061c0a58155002a49240c281870d06529428f800d297a3dbc2844015836e06940a58155030e1a0c1af804701be0054b5d834c808f163c2cf86090ace0944989850b0a3e4b740e982cb036100560a581870b2a0d7c34181a51ab60dd40db81550b3e158c2b3856501be1b746af96bb030a0e9413b804703da0ecc9d681fb294a33b400682a5039e1a3c19180151b8906de1ac814b834a061c0a5834d2d46146c341414b83420d8c0d081a50b3e163ca5a824d029606dcb4e815799f6050c0ab868e836f061c0da414b8b3e163c126814a836b3724b5341a5834a06840c3860906be0b340d8c00d2949069609181a1830e005ca52419d8ac632aa0cdc1172949048e09194a4830f15046b4403d82ea371a00ac0151ab600f412391ab1b6905d668091e71b35055e110822519f105060a081a4829735b46b8868e828733fc9ca8d92808f01340238d12827305d40d14125863625f48c541239a3e351a08bcd551a8d03e629785170459039e16083628047008c03081108183045c4ee40898446179a034c317064627f202ed56b25e5005e1ac80168037061c982401786ae030400b8563001a0cbc198859d0b3e15941a9868300d2061c290851f074a161407c80710f82) (q (ReplayFast.packedGroup 6 0x143400c808f019e1444a1186250c6e26d44ca40cf80d614347f9808f0032493c035800106ea1504067897912da23ac25b8d4d207e1cfc883872b233a05dcae440cf91a6023e000806b0a1a00641ba896f12a6023c11a897a811f184c4cc95fb1a9901b60ed892080d7000427b801906ea01ac0368983122225441dc93fb0f5a1cd440283cc80db0dd4469806b9332254c308918b0c62258a023c135026600a403780b8803319fc000854103ae081400084f7003201ac03684f70a5e07fc836846d08de011c04781db019e475ca398bb8819f0dd439883cb1771023e8368375011e1cc41e58c04811f475c88391271809011e236800f06ea30d45f685ab011e2b1406791410ed60a1402386cf2811033e1ba8731040d023eb4493190402361c398406d8a5e07fc1ba806d019e18448c5808f0f3e076c39a8ba307962ec2067c611019e0c6c55340cf8b5246f4601408f811e2fc2036c06d18ae18448c5879f0e6a05c2036c611019e0c6c03691a32315033e9a3879f0e6a2abc036cbf90796301a035c06d00d60c6c4ff82ab13ed01ae1ba93470f3e1cd406782ab057100ee4fa81db13c10066000845b09ee1504102801900764aec007403ba57603cc035803b0642275c4e28ab3293d03ce079803b94a628fc0da803a81e703f41ba93470f3e1e5c39a910723c6033e5068a41037654ba035c32723bd0066000845b08de13dc2228541040a0dd4035800f0032033c0e889aa819f003c07940198a5e003c1208019019e06d451f40cf8902003c2d493470f3e1e7439a87430e5e16fc12489e30ff228143fb89cd05d20a445a180cf1fee03fc34b4249a68e1e7c39a800f2076268c98c8a008033003c120803b0b524d1c3cf87970e6a441c1278019016224fa00cc249257e0062127ca2d14064c644d2406b800211bc0354241941a294c5209347135a16bc04891a307a108e6297851703fd00ce016803307861e12035c32500d61ab2103c3cb192908160008541040a06e4a78893e840b11bc0ebc38f0a1906761928d3e82e30f2c641401d86460072097c5b10b5e23d2086c90f11e60c54477401d8636268200cc9e3068e26ea000c67f0032264400c812f000213dc297800f03fe046c00e843324620434046846d20da14bc0ff8517033a05c431b84a707320a1c9ee9015042a02d44c5419d87720a140b88637094e0e440eb819d040a2fb45dc8627110108160ed8cf083af30d45ce8c050d7a471a0b8d5d719e5023637c800e803319fc00c800109ee02340b6c8d31309023600c85a9025e0004046851702e209d40b685a9264e25741dd91bd12a618448c5879d0dee1e7c3a187350b52258c48e89331206102c8a582e905222c2c2c383ce82e316a437c816d872646f44c941558482254a046c0190c2205b42d48155011905b64a992bf1291023692c897a803319fc00c8001025e003c0b984f70a5e07fc0b6909f02e218448c587972282441c3cf87430e761cd4047831b19ae02342248add267905c6acd8c82811f18448c5879f0e861cec39a8b97184a023c5ff8a45011a2ba20b6c85d19ad023e308918b0f2e441c5cb82391849006633f8001025e003c08d85a902e614bc0ff923101f618448c587a10d82023c0eb824f063605c40b68037019600648de8a70803318448c587972282475c3ce872f110a31145d583bb0c561d1c27188c1040a081c218842f0032068a127cbf9237a2fba0ebc5a910ba31948de8c40811f18448c587a10d821e5c8a091d70f3a1cbc3cf873b0e6a003c08d923101f6145c0b984450a5e0ee437c86bf03ae0c6c8c6878702e205b42f28431085e080c1028207011e23040d186c70d921a843428715015a100444981db109d075e308918b0f2e441c007811b24620434219801d0b5230bc31b84a707360e6461991bd267a2e441a38ae70b9a0a1cadf84bf006904be00084f703ae04bc33f898313324fec54a8950825f13dc097824f0cfe2612127c61111c61bbc494412f8cfe18448c5879723ae04bca39896283af000427b85410cfe093c1358ce120da28fc62a828108662f5c1a4933d0f5a1cec66e8637094e075c6404281947e4fec3d586ff1976189c5eb811d06924ce437c8b78836b293c50583b90b7e18dc2538a1b036a0e44a03955c84d709ac633922b192909ae9fd87a9236e51cc27083b91885093e33f800109ee09ac12782ed14820ae427b867f148218448c5879f0e6a28142a082810df2468413a9327134d0bb6000826b0cfe18448c58797220e13dc66d86270dde587c5d842b586360f4c1a193470bb61784b11424f8cfe13dc15a824e857327dc0ed89e2856b13dc308918b0f2e441c15a963b0dde2f2215ac67f09ee336a155c61123161e5c8eb9107224e0302140c5410df209d49a08611136e29144ee42758bf21804093923084d719fc097861123161e5c8eb9473222e311201dca530b7e00ea127c8d3148108f62e78283014a4c8a0aad1bd02aa251a11dc0050c9e34ec93541f7a216030e00280db1a6d00ee51f8a352a96282a000c03b000219fc4c9403b800200ec28680c30a26416c11d83ad1ebe4a6c3be8797220e07da11dd05b01f64a6c3be879d0e4e5b1c3c88237924a076c49c40c3807634ac00085bf0a1a1504061843b075a12ac312863711d208dc8cd87a90d161df44ca42378cd24a5497c88ec8187) (ReplayFast.packedGroup 6 0x1404011809f0d5908e6248880704721f4c21884910fea018402f806300ca20248bd831b06420c8c24787ec84731f4c2188491045a122c403955908e108b62a3822c81f3003c11c80f90a820caa116c49100c2017c031806508d608b425b8808845b14bc218822d0fa511ae29784310fa611ac116c541045911ae24887f1092210c4334805500a614b4401848308d6520c2ff8572890701540298d190b3215c2235c4910fa6008c21887f5083e017c010809f0fde102c24185431e1510c6248806100be0154028806300ca11ac24c84bf10121fc426884a90a2212bc3fd843114721fca268c46b0a8e153c7f644bf8922126425bd5591005126623581ab08d6145cab9446b892211ac42d880288d7594c03087d300be06bc00784990df21474290804f032a1244029805106c20d7c13881bf08e62bac23584b510791266030805f289e06ba20fc4990d02107a257c491100e16a4030805f00c6019428a851110121fec8de87f0883f12dc24c849100be019425f841f0fc612bc26844bf896e1244403806100c6017c03284bf10121fecb3b87f0883f017c032841f097e1264029804f09f2460c2b4827d09220184031805f00ca12dc40487f50c5a201c2d4840709111346248806100c6017c03284b7097e20243fa862d100e16a42038053009e09c413e8488897f19fc24c44b789321f4c11c81ab2ae512be8c1841e8923018402f8173092206bc02780511cf5126602f8065084512462578499009e014424844af8a961262241c05500a2120c879449980a2013c0bdcf411d1a05ec7ee44918a821102247c7db25761f9a245c585148511f6412847d102912262df8774890f3d6c299447d83b6205a239c85110660ce443244718c22462c3d0868d114e303c446446d8d065564466446b916621ac1a0883688d322f4876446780aa0144030806509b212a40278ebf08c755ac25c889488bf17145dd445d8b822e1a22dc11b1ee6006222cc31b291a4faa17cc201063238cc17c4455a1ce422c12d90aa889317041db840b080501f62d785c50c82497c3cf87970f421cd439d91070d1a44dc91991d1258619ac03e82610bc658b21c0c543070110c6340804483f707ec0c3442fa60a39ea214c0d90205011633e8529086613fca0a84292386011461f442989fe5054699851b187e0d6498283291a6630fc00b91ed130e235c1c9841b081a3fe2207c51d21f510067d18fd502ca059c76f8e23260a4e2c2d941b7a59a4d4c31a81b6838b071424b92e087e34e3c6998987271e005c61f43ed8be235421f5c2bb00310f9e35486c927310f96007890687c3092c702909687b353c40bb94d087ab3d1448143d3917239e217ecfed0a923f920eec6b5236a17942f6875b09c216242c082fc815b1a8434d81dd01590f4611281690dd50f360538a26861b0b8c31d8486821b03ac08641c5836e48720d2c30d038a0692000c5430a7a00021e1c52111f90ece2ee879e8763145c29082f7184d08b611681fe875f0d6c2af43ab802e3fb205fc343062a1b5c52387970f524472043d2bd010e02fa1d3c75b291508c62d49432837f3f147dc8f391d0a08c47d6418b80a6062c123882c831706fc1af818a87430c6c18b8822873717043b64395a49e48844bd422d801e0cac116438f86363f4a188c20f227504360868310815f03241fe80ae871337ac94481b8870314f41ad437986f2242c909894486f33c8448f83411209061e6f88f19030e27fa1bacbd7014e308a1b9d45f0599021e04380fe80db01b449a436b94de29ea1adc68100010d56584893d15e10d46491930f126d0d3e4fe8a29014e27aa1a2c4332b9d00062a88000810b1dac387871116221d6c5874005800a02120e2c00503890c3600283888607001435742ed800a1d3216ec0050f110b0e00295c6857300148b042ab800a49da143c00515e90a1600291dc850300142d04275800a2272135c0051b95099e0028378849f0014ad74249800a577a120c005271908d6002953c840f001469d4205800a53620ebc00504cd074600282c28377001499941b7800a4f7a0dac00527a105fe00293cc82ef00149da4171800a0f9a0b6c0050f190556002849881ff00142d34019800a1832000c00109f2006407f89830cfe13e40b640ff8cfe03fa093c23712dd03fe00c80010a0603fc4cc896d0c4e10844b040ff8032000428180ff09ca03fc30b918b0f2e475c90040ff92de16a48de895480d750c449140198cfe000427c801900d6336200cc01900d6000428193fd28e64c7c63840f3ac2e2882047c9f1141e029c4ee406b91a6006603580010a060064aff808d0a82140c65a84f919c22fb4315808f171a57d41488cf30c6e32540938d3509f5023e5f6862b14a6184c670842b246e4be41928299164a4f541a2963d192a558c1dd92270156346c74d875b02fe0b742f7406b8002140c308801909f2462c3ce86f7011e32940358ca509760c94a1e8cde811f023c00040cf86361952047c5030c22462c3cb91d7263e18448c5879723ae51cc639406b96f64d245ec4019800214bc27c85030032234c66c85bf2292189c5178c9c803307fc0358cdb0c22462c3cb91d7003101ae0db8ce1199a294c68b8bec80334c7ca458c9e800319fc00c800106ea01ac047907b25361df43cf87970e6a441c0aa83cb0725023e000806b29ee))))) (q (q (q (ReplayFast.packedGroup 6 0x55ac8799603099d121e33f8986879f19f41e5c681130e25741e58969228a264a1e5c34d12ba261c22283b70b8216ac4c987cd0fa2189caae886315361eb424484c101a21cd439d83cb07fe49fc1be421f876e17042d587350e761d0c3af83cf2466087c22e4415883633d414f440b951e248a1a6c40b069a258c1e4867f20510e6e2479174869b1eec205896107921a0481442d58cfa25e497383b312ed0a7e2a9835a80871914021423b89223c7a119c64507760e6a0ced467092e4ee20c9c193031a036405d4027804e06741148ca30b7e4fe43d491b7142106760ce868105a9067611982290a5e0674ab5823b04522f5451d904b16e908ee2df95e727f1067611493fb0f5614bcab5862726f614bcab586130e4e1cbc69482e7033a03ec228842b18fd08ce0138681271e08cc37c822902e6003c21585bf0c4e55ac6d29451090e051c20a87cd0fa247aa119c329060e0a64007897e804f009c66b82290c4e16fc33587a9236e0ca4a0e911718bd07fe3008306804f0ca401386490c3a10cc31b801905420a7c0ff92ff202907fe31b92790ad9009e194912b004e19f43408dbf0a4e44cc194941d2aaa1874340867d03fe0c1c8ef83090c020a842cd856d2526138c1a686e10476515c11944e391da3f72013c329283a19f46df8229001e0e544bf80270eb61ebc8f143b989c613b41dc867d09ca306c25c800b1b423012272d1cb0773139433e84ed0822138c4a18c23077220fc6248c1b2ba627f2272c51b0cee2c14276841109c6173c33e8c1b13fa30144a184b909ca065c29c44ed8cfe138c33e8c2a89c719fc27184ed182e18d42e78c010c22139487e44ed89c613b420884ef25ce1e84346920d127513be31a841109da173c973879f0f421394346920d126d13b627695f309c627d45828633185d13b627184ed182a136c5fe44edaba627dc26d89f089c713b433f84e289db18442e78c2f09d318cc28c90fc869b0d3435386ac89c7138c60044e58a3230ba271d2e70f421a341e484b90a5e207429944db8c22308439b44d7874230ba07ec00f01fa03cc4ef89c50c722762268c9c703b6271225fc099041912de9c7956b12c9048e2988122895f0d0c99e432d881a480ca394141a65617b41a192fc819b12bc34084b70cfe266406685a9230626146bc8962819b12dc340832d0c9e12bc262852f0fae1f644cc89530b524a0c3cf89970e6a1d0c31b826712c6102c8a583b7079e03342ab85470ab6123c81c81411e5112de19684b70a22107a25bc4b70d02189c2578613065a193c26284b3097e18fc17389810c6e099c0ce8915168624a225fc98328521e2a25bc4b7095e189c3098681065a193c26284b312c2587c3d5872f0c7e0b9c4ca863704ce067448d8b43126112de27284ae865b1a0433f84c520f60cb433f84af00da4244313918306a34ac49e7432d898a12dc1a8867f098a41ec2579283065a1e5a25bc67f212112be2628968893314c474844918a82123e2a885550a9e0eba22dc07b02ed0086010845a870300841c04483804219c21d7c021075d0006010800086230084188435b80420d6a019c021006511f60108d5c88e7008455d40e580420392238c02123250bb601082ec858b0084162446d80422b020a1c021028511ae0108db088d3008477344678042369a15cc0210571118e010950888630084897441f804243fa1e9c021287907f601081fc874300847af438b8042436a195c02121750a160108f86847300847b9423180424eb2116c0211ec1089e0108f56841b00847a741ff80423c420dfc0211e0906460108ec083170084750415d80421e9a03dc0211c7501960108e1880c700843c24035804200d2030c02100f5017e85490a480ab439429890e080a70084237810b256d014610693c4809f046c3258635050a06ec2844027a91613841dc8c4c804b509c6464021804e19f43e98491086200943fa800f083e008444388ab004e013c245833108ce5574a0e90fb10fa2a5445040259116009c340843109221f4c03080650916135c012404f8d02009e0278055083e008421884910fa6018402f806300ca009c245805103fe1fd43f888071012493487896770f521fec34584f72316185c3f94051aab2124440187d308621244013848b009e008402881ab0321009e21887b50016009c45480251121009eaac843108e10096010841f00aa013c028840d08d20f4a011c40d0f31008601087d3011a08e2010c7d3045a005c118822d0862148c011806300be057414687d3046208e42188491045a122c029804f00a200840c4819506be062c1d081bf09fe11cc52b8463216a0c5c43c40218046018c02f815d051a1f4c0109153046208e4007811b08621244116848b00c20094013806506560e8432d847d09ae074c1c58227253e118a195c491009e0144195818b06c50cae3e98431092208b4245841f00c201941af84d7204d057611c8053009e09c41b0965280471f4c11c800f065e08b402f823108621244245841f00420cac34191251afe027c011887b02b90cae11682310862148a118c7d30472003c248822d00a6013c028851f06560d641b0835f0cfa1be4138818b08da10c43e9831b0c2221ac434823110c90e863e983a1102e0c8c43a432baca608e611c867d047201843e9805f045a06bc218841f00421f1c293866509fe) (ReplayFast.packedGroup 6 0x4f4a135c43304d50ef600688e6850f092c23681d484ef003c48c4235842a0a1c11a827687670874a2e43a795ee3ee21cfd05920a20ab485842a9a1b23cbc15490c4871306ac341437d89221a0a180c18f0372290a16ac4bb194509461e68c2e80ab01548174227844e081a0a0d1bd11ed026e8f6897e813313f44bf81410df2026448c809b04a2447c3cb91d728e62572128c2d511ed050628189870a0a0504128897518962582128c505028225842828141013626641dd8901128624c412888311329094647391f7240e0c020a0c25102820df21c3c3a70f410df647b83678c2250b2128c09b128a24dc28184db130d05061008319229a1b1417f875b0bc21e846b940e58f2e475c362409b91a602662828990802300443d49119236a1d6c0a0406582364b542dc811b25660194107831102160392032c5b92566093412881cf0132026c03281fc84bb077c4a84045904e0112118d0832142097475a41e783ce08c2061c53f01850d36535921e858f194c163434b866659220fdc01b1d1506de0b981fa8273192c0db40c5818a04e204bc381012d0d16af7802685df0ef49f942db868a23f2002c605000900f6039803c853f153414f42d384962b7a163d4af08ad000e09d8002857f0c6c2bd42a78c8a15fa12fc14f10d909565cf831714f108c648f8931063223c2117c91f121a0c5449841e783ce0c6ca6d41e794da0c8c5ce41d98866131c1cc931c8347046c93984c7070e10920c3c2a703cd05fe2fc896682d30c1c15092cc828f046c32681b508e5045e0c381fb0696113c18d89d8820742445fb968c80db077c036406980d226aa01bc12d026610fc07a826a8037006c9c5801b29a200dc197800e806f006c01b8fed030a003ca6894f10b7239bca5780e78506039c34840cb82fe52ba024d1fd295d00de9c5801b80923e840b48037001e0dc415f8fc9028e388406582a502e6006c17787050d96068c29783aa803701241b88037001e05a415f8fc91fb60b6479f801b1fd9012601b81851fd900de0b4803700920d8401b404981b2040c2ae940e806f05a49828f3f1c423e841b88037054a0b1c15f8fa71f9201240ac8fbf0446045c7ed415984d2442a08ac02b0e0101260b48371006e0afc7e482c71f4e0a9471093051f623cfc16d8fa1019604ec37a40379c423e840658169006e08bc0168029021e045403b8159088a3fa40ec93051e7e04ec02482d304623f9429886971c1e12041ce8fde84631c8c2978e0f1fbe540c3ee839e83b305a41178029021e05647f48077005638847d093051e7e04ec3808fbf05a6095c1378e4304163e9c11181d90a5e14c43918fe4845f09548fa940e844b14bc00b8e6483cf42041538f8105b642da0b4cedd1c4203ec04581691fa60d64083407f80fe079a082c3e7020907ae47e8a4283af53c4a6885b907ae075ca574167853a0b2a0b2c173227a003c222874e8187106c92a83e3018504fe98286dd1cf501164c38fdd002e3f34022938b1c36059c0b48f9b08523b5a022c9871fba005c00680450336290c73d86a71d1204fc0f5863d1f8904fe4c38fdd002e0034022819b1e72290c73d86a71d1204fc7428fcd1c3600dc0b48ed707823ee411286f115523eb4a95966e82134b748ea814f29d64b32022c0a9271e011434140a9930e192c31a834514860d3412b867d271e10cc91c822f001a005c10381bb05360a740548fcd13f208c476b816902ca3f6c70d8f9b1ab207ac08442319f9a4c141188f9b1cf6059c6ac8e1a84630f0436e82bc845f0d14521834d04ae08bc05e935100de0e22117c6350cf60d1433e8a43069a4e3c21981b906b20d8496e91d5045e08c423195e8845f166c1848e0513f23f34741825f1f6d050e21984ab0962131c1cf41098866046c96e91d506ce142c0a184c920e611849248467045e04220a1c11b08f60e140a1436788c6127c23c434d8c6a0d341b389870cfa2c6c615931125f200321b3c367069a18d44c3938f086618441be9311001a081c60f942d18010df63088b0d285a2be21b3c6350a364c44a138b18869b18d41a6867d16364c442e78345271e261c33e8a4305ee18d43258017001a2f7c0dd833b053a0a6c7e689f908b6106c62d8fd6869b0d141a6851b130e0c6c2d48a430c22195432b8bd30f2e450417d434da84e18d49888b18868b261cae98831163220c400786350cfa1484aa38c2f271e003c67482030c9618d40dd828f0b52184418d86aa85ab264c308898f25160e4439b848683bf0f3c4c881df116a25720efc1df1325087e687847683bf0b541e481df0a92106a0efc2d5079e25741a6821f120e077c4ca85cf0c6614642438767076e23443ac851b09c2260a0efc1df088a25741db85c1069a16ac1a28bd125ce1e7c39a873b25de0ffc1b3872906f90d164ae867f0c22173c2748988843f0b541e7895d069a0d1410f867f0c2225741e188e701561124a258738843f19041e4852f25ce45bc3cf88e7043e147c8ca4345879e264216ad42705aa0f3c33f834d12ba077c4c38345096634144ca4345876e17041a28391132a4b9ca02879e85ab0f2433f841b12ba0d34005942705aa43d425c898883bf0f3c1e481df0922143a0efc3cf12ba123c1d986130cfe077cab591392522260a247c95d079e123c1d9c96d0c22497c1d9896a891f0d341e4867f0836)) (q (ReplayFast.packedGroup 6 0x4b2407d867d079208a41a585ab19b630cc11d8b210406170c04240b18cfa02c207dc67d18c602c43408993283a14141d540b1816232bc053823a816308a461940ad8d861a040068e06813f02c4115408186b206ac0ca803d001e09dc040809f0a3a02b407d814312a625444a3894b139246f418a812f226624d20a1c00f130e052c4cc8963028640249af834c82972a6c4b089590726248c8f7933682875a444cc900912c503ee00780fa827b077c4a540ad813e1474040803d001e0d640a180ad0279050e0d580810d05027e04081ab0d060d6401e800f0102027c0569125027b50741c9907b046e189c21093ce813f020401e800f06be0d640d581a700da02b404f40fb80da02b61958026813f09dcb20832b021e142c1544081815a1484ae981930a4206ac040841b0c6a19f4a13803d04ee003c1af8359015a069c01680290286043c287902925a1020601e800f2ba6241c05680810c6a3d5433e8521284e574c05681ab06c206a4016802b028650642848d1d270e349a040c5212ba6064a01ec35f06b202b40d581a7035200f432585212ba6509c31a8081028600b40c9408182360744166860b09621d94255403d84760e2404081ab271e00f4361841b0a3a0a941af8481015a05cc04f840d21823e2c09e90e0813f1be41ef81db180500f60ca808103561be401e938f1926027ca288ca3096a2eb43858bfa813f0f7c19682d4807b0e2437c81ab01024e3c324811b06be0d640568361034e06a40ca81730c6e074416482cd1c56182c01e939d01f6018426c96bd039e027cb0c85bd030a052c2298f5d04aa26a20a5d451194612d463640fb8c6e0e642b9403d8c6e02b42e6809f08e20e6401e84ac813f073c8fc408187120d642078027071203ec1ac941d0c9202b41b081a90b6e553c0a5809f01020b7412681cf0ba20764238414b8b6e0d641b092b3066a046c1af913125ca092c10781cf08e2052c085846f041a0e5c234414ba4e60e0c14340fb83ca0d641c4941d08660a941af80ad03560d840d4819502e6028c0e580fb05920b340d1860129c212ac17984b302d6060c0a58f5d152610441b5414b829629e20c1c183157905aea22831702d602440f68411184d07b67018e591c961ae4706416b97f22fcc0a5c5bf27cd03ee1ac8389032a06aca0e81e5039643ec0d480a301f6052c0b581ed032a16ac2088205156e0cb454f4205854a0d7c1ac8481015a06540b98091040a0c5c61287332b6508167278e0b027a391a0b5cabd210a30b45f0816b052a0c5c1009172829706ac6138195035602b41ac835f07120794a0e820503960a940b984110866120429b814b0ec2119488384ab0c4a478a102d41d039643ec10c41cb8a3a072c10282199256427425a8bf2840b08142088646840b060c1d893fb162a30020e5c51d168e07b40e585370ece1d8c39a91b7040a301c54f8b37190508168d083b709c22ada0f6cc4518ae0cb462e41e586b20e24a0e835f034e38ac6ee806d80da0f020e5c3b11859064614d81ca830729cc0ed8a8282973e4487390c5027b0b6409e82a2815b06041b0814b056a060c1ac835f04b609c4483800f0df2096c576890702e6096c0568fb305ae3f2a056c0ad1d1905d657b8fab04c639fa056cfb31f8202b47ea414b86b2060c1b081a902ea4e740a5942725be07b47048ad7042e09dca33867d049608d20a5c175273a0ad40c181ab06c2069c0d4819103da07940f9821906f2003c1e682c90c0a182c0a5800502ce4fc415e95391ece4a94102414ba73a0b2452b814b0ff9086618496410b3608647b3813083234e7456b821704964d120bac181030606ac0d381a902ea018470881ef0322574c1b9800f05920d8441c82d30297052c341437383c2263a0c8c1811072477c15a818306c2069ca2f8131000a00a413b94f9032219f411ac10d1549064600787fd032105d60c0883906c2060c0d581a706be05d413b946728ba483a0c8d267120505d603c9377000a1a0c32487c928d617340ba8637073208d401e80c78322129a056c0c7015a0c5c374855885e707bc9ce915108e200f43bc4005800a0dca15ac1831fb908ee11d8be7056a509c5f142b584762f9c33e8be50c220ad45ed8bb5285a2f5428d87d517990ad611d867f17cd08ee15a8b3104762e6c14982f313ce24b4189899a85e70bcc15ac5bf125a0eb44f383e717ca21fc15a86f917350f9e19883ad13ce24b42df868117b64fec3d7868d07ce2e6c01386c31b9a2e9a1f3c1970c4e448c1a1868f03ba16dc5ea941b28a22f0a1d6c3ad0f2e24b421283ff17aa117c5da43ada20e55745da423b925a08ec5ed8b31001e279c1d68be5004e0ca4006938921f60f9c5d343ad832e16a41908799081a2ed211dcb3104761ea4345892d0d024bdc5f2423b84761a045f2423b925a2cc419092f72c761e7c3cb8bcd0e6a475c8d68bd5196e460c2888bc3174e0eb4080823b064e1212212cbe510fe4fac9b28b9b25761a3a1ffc3ff179a24b400786810d862e9c5ed84b927750ffe28e9111125a2e9c007868106622f6c87d83e7978645145da42f3801e24b203ec4d300f90bc617982f100c1096e8378e9b04b63a8a1ebc21900690f360f981ef05950f0e14283c183be254a0d8d295036105be88b933f02dd0a5e21592ad0e7e184cab580a71b4a0a9c2288293052e) (q (ReplayFast.packedGroup 6 0x7c55142f3803e316a174c01f24510b9600f846a85bf007c67642dd803e2a6216cc01f1bc5016e00f805a85ab007c38942d3803e2fa2161c01f16450b0600f8c04857b007c63d42b5803e286a154c01f19a50a9e00f8c1a8547007c4c1429f803e24c214bc01f12f10a1e00f894284ff007c4b6427b803e2652131c01f12c1095600f895084a3007c2844237803e308a11ac01f17bd08c600f89988457007c5dc4229803e30aa112c01f1985088600f8a4e8433007c5624215803e0cda108c01f16f1083e00f850e841b007c6214205803e2d2a0fdc01f152107b600f8ab483cb007c55641d9803e2a1a0e8c01f19b1073e00f8a4a8397007c64741bd803e33220d5c01f132106a600f8cb0834f007c63841a3803e142a022cfd5037237ac0b981a3008a046c0cd80370c6a01bc406867a834706e40b9938b00aa367c05e4055803e477c086828307c101160dc8173271637ac98286ad0346036c8fa90e3005206c4096921d00ee011424890e6808b0114a388054834706e40b9938b1bd64c143568d6b06c649f401480f501720c1c6cf80dd0362046c0e283af00aa01120a4c01f0919034e00f850b0a1a13141ad40c9873e37ea062c4cd0996062a057c25113d1000e2488fec8003007c001854b00023e82001c01f034615242a580010a2e120429780af061e07ec7378fe501924c140018f3e815f007c28b80010036068c2a485470a2a144429782fd018a128498280af1fbe3fa47458edd07fa11342238a13143628743529112818b007c240800103460bf479f80d3003614bc745800380060312057c01b090212847ef8fe51fd23a2c0a484c3015e1d420d1c01f0002006c00f854b00023a2c83e8fda8327462c3cf87430e7616a420694310f3617a463b4185803e4594617418383be251a00fc681003d05d689c89ca82df07d49d0416b89d610c2031c0ff042a0844031415386224ad20a5c21707ae47220a1c175074d04be3c987972316177c2f0932509bd04060a4947e81fb077c62340fb805e00a403140ed91a62932060d269291502c6288839a815b195c32c85df0bc215f440c82fe81470ee457640a184b608c204fc5cf232d02460bc8e7e80cf0a7ca5e405f803e1a0a02ec3e3208100f608d83ea8077007c28580990a11009e02f9012803f017400f800f0079007e01e803b004e0244033805d001a007c7ee834906862e3a033c05d001a019c2828fec80cf00ec00f80271782017400685bf1042028c7ee403b8122009c02e801f01da290c01e800d007a007c26886150c4e019c4ec82e90522027c0de8101054e462407994410075027ea0e850506a64312033c03d003e19a40ed809f283a498c19989e300ce09ea04fc03d003e19a405680fc81230f3c013805d003e024405881db0142003404f8d3313ed02c604883cf00ba003400f80a1013e34cc4f14091879e009c02e801f0cd2030404880b105be0d0ca9083f10e2259745e940b1803e0d0c058933c81230f3c01380c11732028402e800d01f60c3c1998a6d012205bc72b8b970cca4a6207dc01f21f6027c5cb40c1804e007c3348045003e4cbc058c7af0d1a37341e740a386920d0c5c940a1803e009c5e08669014206f48a280c08143104400f862723c61ebc346920d079d009e00f8627004e00f41f880a10822028c906912123c5028e00f802700ba00f400783f10652003487d80a1144a451450b40a1803e0174013803d001e0fc4194800d271243ec2df8c471042281a02ec6f9003e021402e409f952a4fea02ec09f066230fc02e409f803e0cc402e941d013e4fec54a8bf4813f2c7c00f405d803e4e3c01e8627013e1b0c02e956b0142207480640a1810a007a02ed38f188e104402e81db27f64eec3d784b90d1a2ef490689df07422f1202ed38f08224fec9dd87af00ba1a3490684d713e5027e00f809f19464fec3d491b728e655b204fc01f271e0cc4ab5809f0c26189c153842b1b4a0a3c95682e7059a1cfcad4409fa6f6566a033c31702a64fea01ec01f014200f448c83310d861a04a0e8027130e189c04f403d814200f41949125004d00f605180a1003e00f448386270d022504172830f283a007c313898700ce0a5c9e740a3814200f44838941003e189c172830f224900f601e80a1879e253a01ec03d04260d1201ec03d003d027e11b93cf052e2502042c1db0475019e11b801e807b25040ed892c803f19f400f83cb01f5007e340867d19ce021410e80fb07920244208809f003e00f4297841a807b398483280a3014201c490b401f81f60f2420a86650cc203ec042821d0cfa0f241148649016204bc00f82c30b7a30cc0338cda803f027c07d8411010a024433e82291ca238d418b831d184a2cfc41f8ca9183a27fc01e83630582007a097c66501f610440428091043a19f41e4822909fe04bc7288317186502c633280fb0822021410e83c906c25614571409f81f610440428091043a14bc1e480b1013e050c33284ff025e052c71f836115c5052e07d83c90829050e0a1841b1cc1050eaa295852145027e05880fb08220214048821d079209fc110809f0286052caa28fe48297089472a41438a5e003410e866509fe395c097d3552a8a397454e409f81f60214048852f0cfa0f2411483311b86506c1aa821d013d02c611480fb0cfa021466d8c332b4a019a042c68f0162) (ReplayFast.packedGroup 6 0x2e449f811f284e0d02010c00903864c14025826d04ae016401e84b302b24e2c0038031005e00a407a80f7017253ec8e4807101ba24fc0f483af1fce509c31b8827004e14c49a58e2f01121bac01083b280b300f4259804b001205640e1927d239a00bc01480f504da518405c94fb2392509c06e83af1fce3f7424c882680af015c02c822308e90026004803d838600f49cd8fea807b01347f040098386024c02e80570012517c24095d3007a03cc0b2403d8096024c05a84b303860024077945f016603fc12b805700b20a9401e85e71f5100f601e81c30012517c0258093016a12cc07780b304d20874a6887fc807b070c004945f054a031c252849d0096024c05a84b301de02cc07f825700ae016401e8d9d0bce088c19794d11a05031e0258093016a12cc0e1800901de517c05980ff04ae015c02c804d20c6179c111821d068d02ce8a881b30c6e405406340099dbe01347f0804b012602d40048d6b016618f47e540b3838607cc0a8964b006203dc1d2856b00420bd2004c4b30096070c0c0809300ba02cc05a81730012015c02c8481093a04a425281151ad6053470883a9072e0ebc010800f020a048c139414d838601740258181012602cc6b580ff04de3fb40a6826906c505360e18129022a120425981730012015c02c835b029a01841d4839922a2091400784050246419a0a6c25700f207840f7923f060624fc26a8105080a112c71c822320c104568bc81e127d903fe025809304d23f0202ec1c30302013481a804b012609a4059805d02a238441d48e9080bb070c0c0805d00ea013481a804b00ee0d348ad809304da36341ce836f22d20534134826f04ae3a4411f81710b72459c044405d8386060402690350096024c1348d8d016609bc1368e91075201840f0955301fe017411f4093a95e070c0c0804b084e509c049800f127e1be4a2f83390742232443881dd115d024ea5781150096109ca13939d02e6001c02b8059033e1b2434e8e231fba3ea404983390446085c3808fc0822b012c1a480db022a02ea1a4c1c3009606040269035205e52bc717901322ba4e74a138ffd0672088c899868e8247015c091404b80963eca1a3d4d11cbd0d0647387d906921f1219cc82b0672212c1a0885e867320ac1a3833910ed022602b80591c5e404c80f80891ff908662d485ad04320cbc0078230869b04a40c6434ba0523b0a18cc5a5211d0c0618c907485d7023433d86f900190b4eab58532856b0ad412a8a18856b0b4c15a918b0f2e441c50e91cf13b90b4e30882b48523173c03442878a2e06320afc15f1f3109562e58068800b053c0024147828e202c0b58d80844f003c0e24221a36e1a2c8bb9146815b460405641c5838a25d201ac5b9256612fc01a41c5838a017c11d822111ce250419d8481001619fca628986844325744c794270a3e25fc33f8c4b130d07fe12a8d150545078e13e8064838b250433f8085810a264a0bac1df129d021e04383151281021e13d82a5021a0c3c1a7864b0b96021c104828307c247f404a81e31ce20f640ea93ae810f0a1c04382a30cfe261c48381751062239c131833f01563a1420692551fad05d614b8c4b04c5021e33f89870b96509c325851b0a3e097413182970016239c46185b90972241c0438eb08243076c49740f38a5e017a057c11b0389008e2d48022811f46dc3458aa080d3239c0ff867f148601a431a942b0cf6094400b800d0242120c1a580f322720e3c4f9406983fe19fc4738a4300d2003444f86770a4a089c047881b069501a60ff867f0cf6509c03480ae82430ad44ee808f141e284c241812102e907fe33f8a490c66509c0ff8a490cfe290c0e7861123161e84346822105224a2c1c8873714750a462d4861113e2284c06788e6844319fc521942b142e303c51841ff85da0ef20f5c34d194502467dc80911f29023633f80698c6a01a40f58677011a0d640ff408d82e637ac03486350c0217c49788139006e04d41cf806f00524d0405b830080d30eb403482910d1e02341cd83b705a607fc19283b1121a088414f42d380d218cc49783ad00d20a44347808d0c660b4c192800f13d10b4e31982eb06460b4a1dbc0690c661d744f48069075a023431981ff125e0ec60cb801706b240fa1d6c4b907350bae33b90d685231804993422192520e1c88f408d8c6a002a034c677011a1804993822103fe0c3c1928359237619643ce872f0c0247241cd863300d206e425c8b4313a5023630086250c660e6c11093270eba19dc046803b21ce0a44937830b120e0bac845845505ae3d221d5c4cf096e430a148c30f064a246414886190cae2d844c042218cee18cc13d808d073618cc31a85f1044204740cb800b09723e3c09c903e874f01a48e4439f802e261a1cdc6330c6a331a1c4c29d14c90e0e00d8375020d0df622c88e680d3084c95e401d803a01a21bac173260a11021b9c8410bae37da1b5c2512872068a00fc01f06f90d5600f8b4481e3007c078421f803e087a081c01f0205079e00f81e6845f007c117425d803e0972034c01f00d1045e00f8116809f007c027434f803e4242086c01f02190d3600f83748697007c1a74345803e0d3219bc01f2d210cd600f89108667007c3ef4097803e025a095c01f02550cc600f934c8653007c71b431d803e2b92075c01f01d50bfe00f8a7685fb)))) (q (q (ReplayFast.packedGroup 6 0xc1c184803f24860a842cd800d025a239c32783091cf6164c120404b803a003c02580631a7d004e8998f35002501ee11091d2805b16a40604013805a01ec009817304ae0d646fb80d92cb101ee0168173010a095c03d8090810b0d640b4407b874e02f42fc806f006d00b603d80850cfe290c2d4802c810b1be433f82db0eba16a4007827727ca1e7c3a1845d12b20e1c4ab883112bd01ee0e786f9001e06aa03ac40d080500461a1801080870cf4021406988720e2202ec32f01cd016e00780f080a7574c020832f07c901461dd831b015a1382025c08d05d9010e37e86ff22321eac8c88583288501060408521001100a695393408013509c33f8029031a063c00495d31eaa18d40949239295e16340208433008638140c584c709460b6c16380d300e9010e020802900123d542c6818f2ba652bc91c867f00860d8c06d801d051a44fc21186ad001e0dc40c8805301a5010e33f8029031e0024ae980410c96509c91c8f550b1a1664a5786350096046c0dd82b70d5a229401d8f010085012e33f800f1b3e090c01d842300870fdc059404180520634695802900123d542cc858d031e574ca57867f0d5a012c44d80b2801300a40c7803f00820024a5793870c02035c0c69427044e0b34168815106ba4cc4a0f8049256901064268028807f02349674029808a073c02085cf007e00a41738045056a509c0e7867f14861e74397861110b228cc4df9239032628f2020c04500d100fe02281cf0b5219fc521836304fa00b615a845d0eee1a2c014c6112316073a00ec36100ba19fc042875d27aa11f4b20802d011200740d18251007601ec2338437070a4c9c15c80290bf2172c9ec83a30082517c1b5401d810a590423e93d500ba19fc01f807b003a03a49d880290c16058a00ec08527aa590401f807b08fa00b402e808d00860db41c2820700c6246400e8051061605bc02d401d8cfe01bca5c835d0039010e6f09514807f0214b20847d00ba1d7409e91df030619fc20d90291bb6437c12e85a9120e172401f80fd008609848bf403f920e437c016808d27aa0bb448c8099021e01bc0f880bb007d02668688f2925a20ab4a3b906481130214b20847d27aa01743ae867f05b60d842908f551b2e10f4644835d0b32246408780290112440c917818b09b2552404c834a8113068c128803b0112062a059c67f20524c82042c05d038a20c44c7407586c2440c25380e922b1017602e80851281017602f807501660d8402e809308fa590404c80d3086e4f541ae80cd0a2e0ebc05b836922da129c25495930596067205bc43702fa031204cc02d28b64f5404c807b070a02241fd83f928e2164c066815d061502ce049847d005a516c02e80b3016e02641c283fb0aae017a05bd1b900be264c03a85c7027a0e54059854700ea02dc2598361018e31348d381190319031e308925912e902de14b81ff046102ce02e80752c824f54049835d06c202cc24891df2486564c05b40c587da11dc103810e816f02dc9f882ec816f246408780c8816700ec162409380ba017c062801f0506241c1458289012607144a08379069e10cc2d49329123207f4036409380ba017c062801f05060d749ea847d00ea4c9c95d81f1005a10dc2fc860123b20574a33920b095a061c499892712523454490408988660e5c1774075865601d202ec35d00b901d6b20836100e9017600f805c80eb44cc18493c904260624921813080bb01740e296412ae2024c03a81c527aa04c40f881870111024e02e81c500c634fc48c93d505065524064407580ba0714031807481132494493829f125227ec499407580ea071469f891927aa07540644063ac82590c08895652576490a02ec36101e6261c02e8d2b050d01760798987019a145c0588361075e058402e8285078604f40c18a3901f901760fa81f90192246200ec01d1232492c064405b86ba032202cc1850351015e4a0833703b608ba026c2f7020500761ae82c902ce044403b82cb0c0a4fc41338d2b0df20d8400e837112e2261ca388908803b0d84721804d0312239c521947106c2440c8138909003a0a0c08b867900d10136302801b03ae25c44848986809709441aa805b045a071201ec619032500c633f80a880534844a38402781020712003c3591fda0d54128841f038a016c2ff820f077e03ec0198361000e037c0138fd501d60d7c0a3400784a2107c02d85f70c0617fc0da820f077e03ec019860b23aa0d840ad82cd000e4efc01480278622236a003c05b0c1617dc30185ff036a056c166835504a2083c1df8007083e03ec01991d506c200f401385b9006100f60e283ef02a60e740148839049a4e747ea812b0666096c8d74031877e00cc8ea838d07e9009e20f8028800f107c1df860b06c203649c5800702b6009c1668e05005304347ea4007883e4e2c06c91d50e464b740ad84290c1616e41f48e01000e02dc01581d3059e043410a8fd4800f182c12b841f01b206bc09b92dd06c2056c21494fb0056001c7e08fe703a60354167947f042a1ff2013c60300c605b2010c05b02e609442218355026a37aa004c6ad0389001e0258009239a012c137825700b200240ac938b0386001c0269305008e008486e8dd32172428472d8f25093a12941e88057219a4174155820a804300240e19305009609bc0ac938b00424b34096807500de) (ReplayFast.packedGroup 6 0xb5403b805700b700441c581bf22660cc202bc3bf02364fd410f4055877e350c02592490371014e06c804b00de04cc295817a80830cbc1938010804f37ac0c6804a804719fc00b4011804e012c02a801100820044013938b00a60e0402a8fdb009641f4745401180aa0044013804b0046015c49f40238022008c00b80550022009c02583810705008e02a80270096008c03194671faa057c008938b00b60dc2031c055002239bc24880550022009c025800d0801016e248800c80ab0154011849480ab152c029c00d0021008e008830f004e012c0118401001a009c008802300a60c3c02584010cfe14a4000852c8047004409580270096000c16e80110046016c8f680630b560c3c6e687670e6a1cec89b92e901160154199405b804e000c008800d000d008e00182dd0022016c011819500ce0cdc25a812a80cf00440068061a84e0b7a001c54b0005016e02d894d0421016e1908313046d014e008805300b619fc006405b80a60c3c008802700960cdc2df806106e20e0416e819700b605249b3405b861e004402a805a80c3014c1878011004e012c9c5806107020dd4737406180c20b72031cbf506360c4c102406180a60044013804b032e14bc295814908763e74033901709e5014e013804b0082009c025805300af519c6f54053927e0042021c045009501069c581b88047008c16e8041015200442d493470f2e475ca4584df182e177c06740238022009c025819700460c840218359001a3f52021cfa3002e3e62011c011004e012c0218197155e008c59a404380221844a16812a80830044013804b00824c348d687690eb64cbc3d092f7164d01060088329004e012c0218c2d001a0102021c01106522aba020c495293100f614092e48023250448c8027009600440ca80410086014c4c380bf2a3e1e8401e868d0f66258a021c1c5008202c402081c50086018411840438db60972020c01112322504013804b00820a8c043847f046219fc4c391d50086098cb5e840d1f9d010600889191282009c025831525ea1e5c8eb914100a6261c8ea80bf0d8a261402196bf0082256401d840d21a1004600880538cfe250448c8293004e012c02b81b1069e18642d4928e8023071400889191282009c025805300c208c428d86352622241c043833f2c721c3413d82e1053d0186013804b1282261c131840d04ba12bc3d7868d23da0b4c13f40538022261c4a089190526009c0258619062a02fc2d492f50f9e1e7c3ce87430dee0acc01e87d903be258c4a9840d08ba47b44b793090f3212f40cc830128fd00f648c8941004e012c3e789072be60712008c91912820714013804b007a004418a80bf25ea1f3c3cb890723ae450436291cb13090046013804b12820a8c02980110461014e4a081c50c6a4c44483833f1fb900f601389190086021c4c38941038a012c01e80390926014c020803b1fa5014e0258f9904c60a8c7e686bb02f217041dd840324a651ca021c98712822464013804b061e085401e804104c60a8c0218739223249b419d829e80870eec20685c125c601d411e89068083077c32592f50f9e1e7c3cb89070e76475c8a080950b9e1b140528959129617040bb83b500e900f6025803d046226148a680e525e900f6149899a804f003c13b81c5128201041878215043a010c013851d0a2e261c01e8053069e250430c85a90d4636a454785e500d647ea029c30f0fae1f64118821912c6261430c808f0b82103401193090eee17640688100807b0a4c0d0823112c600f44c24027801e0714020802704ee0c3c10a89410086014c4838209050601b402f80cd075e105c20c818d025201847388121132d014e4a0825706f21dcc8ff87a30f624bd4118866f053d010e18780531062080c91c827b0b524bd43e1879f12465984494404180c601046a9800f04ee071400e80270086261c058867f069e4bd42d4879706c6090c04483d500fa0e4a044c1c50cfe009c066834f25ea1e7437b83af003a2504013834f06c60b9c15781c104964ea4013834f003a25041b182e7055e07040c7824b0d2252ba03ed141128208049ff823323f5018e020800f038a145c4c3801d00850106007827712820c540e28041069d010e0318043001e009c0044043801e0d3c021800f072601f40138363001e010c03183930a5e090c3c7907b24c6254c20e840921a501f613b8619001e2504547807d001e0714a0c89208087003c4a0804304ed018e007894104ee0714290851d0087010c4b1840b04c5010e0138941052605cc031823106c60b9c0d0829f067a18bc02182e3119e4084849813b09a9018e4c9903b151e24a2025c04b0cfe03b40e7404b80be0954009829113d2073c2d489bf06fa30ba01fc0a315da09245fa402980be004e014803f0cfe004c48382eb0b962c641618a150c22462c3d0868d081a48344df4029a3be476c33f92f9001a00fc47383c706b2012c91c80291e0e12dc8f6841b2055012e8ed867f25f20034193803b268217e41ab803f11ce0d6472180372092503a01fc67f011a193c3ae80630b9e4be4ae9800f04ee002c025809f102602d48ef913326820c3c1a9803b28ba17e4172803f25aa093c25b80e10755012e1ab835d0095018e00986f907c900fe0078f55027a09740c1833503be1f2c626401380260d5c1ae804b0df20d8433f82572266)) (q (ReplayFast.packedGroup 6 0x1a3457e920c801f017c00980090022046c006813906be4754025836103ce003c0ec80172472008415396bd108241fc08e938b27c5005e02f80090026004408d8139009600ac11b8013002200c4011400f80be002400980110236003409c804b03ce0cec05383171e720bf417f851b039600c40f6400d80be004c00f8009032a148428f8023081a00340078317065a07b2007c2a70ea608da006c05f0026007c2068009032a16a418d832300f62a02004c05f004a012c004800d0236005c007864b002619e433b80190d5a4e2c0d28e7b04ea0d8a00cc64b0096046c9828097007239ec00c938b05360adc0e4836303ee030c3808ff906fe00840f385b90345009602f80090052009c290851f004a072c3be86110f2e475c60182bf18fd009601281d1081a1d4c0de40258c224c2425c8c1900a232e2004c029001e004400f800700be06340129427081a00240c78353006600dc7858253226a4ec4122808305ae2f8a01bd45f0576013a01ac64b0b9e05da019c64b29a253c402483dd0195009e014801e801f003c0258007002e0dc4737938b027d003e0078371002e006c0c7400f806a003c019805f0012009c290945f03125344a7885b900b900d673781070067005c017c18f005b0104a68402b84a2006c697401f80be0b6c00380170152122c16d802b271e0044292819b08360dec21a801f0c96046c33b88411ff2006406c80b923aa10a41b2817e80574e3c8f6805f05b6001c00b80a9091600ac11a8229044a00dc154402b815218440158c1f182e4a1ca45402b8152122c18d8fcd06762f2c0168bd28047005416c8323062e0b02010c01f0db600bc0108435271d0086010802b00460052015c40d005e110c21a802109ce147c203801f077e012c005811300563c1c00a93051cdd00ae025825f06c23a24a7d93512716226c015807f1d3e0fcc03c809c805f004c00880150042147c025800b003e005c0cd91ed271e10340898f0725ba47b400980110236147c025864d0cee0d7c00c81b51d120a6c16493510492074a010c01f24c64e3c2068024803f007c2088033003e1044206820d0efa1e5c8a08013103a005445b804b0a3e009200fc013103a0bcc16d804b002a3b2c18d8e3305f5007629d85d7082500560ba8015002607144a0864b035600ec08d801d0cf2146c017826b051e0a6c14e8971003e116c17c868e803f005400981c51282007428d802f02ea148402581ab120e04bc04d401d9cd6005600a81c50df200ea00ac1ab0b5200ec00f805f092202c428b89930b7e00744a08081019a0ebc3138407002a47ec03692b12a3a1224093830f03c6013200ac05f019a007c4c9803b0c4e00744a085bf092206ac2d4801523360f543d4804101261a2c036806526da049a00ec01f00be00ec14c8517010203341d792f9064a120c483801d27aa0c1423e85ff06c658f42d2921105e20374050401f8076007c4a092c10c9e44cc97c832511da4f54b1e802107a6265a010c04b0c4e001c483932d0f5a1b9401d811b02aa1a3c132954312bd007e02f80cd007602c400f804b03560bdc4c985bf068600540218907023600841ea806d086611e496a810b00820a0c01a404380760bdc4c98343267a1eb437281ab0b7e005402f80cd0162007c2d487b704060c3c01083d5072601b497d80648077004489980110026264c2df803b03560ba4a8e403b8022004c0218045068a00ec0d54045a2660042021c0110026017c0088013123206ac0589133063e16a447d8141068900ee48c831f061e00440099133003e23e495f957111f500ce98a8ba4806305cc0038033006219fc292403382e6001c1dd864b0a5e10342928c490c6a06ec4b88fd7006641240ab9249015e39ea019c63502e63f5c82492490066071c12c8e7a806f10b431482952602047419d910f0dfa1d24186402f8cfe00ec01b938f005e004c18e8c4b034e029c115403b806e010c0228ca306ee188401d404580862d346514043806e0d9c02180a7175e0e1c3be40438efa1e5c8eb948b18d100ee33f938e806f19fc01b802f0076010c9c7913907761034624827e80874e3c01d81a7085655ac9308262807716a4308942d0c3e033c4aa4037805e012c41895d30cfe4e3c01b803b0c2244e40c98b06807731bc0538bb6806f20c40098058805f004c0f58ca3014e2ec465186130cfe55ac984938e804f1484a57871c80430d3c093862706a1001e7f68491005e01040038027260a00840258fed043600ea017c043000f009c04280271ad6001c0a7810925ba00440198361009604cc096802f01ea50ec0f48271036e3f72019c11b006d009e023802706c24b740198045002201a4010804b06be05ec06c84292d660b3416491d902fe068c1c280351ba9011602280330096009c0bd80d908525acc0a2849b26d6052a022c013008e477c025804502f6014cb2c404786b2009a019c02104a23fb2010c0331b02001c025802109e100ce019802700aa00cc02580470371015620f8067002100ce02d8055078a00cc326804b25ba0d8400391d529f6107c405801102d608e403181cd1a7250ec2528057005e07a418c81b7235e050c1ed4063878a53ec9a9817b0095016e1e2806300b6012c13c86a70249016e2d2805b00cf34e402f40638c9a107c057801080ab490402a4057a60a169409a812d243a) (q (ReplayFast.packedGroup 4 0x12c0209153056239ea006c0050922041c0168e6e801300142488e6f0012041a005c0050922002c2ae854901c61372005c005035a0014248800b11960d5c00e400b80de01c403980050922037c77f8e6f0012012c0038001026639ea004c00501f200ba002c00906b2017c009801f00120654006835f000a02048ea96bd1f863f3c20681cb268e1e84346863d0a690016006805f0026007c005800509723f42002c00900be00341af80130022007c0028fcf081a008415e8bfd0fc231d2002c0052d7e0ea49d8928b179e1f24123400d80be003c030823b00be004c00f800d001e072c0048195002e147c19681d0802f017c009801f081a004408d80090096475409c96bd002e00ac7eb8031067608da00bc00923aa5af402f80130022046c09c804b003e103428d8017007e0a9c12b80ab023a4d4473b401786763f5a007c00d00be004c004831b001e0d84957805f0026007c3be87a10d1a004408d8009032a14dcb058535080e20745fd84b3097201945fe803d0a4200d4025813926a20dca007c05f0026007c3be87a10d1a00240ca87b2801b017c00981e7003e00240ca800d000e509c04080230016003c61780a7062e0cb417e81e503da47b425c8da103f5003e02f8013063630ba006c05f0026007c006804b001e0c6c191877d0f42) (ReplayFast.packedGroup 1 0x2a0014248801b00060004003842f0095001e001800501f2063a001c0030009000600280030012002c00284911cde041c0038001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33339 : (runProg 6 (evenMask 217) (s33339,get4 s33339 0) p33339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h13 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h114 h124 h128
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33339 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4100 u50 50) u114 114),Z7415,(R u1 Z4 1)⟩,⟨(R u53 Z1032 53),(R Z4991 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2000,(R Z5535 u103 103),Z2000,Z2000⟩,⟨(R u121 Z2938 121),Z6740,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4506,(R (R Z7601 u46 46) u95 95),(R u65 Z207 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5107,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2189,(R Z5730 u103 103),Z2189,Z2189⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z6921 u13 13) u77 77),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z459,(R Z4766 u78 78),Z459,Z459⟩,⟨(R Z1473 u13 13),Z5269,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2382,(R Z6018 u47 47),Z2382,Z2382⟩,⟨Z3581,Z7107,Z3581,Z3581⟩⟩,⟨⟨Z736,(R (R Z4878 u51 51) u78 78),Z736,Z736⟩,⟨Z1739,Z5401,Z1739,Z1739⟩,⟨(R u53 Z2728 53),Z6329,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3835,(R (R Z7261 u46 46) u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4168 u50 50) u114 114),(R Z7444 u95 95),(R u65 Z24 65)⟩,⟨Z1087,Z5013,Z1087,Z1087⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5560 u50 50) u114 114),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2982 121),(R (R (R Z6775 u13 13) u46 46) u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4592,(R (R Z7657 u47 47) u95 95),(R Z279 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5151 u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z5761,Z2233,Z2233⟩,⟨Z3382,(R Z6978 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z515,(R (R Z4801 u78 78) u91 91),Z515,Z515⟩,⟨Z1519,(R (R Z5302 u50 50) u114 114),Z1519,Z1519⟩,⟨Z2446,Z6110,Z2446,Z2446⟩,⟨Z3633,(R Z7134 u47 47),Z3633,Z3633⟩⟩,⟨⟨Z780,Z4907,Z780,Z780⟩,⟨Z1815,(R (R Z5443 u91 91) u103 103),Z1815,Z1815⟩,⟨(R u117 Z2749 117),Z6426,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3878,(R (R (R Z7303 u13 13) u46 46) u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4274,(R (R Z7483 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,Z5035,Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R (R Z5658 u51 51) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6824,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z334,(R (R Z4686 u50 50) u114 114),(R Z7720 u47 47),Z334⟩,⟨Z1328,(R (R Z5181 u50 50) u114 114),Z1328,Z1328⟩,⟨(R u60 Z2261 60),(R Z5797 u51 51),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3456,(R (R Z7031 u46 46) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4820 u50 50) u78 78) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,(R Z5352 u103 103),Z1568,Z1568⟩,⟨(R u128 Z2483 128),(R Z6218 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3708,(R (R (R Z7185 u13 13) u47 47) u77 77),Z3708,Z3708⟩⟩,⟨⟨Z864,Z4935,Z864,Z864⟩,⟨(R u117 Z1907 117),(R Z5466 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6522 u47 47),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R (R Z3989 u78 78) u91 91),(R (R (R Z7340 u13 13) u47 47) u77 77),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4368 u91 91),(R Z7543 u47 47),(R u68 Z161 68)⟩,⟨Z1143,Z5078,Z1143,Z1143⟩,⟨Z2173,(R (R Z5696 u50 50) u114 114),Z2173,Z2173⟩,⟨(R u128 Z3198 128),(R Z6870 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4742 u78 78),(R (R Z7784 u47 47) u95 95),(R u68 Z372 68)⟩,⟨Z1363,(R (R (R Z5216 u50 50) u91 91) u114 114),Z1363,Z1363⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z5837,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3531,Z7068,Z3531,Z3531⟩⟩,⟨⟨Z595,(R (R Z4857 u78 78) u103 103),Z595,Z595⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5375,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6274 u13 13) u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3758,(R Z7224 u47 47),Z3758,Z3758⟩⟩,⟨⟨Z950,(R Z4957 u91 91),Z950,Z950⟩,⟨Z1963,(R Z5493 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z6673 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4055,(R (R (R Z7380 u13 13) u47 47) u77 77),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R Z7425 u95 95),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),(R Z4997 u51 51),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2032,Z5542,Z2032,Z2032⟩,⟨(R u121 Z2943 121),Z6752,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z225 u77 77),(R (R (R Z4530 u50 50) u103 103) u114 114),(R Z7623 u46 46),(R Z225 u77 77)⟩,⟨(R u96 Z1219 96),Z5114,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2213,(R Z5736 u103 103),Z2213,Z2213⟩,⟨Z3323,(R (R Z6927 u13 13) u77 77),Z3323,Z3323⟩⟩,⟨⟨Z466,(R Z4782 u78 78),Z466,Z466⟩,⟨(R (R Z1497 u77 77) u95 95),Z5276,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R Z2397 u78 78),Z6042,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R (R Z4884 u51 51) u78 78),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1760,(R (R Z5407 u50 50) u114 114),Z1760,Z1760⟩,⟨(R u53 Z2735 53),(R Z6334 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3858,(R Z7279 u46 46),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4194 u91 91),(R Z7450 u47 47),(R u65 Z28 65)⟩,⟨Z1099,Z5019,Z1099,Z1099⟩,⟨(R u57 Z2086 57),(R Z5567 u51 51),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6784 u95 95),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z296,Z4616,(R Z7679 u47 47),Z296⟩,⟨Z1300,Z5158,Z1300,Z1300⟩,⟨Z2237,Z5773,Z2237,Z2237⟩,⟨Z3413,(R Z6992 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z526,(R (R Z4805 u78 78) u91 91),Z526,Z526⟩,⟨(R u96 Z1530 96),(R Z5315 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2451 u103 103),Z6129,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3644,(R Z7159 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4915 u50 50) u114 114),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1851 68),(R Z5452 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6466,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3882,(R (R (R Z7317 u13 13) u47 47) u77 77),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4314 u91 91),Z7507,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R (R (R Z5042 u50 50) u51 51) u114 114),Z1122,Z1122⟩,⟨Z2145,Z5671,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6831,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4691 u50 50) u114 114),(R Z7736 u95 95),(R u4 Z341 4)⟩,⟨Z1335,Z5194,Z1335,Z1335⟩,⟨Z2272,(R (R Z5805 u50 50) u114 114),Z2272,Z2272⟩,⟨Z3470,Z7048,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z564 4),(R Z4840 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1572,(R Z5358 u51 51),Z1572,Z1572⟩,⟨(R u128 Z2488 128),(R (R Z6238 u13 13) u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3718,Z7196,Z3718,Z3718⟩⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z4940,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1924,(R Z5473 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z6570 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4010 u78 78),(R (R (R Z7349 u13 13) u46 46) u77 77),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4388,(R Z7557 u46 46),(R u68 Z165 68)⟩,⟨Z1161,Z5086,Z1161,Z1161⟩,⟨Z2177,(R Z5708 u103 103),Z2177,Z2177⟩,⟨Z3211,Z6889,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4746 u51 51) u78 78),(R Z7805 u47 47),(R u68 Z379 68)⟩,⟨(R u60 Z1398 60),Z5227,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2323,(R Z5845 u51 51),Z2323,Z2323⟩,⟨Z3545,(R Z7073 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z669,(R (R (R Z4862 u50 50) u78 78) u114 114),Z669,Z669⟩,⟨(R u65 Z1689 65),Z5383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R (R (R Z6282 u13 13) u47 47) u77 77),Z2658,Z2658⟩,⟨Z3762,Z7232,Z3762,Z3762⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4961 u51 51) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1967,(R (R Z5501 u51 51) u91 91),Z1967,Z1967⟩,⟨(R u57 Z2926 57),(R Z6679 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4061 u91 91),(R (R (R Z7388 u13 13) u46 46) u77 77),(R Z4061 u91 91),(R Z4061 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4126,(R Z7430 u46 46),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R Z5003 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2044 56),Z5549,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z6764 u13 13) u77 77),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z248,(R Z4548 u103 103),Z7637,Z248⟩,⟨(R u57 Z1239 57),Z5136,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R (R (R Z5742 u50 50) u103 103) u114 114),Z2221,Z2221⟩,⟨Z3351,Z6940,Z3351,Z3351⟩⟩,⟨⟨(R Z488 u78 78),(R Z4787 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1505,(R Z5287 u51 51),Z1505,Z1505⟩,⟨Z2428,Z6058,Z2428,Z2428⟩,⟨Z3595,Z7120,Z3595,Z3595⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4892 u50 50) u78 78) u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1765,(R (R Z5420 u91 91) u103 103),Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3864,(R (R Z7287 u46 46) u47 47),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R Z7464 u46 46),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5023 u50 50) u114 114),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R (R Z5575 u50 50) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3015 57),Z6796,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z310,(R (R Z4628 u50 50) u114 114),(R Z7693 u46 46),Z310⟩,⟨Z1311,Z5165,Z1311,Z1311⟩,⟨Z2241,(R Z5781 u51 51),Z2241,Z2241⟩,⟨Z3422,(R Z7004 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4811 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1539 96),(R (R (R Z5321 u50 50) u91 91) u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2472,Z6146,Z2472,Z2472⟩,⟨Z3671,(R (R Z7173 u13 13) u77 77),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z814 1),(R Z4922 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R (R Z5456 u91 91) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6480 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3886,(R (R (R Z7328 u13 13) u46 46) u77 77),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4328 u91 91) u103 103),(R Z7518 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R Z5050 u51 51),Z1126,Z1126⟩,⟨(R Z2159 u46 46),Z5678,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z351 4),Z4732,(R Z7755 u46 46),(R u4 Z351 4)⟩,⟨Z1339,Z5206,Z1339,Z1339⟩,⟨Z2290,(R Z5818 u51 51),Z2290,Z2290⟩,⟨Z3489,(R (R Z7056 u13 13) u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z580 68),(R Z4847 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),(R Z5364 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2494 128),(R (R Z6250 u13 13) u77 77),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3729,Z7204,Z3729,Z3729⟩⟩,⟨⟨Z911,(R (R Z4946 u50 50) u114 114),Z911,Z911⟩,⟨(R Z1949 u46 46),(R Z5479 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6586 u46 46) u95 95),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R (R (R Z4027 u50 50) u78 78) u114 114),(R (R Z7357 u13 13) u77 77),(R (R (R Z4027 u50 50) u78 78) u114 114),(R (R (R Z4027 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4399 u50 50) u114 114),Z7578,(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R (R Z5091 u91 91) u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2181,(R Z5715 u103 103),Z2181,Z2181⟩,⟨(R (R Z3235 u47 47) u64 64),Z6902,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4753 u78 78) u91 91),(R (R Z7827 u46 46) u47 47),(R u65 Z421 65)⟩,⟨(R u96 Z1431 96),Z5234,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2345 u77 77),(R (R Z5862 u50 50) u114 114),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3550,(R Z7078 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4868 u78 78),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u65 Z1700 65),Z5389,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6302,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3809,(R Z7244 u46 46),Z3809,Z3809⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4968 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,Z5524,Z1971,Z1971⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4080 u103 103),Z7399,(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4150,Z7438,(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5007 u51 51) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2071,(R (R Z5553 u50 50) u114 114),Z2071,Z2071⟩,⟨(R u57 Z2953 57),(R (R Z6769 u13 13) u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z264,Z4563,(R Z7648 u46 46),Z264⟩,⟨(R u121 Z1268 121),(R Z5141 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R (R Z5755 u50 50) u114 114),Z2226,Z2226⟩,⟨Z3357,(R Z6967 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R (R Z4793 u50 50) u78 78) u114 114),Z493,Z493⟩,⟨Z1509,(R Z5293 u51 51),Z1509,Z1509⟩,⟨Z2437,(R Z6086 u46 46),Z2437,Z2437⟩,⟨Z3610,(R Z7128 u95 95),Z3610,Z3610⟩⟩,⟨⟨Z767,(R Z4903 u78 78),Z767,Z767⟩,⟨Z1799,(R Z5424 u91 91),Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6386 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3874,(R (R Z7297 u13 13) u77 77),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4230 u50 50) u114 114),(R Z7475 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5029,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5654 u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u60 Z3062 60),(R Z6803 u47 47),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z329 u103 103),Z4666,(R (R Z7702 u47 47) u95 95),(R Z329 u103 103)⟩,⟨Z1319,(R (R Z5172 u50 50) u114 114),Z1319,Z1319⟩,⟨(R u60 Z2248 60),(R (R Z5790 u50 50) u114 114),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3428,(R Z7018 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z548 4),(R Z4816 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,Z5332,Z1564,Z1564⟩,⟨(R (R Z2479 u47 47) u64 64),Z6174,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3682,(R (R (R Z7179 u13 13) u77 77) u95 95),Z3682,Z3682⟩⟩,⟨⟨(R u65 Z849 65),Z4927,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R (R Z5462 u91 91) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z6510,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z3982 u78 78),(R (R (R Z7334 u13 13) u77 77) u95 95),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4342 u91 91),(R Z7527 u46 46),(R u4 Z145 4)⟩,⟨Z1132,Z5072,Z1132,Z1132⟩,⟨Z2166,(R (R Z5687 u50 50) u114 114),Z2166,Z2166⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6850 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4737 u78 78),(R (R Z7763 u46 46) u47 47),(R u68 Z365 68)⟩,⟨Z1347,(R (R Z5211 u91 91) u103 103),Z1347,Z1347⟩,⟨(R Z2294 u124 124),(R (R Z5826 u50 50) u114 114),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3498,(R (R Z7062 u13 13) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4851 u78 78) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5368 u51 51) u103 103),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2498,(R (R (R Z6258 u13 13) u77 77) u95 95),Z2498,Z2498⟩,⟨Z3738,Z7217,Z3738,Z3738⟩⟩,⟨⟨(R Z916 u114 114),(R Z4952 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1955,(R Z5487 u91 91),Z1955,Z1955⟩,⟨(R (R u56 Z2883 56) u64 64),Z6653,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨(R Z4047 u78 78),(R (R (R Z7365 u13 13) u77 77) u95 95),(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4420,Z7591,(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R Z5101 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2185,(R (R (R Z5719 u50 50) u103 103) u114 114),Z2185,Z2185⟩,⟨(R u128 Z3245 128),(R Z6914 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4759 u78 78),(R (R Z7843 u46 46) u47 47),(R Z436 u77 77)⟩,⟨Z1469,(R Z5261 u103 103),Z1469,Z1469⟩,⟨Z2376,Z5974,Z2376,Z2376⟩,⟨Z3570,Z7087,Z3570,Z3570⟩⟩,⟨⟨Z713,(R Z4874 u78 78),Z713,Z713⟩,⟨(R Z1734 u36 36),Z5395,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u53 Z2722 53),(R Z6314 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3829,Z7252,Z3829,Z3829⟩⟩,⟨⟨(R u68 Z1013 68),Z4972,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z5531,Z1975,Z1975⟩,⟨(R u121 Z2934 121),Z6736,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4091,Z7405,Z4091,Z4091⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4104 u51 51),(R Z7419 u46 46),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),Z4993,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),(R (R (R Z5536 u50 50) u103 103) u114 114),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2940 121),Z6742,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4508,(R (R Z7602 u47 47) u95 95),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),Z5108,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,(R Z5731 u103 103),Z2198,Z2198⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z6922 u13 13) u77 77),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z461,(R Z4767 u78 78),Z461,Z461⟩,⟨Z1478,Z5270,Z1478,Z1478⟩,⟨Z2385,(R Z6020 u47 47),Z2385,Z2385⟩,⟨Z3582,Z7108,Z3582,Z3582⟩⟩,⟨⟨Z738,(R Z4881 u78 78),Z738,Z738⟩,⟨Z1740,Z5402,Z1740,Z1740⟩,⟨(R u53 Z2729 53),Z6330,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3837,Z7267,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4184,Z7445,(R u65 Z25 65)⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨(R (R Z2081 u103 103) u120 120),Z5564,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R (R Z6776 u13 13) u47 47) u77 77),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4598 u50 50) u114 114),(R Z7674 u46 46),(R Z280 u78 78)⟩,⟨(R Z1282 u91 91),Z5155,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,(R (R Z5762 u50 50) u114 114),Z2234,Z2234⟩,⟨Z3384,(R Z6979 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z517,(R (R (R Z4802 u78 78) u91 91) u103 103),Z517,Z517⟩,⟨Z1520,(R Z5305 u51 51),Z1520,Z1520⟩,⟨(R Z2448 u103 103),Z6114,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3635,(R Z7139 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R Z783 u32 32),(R Z4910 u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1816 u103 103),(R Z5446 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6434 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3879,(R (R (R Z7304 u13 13) u47 47) u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4290 u50 50) u114 114),Z7501,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R (R Z5036 u50 50) u114 114),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z5661 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4688 u50 50) u114 114),(R Z7723 u46 46),(R u4 Z335 4)⟩,⟨Z1329,(R (R Z5182 u50 50) u114 114),Z1329,Z1329⟩,⟨(R Z2264 u36 36),Z5800,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3460,Z7038,Z3460,Z3460⟩⟩,⟨⟨(R u4 Z560 4),(R Z4824 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1569,Z5355,Z1569,Z1569⟩,⟨Z2484,(R Z6222 u47 47),Z2484,Z2484⟩,⟨Z3710,Z7189,Z3710,Z3710⟩⟩,⟨⟨(R Z885 u20 20),Z4936,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1914 117),(R (R (R Z5467 u50 50) u91 91) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6546,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R (R Z3990 u78 78) u91 91),(R (R Z7343 u13 13) u77 77),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4378 u103 103),(R Z7549 u47 47),(R u68 Z162 68)⟩,⟨Z1146,Z5080,Z1146,Z1146⟩,⟨Z2174,(R (R Z5697 u50 50) u114 114),Z2174,Z2174⟩,⟨(R u128 Z3199 128),(R Z6875 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4743 u78 78),(R (R Z7787 u46 46) u95 95),(R u68 Z373 68)⟩,⟨Z1364,(R Z5220 u91 91),Z1364,Z1364⟩,⟨(R (R Z2320 u13 13) u46 46),(R (R (R Z5838 u50 50) u51 51) u114 114),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3534,Z7070,Z3534,Z3534⟩⟩,⟨⟨Z663,(R (R Z4858 u78 78) u103 103),Z663,Z663⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5376 u50 50) u114 114),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6277 u13 13) u46 46) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3759,Z7227,Z3759,Z3759⟩⟩,⟨⟨Z956,(R Z4958 u91 91),Z956,Z956⟩,⟨Z1964,(R (R (R (R Z5494 u50 50) u51 51) u91 91) u114 114),Z1964,Z1964⟩,⟨(R u57 Z2920 57),(R Z6674 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z4056,(R (R Z7383 u13 13) u77 77),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4120,Z7426,(R u1 Z10 1)⟩,⟨(R u117 Z1056 117),Z5000,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2033 56),Z5543,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2944 121),Z6754,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z228,(R (R (R Z4532 u50 50) u103 103) u114 114),(R (R Z7627 u46 46) u47 47),Z228⟩,⟨(R u96 Z1222 96),(R Z5127 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,(R Z5737 u103 103),Z2216,Z2216⟩,⟨Z3331,(R (R (R Z6928 u13 13) u46 46) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z476,(R Z4783 u78 78),Z476,Z476⟩,⟨(R Z1498 u77 77),Z5278,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2398 u78 78),Z6046,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3591,(R Z7114 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R Z753 u77 77),(R Z4887 u78 78),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R Z1761 u114 114),(R Z5410 u51 51),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2736 53),(R Z6338 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3859,(R Z7280 u47 47),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4195 u91 91),(R Z7455 u95 95),(R u65 Z29 65)⟩,⟨Z1100,Z5020,Z1100,Z1100⟩,⟨(R u57 Z2089 57),Z5570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6787,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z301,Z4620,(R (R Z7682 u46 46) u47 47),Z301⟩,⟨Z1302,(R (R Z5159 u50 50) u114 114),Z1302,Z1302⟩,⟨Z2238,(R (R (R Z5774 u50 50) u51 51) u114 114),Z2238,Z2238⟩,⟨Z3415,Z6995,Z3415,Z3415⟩⟩,⟨⟨Z532,(R (R Z4806 u78 78) u91 91),Z532,Z532⟩,⟨Z1533,(R (R Z5316 u91 91) u103 103),Z1533,Z1533⟩,⟨(R Z2452 u103 103),Z6130,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3647,(R Z7163 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u96 Z794 96),Z4919,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1853 68),(R Z5453 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6470,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3883,(R (R Z7320 u13 13) u77 77),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4315 u91 91),(R Z7509 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R (R Z5045 u50 50) u114 114),Z1123,Z1123⟩,⟨Z2151,Z5672,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6833,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4692 u50 50) u114 114),(R (R Z7737 u46 46) u95 95),(R u4 Z345 4)⟩,⟨Z1336,Z5198,Z1336,Z1336⟩,⟨Z2279,(R (R Z5806 u50 50) u114 114),Z2279,Z2279⟩,⟨Z3471,(R (R Z7053 u13 13) u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z566 4),(R Z4841 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1573,Z5361,Z1573,Z1573⟩,⟨(R u128 Z2490 128),(R (R Z6242 u13 13) u77 77),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3719,Z7197,Z3719,Z3719⟩⟩,⟨⟨Z892,(R Z4941 u103 103),Z892,Z892⟩,⟨Z1937,(R Z5474 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z6578 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z4022 u78 78),(R (R (R Z7350 u13 13) u47 47) u77 77),(R Z4022 u78 78),(R Z4022 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4392,Z7568,(R u68 Z166 68)⟩,⟨Z1165,Z5087,Z1165,Z1165⟩,⟨Z2178,(R Z5709 u103 103),Z2178,Z2178⟩,⟨(R (R Z3232 u47 47) u64 64),Z6893,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z387,(R Z4749 u78 78),(R Z7819 u46 46),Z387⟩,⟨(R u60 Z1404 60),Z5228,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2326,Z5852,Z2326,Z2326⟩,⟨Z3546,Z7074,Z3546,Z3546⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R (R Z4863 u51 51) u78 78),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5384 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R (R (R Z6284 u13 13) u47 47) u77 77),Z2659,Z2659⟩,⟨Z3763,(R Z7235 u47 47),Z3763,Z3763⟩⟩,⟨⟨(R Z968 u91 91),(R Z4964 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1968,(R (R Z5502 u51 51) u91 91),Z1968,Z1968⟩,⟨(R u57 Z2927 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4063 u91 91),(R (R (R Z7389 u13 13) u47 47) u77 77),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u91 91),(R Z7431 u47 47),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R Z5004 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2046 56),Z5550,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z6766 u13 13) u77 77),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z249,(R Z4551 u103 103),(R Z7643 u95 95),Z249⟩,⟨(R u57 Z1242 57),Z5137,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R (R Z5746 u51 51) u103 103),Z2222,Z2222⟩,⟨Z3352,(R Z6942 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z490,(R (R Z4788 u78 78) u103 103),Z490,Z490⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨Z2431,Z6074,Z2431,Z2431⟩,⟨Z3596,Z7122,Z3596,Z3596⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R (R (R Z4893 u50 50) u78 78) u114 114),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨(R (R Z1789 u36 36) u51 51),(R Z5421 u91 91),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u117 Z2741 117),Z6362,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3866,(R (R Z7294 u13 13) u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4212 u103 103),(R Z7470 u46 46),(R u65 Z33 65)⟩,⟨Z1108,(R Z5024 u51 51),Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R (R Z5576 u50 50) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3036 121),Z6798,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z315,Z4648,(R Z7694 u47 47),Z315⟩,⟨Z1313,(R (R Z5166 u50 50) u114 114),Z1313,Z1313⟩,⟨Z2242,(R Z5782 u51 51),Z2242,Z2242⟩,⟨Z3424,(R (R Z7005 u46 46) u95 95),Z3424,Z3424⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4812 u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1541 96),(R Z5326 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6153 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3672,(R (R Z7175 u13 13) u77 77),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),Z4923,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u116 116),(R (R Z5457 u91 91) u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2763 53),Z6493,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3974 u78 78),(R (R (R Z7329 u13 13) u47 47) u77 77),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4329 u91 91),(R Z7522 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨(R Z2161 u46 46),Z5679,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6843,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4734 u78 78),(R Z7756 u47 47),(R u4 Z352 4)⟩,⟨Z1340,Z5207,Z1340,Z1340⟩,⟨(R Z2291 u124 124),Z5821,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3491,(R (R Z7057 u13 13) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z581 68),(R Z4848 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5365 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2495,(R (R Z6253 u13 13) u77 77),Z2495,Z2495⟩,⟨Z3733,Z7205,Z3733,Z3733⟩⟩,⟨⟨(R Z913 u114 114),(R Z4947 u51 51),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1950 u46 46),(R Z5481 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2869 56),(R (R Z6592 u47 47) u95 95),(R u56 Z2869 56),(R u56 Z2869 56)⟩,⟨(R (R (R Z4028 u50 50) u78 78) u114 114),(R (R (R Z7358 u13 13) u46 46) u77 77),(R (R (R Z4028 u50 50) u78 78) u114 114),(R (R (R Z4028 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4414,Z7582,(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R Z5095 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2182,(R Z5716 u103 103),Z2182,Z2182⟩,⟨(R Z3237 u47 47),Z6904,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4754 u78 78),(R Z7833 u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1432 96),(R Z5247 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2346 u77 77),(R Z5868 u51 51),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3563,(R Z7079 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z705,(R Z4869 u78 78),Z705,Z705⟩,⟨Z1706,Z5390,Z1706,Z1706⟩,⟨(R Z2663 u116 116),Z6306,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3823,(R Z7245 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u68 Z1004 68),Z4969,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,Z5525,Z1972,Z1972⟩,⟨(R u121 Z2931 121),(R (R Z6732 u13 13) u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4084,Z7400,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4162,Z7439,(R u65 Z20 65)⟩,⟨Z1070,(R Z5010 u103 103),Z1070,Z1070⟩,⟨(R (R Z2077 u103 103) u120 120),Z5557,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2956 57),(R (R (R Z6770 u13 13) u77 77) u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z270,(R (R Z4566 u50 50) u114 114),(R Z7649 u47 47),Z270⟩,⟨(R u121 Z1270 121),(R (R (R Z5142 u50 50) u103 103) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,(R Z5756 u51 51),Z2228,Z2228⟩,⟨Z3359,(R Z6968 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z505,(R Z4797 u78 78),Z505,Z505⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨Z2439,(R Z6089 u47 47),Z2439,Z2439⟩,⟨Z3611,Z7131,Z3611,Z3611⟩⟩,⟨⟨Z771,Z4904,Z771,Z771⟩,⟨Z1805,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z6390 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3875,(R (R (R Z7298 u13 13) u77 77) u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4251,(R Z7476 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z5030 u50 50) u114 114),Z1115,Z1115⟩,⟨(R u121 Z2121 121),(R Z5655 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 Z3068 60),Z6818,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4673 u50 50) u51 51) u114 114),(R Z7708 u46 46),(R Z330 u103 103)⟩,⟨Z1320,Z5176,Z1320,Z1320⟩,⟨(R u60 Z2254 60),Z5794,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3430,(R Z7023 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z551 4),(R Z4817 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1565,Z5333,Z1565,Z1565⟩,⟨(R (R Z2480 u46 46) u64 64),Z6186,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3684,(R (R Z7182 u13 13) u77 77),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1885 53),(R (R Z5463 u91 91) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6517 u46 46),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨(R Z3984 u78 78),(R (R Z7337 u13 13) u77 77),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4346 u50 50) u91 91) u114 114),(R Z7528 u47 47),(R u4 Z152 4)⟩,⟨Z1134,(R Z5073 u91 91),Z1134,Z1134⟩,⟨Z2167,Z5691,Z2167,Z2167⟩,⟨(R Z3183 u46 46),(R (R Z6853 u47 47) u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4739 u78 78),(R (R Z7778 u46 46) u95 95),(R u68 Z366 68)⟩,⟨Z1349,(R Z5212 u91 91),Z1349,Z1349⟩,⟨Z2295,(R (R Z5827 u50 50) u114 114),Z2295,Z2295⟩,⟨Z3501,(R (R Z7063 u13 13) u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4852 u78 78) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R Z5371 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2499 128),(R (R Z6262 u13 13) u77 77),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3739,Z7220,Z3739,Z3739⟩⟩,⟨⟨Z917,(R Z4954 u91 91),Z917,Z917⟩,⟨Z1957,(R (R (R Z5488 u50 50) u91 91) u114 114),Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R Z6657 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4052,(R (R (R (R Z7366 u13 13) u46 46) u77 77) u95 95),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4472 u103 103),(R Z7593 u46 46),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),Z5103,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2186,(R Z5723 u103 103),Z2186,Z2186⟩,⟨(R Z3263 u95 95),(R (R Z6917 u13 13) u77 77),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z440,(R Z4760 u78 78),Z440,Z440⟩,⟨(R Z1470 u13 13),(R (R Z5263 u51 51) u103 103),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2377,Z5982,Z2377,Z2377⟩,⟨Z3572,Z7089,Z3572,Z3572⟩⟩,⟨⟨Z722,(R Z4875 u78 78),Z722,Z722⟩,⟨(R (R Z1735 u36 36) u50 50),Z5396,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u53 Z2724 53),Z6318,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3830,(R Z7253 u46 46),Z3830,Z3830⟩⟩,⟨⟨(R Z1018 u116 116),(R (R Z4973 u50 50) u114 114),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1976,(R Z5532 u103 103),Z1976,Z1976⟩,⟨(R u121 Z2935 121),Z6737,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4092,(R Z7407 u46 46),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,Z7423,(R u1 Z6 1)⟩,⟨(R u53 Z1041 53),Z4994,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2002 u47 47),(R Z5540 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6744 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4511,(R Z7619 u46 46),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R (R Z5109 u50 50) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2210 u47 47),(R (R (R Z5732 u50 50) u103 103) u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3317,(R (R (R Z6923 u13 13) u77 77) u95 95),Z3317,Z3317⟩⟩,⟨⟨Z462,(R (R Z4769 u78 78) u91 91),Z462,Z462⟩,⟨(R Z1495 u95 95),(R (R Z5271 u50 50) u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2391,Z6034,Z2391,Z2391⟩,⟨Z3583,(R Z7109 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z740,(R Z4882 u78 78),Z740,Z740⟩,⟨Z1743,(R (R (R Z5403 u50 50) u51 51) u114 114),Z1743,Z1743⟩,⟨(R u53 Z2731 53),Z6332,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3840,(R Z7274 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4188,Z7447,(R u65 Z26 65)⟩,⟨Z1090,(R (R Z5015 u50 50) u114 114),Z1090,Z1090⟩,⟨(R Z2082 u120 120),Z5565,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩,⟨⟨Z281,(R Z4603 u51 51),(R Z7675 u47 47),Z281⟩,⟨Z1288,Z5156,Z1288,Z1288⟩,⟨Z2235,Z5767,Z2235,Z2235⟩,⟨Z3385,Z6982,Z3385,Z3385⟩⟩,⟨⟨Z518,(R (R Z4803 u78 78) u91 91),Z518,Z518⟩,⟨(R u96 Z1527 96),Z5312,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2449 u103 103),Z6122,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3639,(R (R Z7142 u47 47) u95 95),Z3639,Z3639⟩⟩,⟨⟨(R Z784 u32 32),Z4912,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1817 u103 103),(R Z5447 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3880,(R (R Z7310 u13 13) u77 77),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4306,Z7502,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,Z5040,Z1120,Z1120⟩,⟨Z2136,(R Z5662 u103 103),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4689 u50 50) u114 114),(R (R Z7727 u46 46) u47 47),(R u4 Z339 4)⟩,⟨Z1330,Z5192,Z1330,Z1330⟩,⟨Z2269,Z5801,Z2269,Z2269⟩,⟨Z3467,Z7042,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z561 4),(R Z4825 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1570,Z5356,Z1570,Z1570⟩,⟨Z2485,(R Z6224 u47 47),Z2485,Z2485⟩,⟨Z3713,Z7190,Z3713,Z3713⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z4937 u91 91),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u117 Z1917 117),(R (R Z5468 u51 51) u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z6550,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R (R Z3991 u78 78) u91 91),(R (R (R Z7344 u13 13) u77 77) u95 95),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4380 u103 103),(R Z7553 u46 46),(R u68 Z163 68)⟩,⟨Z1153,Z5081,Z1153,Z1153⟩,⟨Z2175,(R Z5701 u51 51),Z2175,Z2175⟩,⟨(R u128 Z3200 128),(R (R Z6878 u46 46) u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4744 u78 78),(R (R Z7788 u47 47) u95 95),(R u68 Z377 68)⟩,⟨Z1367,(R Z5221 u91 91),Z1367,Z1367⟩,⟨(R (R Z2321 u13 13) u47 47),(R (R Z5841 u50 50) u114 114),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3540,Z7071,Z3540,Z3540⟩⟩,⟨⟨Z664,(R Z4859 u78 78),Z664,Z664⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6278 u13 13) u46 46) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3760,Z7228,Z3760,Z3760⟩⟩,⟨⟨(R Z964 u91 91),(R Z4959 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1965,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R Z6677 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4059,(R (R (R Z7384 u13 13) u46 46) u77 77),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4122,Z7428,(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),Z5001,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2038 56),Z5544,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2945 121),Z6758,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z237,(R (R Z4536 u51 51) u103 103),Z7633,Z237⟩,⟨(R Z1231 u120 120),Z5131,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2219,(R (R (R (R Z5738 u50 50) u51 51) u103 103) u114 114),Z2219,Z2219⟩,⟨Z3337,(R (R (R Z6929 u13 13) u47 47) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z482,(R (R Z4784 u78 78) u91 91),Z482,Z482⟩,⟨(R (R Z1499 u77 77) u95 95),Z5285,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R Z2399 u78 78),Z6050,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3593,Z7118,Z3593,Z3593⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z4888 u78 78),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R Z1762 u114 114),Z5417,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2737 117),(R Z6340 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3860,(R Z7283 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4196 u91 91),(R (R Z7457 u46 46) u95 95),(R u65 Z30 65)⟩,⟨Z1101,Z5021,Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z5571,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R Z6789 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z302,(R (R Z4626 u50 50) u114 114),(R Z7688 u95 95),Z302⟩,⟨Z1305,Z5163,Z1305,Z1305⟩,⟨Z2239,(R (R Z5777 u50 50) u114 114),Z2239,Z2239⟩,⟨Z3417,(R Z6997 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z4807 u50 50) u78 78) u91 91) u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1535,(R Z5318 u91 91),Z1535,Z1535⟩,⟨(R Z2453 u103 103),Z6138,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3649,(R Z7164 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u96 Z804 96),Z4920,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),(R (R Z5454 u91 91) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6474,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3884,(R (R (R Z7323 u13 13) u77 77) u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4326 u91 91) u103 103),(R Z7513 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R (R Z5046 u50 50) u114 114),Z1124,Z1124⟩,⟨Z2152,(R (R Z5674 u50 50) u114 114),Z2152,Z2152⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6836 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4704 u51 51),(R (R Z7738 u47 47) u95 95),(R u4 Z346 4)⟩,⟨Z1337,(R (R Z5202 u50 50) u114 114),Z1337,Z1337⟩,⟨Z2281,Z5816,Z2281,Z2281⟩,⟨Z3472,(R (R Z7054 u13 13) u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z574 68),(R Z4842 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1577 u32 32),Z5362,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2491,(R (R Z6246 u13 13) u77 77),Z2491,Z2491⟩,⟨Z3722,(R Z7198 u46 46),Z3722,Z3722⟩⟩,⟨⟨Z895,Z4944,Z895,Z895⟩,⟨(R Z1945 u46 46),(R (R (R Z5475 u50 50) u91 91) u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6581 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R (R Z4025 u50 50) u78 78) u114 114),(R (R (R Z7353 u13 13) u77 77) u95 95),(R (R (R Z4025 u50 50) u78 78) u114 114),(R (R (R Z4025 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4394,(R Z7574 u46 46),(R u68 Z167 68)⟩,⟨Z1167,(R Z5088 u91 91),Z1167,Z1167⟩,⟨Z2179,(R (R (R Z5711 u50 50) u103 103) u114 114),Z2179,Z2179⟩,⟨(R Z3233 u64 64),Z6895,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4750 u78 78),(R Z7820 u47 47),(R u1 Z389 1)⟩,⟨(R u60 Z1410 60),(R (R Z5229 u50 50) u114 114),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2342,(R (R (R Z5855 u50 50) u51 51) u114 114),Z2342,Z2342⟩,⟨Z3547,Z7076,Z3547,Z3547⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z4866 u78 78),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5385 u51 51),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6294,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z7238,Z3801,Z3801⟩⟩,⟨⟨(R Z969 u91 91),(R Z4965 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,(R Z5508 u91 91),Z1969,Z1969⟩,⟨(R u57 Z2928 57),Z6716,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z4068,(R (R (R (R Z7392 u13 13) u46 46) u47 47) u77 77),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u91 91),Z7434,(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R Z5005 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2050 56),Z5551,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z6767 u13 13) u77 77),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z250,Z4556,Z7646,Z250⟩,⟨(R u57 Z1248 57),(R Z5139 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z5752 u103 103),Z2224,Z2224⟩,⟨Z3353,Z6961,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u78 78),(R Z4791 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1507,Z5291,Z1507,Z1507⟩,⟨Z2433,Z6078,Z2433,Z2433⟩,⟨Z3606,Z7123,Z3606,Z3606⟩⟩,⟨⟨Z758,(R (R Z4896 u51 51) u78 78),Z758,Z758⟩,⟨(R Z1791 u51 51),(R Z5422 u91 91),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u117 Z2742 117),Z6374,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3868,(R (R Z7295 u13 13) u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4214,(R Z7471 u47 47),(R u65 Z34 65)⟩,⟨Z1110,Z5027,Z1110,Z1110⟩,⟨(R u121 Z2115 121),Z5586,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3037 121),Z6800,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z321,(R (R Z4650 u50 50) u114 114),(R Z7699 u95 95),Z321⟩,⟨Z1316,Z5170,Z1316,Z1316⟩,⟨Z2243,Z5788,Z2243,Z2243⟩,⟨Z3425,(R (R Z7006 u47 47) u95 95),Z3425,Z3425⟩⟩,⟨⟨(R Z545 u91 91),(R Z4814 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1544,(R Z5329 u103 103),Z1544,Z1544⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6157 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3675,(R (R Z7176 u13 13) u77 77),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),Z4925,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R (R (R Z5458 u50 50) u91 91) u103 103) u114 114),Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z6494,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R Z3976 u78 78),(R (R Z7332 u13 13) u77 77),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4330 u91 91),Z7525,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R Z5058 u91 91),Z1128,Z1128⟩,⟨Z2163,Z5685,Z2163,Z2163⟩,⟨(R Z3180 u64 64),(R Z6844 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4735 u78 78),(R Z7759 u46 46),(R u4 Z353 4)⟩,⟨Z1344,(R Z5208 u91 91),Z1344,Z1344⟩,⟨(R Z2292 u124 124),Z5822,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3493,(R (R Z7058 u13 13) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4849 u78 78) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1646 96),(R Z5366 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2496 128),(R (R Z6254 u13 13) u77 77),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3735,Z7209,Z3735,Z3735⟩⟩,⟨⟨(R Z914 u114 114),Z4950,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1952,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1952,Z1952⟩,⟨(R u56 Z2875 56),(R Z6638 u46 46),(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨(R Z4042 u78 78),(R (R (R Z7359 u13 13) u47 47) u77 77),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4416,(R Z7584 u46 46),(R u68 Z171 68)⟩,⟨Z1178,(R (R (R Z5096 u50 50) u91 91) u114 114),Z1178,Z1178⟩,⟨Z2183,(R Z5717 u103 103),Z2183,Z2183⟩,⟨(R u128 Z3242 128),Z6910,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4756 u78 78),(R Z7834 u47 47),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5251,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2347 u77 77),(R (R Z5966 u13 13) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3564,Z7083,Z3564,Z3564⟩⟩,⟨⟨Z710,(R (R (R Z4870 u50 50) u78 78) u114 114),Z710,Z710⟩,⟨Z1712,(R (R Z5391 u50 50) u114 114),Z1712,Z1712⟩,⟨Z2665,Z6308,Z2665,Z2665⟩,⟨Z3826,(R Z7248 u95 95),Z3826,Z3826⟩⟩,⟨⟨(R u68 Z1008 68),Z4970,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R (R Z5526 u50 50) u114 114),Z1973,Z1973⟩,⟨(R u121 Z2932 121),Z6733,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4088,Z7401,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4166 u50 50) u114 114),(R Z7440 u46 46),(R u65 Z21 65)⟩,⟨Z1076,(R Z5011 u103 103),Z1076,Z1076⟩,⟨(R Z2078 u103 103),Z5558,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2978 121),(R (R Z6773 u13 13) u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4568 u50 50) u114 114),(R Z7654 u95 95),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5146 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨Z3373,Z6972,Z3373,Z3373⟩⟩,⟨⟨Z512,(R Z4798 u78 78),Z512,Z512⟩,⟨Z1517,Z5297,Z1517,Z1517⟩,⟨Z2440,(R Z6090 u47 47),Z2440,Z2440⟩,⟨Z3613,Z7132,Z3613,Z3613⟩⟩,⟨⟨Z773,Z4905,Z773,Z773⟩,⟨(R Z1813 u103 103),(R Z5429 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),(R Z6392 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3876,(R (R Z7301 u13 13) u77 77),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4252,(R Z7479 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R Z5031 u51 51),Z1116,Z1116⟩,⟨(R u121 Z2123 121),(R Z5656 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 (R u52 Z3072 52) 60),(R Z6820 u95 95),(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4674 u50 50) u51 51) u114 114),Z7712,(R Z332 u103 103)⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨Z2255,Z5795,Z2255,Z2255⟩,⟨Z3451,(R Z7027 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z554 4),(R Z4818 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,Z5338,Z1566,Z1566⟩,⟨Z2481,Z6206,Z2481,Z2481⟩,⟨Z3686,(R (R Z7183 u13 13) u77 77),Z3686,Z3686⟩⟩,⟨⟨(R u65 Z854 65),Z4930,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),(R Z5464 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z6518 u46 46),Z2806,Z2806⟩,⟨(R Z3986 u78 78),(R (R Z7338 u13 13) u77 77),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),(R Z4362 u91 91),(R (R Z7536 u47 47) u95 95),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨Z1135,Z5074,Z1135,Z1135⟩,⟨Z2169,Z5692,Z2169,Z2169⟩,⟨(R u128 Z3196 128),Z6858,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4740 u78 78) u103 103),(R (R Z7779 u47 47) u95 95),(R u68 Z367 68)⟩,⟨Z1355,(R Z5214 u91 91),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5830 u51 51),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3503,(R (R (R Z7064 u13 13) u46 46) u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4853 u50 50) u78 78) u103 103) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5372 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2500 128),(R (R Z6266 u13 13) u77 77),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3741,Z7221,Z3741,Z3741⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4955 u91 91) u103 103),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1959,(R (R Z5489 u51 51) u91 91),Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R Z6658 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4053,(R (R (R (R Z7367 u13 13) u47 47) u77 77) u95 95),Z4053,Z4053⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4480,(R Z7594 u47 47),(R u1 Z176 1)⟩,⟨Z1182,(R Z5104 u103 103),Z1182,Z1182⟩,⟨Z2187,(R Z5724 u103 103),Z2187,Z2187⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z6919 u13 13) u77 77),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z446,(R Z4761 u78 78),Z446,Z446⟩,⟨(R Z1471 u13 13),(R Z5267 u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2379,Z5985,Z2379,Z2379⟩,⟨Z3574,(R Z7091 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4876 u78 78),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R Z5397 u50 50) u114 114),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3832,(R Z7254 u47 47),Z3832,Z3832⟩⟩,⟨⟨Z1023,Z4977,Z1023,Z1023⟩,⟨Z1984,(R Z5533 u103 103),Z1984,Z1984⟩,⟨(R u121 Z2936 121),Z6738,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4098 u50 50) u114 114),(R Z7408 u47 47),(R (R Z4098 u50 50) u114 114),(R (R Z4098 u50 50) u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4116,Z7424,(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R (R Z4996 u50 50) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,(R Z5541 u103 103),Z2030,Z2030⟩,⟨(R u121 Z2942 121),(R Z6745 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4520 u103 103),(R Z7620 u47 47),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),Z5113,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u47 47),(R (R Z5733 u51 51) u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3321,(R (R Z6926 u13 13) u77 77),Z3321,Z3321⟩⟩,⟨⟨Z464,(R (R (R Z4778 u50 50) u78 78) u114 114),Z464,Z464⟩,⟨(R (R Z1496 u77 77) u95 95),(R Z5272 u51 51),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R Z2396 u78 78),(R (R Z6038 u13 13) u77 77),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3586,Z7110,Z3586,Z3586⟩⟩,⟨⟨Z749,(R (R (R Z4883 u50 50) u78 78) u114 114),Z749,Z749⟩,⟨Z1749,(R (R Z5406 u50 50) u114 114),Z1749,Z1749⟩,⟨(R u53 Z2732 53),(R Z6333 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3854,(R Z7275 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4190,(R Z7449 u46 46),(R u65 Z27 65)⟩,⟨Z1093,(R Z5016 u51 51),Z1093,Z1093⟩,⟨Z2083,(R (R Z5566 u50 50) u114 114),Z2083,Z2083⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6783,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z290,(R Z4604 u51 51),(R Z7678 u46 46),Z290⟩,⟨Z1299,Z5157,Z1299,Z1299⟩,⟨Z2236,(R (R Z5768 u50 50) u114 114),Z2236,Z2236⟩,⟨Z3386,Z6985,Z3386,Z3386⟩⟩,⟨⟨Z523,(R (R Z4804 u78 78) u91 91),Z523,Z523⟩,⟨(R u96 Z1528 96),(R Z5313 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2450,Z6126,Z2450,Z2450⟩,⟨Z3641,Z7145,Z3641,Z3641⟩⟩,⟨⟨(R u96 Z790 96),Z4913,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1848 68),(R (R (R Z5448 u50 50) u91 91) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6454,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3881,(R (R (R Z7316 u13 13) u46 46) u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4313 u91 91),Z7506,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5041,Z1121,Z1121⟩,⟨Z2140,(R (R Z5666 u50 50) u114 114),Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6829,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4690 u50 50) u114 114),(R Z7735 u95 95),(R u4 Z340 4)⟩,⟨Z1331,(R Z5193 u91 91),Z1331,Z1331⟩,⟨Z2270,(R (R (R Z5802 u50 50) u51 51) u114 114),Z2270,Z2270⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4838 u78 78) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,(R (R Z5357 u50 50) u114 114),Z1571,Z1571⟩,⟨(R u128 Z2486 128),(R (R Z6234 u13 13) u77 77),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3716,Z7191,Z3716,Z3716⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z4938,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1919 u103 103),(R Z5472 u91 91),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2821 53),(R Z6558 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R Z7347 u13 13) u77 77),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4382,(R Z7554 u47 47),(R u68 Z164 68)⟩,⟨Z1158,(R (R Z5082 u50 50) u114 114),Z1158,Z1158⟩,⟨Z2176,Z5707,Z2176,Z2176⟩,⟨Z3209,Z6887,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4745 u50 50) u78 78) u114 114),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z378 68)⟩,⟨Z1394,(R Z5224 u103 103),Z1394,Z1394⟩,⟨Z2322,(R (R Z5842 u50 50) u114 114),Z2322,Z2322⟩,⟨Z3542,Z7072,Z3542,Z3542⟩⟩,⟨⟨Z666,(R Z4861 u78 78),Z666,Z666⟩,⟨(R u1 Z1663 1),Z5382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6280 u13 13) u46 46) u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3761,Z7230,Z3761,Z3761⟩⟩,⟨⟨Z966,(R (R (R Z4960 u50 50) u91 91) u114 114),Z966,Z966⟩,⟨Z1966,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R Z6678 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z4060,(R (R (R Z7385 u13 13) u47 47) u77 77),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4124,Z7429,(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R Z5002 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u56 Z2040 56),(R (R Z5545 u50 50) u114 114),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2946,(R Z6761 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z243,(R Z4546 u103 103),(R Z7634 u95 95),Z243⟩,⟨Z1235,(R (R Z5132 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2220,(R (R (R Z5741 u50 50) u103 103) u114 114),Z2220,Z2220⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩,⟨⟨(R Z487 u78 78),(R Z4785 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1500,(R (R Z5286 u50 50) u114 114),Z1500,Z1500⟩,⟨(R Z2400 u78 78),Z6054,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3594,(R Z7119 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R (R (R (R Z4889 u50 50) u51 51) u78 78) u114 114),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨(R Z1763 u114 114),(R Z5419 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2738 117),Z6354,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3861,(R Z7284 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4198,(R (R Z7458 u47 47) u95 95),(R u65 Z31 65)⟩,⟨Z1103,Z5022,Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R (R (R Z5572 u50 50) u51 51) u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),(R Z6790 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z303,(R (R Z4627 u50 50) u114 114),Z7691,Z303⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2240,(R (R Z5778 u50 50) u114 114),Z2240,Z2240⟩,⟨Z3418,(R Z6998 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z541,(R (R (R Z4808 u51 51) u78 78) u91 91),Z541,Z541⟩,⟨(R u96 Z1537 96),(R Z5320 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2454,Z6142,Z2454,Z2454⟩,⟨Z3651,(R (R Z7167 u46 46) u47 47),Z3651,Z3651⟩⟩,⟨⟨(R Z806 u78 78),Z4921,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1859 68),(R (R Z5455 u91 91) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z6478 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3885,(R (R Z7327 u13 13) u77 77),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4327 u91 91) u103 103),Z7516,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R Z5049 u51 51),Z1125,Z1125⟩,⟨(R Z2157 u46 46),(R Z5675 u51 51),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6839 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4730,Z7754,(R u4 Z347 4)⟩,⟨Z1338,(R Z5203 u51 51),Z1338,Z1338⟩,⟨(R Z2289 u124 124),(R (R Z5817 u50 50) u114 114),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3488,(R (R Z7055 u13 13) u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4843 u50 50) u78 78) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1578 u32 32),(R Z5363 u103 103),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u128 Z2492 128),(R (R Z6248 u13 13) u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3727,(R Z7199 u47 47),Z3727,Z3727⟩⟩,⟨⟨Z901,Z4945,Z901,Z901⟩,⟨(R Z1948 u46 46),(R (R Z5476 u51 51) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2847 117),(R (R Z6585 u46 46) u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R (R (R Z4026 u50 50) u78 78) u114 114),(R (R Z7356 u13 13) u77 77),(R (R (R Z4026 u50 50) u78 78) u114 114),(R (R (R Z4026 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4398 u50 50) u114 114),(R Z7575 u47 47),(R u68 Z168 68)⟩,⟨Z1174,(R Z5090 u91 91),Z1174,Z1174⟩,⟨Z2180,(R (R Z5712 u51 51) u103 103),Z2180,Z2180⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6901 u13 13) u77 77),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4752 u78 78),(R Z7824 u47 47),(R u65 Z415 65)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5233,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2344 u77 77),(R (R (R Z5856 u50 50) u51 51) u114 114),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3548,Z7077,Z3548,Z3548⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4867 u78 78),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u65 Z1698 65),Z5388,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6298,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7242,Z3806,Z3806⟩⟩,⟨⟨(R u68 Z999 68),Z4967,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z5521 u103 103),Z1970,Z1970⟩,⟨(R u57 Z2929 57),Z6719,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z4076,Z7398,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4136,(R Z7435 u95 95),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5006 u50 50) u103 103) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2067,Z5552,Z2067,Z2067⟩,⟨(R u57 Z2952 57),(R (R Z6768 u13 13) u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z258,Z4561,Z7647,Z258⟩,⟨(R u57 Z1254 57),(R Z5140 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,Z5753,Z2225,Z2225⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨(R Z492 u78 78),(R Z4792 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1508,(R (R Z5292 u50 50) u114 114),Z1508,Z1508⟩,⟨Z2434,Z6082,Z2434,Z2434⟩,⟨Z3609,(R Z7124 u46 46),Z3609,Z3609⟩⟩,⟨⟨Z762,(R (R Z4897 u51 51) u78 78),Z762,Z762⟩,⟨Z1793,(R Z5423 u91 91),Z1793,Z1793⟩,⟨(R u117 Z2743 117),Z6378,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3873,(R (R Z7296 u13 13) u77 77),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4224,Z7474,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,Z5028,Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R Z5653 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3039 121),Z6801,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z328,(R (R Z4652 u50 50) u114 114),(R (R Z7701 u46 46) u95 95),Z328⟩,⟨Z1317,Z5171,Z1317,Z1317⟩,⟨(R u60 Z2245 60),Z5789,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3427,Z7017,Z3427,Z3427⟩⟩,⟨⟨Z546,(R (R Z4815 u78 78) u103 103),Z546,Z546⟩,⟨(R Z1551 u78 78),Z5331,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6170 u13 13) u77 77),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3680,(R (R Z7178 u13 13) u77 77),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z845 65),(R Z4926 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R (R (R Z5459 u51 51) u91 91) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z6506,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3978 u78 78),(R (R Z7333 u13 13) u77 77),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4337 u91 91),Z7526,(R u4 Z144 4)⟩,⟨Z1129,Z5059,Z1129,Z1129⟩,⟨Z2164,Z5686,Z2164,Z2164⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6845 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4736 u78 78) u91 91),(R Z7760 u47 47),(R u68 Z361 68)⟩,⟨Z1346,(R Z5210 u91 91),Z1346,Z1346⟩,⟨(R Z2293 u124 124),(R (R (R Z5823 u50 50) u51 51) u114 114),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3495,(R (R (R Z7059 u13 13) u77 77) u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4850 u78 78) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5367 u50 50) u103 103) u114 114),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2497 128),(R (R (R Z6257 u13 13) u77 77) u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3737,(R Z7212 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R Z915 u114 114),Z4951,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,(R Z5486 u91 91),Z1954,Z1954⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z6642 u47 47),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,⟨(R Z4045 u78 78),(R (R (R Z7364 u13 13) u77 77) u95 95),(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4419,(R Z7588 u95 95),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R Z5100 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2184,(R Z5718 u103 103),Z2184,Z2184⟩,⟨(R u128 Z3243 128),Z6911,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4757 u78 78) u103 103),(R (R Z7837 u46 46) u47 47),(R u65 Z428 65)⟩,⟨Z1447,Z5257,Z1447,Z1447⟩,⟨Z2375,Z5970,Z2375,Z2375⟩,⟨Z3566,(R Z7086 u95 95),Z3566,Z3566⟩⟩,⟨⟨Z711,(R (R Z4871 u51 51) u78 78),Z711,Z711⟩,⟨Z1717,(R Z5392 u51 51),Z1717,Z1717⟩,⟨(R u53 Z2721 53),Z6310,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3827,Z7251,Z3827,Z3827⟩⟩,⟨⟨(R u68 Z1010 68),Z4971,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,Z5530,Z1974,Z1974⟩,⟨(R u121 Z2933 121),Z6734,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z4089,(R Z7402 u95 95),Z4089,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4167 u50 50) u114 114),(R Z7441 u47 47),(R u65 Z22 65)⟩,⟨Z1079,Z5012,Z1079,Z1079⟩,⟨(R (R Z2079 u103 103) u120 120),Z5559,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2979 121),(R (R Z6774 u13 13) u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4582,(R (R Z7656 u46 46) u95 95),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5147 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z5760,Z2232,Z2232⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4799 u78 78) u91 91),Z514,Z514⟩,⟨Z1518,(R (R Z5301 u50 50) u114 114),Z1518,Z1518⟩,⟨Z2443,(R (R Z6106 u13 13) u77 77),Z2443,Z2443⟩,⟨Z3620,(R Z7133 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R Z779 u32 32),(R Z4906 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1814 u103 103),(R Z5430 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z6418,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3877,(R (R Z7302 u13 13) u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4258,(R Z7480 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,Z5034,Z1117,Z1117⟩,⟨(R u121 Z2125 121),(R (R (R Z5657 u50 50) u103 103) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6823,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4676 u50 50) u51 51) u114 114),(R Z7719 u46 46),(R Z333 u103 103)⟩,⟨Z1326,(R (R (R Z5178 u50 50) u51 51) u114 114),Z1326,Z1326⟩,⟨(R u60 Z2258 60),(R (R Z5796 u50 50) u114 114),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3454,(R Z7028 u47 47),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z555 4),(R Z4819 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1567,Z5339,Z1567,Z1567⟩,⟨Z2482,Z6210,Z2482,Z2482⟩,⟨Z3707,(R (R (R Z7184 u13 13) u46 46) u77 77),Z3707,Z3707⟩⟩,⟨⟨Z859,(R Z4932 u51 51),Z859,Z859⟩,⟨(R u117 Z1905 117),(R Z5465 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6519 u46 46),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨(R Z3988 u78 78),(R (R (R Z7339 u13 13) u46 46) u77 77),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4367 u91 91),(R Z7542 u46 46),(R u68 Z160 68)⟩,⟨Z1137,(R Z5077 u103 103),Z1137,Z1137⟩,⟨Z2171,(R (R (R Z5693 u50 50) u51 51) u114 114),Z2171,Z2171⟩,⟨(R u128 Z3197 128),(R Z6866 u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4741 u78 78),(R (R Z7783 u46 46) u95 95),(R u68 Z371 68)⟩,⟨Z1358,(R Z5215 u91 91),Z1358,Z1358⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z5831 u51 51),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3505,(R (R (R Z7065 u13 13) u47 47) u77 77),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4854 u51 51) u78 78) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5373,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2502,(R (R Z6270 u13 13) u77 77),Z2502,Z2502⟩,⟨Z3756,(R Z7223 u46 46),Z3756,Z3756⟩⟩,⟨⟨(R (R Z941 u20 20) u51 51),(R Z4956 u91 91),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1961,(R Z5492 u91 91),Z1961,Z1961⟩,⟨(R u57 Z2917 57),(R Z6662 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4054,(R (R (R Z7379 u13 13) u46 46) u77 77),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4490 u50 50) u114 114),(R Z7599 u95 95),(R u65 Z202 65)⟩,⟨(R u56 Z1186 56),Z5105,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2188,(R (R (R Z5726 u50 50) u103 103) u114 114),Z2188,Z2188⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z6920 u13 13) u77 77),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z452,(R (R (R Z4762 u50 50) u78 78) u114 114),Z452,Z452⟩,⟨(R Z1472 u13 13),Z5268,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2380,Z5990,Z2380,Z2380⟩,⟨Z3575,Z7095,Z3575,Z3575⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R (R (R Z4877 u50 50) u78 78) u114 114),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R (R Z1738 u36 36) u50 50),(R Z5398 u51 51),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u53 Z2726 53),Z6326,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3833,(R Z7259 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R u53 Z1027 53),Z4978,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),(R Z5534 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),(R Z6739 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4099 u50 50) u114 114),Z7411,(R (R Z4099 u50 50) u114 114),(R (R Z4099 u50 50) u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33339 ok33339)
