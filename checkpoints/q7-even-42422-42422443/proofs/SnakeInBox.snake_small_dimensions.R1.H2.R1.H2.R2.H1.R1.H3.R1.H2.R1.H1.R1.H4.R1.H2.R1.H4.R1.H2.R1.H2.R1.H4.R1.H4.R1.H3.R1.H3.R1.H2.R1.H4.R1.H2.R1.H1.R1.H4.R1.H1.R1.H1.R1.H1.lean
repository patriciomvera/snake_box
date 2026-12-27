import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36523 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 7969822192339821985828) (lf 90117)) (node (lf 88255274414891845003001860) (lf 16107217008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778560579) (lf 1044959918052671508) (lf 6778560579) (lf 6778560579)) (node (lf 15101321377) (lf 990876589946519566) (lf 15101321377) (lf 15101321377))) (node (node (lf 1253521) (lf 3244369) (lf 936849882932019256) (lf 1253521)) (node (lf 11745452171) (lf 125356003328046) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 1022424878559035428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454227497) (lf 8191102047635353419796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353741) (lf 972881979761164350) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927727) (lf 828744798835245078) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983751221386) (lf 139647037456438) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279119913) (lf 126459138850916) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 6493992581253686394892) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798647) (lf 990896381961420826) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1138823) (lf 3375405) (lf 1044956070835716132) (lf 1138823)) (node (lf 30239321546787) (lf 7896017206044386557996) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821732469624815622) (lf 120956346195990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 7010501416418004992014) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3227993) (lf 999920075904106552) (lf 13624254603)) (node (lf 95119232770189) (lf 963869284357554228) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 124809335062566) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110232232) (lf 990906277163565076) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 918828887084204039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 125358016593996) (lf 12148170915) (lf 12148170915)) (node (lf 5973368901) (lf 124809335324742) (lf 5973368901) (lf 5973368901)) (node (lf 13577312605488242360368) (lf 7231979443291280621590) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214813719) (lf 13690830853) (lf 2214813719) (lf 2214813719)) (node (lf 102816351084699) (lf 1022401787203895308) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 8191147079233580695564) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 7010510433512864399392) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3424567) (lf 990896382766727206) (lf 1220741)) (node (lf 3288670247) (lf 119858310889516) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022431474957811738) (lf 5973286981) (lf 5973286981)) (node (lf 130307497435301) (lf 999877188910546958) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11611021453) (lf 3514795) (lf 990899682912272446) (lf 11611021453)) (node (lf 34637770711055) (lf 131953475846196) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 1022439173015715888) (lf 14966939847) (lf 14966939847)) (node (lf 2056429) (lf 6051252714582900473878) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 1008901983103090734) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 8855464093750886432854) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 1130525566756962392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 8191327228716233981974) (lf 974931) (lf 974931))) (node (node (lf 4228046863) (lf 1080983766396960858) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 1044959917515800588) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701911) (lf 990910674673270796) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089185) (lf 972865486348320800) (lf 2089185) (lf 2089185)))) (node (node (node (lf 598023) (lf 3547567) (lf 936845484885508144) (lf 598023)) (node (lf 12416589993) (lf 1144009971319881774) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 1130507970812559392) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 7010438369321756573716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3375473) (lf 990906280384790596) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 15301640246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 124807320944700) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 7674584207470803320854) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393365) (lf 1035926879402246196) (lf 12416393365) (lf 12416393365)) (node (lf 65424767508519) (lf 126458467762266) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 7231790286609372577804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 8191093043734633545754) (lf 2056403) (lf 2056403))) (node (node (lf 2617548835) (lf 1035953265466703879) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 1044959917650018318) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 7010438366023221690382) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8560262115688654241824) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 855774093315112996) (lf 548871)) (node (lf 99517413499043) (lf 1089656) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342723) (lf 1022408384944848918) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305041) (lf 6493974567954688507918) (lf 15101305041) (lf 15101305041))) (node (node (lf 1646745) (lf 3391829) (lf 7674701319752812838968) (lf 1646745)) (node (lf 1417261) (lf 126455514972206) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 124809335046180) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 7231952420594004721684) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 999903577525436478) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7969822184643240591382) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094669) (lf 1008908580172857402) (lf 10403094669) (lf 10403094669)) (node (lf 12416622761) (lf 139653278580836) (lf 12416622761) (lf 12416622761)) (node (lf 123159866572952) (lf 7305649320498383061004) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783959) (lf 8191291202118238208026) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204363) (lf 3457327) (lf 7010555472807673069606) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8855247897879028072492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 1044959918186889238) (lf 14430052551) (lf 14430052551)) (node (lf 1859747) (lf 990883187016384526) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3359067) (lf 120959030247484) (lf 11476885643)) (node (lf 130303739076749) (lf 9371927873127721943092) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 96763667513392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 1044956069761974292) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 1035922479140667399) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 1080976068808933452) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 186922882973764) (lf 1130522267685158992) (lf 186922882973764) (lf 186922882973764)) (node (lf 16175177961) (lf 8191210135125922136086) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214780943) (lf 1008923973335646294) (lf 2214780943) (lf 2214780943)) (node (lf 1126002723126591642) (lf 1022413881831981068) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 855760899175579660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529118) (lf 7674638256163890004000) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 122887) (lf 3277113) (lf 8191291208715307974694) (lf 122887)) (node (lf 3825541157) (lf 8855473077860397006892) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1130522264061280282) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 7969849201842958352398) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1171471) (lf 3457381) (lf 8560181067388035842110) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 918836583665713206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040648847) (lf 1022421581366280248) (lf 16040648847) (lf 16040648847)) (node (lf 2056431) (lf 720658407778156566) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 11677319175) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 1035945570093285462) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 138003609256030) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 8560289131788860375062) (lf 679987) (lf 679987))) (node (node (lf 10551960982613844508686) (lf 14630838362) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 11732696719070832541742) (lf 1022405085873045518) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6376087639) (lf 5903624714399380570126) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 7231979448788838760480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3162439) (lf 1044931877553012784) (lf 335897)) (node (lf 1400875) (lf 8265060175009817395246) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 972865487086747680) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 8191048004439824875540) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3482023) (lf 8560226107782356140102) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1144040757645852726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 124808529051708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 747680005542428694) (lf 16175177957) (lf 16175177957))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 65424633159703) (lf 139652607492186) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 6789077436038792790028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 792718200839471130) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 125352379449351) (lf 11208532131) (lf 11208532131)) (node (lf 104465954111648) (lf 1022408384810631188) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332287299617) (lf 7969669057857863204878) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 999889283538452516) (lf 286739)) (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 137998776107030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 7231844330904412749838) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 3359063) (lf 8560145035292481929272) (lf 1006739467)) (node (lf 26941055082509) (lf 1144009971320422446) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1022418281623388198) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404901) (lf 855765297222090772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 8486466156383682871372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 679955) (lf 1022425980218163268) (lf 679955) (lf 679955)) (node (lf 2089199) (lf 855766396733718550) (lf 2089199) (lf 2089199))) (node (node (lf 14832378005) (lf 12483338298) (lf 14832378005) (lf 14832378005)) (node (lf 34638710399003) (lf 139653412798566) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002650) (lf 990883186882166796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 66527500640313) (lf 8560289133987883630618) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3260721) (lf 990893084231794726) (lf 1597587)) (node (lf 127005338427555) (lf 102266124582956) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 1022408385213284378) (lf 15503909063) (lf 15503909063)) (node (lf 13134568226422340206660) (lf 7674638246268285353998) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 972891874627551292) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 1026919679140855860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989003) (lf 882802290632196144) (lf 14966989003) (lf 14966989003)) (node (lf 909387) (lf 693636810013884438) (lf 909387) (lf 909387))) (node (node (lf 3691192343) (lf 11543814188) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834789) (lf 8265123247394833252438) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 1022439175163199568) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 7674737329858134196246) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375612431) (lf 1080981567373705302) (lf 6375612431) (lf 6375612431)) (node (lf 173726931304500) (lf 1022421578413490188) (lf 173726931304500) (lf 173726931304500)) (node (lf 15101305051) (lf 7969849200743446724620) (lf 15101305051) (lf 15101305051)) (node (lf 115457101795695841518534718) (lf 828750296393383968) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1171591) (lf 3440955) (lf 999920074696146982) (lf 1171591)) (node (lf 7046897705) (lf 11543707692) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1044959918455324698) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 990906276760911886) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11745222795) (lf 3424615) (lf 8560226103384309628990) (lf 11745222795)) (node (lf 97318524477583) (lf 981902372551442486) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 1130517868027969592) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859755) (lf 7674566193072293806102) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 1144009971924451374) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 14362280022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 6124958620587021942796) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 7010483408616565243930) (lf 2007267) (lf 2007267))) (node (node (lf 6509830161) (lf 1080987064797626464) (lf 6509830161) (lf 6509830161)) (node (lf 140200551866543) (lf 1022418280012775438) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321435) (lf 7969660050658608447502) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 3293511) (lf 7969930285327948841008) (lf 1187975)) (node (lf 3959808043) (lf 117659421818926) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1022439171941974048) (lf 1794251) (lf 1794251)) (node (lf 57731273498697) (lf 7969714097152671875092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456911) (lf 3424627) (lf 8191327260602071187536) (lf 11879456911)) (node (lf 62125695688745) (lf 139646433427510) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 138003205521468) (lf 16174948557) (lf 16174948557)) (node (lf 15906676909) (lf 8191102048734865047574) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107389979) (lf 126452897726518) (lf 6107389979) (lf 6107389979)) (node (lf 93696104703966975552176150) (lf 8855473106447699329120) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 5903651734897633214476) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 7969822186842263846938) (lf 2023543) (lf 2023543))) (node (node (lf 12013854883) (lf 15301927012) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 1022421578950361108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401054597152) (lf 5903651735997144842254) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 8560145024297365651492) (lf 1138821)) (node (lf 8412526037914533249156) (lf 783720896786710572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 1022431474689376278) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859683) (lf 990879888481452046) (lf 1859683) (lf 1859683))) (node (node (lf 5033385995) (lf 3490135) (lf 990906279579484216) (lf 5033385995)) (node (lf 90673421184014633310388236) (lf 8412553066105004310580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1022425978204897318) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 999880487445430292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 123158993305676) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 1022439174357893188) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 972859988790181910) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120957017735316) (lf 1008918475643289676) (lf 120957017735316) (lf 120957017735316)) (node (lf 94905178124558541550600218) (lf 124807724097604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 7231916387398939181068) (lf 122610379350227) (lf 122610379350227)) (node (lf 1693419987324829752) (lf 7231862355198526914592) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 172037) (lf 3424565) (lf 972868784883204134) (lf 172037)) (node (lf 1035923583082487942) (lf 8043744281021662281772) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 1022421579353014298) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 7010591488410552565774) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 999917870841004092) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 1035926878395613236) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027382927) (lf 1022435874480783408) (lf 14027382927) (lf 14027382927)) (node (lf 614443) (lf 7969687076654419230742) (lf 614443) (lf 614443))) (node (node (lf 83573018345606) (lf 1144008871808172039) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339638464533) (lf 8412724221582542372950) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 124809335472216) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 990906277297782806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375563287) (lf 14362402902) (lf 6375563287) (lf 6375563287)) (node (lf 69823216705591) (lf 1022435872064864268) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (node (lf 17114718399) (lf 8191183119025716002848) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 57349) (lf 3244349) (lf 8560118009296671146032) (lf 57349)) (node (lf 15637749927) (lf 837765192095285294) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022413883174158368) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 8560289127390813863950) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3359083) (lf 999920076306759742) (lf 2214731791)) (node (lf 96218744414351) (lf 14630469686) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 124809335210040) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 8560009908611962896406) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 981883680853491719) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796951) (lf 123159932829786) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 990879889286758426) (lf 2023651) (lf 2023651))) (node (node (lf 1319057) (lf 15033171975) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 1022431474152505358) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 6124994650483552600078) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 990906277968871456) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3457357) (lf 8191327243009885143088) (lf 1187973)) (node (lf 12550774955) (lf 123156980039726) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 792723701014855716) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 6789140490831622602772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 3309943) (lf 999920078051590232) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 963872582892437562) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206673) (lf 127558583386172) (lf 15101206673) (lf 15101206673)) (node (lf 7584211047) (lf 7674638250666331865110) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111115) (lf 442375) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813353) (lf 1144037459111116896) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 7010483400919983849484) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 972862187813437466) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078338083) (lf 15435874311) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 1022435872601735188) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7010456380421731205134) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 828752495416639524) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 990893084097576996) (lf 90119)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (node (lf 6778593349) (lf 1022401787874983958) (lf 6778593349) (lf 6778593349)) (node (lf 123709890961617) (lf 8191048001141289992206) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1384593) (lf 3260753) (lf 972878680487854136) (lf 1384593)) (node (lf 12550758563) (lf 9371972905825460846638) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 1022425978070679588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66527500738633) (lf 6789194534027151147028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 11879702673) (lf 125356808634426) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 1022435875420307518) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 7010591492808599076886) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805797013) (lf 918836587625283642) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (node (lf 123159866687640) (lf 6789140486433576091660) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986667575) (lf 8191210137324945391642) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3440941) (lf 8560289139485441769508) (lf 1204359)) (node (lf 56628540203047) (lf 8043591158634331406380) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504451858438) (lf 124809334931478) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876195) (lf 8191093037137563779086) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3277145) (lf 1044956072177893432) (lf 10403045515)) (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1130525563401519142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 990910675210141716) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 963864884028997637) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 8855473095452583051340) (lf 12148170899) (lf 12148170899)) (node (lf 5973368853) (lf 1022439174492110918) (lf 5973368853) (lf 5973368853)) (node (lf 13577312604388730732592) (lf 7674701301061115166742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214813711) (lf 13691297868) (lf 2214813711) (lf 2214813711)) (node (lf 1126004372998078634) (lf 1022405085738827788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 828739301277106188) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 8191102054232423186464) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3473719) (lf 8191210143922015158310) (lf 1351813)) (node (lf 3825541159) (lf 9371927868729675431980) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1130517866014703642) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 7231979438893234110478) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13758505101) (lf 3375461) (lf 8191237178713918963774) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 12080578612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 1130525564072607792) (lf 13624729743) (lf 13624729743)) (node (lf 1941707) (lf 6125039690877872898070) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 1080959577141149742) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 1026938370838528086) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 1044953867785887832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 8560262110191096102934) (lf 974899) (lf 974899))) (node (node (lf 6375530511) (lf 119855828107354) (lf 6375530511) (lf 6375530511)) (node (lf 69823216672815) (lf 1022398488803180558) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338135) (lf 999920072951316492) (lf 6510338135) (lf 6510338135)) (node (lf 1974497) (lf 120957016965152) (lf 1974497) (lf 1974497)))) (node (node (node (lf 204817) (lf 3490115) (lf 972874282441343024) (lf 204817)) (node (lf 15637815465) (lf 8855274920576303972398) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1022424878290599968) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 7969669061156398088212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3408241) (lf 999920076709412932) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1144039658134208566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 138001460478012) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693645) (lf 7969732112650693017622) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877013) (lf 12080685108) (lf 14563877013) (lf 14563877013)) (node (lf 65424767508503) (lf 131956025983066) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 5682272791614206427148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 6494001596149522546714) (lf 2056371) (lf 2056371))) (node (node (lf 3422855203) (lf 1035953267681312868) (lf 3422855203) (lf 3422855203)) (node (lf 1515697) (lf 1022401787740766228) (lf 1515697) (lf 1515697)) (node (lf 53332690018385) (lf 7231799294908138962958) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 999920074293493792) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3457315) (lf 936838887815741476) (lf 155659)) (node (lf 125905692565667) (lf 983047) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1022413882503069718) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 6789122473134578204686) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646761) (lf 3424597) (lf 7969849224932702535736) (lf 1646761)) (node (lf 26941055131661) (lf 9371981913024715604014) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1022439172210409508) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751456828358694338600) (lf 7674674278363839266836) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 12483231802) (lf 16174686381) (lf 16174686381)) (node (lf 712787) (lf 1022439173955239998) (lf 712787) (lf 712787)) (node (lf 17114718439) (lf 990893083158052886) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832328853) (lf 1080966174210916410) (lf 14832328853) (lf 14832328853)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7969732107153134878732) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 990910675612794906) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3522863) (lf 990888686185218086) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 98967589650476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 1022405086678351898) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 8191102044336818536462) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3391835) (lf 999903577189630012) (lf 13624369291)) (node (lf 792728653582860428) (lf 123157382692916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 124806381404208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 5903651740395191353366) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 1035922481355735084) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 186922882973716) (lf 120960238510160) (lf 186922882973716) (lf 186922882973716)) (node (lf 132507057856721) (lf 8560145016600784257046) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4228128791) (lf 1026938371845161046) (lf 4228128791) (lf 4228128791)) (node (lf 9224227823600260169882) (lf 828739303894351884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 972854491232043020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529086) (lf 7969786161343779700768) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 188423) (lf 3309881) (lf 8560226090190170095654) (lf 188423)) (node (lf 7046766629) (lf 1035922480349102124) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 124809334964250) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 990896381156114446) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961448974183116652550) (lf 3506533) (lf 7969930293024530235454) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 12482723894) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845455) (lf 1022424879901212728) (lf 16040845455) (lf 16040845455)) (node (lf 1958091) (lf 7010483406417541988374) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 11678048302) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 126458199326806) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804653084887) (lf 127558584336488) (lf 135804653084887) (lf 135804653084887)) (node (lf 13651140118577370775602) (lf 6493974574551758274586) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10551960982613844475918) (lf 1144034161046044762) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819325103) (lf 1022407284896333838) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 666610814203101198) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 7674701306558673305632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598041) (lf 3211591) (lf 990896383437815856) (lf 598041)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1022435873407041568) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 6051252713483388846100) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 8560262136579375169606) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 16107044918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 138002668585020) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177933) (lf 7010510428015306260502) (lf 16175177933) (lf 16175177933))) (node (node (lf 7969822190145161576596) (lf 1144013269854748679) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93694038668630720082395158) (lf 8486529217773582450784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 7010438364923710062604) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 7010555466210603302938) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022413882368851988) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 990874390923231246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 7674701308757696561188) (lf 548883)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 855766399216762902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272225) (lf 7305631307199385174030) (lf 15101272225) (lf 15101272225))) (node (node (lf 1812045835) (lf 3408215) (lf 990899682509619256) (lf 1812045835)) (node (lf 33538393350157) (lf 139649654702126) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 124805710315558) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608659657) (lf 936830091722719252) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 963882478497087564) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022431477776384068) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 882787994900594710) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832377997) (lf 12482723847) (lf 14832377997) (lf 14832377997)) (node (lf 33539064487979) (lf 16107110512) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696389844702937114) (lf 8191102043237306908684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1693419988264484952) (lf 6789140497428692369440) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1597603) (lf 3309873) (lf 8191183122324250886182) (lf 1597603)) (node (lf 783718705347707014) (lf 9371783753541599313964) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 1022413882771505178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134568226422340206628) (lf 990888684574605326) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 120960238354492) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 125356405981236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415695) (lf 1022424879364341808) (lf 14027415695) (lf 14027415695)) (node (lf 909355) (lf 7010456384819777716246) (lf 909355) (lf 909355))) (node (node (lf 3691175955) (lf 11543085063) (lf 3691175955) (lf 3691175955)) (node (lf 33538661834773) (lf 981902374564741206) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 1130525566220091472) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057660081) (lf 7969885235038023893014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375858209) (lf 117656804851798) (lf 6375858209) (lf 6375858209)) (node (lf 1564735) (lf 1022424876948422668) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8191210129628363997196) (lf 14832853197) (lf 14832853197)) (node (lf 17114783967) (lf 7010591498306157215776) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1237127) (lf 3473723) (lf 1044956070969933862) (lf 1237127)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022407286104293408) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 990910674807488526) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783705509597364358) (lf 3457383) (lf 990910678028714046) (lf 783705509597364358)) (node (lf 105015240155279) (lf 1035945568885194806) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159822) (lf 972878681226281016) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056395) (lf 7969714098252183502870) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 98959670804487) (lf 5972959257) (lf 5972959257)) (node (lf 1098977826827436180) (lf 1144031961552978006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 6493893502061884063756) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 7305631313796454940698) (lf 2007251) (lf 2007251))) (node (node (lf 1297089471455625232) (lf 1080987064931844192) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650796044462) (lf 124804099702798) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321431) (lf 8191020979543525720078) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3342663) (lf 990906279042613296) (lf 1253511)) (node (lf 3959775243) (lf 8265123225404600696878) (lf 3959775243) (lf 3959775243)) (node (lf 1663115) (lf 1130525562998865952) (lf 1663115) (lf 1663115)) (node (lf 66528037642343) (lf 990879888884105236) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940559) (lf 3473779) (lf 8560262142076933308496) (lf 14026940559)) (node (lf 62125695688721) (lf 17046683702) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206729) (lf 15235514428) (lf 15101206729) (lf 15101206729)) (node (lf 15906480301) (lf 6789194535126662774806) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 131948911968263) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407757334) (lf 126458870415456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 8191048000041778364428) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 8191183115727181119514) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013887651) (lf 1080990363466727526) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1022424877485293588) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 6125012664882062114830) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 7969786163542802956324) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 8191246171619522560036) (lf 1204357)) (node (lf 8412526040113556504708) (lf 95669054717996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1130517865746268182) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 8191075022739054264334) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3539287) (lf 8191291218610912624696) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 102266661453876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 1022431475763118118) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461608) (lf 990896381558767636) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161207443) (lf 1105925) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8486529206778466173004) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1044959921273897028) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992464) (lf 120956345876502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120957017735308) (lf 1008918475777507404) (lf 120957017735308) (lf 120957017735308)) (node (lf 94905178115550791936065562) (lf 1022395190134030348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 7674638245168773726220) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 8191093047033168429088) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3473717) (lf 120957419618342) (lf 303109)) (node (lf 1035923583015338118) (lf 963864886311043116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1130507970409906202) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 8191183109130111352846) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11610988683) (lf 3440993) (lf 122060555403324) (lf 11610988683)) (node (lf 34637904994343) (lf 126455917625396) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845521) (lf 120958091026480) (lf 16040845521) (lf 16040845521)) (node (lf 109412288176133264657432618) (lf 990876590483390486) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 1144008872412823596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 138003475005528) (lf 52232641372183) (lf 52232641372183)) (node (lf 16174948529) (lf 8191291199919214952470) (lf 16174948529) (lf 16174948529))) (node (node (lf 4228079631) (lf 1144031962022789206) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 124809334849548) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 8560172032700990390284) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114587327) (lf 855771894291857440) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 139271) (lf 3309885) (lf 855780690384879664) (lf 139271)) (node (lf 11879653541) (lf 1026916379263418414) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022418281220735008) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3391851) (lf 1044956072580546622) (lf 3288473615)) (node (lf 105015105904783) (lf 15033172022) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 1022439173552586808) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 6789140491931134230550) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 1008905279020367879) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 9371954915616207143002) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 6493920523659648335884) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 8191075029336124031002) (lf 2023635) (lf 2023635))) (node (node (lf 15100813457) (lf 15033491552) (lf 15100813457) (lf 15100813457)) (node (lf 12819243169) (lf 1022435872199081998) (lf 12819243169) (lf 12819243169)) (node (lf 17114587355) (lf 6493929531958414721038) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 8191291205416773091360) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3490125) (lf 999920075367235632) (lf 1253509)) (node (lf 11611234443) (lf 8486529190285791756334) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 1022413883442593828) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 7010501419716539875348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027071633) (lf 3375481) (lf 1044956074325377112) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 117660227125306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948497) (lf 1022424880303865918) (lf 16174948497) (lf 16174948497)) (node (lf 8523751535) (lf 7969786155846221561878) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698373275) (lf 1105974) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 139653010145376) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 7674566187574735667212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 999883785980313626) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 124809334915092) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 7305604285601620901902) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 7010591500505180471332) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 8191183121224739258404) (lf 155655)) (node (lf 99517145063587) (lf 1144046255204073479) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778626117) (lf 1022405086409916438) (lf 6778626117) (lf 6778626117)) (node (lf 15101305049) (lf 8559982882616152113166) (lf 15101305049) (lf 15101305049))) (node (node (lf 1646737) (lf 3342673) (lf 120958627577912) (lf 1646737)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 1022431475628900388) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66527500738601) (lf 792714902304587796) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 9371972912422530613306) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 1130522266477199422) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 7231952421693516349462) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805797005) (lf 963872580610506757) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 15301804132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374549144) (lf 738667308729532428) (lf 119311374549144) (lf 119311374549144)) (node (lf 113039213253971785714155574) (lf 8560145018799807512602) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1335431) (lf 3457325) (lf 6789194543922755797030) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8412526040109193527340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512067) (lf 1022439171270885398) (lf 13490512067) (lf 13490512067)) (node (lf 1892579) (lf 747675607495917582) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3293529) (lf 936853181466918972) (lf 11476787339)) (node (lf 130304007577765) (lf 8265123228703135580212) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1044959919260631078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 8191327227616722354196) (lf 909421) (lf 909421))) (node (node (lf 3556941843) (lf 1008900883591462956) (lf 3556941843) (lf 3556941843)) (node (lf 12550824099) (lf 1035940072535146572) (lf 12550824099) (lf 12550824099)) (node (lf 5570600981) (lf 1044959921408114758) (lf 5570600981) (lf 5570600981)) (node (lf 16175194321) (lf 7969849206241004863510) (lf 16175194321) (lf 16175194321))) (node (node (lf 4228128795) (lf 13690830855) (lf 4228128795) (lf 4228128795)) (node (lf 1126004372998078618) (lf 1022407284762116108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 7010591487311040937996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 792721499374354464) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3522871) (lf 990899681301659686) (lf 1613957)) (node (lf 7046766631) (lf 123156845821996) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 972862188551864346) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 7305766415188206534670) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13758734477) (lf 3391845) (lf 7969885257028256448574) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 1144013269855305780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939791) (lf 1044959919931719728) (lf 14966939791) (lf 14966939791)) (node (lf 1941675) (lf 6493974572352735019030) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 11677319173) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 125358687682646) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1044959922616074328) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 999920073622405142) (lf 811091) (lf 811091))) (node (node (lf 6375858199) (lf 14630821978) (lf 6375858199) (lf 6375858199)) (node (lf 8523341879) (lf 1022399588314824718) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1044956069225103372) (lf 8523620447) (lf 8523620447)) (node (lf 17047617760) (lf 999887084515196960) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 335889) (lf 3227973) (lf 120958090706992) (lf 335889)) (node (lf 15637881001) (lf 102266258800686) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 1022425977802244128) (lf 6107521091) (lf 6107521091)) (node (lf 8781695141208057757862) (lf 8191029990041315360788) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 3441009) (lf 1044956072983199812) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 126451891093558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 124807723647036) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315693613) (lf 8191093041535610290198) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416458905) (lf 12080021511) (lf 12416458905) (lf 12416458905)) (node (lf 30239992635415) (lf 14630715482) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 5903633720499123699724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 7010510430214329516058) (lf 1859795) (lf 1859795))) (node (node (lf 3422871587) (lf 1080989262411497479) (lf 3422871587) (lf 3422871587)) (node (lf 1515681) (lf 1022405086275698708) (lf 1515681) (lf 1515681)) (node (lf 53332690018337) (lf 7305586271203111387150) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 1044956070567280672) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 972867685371576356) (lf 286731)) (node (lf 125906229436579) (lf 1106040) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1022418280549646358) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 720654009731645454) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 990896383974686776) (lf 7379454317793767374980)) (node (lf 33538124898317) (lf 131953073193006) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 1044959919126413348) (lf 121509793849485) (lf 121509793849485)) (node (lf 108807751488355205487591464) (lf 7969822183543728963604) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (node (lf 16174686377) (lf 1144016568390189114) (lf 16174686377) (lf 16174686377)) (node (lf 745555) (lf 1130525565012131902) (lf 745555) (lf 745555)) (node (lf 1958119) (lf 8191183113528157863958) (lf 1958119) (lf 1958119))) (node (node (lf 14832328845) (lf 102263642062906) (lf 14832328845) (lf 14832328845)) (node (lf 101716906541208) (lf 15436021862) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909905995) (lf 8191093036038052151308) (lf 52232909905995) (lf 52232909905995)) (node (lf 139654554501334) (lf 8191327230915257237530) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1597579) (lf 3211569) (lf 8191147093527231856678) (lf 1597579)) (node (lf 96218610196643) (lf 9371756731943835041836) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503777987) (lf 1130491477735243802) (lf 15503777987) (lf 15503777987)) (node (lf 59930430971941) (lf 792711603769704462) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 972886377069330492) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 8486529193584326639668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 96765278126128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 6493947550754970746902) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 1080958476085460999) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286643) (lf 13691191372) (lf 33538930286643) (lf 33538930286643)) (node (lf 186922480205844) (lf 124809335406672) (lf 186922480205844) (lf 186922480205844)) (node (lf 132507057856689) (lf 990899680227917846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375612439) (lf 1035945570965700694) (lf 6375612439) (lf 6375612439)) (node (lf 33539064504365) (lf 1022418279878557708) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 999876089398919180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 990888685782564896) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 319495) (lf 3359035) (lf 990910676418101286) (lf 319495)) (node (lf 3825606697) (lf 126455380754476) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022439171539320858) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 8191210130727875624974) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3359079) (lf 990906279982137406) (lf 96216999387275)) (node (lf 97318524510351) (lf 1144016568389681206) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159878) (lf 1022425979412856888) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 7231844335302459260950) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 3825410069) (lf 3825410069)) (node (lf 1098979476296319140) (lf 1080981566367072342) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610110881943) (lf 1044959923018727518) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 6789122479731647971354) (lf 2023669) (lf 2023669))) (node (node (lf 1318945) (lf 1026943869269082208) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1022408384407977998) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 7010429358823966933006) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 7969849211738563002400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598057) (lf 3227975) (lf 8191210149419573297200) (lf 598057)) (node (lf 3020251171) (lf 8265105211006091182126) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 124809335013408) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 6789122476433113088020) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956877) (lf 3359091) (lf 999920076843630662) (lf 9731956877)) (node (lf 1450033) (lf 1144046255204073526) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 118753900298300) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 7305658333195195957270) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 8855464099248444571744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 990874390789013516) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022418280415428628) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 8191029986742780477454) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 6789194542823244169252) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 990896382632509476) (lf 548899)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101206689) (lf 7674566188674247294990) (lf 15101206689) (lf 15101206689))) (node (node (lf 2885787659) (lf 3424599) (lf 8191246182614638837816) (lf 2885787659)) (node (lf 33538124849165) (lf 12080037940) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 1022421580158320678) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 972858889278554132) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1022435875822960708) (lf 14698602707) (lf 14698602707)) (node (lf 1958063) (lf 891795194289553430) (lf 1958063) (lf 1958063))) (node (node (lf 14832279693) (lf 12483354682) (lf 14832279693) (lf 14832279693)) (node (lf 33539064422427) (lf 139654083887216) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 792710504258076684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1693419988264484920) (lf 738678303845810208) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8265060173910305767468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1022418280818081818) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 8191147080333092323342) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 999913472794427452) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 9371972909123995729972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988999) (lf 1022431476434206768) (lf 14966988999) (lf 14966988999)) (node (lf 811083) (lf 7305604289999667413014) (lf 811083) (lf 811083))) (node (node (lf 5838921751) (lf 11543830572) (lf 5838921751) (lf 5838921751)) (node (lf 33538930286629) (lf 119861129461846) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175145169) (lf 990900779739562006) (lf 16175145169) (lf 16175145169))) (node (node (lf 1812127759) (lf 14362386518) (lf 1812127759) (lf 1812127759)) (node (lf 34638576148527) (lf 1022425976460066828) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 8560145011103226118156) (lf 15101305037) (lf 15101305037)) (node (lf 17114783935) (lf 7674674284960909033504) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1368199) (lf 3522875) (lf 828759092486406192) (lf 1368199)) (node (lf 11879653543) (lf 810743594062610478) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022408385615937568) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 8191327224318187470862) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3309929) (lf 8191327250706466537534) (lf 1187857)) (node (lf 131403519221903) (lf 117655797940278) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065127054) (lf 1022435875017654328) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056363) (lf 990879889018322966) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 98965106638900) (lf 5973155865) (lf 5973155865)) (node (lf 1098979476296204436) (lf 139652339056726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 7010402336126691033100) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 7674566195271317061658) (lf 2007219) (lf 2007219))) (node (node (lf 1319065) (lf 15033171973) (lf 1319065) (lf 1319065)) (node (lf 12819308721) (lf 1022424877082640398) (lf 12819308721) (lf 12819308721)) (node (lf 17114603743) (lf 5682272792713718054926) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 990899680899006496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3375437) (lf 8191291214212866113584) (lf 1384583)) (node (lf 11745468587) (lf 119858445107246) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1044959918857977888) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 8191075026037589147668) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715085) (lf 3506547) (lf 999920077514719312) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 112162668904506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948553) (lf 124809468690492) (lf 16174948553) (lf 16174948553)) (node (lf 1080994217999302828) (lf 792716001816215574) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14698111123) (lf 442373) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730988573316399126) (lf 131956428636256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967257) (lf 6493974566855176880140) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 855768595756974106) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 15435874309) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1022431474555158548) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 6493947546356924235790) (lf 15101321437) (lf 15101321437)) (node (lf 3227925) (lf 8191147092427720228900) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 990906278237306916) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9371729710346070769708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664485213765386246) (lf 972859989528608790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843875) (lf 8560009904213916385294) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3178841) (lf 990910677626060856) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 9371783757939645825076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1022435873809694758) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 8191210134026410508308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013756563) (lf 810742494416699399) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 8855464088253328293964) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1022431477910601798) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 999881586957058070) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120956615032972) (lf 1026932871938015239) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178124557991190806554) (lf 1022398488668962828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 7969786150348663422988) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 6494001599448057430048) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3359031) (lf 999890383050080294) (lf 565253)) (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1022424877887946778) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 855761998687207438) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13758472331) (lf 3473761) (lf 127558113624124) (lf 13758472331)) (node (lf 26941189316623) (lf 9371981916323250487348) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988943) (lf 124809335144496) (lf 14966988943) (lf 14966988943)) (node (lf 1958125) (lf 8191048005539336503318) (lf 1958125) (lf 1958125))) (node (node (lf 117657945956486) (lf 95661135872007) (lf 117657945956486) (lf 117657945956486)) (node (lf 11363464596172608782372) (lf 9371954913417183887446) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 103367511432038939215151174) (lf 999917871176597592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 8560226081394077073430) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6375563279) (lf 1008926172224684122) (lf 6375563279) (lf 6375563279)) (node (lf 69823216705583) (lf 1022439170599796748) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 990900779068473356) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 882793492458733600) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204807) (lf 3162431) (lf 882802288551755824) (lf 204807)) (node (lf 12416524453) (lf 95665565122606) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 124805307662368) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 6789077440436839301140) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3457387) (lf 8560289153779092930622) (lf 5435957263)) (node (lf 105015105872015) (lf 1035953265466703926) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1130525564609478712) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 738672806287671318) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877015) (lf 1008905281637974068) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 8855464095949909688410) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 6789068428839538032652) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 8560009910810986151962) (lf 2023603) (lf 2023603))) (node (node (lf 1843361) (lf 1144037459110920199) (lf 1843361) (lf 1843361)) (node (lf 1564849) (lf 124809334865934) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 6789077437138304417806) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 990910676015448096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3178833) (lf 855785088431390776) (lf 1384581)) (node (lf 11745452195) (lf 8855464071760653877294) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1022418281489170468) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 7674584206371291693076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027202705) (lf 3408249) (lf 8560289168072744091736) (lf 14027202705)) (node (lf 11879702701) (lf 119859250413626) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 1022431477373730878) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 990888685111476246) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868947) (lf 139646903238710) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 8855473108646722584676) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509721) (lf 990879888347234316) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 7674701303260138422298) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 1144040758115811430) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1022439171136667668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 7674539167076483022862) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 7231952429390097743908) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 8560118002699601379364) (lf 286727)) (node (lf 125905424130211) (lf 983045) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681079912863791333380) (lf 1022407285433204758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 6125039686479826386958) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1384601) (lf 3375445) (lf 999900278654730296) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1035923579860729902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1022435873675477028) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 7010591491709087449108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 11879686313) (lf 126456320278586) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609772716176) (lf 120959030550590) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 7674674279463350894614) (lf 1974511) (lf 1974511))) (node (node (lf 14832378011) (lf 1008908577555300359) (lf 14832378011) (lf 14832378011)) (node (lf 11511308765289616048152) (lf 1144039658134372452) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 7010501415318493364236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 8191246166121964421146) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3359023) (lf 792724797909237798) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8486313016404165951532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520195) (lf 1130525562327777302) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859779) (lf 7010510423617259749390) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3342681) (lf 972881979022753852) (lf 13624270987)) (node (lf 130304007577741) (lf 119858847760436) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1022418282294476848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 999920073488187412) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 1026915279751708679) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 126457528238156) (lf 12550824083) (lf 12550824083)) (node (lf 5973254165) (lf 1022435876628267088) (lf 5973254165) (lf 5973254165)) (node (lf 16175194289) (lf 990896381692985366) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375612443) (lf 13691314252) (lf 6375612443) (lf 6375612443)) (node (lf 1126004372998013082) (lf 1022408384273760268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 7231952416195958210572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 7010555469509138186272) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3227961) (lf 8191246172719034187814) (lf 1105927)) (node (lf 3288670245) (lf 125355869110316) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022435873004388378) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 7674701296663068655630) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 8191246185913173721150) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 139650057355316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966907023) (lf 124806918275128) (lf 14966907023) (lf 14966907023)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 11678031918) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 8855473100950141190230) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 124809469722718) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 1044956069896192022) (lf 811059) (lf 811059))) (node (node (lf 6375858191) (lf 14630469639) (lf 6375858191) (lf 6375858191)) (node (lf 8523341871) (lf 1022401787338113038) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451415) (lf 5534689832924518449166) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1044923081459990560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3342661) (lf 999895880608219184) (lf 598033)) (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679563) (lf 1022431475360464928) (lf 1679563) (lf 1679563)) (node (lf 9076843046387410583718) (lf 7969687075554907602964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436088337) (lf 3457393) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 15435874358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 124807857881148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315497005) (lf 6789149499130388987926) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 1144013269854748677) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 1144034160576233562) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 6051207673089068548108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 8191102050933888303130) (lf 1859763) (lf 1859763))) (node (node (lf 87650737709102135901454371) (lf 1080989263955099748) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1450145) (lf 1022407285298987028) (lf 1450145) (lf 1450145)) (node (lf 53332689952801) (lf 7674521152677973508110) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 8560289137286418513952) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 120957285400612) (lf 548875)) (node (lf 99517413531813) (lf 139646903238776) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 124804636573718) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 7010483402019495477262) (lf 15101272273) (lf 15101272273))) (node (node (lf 1138699) (lf 3490133) (lf 8191210153817619808312) (lf 1138699)) (node (lf 33538393350181) (lf 11677925422) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 1022413883576811558) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205353373736) (lf 990893083023835156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 139650460008506) (lf 16174686353) (lf 16174686353)) (node (lf 680003) (lf 1044959920871243838) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 8560117995003019984918) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805747853) (lf 12482723845) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 1144040757646000230) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 7010510422517748121612) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 66528440295513) (lf 999920073890840602) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1335443) (lf 3244337) (lf 8560081975002093977638) (lf 1335443)) (node (lf 127005338443943) (lf 11543167020) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044291) (lf 1022407285701640218) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 7010555459613533536270) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3473755) (lf 999907975236206652) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8855464075059188760628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 138000520937520) (lf 14027415751) (lf 14027415751)) (node (lf 1007727) (lf 6789095455934860443670) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 94566053412871) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 139651667968076) (lf 31339638579221) (lf 31339638579221)) (node (lf 186922882859028) (lf 138003474939984) (lf 186922882859028) (lf 186922882859028)) (node (lf 16175177937) (lf 8191237156723686408214) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228128783) (lf 1035945571099918422) (lf 4228128783) (lf 4228128783)) (node (lf 1423171021246464044) (lf 124803965485068) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123709890977997) (lf 7674701295563557027852) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544365527102) (lf 8191147090228696973344) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 581639) (lf 3391803) (lf 8191327237512327004198) (lf 581639)) (node (lf 7046832169) (lf 131952938975276) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1130525562596212762) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 8560145012202737745934) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745239183) (lf 3408231) (lf 8191291221909447508030) (lf 11745239183)) (node (lf 105015240155303) (lf 13690830902) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 1022431476971077688) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859787) (lf 7305631311597431685142) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 1144009971319816199) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296319124) (lf 131955757547606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415303) (lf 5903597691702104670220) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056437) (lf 720660606801412122) (lf 2056437) (lf 2056437))) (node (node (lf 6509830169) (lf 1035951068658057312) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 1022413881966198798) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 7674512145478718750734) (lf 123710025195735) (lf 123710025195735)) (node (lf 3416479) (lf 990896382364074016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 7674737344151785357360) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 963865985822670894) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 138003474546720) (lf 1663171) (lf 1663171)) (node (lf 66527500755045) (lf 720657308266528788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715087) (lf 3391859) (lf 990910679236673616) (lf 10805715087)) (node (lf 62125695688749) (lf 983094) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 124809065988156) (lf 15101206733) (lf 15101206733)) (node (lf 15906676941) (lf 990883187553255446) (lf 15906676941) (lf 15906676941))) (node (node (lf 6107127819) (lf 102258474139655) (lf 6107127819) (lf 6107127819)) (node (lf 93696104730989123407855638) (lf 125359358771296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 8191029985643268849676) (lf 8120901719) (lf 8120901719)) (node (lf 16443539636) (lf 7010591495007622332442) (lf 16443539636) (lf 16443539636))) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 124804502355988) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457250336) (lf 8559964868217642598414) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408145) (lf 792723698397610020) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8191210142822503530532) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 1022425977131155478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8302034753247350751392) (lf 7969714093854136991758) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1812062219) (lf 3473751) (lf 7969930289725995352120) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1144013269854765108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1022424878693253158) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 120956211658772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 124809335308356) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 936831191234347030) (lf 1974385) (lf 1974385))) (node (node (lf 87971266199692) (lf 1144016568389681159) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124558541550665770) (lf 17046683768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 7010555458514021908492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1693419988264353848) (lf 7010501426313609642016) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 106501) (lf 3375413) (lf 855775192826740774) (lf 106501)) (node (lf 1035920284480454790) (lf 112161729380396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 124804905009178) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 828740400788733966) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 120960775290940) (lf 9887797121270128132100)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 972874283179769904) (lf 16040730823) (lf 16040730823)) (node (lf 811051) (lf 7674539171474529533974) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 1144008872278605868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286613) (lf 9371927891819419615318) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 120960775381080) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175145137) (lf 8191246163922941165590) (lf 16175145137) (lf 16175145137))) (node (node (lf 4228079639) (lf 14362001415) (lf 4228079639) (lf 4228079639)) (node (lf 4228341815) (lf 1022431474018287628) (lf 4228341815) (lf 4228341815)) (node (lf 123160135155916) (lf 7674728317161321299980) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114718431) (lf 7969822190140798730272) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1630343) (lf 3195197) (lf 8191183127821809025072) (lf 1630343)) (node (lf 12416524455) (lf 98967723868206) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 792721501991600160) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 999920073085534222) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140973581) (lf 3342697) (lf 8560262132181328658494) (lf 1140973581)) (node (lf 105015105904807) (lf 14362001462) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978770662473870) (lf 972878682836893752) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1663147) (lf 8191075027137100775446) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 963869282075574277) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930803) (lf 8412724223781565628506) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804653068487) (lf 990869992742436876) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 7969714100451206758426) (lf 2056439) (lf 2056439))) (node (node (lf 15100813465) (lf 15033475168) (lf 15100813465) (lf 15100813465)) (node (lf 12819308705) (lf 1022425976594284558) (lf 12819308705) (lf 12819308705)) (node (lf 14967070935) (lf 5903633721598635327502) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3440973) (lf 990910677089189936) (lf 1646727)) (node (lf 11611234467) (lf 8486511175887282241582) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1022408385884373028) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243881) (lf 6493992585651732906004) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 3252619) (lf 1044956073788506192) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 8043744288718243676218) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16175079633) (lf 138003608223804) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 7010555464011580047382) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 1089590) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 15033368672) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 720652910220017676) (lf 8120901705) (lf 8120901705)) (node (lf 8121147479) (lf 936833390257602586) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1130517865612050452) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 6789095451536813932558) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 990910676283883556) (lf 1597573)) (node (lf 1368103) (lf 7527082324569524437036) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 1022435872735952918) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811075) (lf 738668408241160206) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3211609) (lf 8191327247407931654200) (lf 11476770955)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 972868787232243750) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 8191246162823429537812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161240211) (lf 837764092583575559) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1026932873280389196) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1022435875957178438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510795824) (lf 1044917583901851670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120957017686156) (lf 1080976068271767559) (lf 120957017686156) (lf 120957017686156)) (node (lf 105015911211163) (lf 1022399588180606988) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 990888684440387596) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 6789149504627947126816) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3408183) (lf 7969849215037097885734) (lf 1155205)) (node (lf 2751782949) (lf 9371909854331165917228) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1022425977399590938) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 120955809005582) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835723) (lf 3490145) (lf 1044957166320730172) (lf 112711552835723)) (node (lf 34637904994319) (lf 1080962874669400116) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730767) (lf 999895880944042032) (lf 16040730767) (lf 16040730767)) (node (lf 1941731) (lf 8559982887014198624278) (lf 1941731) (lf 1941731))) (node (node (lf 117657878806662) (lf 837765192095219719) (lf 117657878806662) (lf 117657878806662)) (node (lf 11363464596172608782356) (lf 8486529212276024311894) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215151126) (lf 1022439175700070488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 990910675344359446) (lf 974947) (lf 974947))) (node (node (lf 6375858203) (lf 1008926172358901850) (lf 6375858203) (lf 6375858203)) (node (lf 8523341883) (lf 1130525561656688652) (lf 8523341883) (lf 8523341883)) (node (lf 6510338139) (lf 990906276626694156) (lf 6510338139) (lf 6510338139)) (node (lf 2089201) (lf 936836688792485920) (lf 2089201) (lf 2089201)))) (node (node (node (lf 335879) (lf 3350935) (lf 891809487940714544) (lf 335879)) (node (lf 15637749925) (lf 11677384750) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1022421579755667488) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805189808295) (lf 675621311992741908) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3285391) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 131404458745999) (lf 125352379449398) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 1044959920468590648) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194637) (lf 7010501420816051503126) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780629) (lf 1026919680147488820) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 125358956118106) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 666609714691473420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 738675005310926874) (lf 2056419) (lf 2056419))) (node (node (lf 15100813457) (lf 1035953267547095140) (lf 15100813457) (lf 15100813457)) (node (lf 1564833) (lf 1130525561790906382) (lf 1564833) (lf 1564833)) (node (lf 1144037465621479638) (lf 675618013457858574) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293449) (lf 8191327234213792120864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3211601) (lf 882806686598266936) (lf 1646725)) (node (lf 12550791339) (lf 1026916380605972526) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 124805576097828) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 990882087907393556) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 1044957174105440350) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 9371927876426256826426) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 1130517868430622782) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735143) (lf 8191147084731138834454) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868939) (lf 139646432886791) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136281) (lf 1035953266674679908) (lf 66524279136281) (lf 66524279136281)) (node (lf 123159866687688) (lf 8191075021639542636556) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800631) (lf 7969849208440028119066) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 1144040758250029158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 7969687072256372719630) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 7674674287159932289060) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p36523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b636886cf015a469a935d02720aa0d7c77a5269833e066404e80c6a4cf1bfc329526580a2015417252638f3a1e7c57e52618dca07f414b525f8b8a172c5ac525d8f3a1e6c5b4525b80ae158292cc7010ef61ec292bc6290da2086415752558e061bfc5445253889e11541fe52518e0e119c269524f9f3639d419c8fb8a49b01d40128218a4973d6476a81b51c31492688288c2a48f187438087810446194a922c83b104b23a441252438082010c5f78c7f0672331a920c5c70f5148fe3cf8271076a0e5a91ec30b056948ee0208043225548e619e88c9919223a441d52379052214a89dd13b0e9548d611f8ca4a45348a4037523380de48a405c52318e0a198a917c8e9119148b637f86508fb723dc3ed806ea45713ac909d21300dd454e0ad808c8ff7241c3fd48ef921623bc3a547f392121fca3f1c7e322a60bea914d21b0fb1489e40381d2a44b057409c5223908e20ba910c77b0f022bca90fc31706362a52420c901108123c648088f10e95228647b88a08fdb241c3f6521d8ef61bfc26984d10b72106c3d891a90ca121fe43f921b92121f8a90cc0fb0119485e1ff8528a42b221c29552138fb623dc440481191ee2042908c0f30119483e0b4808ca41b0c3c186808ca4170bfc904c70905cd481e3d1871108e21ef43ad85a4a40b47a42d586d90a3a146c13d82770069480e1938325235948063ce831b02e244a42c8885590aa218445951318f3e0ee445f48a9a26222a28f2c78323c922564808894a3ff03f404651fd90c221528fdc2fd05c547e617e82e6a3ef210c469c8e911a546363cf83b9231947d623191f0a3e7144c2dd858ea3e31e7c0b885bf0b2547be8d386d8a3db05ec8e851eb8ef61bfc3d451e98d9e1d942d551e788e21b628f2c13506e9478e38a86d8a3c313c426851df88ce128a8eec4570119440e3d291010752440c192832723611f763ee806ea2031e9436b8283050a44028edc807108f23dc423484b916a212a8ecc5130a7d237637d87a88d77237435d51d78dda11c48df51d58e120b8a8d7c7a50ed20c9419391af0b59474e3d285a70ed20eaa8e8c7a504fe0f2c1d351cf84fe1b62883c463220d4736277861687471e9413f83d10e260e8c3ae87bca3931bcc8e451cb84f2472606282b0a38f243c454512f8f4a05fc23b912f23891ebe3cd87aea38b1e94142817f075122fe3bf87ac8fa31f4445f518380de460c1c351c3822e04fa2c1c56d0a7d15fe2bf80890b0547063d283cd0f79159e176871e8ac3159c3ad85608f571c0c3cd877f07861eaa8dfc7070db146f6239846f006946ee218878b0cd2135c26682dd01e6034a8dcc79b0ef61bfc3d546558c3a19528dbc6250e1a10c43c58668a36b119c8d051b384b2094c32248d98c4a18a411a47d58faa236435d48b18fa222c2455c90b115546c623b91af88ea00d28d6c46d08d200d28d5c7a90f9f1f3c45551a991a2244a8d3c6270c5200d243cc8e910f14696128824b1ff5468e88288e0904f1b848ca871d104e243c47051a18de645928cfc6fb233b1e6c3d5519b8dde1b628ccc1f10475465e13f82e69057188c37891648fa71f4c41548d1920223428cac26b05de0b0a46dc8db0d75464e35d88af11d223728c8c30b0559463e06282b2a31b0c6c1cb518b84e20c6c1ce47a98f361ea2414c8e910514626119870f046d461e087812ca30b0154119870f2285460e42487dd91be1f721aac04304a607a410c434b86961d541aa42cf80aa0954167823282270454089876aa3030c7c1d1432f8eba1da42af432d865a0cbc1999082865b3a541968e8ca2ff15142a5876aa2fb01040b0808ca2f7196c2289150a2f307a410b821522ef1db41a7517583d2085a8b9c34f06961db412f869ea2e3015413a8277046945be8b286d90f4606028b6c25504a60ab216bc2d7073e45ae0f78286a2d313048b38433096a0fcc25151678896113425151658f4a09e436c516382d211748ad51618e1a457e23386d8a2bb00fc1548499018d454602a9150a2b7015412b808ca2b309341c251578b461b628aac46b0db1454e484882ca2a308dc0198432a29f1cd4283514d80ae1144046514b8c4a1e843c3876aa293060c1a9514788b61cd4350480f9212203a8a1c253228545161eb83e120b5450e02a81e9046d45061679140803b015412b8237003a02328a0c05504aa08e2000c00f00060004037841d0fae21a6483886889fb13f4046513f8f361dfc1e287b0a27b116c046513b91e2240442851218f46174489051398a1615b429e51378e2a135a426c90f109944d63cd831b0efe0e7488e87aaa267449c2f55131921e22da3e7c7cf122144be3b485ac8d371a6c2d6512d885600d288ac7a52229446e30d86e5223544ae18f83528c87188c321510d8f464432894c1710739449e88288b6a24b103401a51238f4614542eb912188e2169288fc7a30a2a175c23885aca23b2444427c90b109d446e0fe8634a2331e941d1511788ae1a8288ac279074d44460b8827122221642889c37b0f2d44463a4839ca2171e6c3d689110f9e22ac23186e722161d142c7490d921a0dec3ea88fb221f15d43cb510d88e214542d6510b8f361c0c13587ab0d76244446dc90b11b544261928236a20f1e74286858ea20b243c48651038b561da41d451018b561a6e28d851d00691a6634c808b0d35) (ReplayFast.packedGroup 6 0x4cae0ec808ca65304d43c185838a16160a993c13523b14c9647c85910d6e4ac2991c6d705614c8609a878323b14c7e0ae813c94c70f041db8a62a63b09c447c531b84ae08e28f7c17f02fa0e7c8f753198e221ef298bc0810a0d4c5618f834ea62711c42d2531187ba1ef2987cf4103523952986c15902714c2e1e787bca6131fcc3eb530784264c16378864aa25f44bc8d783a4a60702042c45301879a4b9a97fc46b25b94bf60bd92f0a5f709bc18b839aa5f31e5c97bc8a710a14bd63be856d0f5a449c2f652f384f24462978c46b0b6616aa977c31f0ed54bb62f587970f26073c0e892eb888e0944909d21309d14ba645889170f594b9e13c9180a5cb0824156526788d6499a971c43109994b861fb8410a5bf0f2c94952dd8de6031425452db862623c296cd1050b1e1ac43d452d7883614f296ac4050dc6142c294888d110e48bc44186310a7a4b4e335841b0cc14b464588590a59f05ec1d452c58cc2199c35e870f23664b1411952cd8cd615ac3c952cb8e1e1982964c1ed04294b1e0bd9102a58b07a432252c3843e106c33452c1834214fa95fc6e30ada142c2028529090221e444652bd91321d2a95dc70b0f0e19a433082590d454ae612c823290bf217c03752b7814e134295ac89111f5103e377840f0c854ace1bb834ca56322c43a552af880a48ca956c0a301a54aae08b92a982b604e2953c1690b114a963378794a54709e41d452a184ca1a8294fc797253b229c45650d785ce0ba413e82369fc320cc3ec4f439fc23d0c0d590d6a5371f6441982f8a53319bc8cac6e3232948ce9199106a52f084c1a65295922222ac883529384fe4462948c5b309454a3e202928d8ada142c294528b826e1fec3e6528989de4a1e23384cca50b0c0c180808c91ab118c46a5283862e0e72940c8a90bd949fe318927d8a5249ee44788caa4b311c492c52798aea17aa93bc4630b1d499e2d785a4a4b316c42d2525784c61a7291ec309060e0232919c529111622b2916c117027148762ba8792a40b1f6441982faa40315842af8519027147ce2e791bb8a2a16928cac4050c61463e138839ca317188c32186470e9e1db412d86d9053e08528bcc2630d4145a644a853c899f1b2c267513587e610ca894c8b10b1d44462b78792921f1e6c90e490b8e1a46ea484c0372465241e3d1920492030eec88840a780a2029a47fc62324ad23e61db9200904f0bbc413469b8f461a6a47bc04322f123d602b916891e71e7c89448ed877244d2474c61d24cd239e3cd925891bf187491648d78dda48f246ac79d23e5233637e9194918f1bcc8c748c5876a462a45fc79b117d0e663cf83988c63186c31841278072049a328c61d0ca1080601d820083ff00ec0ff4407807a101a05ac037016902de01b80b6816300dc05840b3806e02ca05cc037017104de0258136819701240654227809a089a114c04d04510896026822484570134115441f809e107a210c04f08411076027841c8847013c21147ad8f361eb2329c61d0ca5222648588889183242c46247df921e1f7a448c90f1199220e4878890907b243c41e481b91be206a409c8df10251f9e46f87e69063237c418486f91be220a436c8df10dd1f2e47b87ca90cb23dc432481991ee20623fac8f70fe9218647b886c908b218442243f191820fc244cc8c11131223e460888e90f7230443d48039182200a35dc8e90d75079e47481e6916b23a447348a7920223fa41cc9011071222e480888a90cf2404463485f90be219a442c85f11ad21ce42f88a690c7217c442485d90be21ca3c2c8b50f09216e45a88d490af22d442d4833916a20ca40ec8b51039205645a88148f9324243e448179212215a3e3c9070f8d202e483885c8fdf241c40b478591f21e123a5c8f50e951f86479874a8fbf23b43a543f190c60fc20f3c80b03cd03ae3f780ea80df1f8403747d98fbe01ba3ebc7d900dd1f363eb806e802f1f3400b47cb8f96005a3e4c7c9002d49d620286e3090a02bc15981f70c690e5e3cf8396873b1e7c1ce439b8f3e0e6a3d8c79b0f61164e3ce85928b2f1e742cb458f8f3a163a2c8c79d0b2116563ce85948c67186c31946358c3618d2929c62724a548960299224a4631894918525189e249428e5c6f32395482e13a920aa40f176c903519980aa46628c2c2532309462602a9188a367188c8d951878082461a8e1c053238546063d29180a2eb094c8ba42d781520b5a8bdc25922f5457607c915ca28f09948a3423380aa08ca11ac055046908de02a82368477015411d443380ae10ca3dec7a10f7908e602a8238842f010c10b510980aa44222d4c7a30b51169e3d185a687571e941d545ad8f4616b22d2c7a30b4916ae3d185aa83eb18a40fa43fd8c4e0ff2334c6250cd104ee029813a827f014c09f413d80a604f2069c05101a5031e01f80c6825b0104096413980a604e2322c6230c89192631186488ccf189433346658c4a1992331c6250cc519863128660842b010c10a421d8086087210cc0430431086e021821a882701142094411808a104220bc045082d105602284148833011420c43a58f4a0e921d3c7a5074d0ea63d283a88c8f188c323464b8c46192a926c043249947a63d191e891b3015446c47c78f8e005a053c0d3014a029c36c52738866189c1fc876aa4e31b4414282830ed649be28b85190069)) (q (ReplayFast.packedGroup 6 0x144c2cb533da67a244aa43c405290d531e23384f125c55186a3088faa98b11ac2d254c38f164dfaa60c8fb0f2d52fe0e08e0ca97b1da42cc85a122020eaaa5dc8a924f152e618a87830fbd52de21893a5295a15a4334922504b200bc11954b58bb21ef2a59d4950e3552c60ad813ca95f020409c51af8b5a11dc8d754ad88621e2c2af52418efa4902a55c5a12205489e3ed9226a9531bc415854a78cfa1e4a8b0c62522c1529648988a70f25528e8fe89192339527e2e7926685ef02c4a4f82f6a943038417a80b1293f486c416549da8d21e4aa4dc3ff24fd52663c992b50ca120e68ce86b3072d0cfe41c88a711e20cfc2918796a92f1e54a4ac8a711c9524e3c58660a9231e44294548f8d761f82a46d2e108220fcc2af548ba45e22baa44d4850909521e3188481290b21ec465548384be0872a40c3150fbd51fe22b8412a8fb09bc1cb547b85da1c72a3cc1e90465516637d87730cfa51648ce547789de477a959c915122648bc45386330f2a07dc95954758eba0d32a31d463122951ce10986f1055951c646088e2a7c34f84489546f8cfa18cca36d4690f2951ae33e8630a8d3230447e5467864604a41a75465856a0ac4104827b0069518e45a871ca8c344143d45127a24e1ea2a2fd1a30f5151760bd945b8a2a4bc29acc6f126b14dfe3d2937ea8b3468c38d5457867207faa2ad1610865514e09d9451823604643b5544f88ce1c549c5544d84fa08c438782e2a89700bc9865449a8761f32256c4ad0d861292a23c4a1091a1b62a22c32505060ea2a21c127070a212c3fc54418c9e089aa1fc6f10c8950f60ad82570719207e32782270846217440f515f882a1044377915ea8771fbc11282b701a550e601b80e30f9950de22b84b30db218dc24884128caf195c2a78432a86b1b1436b84a8a3bb059407791dca8670d140964f378eda192a26ac85d1001133e26784d4929f013c0258f36927f1c2c3de48338fb220cc17b493d929e24fc1dc893ca863021c2c3542f81fa141aa16c0810b0d50ae24b8506a85316cc97f54278d7a1b2c2544a3b8aea15b451d538b8de64e2aa12c66d1691508e21e87daa8431b0c36b82aca83f0e241f44487890e126436c541d82ae506e0878138a833053c0818539026d505e23384a8a82b183c283541381da4f9aa08c63f0829503e08e876a8693097c01781130692205631e82188fd301ac033806d03fe20543fc87e9281b049c00580b0a8174fdc0ff54098c1e1622a03c8150fd1501640894038fca02c2a00c1eb042d4ffe2478410a7fb0fcc20845558aaa4fee08d813ea7f308a43f7880ca7ef20543fc53f586be078411440cb8122032a31dc63b08294fce39f874727e3467488e8396a7df096c10c53bba37a4eea9f6c25d042d4fae0f08201045218ac326869ea3bb01148ee40138fba01bc3ff885d026e004c20e53e9888a17a4073922aa7cf026c06353e588ce16d496e53e38a2a158a9f0c8a70f294f7e3bb85710b7614f2858d0b92162179c7e053dd8ef21ddc56b53db8fbe23ea675ccf70bc633aa9ecc0db01b23ea29ebc0e701ba38229eac4451a694f4e68f8c9d0c9e35129e8c7d910b61a3a9e7cfad20e741dc2f4907291bf1dec8dc91a911bd4f363ae87690ac54f2e0908034a26b112c89a53c9914e244a9e3c1e103fd4f161518216a787300419d8c8ca53f011401f84a68b074a7c2d8858316e94f063d79363a24e17ba2c1d29f0b364744575936327821dfc5468b4f272e04d448988950b054f062eb929ea6c74d8c5ca53bf8a1614aa9dec15902794eee38686d8a77306d470753b7862a4d329b1c5db26c54ea62b693a90b054ed62859360a7671b8c9c047e78fce1fda9d8c3f90a3d4ebe2318484a75b1dcc3d65271a4e2446243fc0e309da21fc05a53ab822e04ea9d4c5ed110622da9d3c31506dd4e5645988b123fa245c9ca53a58e1a1e2c2188660a747117435153a183fa18ca9cfc3c5117d4e7618a88f0a73705c49b653999222213c4795397878e1eb29cac3bf0f5e1eb4359874307394e4e1e387030f5d4e461dd827111e54e3e0d091d8a71b09d4173538b84ea1b629c4c17107354e1e0fe833ca70b19bc31953838e260f443de5381880a18d29bfc31f24e246029bed1bd0db14a5e3b69296a6f722244885379808601041a55377a4e20ea29bac78b0ed54dce277846725c71c3497153718eda190a9b7c6b50b1d4db62868590a6d7026c01a530b8e264c2a9b4c5710f2d4a7e2fa929ea6cf1bfc9a68913227d4d961e59324a6c7175494f5361826a4d7e2b7853ea6bb15bc294535b863e0ea29acc2130c894a7e94f87c4a6af44541ee91caa6ab1dfc45688b111e2245c356913ea6a746a492353518f16198a9a7c7810446491c8fbd1f706d90dd616481b506e94d3630e878111e14d2e18f83a4a6931ae42c95347850a0e9a9a2c66b0cc54d0e1db831b02e20e7435c91f0a68309ac3ea532584fe460294fc7bb15d62d8c5ba8b930f3a14342ba8779264a2c249a08a8d04fe47448c0816d158216441bd929ea6832bac3ce8b930ef214349928b0916ea15d41e085dd0afe2d3c99a933f826a3c9299ec8a70f2d4c960b8831b26494cee06286f304ea0bf4158533983420694792533790b21fd40935335827e470c08c83a4a6670c6c8f253318116021c2c4532fa57a14fa996c12b0119) (q (ReplayFast.packedGroup 6 0x6847d295f582ce5662a71c0312bde41541248fef04a241a4a08905d1d0a090c813806d00d20404195832322e6193432d905f07da149c83195f50a62538c21055f58afe181483255f3805e09d411955f1835a3e92a72c5e929ca074aaf7c63d1dea0f947d281ab07b2416aaf6c169071957ae32d8236abd3579c26395ceabcf06b483355e587da1072af1c49d2b7e3652af0c4570829577ea08905cabb7114421955d982d211742c25163836a419c2638e2c8c7b08f431e905502b6458aaebc0230036114c90c463d821e3a14018824904a23fbc834941120ba18f4adbc15d2bb918f61289069006209247f7941120ba043c74295dd006209247f7825120d2504482e845d0b0a08f4298863d20aa458e8b1838c8c7b043c742806d00d208f4080802f195632bc121824904a2409c7f79069046e196c32c864d20be51441f6863d08420caca71d4e310d5458e0ad95d9023632ac6579163204e08fc7f783410f1604f28b1c1171ed208f4017823322c63e94ae681a52b6b56dc7165163847a043cada90691d0a008c00d91452bb603bc8ee91632bad57762939062abb7045c7b481bb1c5956d608b8f69023632ac657824b04a23fbc82a83412b6a0f947d255d9847a00bcaec9069048a5742aecc10f1d0a08f46558caf2bb651443b695d90d3d576e0878e85022e3da408c823d0046006c3a6834f02b6576404695b503b23e92adac15b034e56d42ad9066abb3117422b95d7a0c65756293905caba7046c017945106822052ae8c237204d573e71695cd8352068c77a81171ed1572e293841120b957261f9844b0821571e22a8580ab8b06147b455c383224192ae0c0e308fe02caadfc093016556f63c485dd263156ee21c841cab73063c6ca55b785ba416aadac1a1027a3bd2ad9c4bd1c5956c640281d2ab5f043c09d55ad84be4532a11c04f284556ae00d802301190d1e00c802101190d061a383410ed5503690d940cab5323bc4678654ab4f1274208514f88b618248a755a586820862ad1c2650d3d02863868662813f027c05086d8ab4311640ae854d0b01504622b9410a9bb094ca6e559f8106022c063802d082156761f6864f083d02d6048847f0169566e0ae93aaab3300fc07a808ca7cf12649f3541588b25052aa9c7152aa5565e3bb850b0f2e23ec4418540ab2b17749c155938986132436c5591859a0b5436c558f820a0ce4093558d852202d231ec63d06a9562e3ec884b070908a640e8228ab13045c912558784920d741c255858056034aac1c23f03c2080289ec0fd2279560601e84410fb955fe29c8c28aafb2edc2f48bb8aaf7340c2f48cfcaaf335142f28d4caaef028c8d35575988e17a462055698da255a2ab9cccf2ae317a466a556faa9631f4663833b17d955b606c8bd8aad710d4aa39540aad30acca1282b0aacf1c64633556597ca053c635556388fe038c05c5561866e0534093555f916a22ba594c6252abe10145948b258cda2c92aafc67d0cde10145914ab18c4618945568ab10ce62abaaa1c121234d5506aa08d1b087e34d291ad543246a3232aaec33b278d556e39b8698aab3054c0a58bf8aaaf1b44312862922db45b411b555581da554e04d80d2aaa3010c01f82b2aa9f1f743c88849070d553606f9525812602c2a12c6230c524fba5a6c1630b112d0e3118625169a50945a14abf8c4618943c8952495732afc55c554baa962fbc19a8be6aa970cdc19c8c7eaa93324c19b8be8aa8f1824a15554599d217a467755438496091463b5541888e110c689553f81be039c5db553d8fb61f5c3f2940d8fe65032a9dc49d082d54e65a38b430ce62d02a9bc6c70d9e1332a9ac34516e154ce69a85e91a8954c6026804917995256a4a871c90671c64419552faa5e33141208ca4aa5f093c1228c8eaa1f113ca87552daa5a31ac63885e318cd54b6a968d270bca34c2a96c5e90bce34faa95cbf90bd22fd2a94c169089e1622a93c87909052d1e3118625167e2d2433e8b46a8b31b74a2c4bf197e2149c67d552595722ac455fc66d157d53ee557866f156d2dc6311862929f52db666c87911a712dae5b68b6b0cfa2dc25b6c66f0ce62db2a91c62f18c554860729204aa3f1d643b28565096a158aa8ecc6d1a5a17a469c551b8d721652a8cc6230c52097c10c527f8dc6101493f55178b7654562898590aa27188c313841491ff01e404180f901fa23faa88c85b0fb1543e31286270a9210ca419c2bd10655436247950b88a6104aa84c35f180953e602094f8aa0f114c20a550588a603e42498506aa071f24416550198fa18bc665542b81f250aa7f0cfe105e953fe1aa82e2a9fb49948d354fb84ba0862691cd231a7e14e461254f9822202748d354f782f205d401a54f58df61dcc8ce53598eda4d62a79c6bd0d8a0b9aa78c35529ba1bc432154ef82ba53b62a8844f0b0927a63c8862f13d153ae1f98414a9d3514409c54e788e2134aa72c80529c71fcc09354e18c561052a6fc257046d461e0ab9186a9bb07a410a54db8582409a9efc51327bd5366192828322314ae633492b90cc1535e325825f0c85535636686c50d2e1cf2a69c6ef081a192aa68c6f3056505fe0bf93469b5b36b4808829120cd533e39d83e8a20705ec2d99102a24f15d43b991270bd9533607792ac8b5f11ac2d785a8a35f1da48d754cb8dae0a0c142869aa993) (ReplayFast.packedGroup 6 0x4184440856d2b9611e42734359902a477482f844b1dea012c05a90690026418c22482b51d0a00e41a4803106b241540b295ab01aa03bc3eb8e2d24364caa1acd05f0896112401c8349020200c46568ca90f22148cae584150c560d648308363891e41921acc04b01c650e43ec87fb10b604dc345868f06b20d7c1b186f92b51477677a804b016a41a4009906308920ad4742834900624774a0c87fb20ca064c6ca943920c2114c24795caa3bb4fac8ee8d94a7ff217403751dd9dea4ffc05a841b005e462411b86610eba1d6c8ee53eb805e02d483493eb1dea004c83182b51d0a561c119959901c6035c8308e2d2bae0b740b295b3a0b60d7482a55998096112401c83490f9a21a421155879dea4ffe813926b06ce45129f5c64d0c9e5742995d5cb012245ce23c80b283b712d4263906101ba38b2009c1db1f4a004c82f844f26563bd40ae95ab22e6573a995d5e920bd45ce0768fa5098e419c0d68ef5022e065a009c1db1f4a004c830845922e63bd40ae95ab01e6573a8b9c1db1f4a004c8308659835a573431ed5b320cd004e15a80b520d23a1401c834903b63e940739423100e10f4027863d1dea00bc0d081ad03563da4833905b02ea074c2f087bb0bbe0f6429893a5002608dc935463d83b63e9407382b503a605742f390670a9a04f20edc2b5016a41a474280230036059c31e906103b6417c995845520ba1964432c0e3102b45cc6ca465980720d24a1187e520ca064c0c38d951ed217f604995c083b7076c77a81670046006c227808d01de38b42fe81c320cd17f622781670a9217f42c041db82ce008c00d865920be113c2a8808d03b6160232cc1171ed202d4834863d20c2059c15a8e8500720d24011801b0062181c82e84552b3202346ca80d50126508c3f280b308f21042303c04f022e3da42238039069245cc6ca809301c648a4ae042b5816a41a4742802f028201ac0a58143029e05347d28ef520c6415408b811b1ed20ad46ca80930cb24174a76905f07da181c830863d88b218f232cc031195632bc22a93ff28a210543b6838c8c0f32ac657847f2b821f9443284070c5618bc7f790650432181c1a085530afd0ad6742814b22e63e9205ace850046196405a814b029e3e9415a9062816b196405a8fef1d0a008c00d881520c6117415a8fa527d6023407695cea7d7008c15a8fa508ba0d24080802f02ba05a477a90550672049c3f887f70ff21fbc409884b2b0e416c9f5823305ba573a9f5d02724d64faa40ac6591d0a00c440a51dd830a048240ac52720ba419422b95a68cb3365440a80b51fde3a1401c83490202008c018865920c6053c293905d20ca115c2088479091e418407184450fba1f5c3ed87f72436220409380b30672024482a8e2d23ba3e942f484e68cb302d47f78e850cb24192adbd45127ff154c2c2465988ba196477a811702ba3da42c295b50a9a3e940d390668cb3050c22e8039020256d47d280df0cb2049c19c905502d256da32cc04b08ba0d2401887f70fba56dc32c905f086e10e482e93ff20c156deada8fa50b1217ccaf355b58c0e059c2c442b588ba57d2155c5272b96127482e41df85561b1415a40b59d0a02d477a81df1f4a0564018941120ba149c831906508ba181c2c451738326419240ac02f22e5077e01895df1d0a02d477a8023003620540ef906108b656dc0465173809e013482f95eb204d077e05a8ef51d0a039c293906302ba11740ef48159d0a021404080d52bba077e742814b016a3bd46558caf03be04647428039069200bca77858520be14c42a9804f28a2574c3e6881522e621a43268422a2ef180c2c441df816a3bd421a95ef20be57e482e8441087e418c830815d0aa256ac27c8580816b077c82f95f920ba02d42209063087e418425a906708a257c431ec16701f656aa05ac1df20be57e482e84511d0a050c02580390692008c01780310c7a195cada808101aa1f6c3f295fb2bd23e94acc80fb01de36548308e2d016a0a2410a8217064645daafdc0290046006c0178cab195e57649378341071956d600d914d0cb3059caf48fa48c7b57e482e95dd1d09077e742803103be18f4831441f81c641820efd5ef0cb23a1422e95f920ba077c0978023003600bc06a808d02d2059c82a926b1f4a0d7411980d92b69077e1f6845d0286012c01c8349005e1f343ed8869100e107cad585890bc2077c0e98fa4883f04bc0b4926b046e193420f55ef886e57e482e46599d0a050caf790632bf24174afd86590a76419c83285f30afd19661f681010cb157ee1f681010a62196226ac13709aa1082afcc031282157be018863d8a4e577a1a4d5ef20aa0944834863d08ba115c831905d069257ce2938e84869357bc82a825120d209247f78243204e08f40178cab195e0d2232cc1370ffe21b420e463dabde4154128906904923fbc1219027047a00bc6558caf0c7a0d261a48659046d18f6af790550486409c11e802f0c7a08daa71c1b51c5918f601895ef20aa09247f7825120d2504482e8e852bba57bc82a82491fde09448348243204e00bc11e94e30cb2205431e8ef5195632bcaf9858502ce3e94afc876b023e57daafcc63d1dea0474afbc1a11ed157ceaf7905504a241a41248fef005e08f410c8639102a085412190270c7a3bd40148023003632ac657926f2be61dac158811d1ed2)))) (q (q (ReplayFast.packedGroup 6 0x7477a8013010e022c0188cab195e005421d8437087a418c82e90690c7656da00ac01d1dea043c742806b0026025c81382531fde095c82a81171ed2563c00e8ef5021e3a141a4806b0fee1fe442588130fe221a40098097204e095c82a82531fde0ce412c90690846107400a8201016f19bc1c34097809e01ac00e8ef5021e3a1401c8013010e020c1a481010052025c71680d3056e1f2482a80b7097a41840758fef04be41a4327842310d621c443487f3103a216c44e87cd024e08ac1bd868d027a13942a6857b20c503ae04b8e2d002602dc25e90610f924154035801d1dea043c742808b020200c419c81270fe21fdc434881301ea560ca70905c816f1f2482a806b003a3bd40878e85022e3da400980b704be3fbcac78013016e097c7f781e1003a3bd40878e850f92415419c80971c5a020c01480d30e2a0adc20d808b069200c46558caf0fe21fdc43487ef10261074112958307da0d6c315905d20b6104c16d8467286e133205bd0670f92415404b8e2d0026020c014804f01a61c5415b821f00d6007477a810f1d0a00e41a48101005e41a4133864f103e108c00681e510d621c4434921b0fe6207442d87cd04560d6c1b0905b05b61964093832b06f61a2c31580b70512086a05bcfa500d6007477a810f1d0a004c0458031195a32a46558caf22be4174292840511de02dc30380ea8f93025c71680290026020c06982b7069209741328fef20d2078440f4659803a3bd408b863d834e3da204bc01d1dea045c7b4804f00d6043c74280390692025c00a841d10d21f3406c80dd1f4a41841b190630c2256840de9066812f013c035801d1dea043c7428039022e3da40098349012e108c20e864f07da41a482e825f04ca3fbc82a83390c7a1f743fb958e8c7b01ac00e8ef5021e3a1400980830692040401480dd01ae41846ca8493018e049c144940a812f007477a81171ed2025c027806b021e3a1401c801301160d24080803110d621a43e487cd07da037406b905d20c23654155c493082101ae00e8ef5021e3a1408b8f690026021c041808b069200a4035814f029a418c82a825729da0974132902720be3fbc83481e10b0a14c42a69067055606f471642ab81a60adc40f401d803a004c0458531010e0aac2c29062856b0284219411f823e503a155c01d0a7214dc82f9067098e38b41558f692b9a0ad47d2435981220d62155c01d0a6e419c29c905f098e538a00ec01d05563a140888f69036a06e431e42ab8556418c00e83638026022c01885272b960d8c82e42ab85563e9400e86112662004a1acc0d7016500761558fa520c200740a181471d0a41540888f69036e45120fcc6ef0c89007600e8e8503f20d6482e452385421b621acc1111ed2004c041808b005200c46558caf036a06e40db8e2d20ce416c06984cb0cb107e61ac801d1d0a04447b4804b0692040401e81f90ffe148c09b4359803a3a141558fa501c656e207ac3ed2b75007601c804b00260d240188359102600740fc87dd20ba111c834825904be09948138fef20aa078419c82010c56578200ec2ab1f4a038c6ca95c506b221b440d80dd1c5a019c0098083069200a40db80f501a6416c82f82b705ba0074add9027002a08921acc2ab1f4a1ffc43283588cb30b6c8af4359820204dc01c85231ed2047c08e83588a47012c0098083069200a40da80f51c5a417c069843927fe00721acc12305563e940978121056b061c832401d825e108c326801d204e49ac327826520d1007604380830116007416e95b28557012c097801301060d240808031028a06847b4811f023a044474280390cb2418407381db0fba1f343ff8869026e06b40d595cd20ce416c71692ad05ba131c813926b20be0994211864f20d107e601e843f0fb902d6227808c8027004c05a8fa5021e3bd408895f683b710d4223843920d2417c6558caf087e111482e90630c76195c3b540f58372458a05ad5c30027076c15581590026418c742852720ba02d4027804920be38b422580ef2b5502d674281db022e3da4155801320c60d6405a906908920ad401c834900621f5c90d81f9010a03d4ae58d9508f256fa0fcce85020200a40ed81171ed20aac00990630a4e417483282b5016a41a4224834906b200e43ee87f7024e0cac3eb921b0f9a1fbc0ac8023003600bc04681930896365482f809301620a2410a8fef067207e482a9145037638b406982b7288250f481342ab86b2076c05a90690026418c15a8e851f4a148c83095d50bd2112401c83490556112c82f8815809e489a155d0650bd2045c7b484490062572c15584791b2a024c05987eb0fb3218c273452383b6045c0cb8e850026418caea8e850062114c24995ca86b3076c00990631d0a00c4293905d20ca0d647d280e701be41846ca845305550d660ac95d703260d6220fc52720ba419422595c90556123c1acc41f1b29076e00990631d0a575477a80b520d2004c8318449056a3a140ed83591f4a112429181db009620543ec4523809600e41a4845320c2039c2914815a0ca112401c83490062572c1558479091e365483080df0bd250e4a1187dd10d21f9444088a3016613b42bd800f0ce610823ecd0650892012c01c83490062417c22595c90556123c6ca906101be148e2f4922683b7012c01c8349006214dc29c906720be112c0ed84b50fb6) (ReplayFast.packedGroup 6 0xfd420b436588c63cb4822859506d20d94958560f8dba19f4286840508c618c4a458594ac1b1bf438e560b841a0d32892c19f01ee49a265fc6ef0c8644943224c57841a00d2162c8290dc21bf413586bb058a315c0d88cbe8fb31f6403756098c8a192422583f30dde1042b03c7770ade1e5ab02c1630259580e02b842f0069580612b82349123224447055ff8e2a0b8a95bc6cd0da21b5c95b55cbab961692afed09d1d1e149c84943fb87f6147a8e9d1d30dae16a2afdc32f244a15a2afcc6a10c89535ea6b86a10c8557deaf5808b08ae085432255f58eea1be43398653256a1e5214dc6e1053557ce25684a9008a46b2af8c02d0a3d57be3ce850d11dd445e32291170c9544961069124abd7192ca6b8214abd309c418d95e78446578e1b682c31052210aa3ac74d28e94b9613b92e4abbf48bc45a8633051e1c72aeec66b0e39575ea58813d02ae0d3a8d8c769064646c42d655d58b62169eae994f70b4e16a428e84770069574e28d84750b49574623580c50de612aaae7c03500ae5042ae6c03307f25042ae5c7650db1571618f92a289fb140c27e55c382520662ac0d5c30ed21692179c34b2842077c0c485aa85e3518ca7a82f105e62454ac08829009a012416455c38b5216943a9851b069a0824a7b5581a9ea2454917946b1226229ca31867d0ee656dc3c981552b0221248ac55b98dda09e415655b78cfa56ce9f094f4a8c71bec36e94f50cfa518a8fbc22323ee56be3379246ab5309d437686d8a7cb13bc9f255a78b624b1aa68c67d2b2d527e28a949ea7df1bcca6893ef0561525ea4b871cab4b1b9433e959728d24e82ad0c67d2b3b0f0cacb93c929e956663369246a8fb0c5c1d6947cab2f0dec3bc8794a77718949dd53778f4a4dda938c7a524e147be3d291ee921f1874487490b8c4a242aaabc6bf2aad510e0a69442a7d3054c9f452f58b824bd29b0c78326c14d563cd9354a6cf1e6c9b3527380ae49ca480c79f120146363bf918c9e27112478954ab8ade565a9f9c59929554ed635693f2a4671e0c9da48f78a1a48ca413c6fd104d094e12988f6a85b0c6ca1654118e16504240dc0531035129613084a4ab1f0534ac7558d81c25632acac4432b39557611f955ca8830914a2054578492515a2c1c5b90b05561e2e2939ea54b1dd495241e78c42079aac1c4550b090fc630f83f09e37097c78d53e781da4f9aab4c25d2b49554e0ab95aea9db17e4ad054eb8f1256529e3c23f278d23fe35f88fea8d71b74a3554e38d7e55a2a19c1612865032e06b80caa78b096c9e253d981ba4f629ebc0e927ad23a63bd88e8918b1e7c46254e181da554aa3cc25328f1528e22594eaa86f1154a89493f8f0e24fa983c76d260d46160f49184a2eb010c8ba518d8772528c8c6542d84de0ee41cb54118f0e4ae2a07c1a9035a38ea42dc32310b5502e8d6920302e60ea213dc76d0426231ca69827b04ee00d4191812906a54ffe23585b30b514faeae48660873721541cd53718f9e1ec2995c45d0b11483e130920ea5df1c3c33252bb882600b4063526b84b6085290cc45b0e72482613186a2a3bb23bc41f836ca2c710440fc8414a28b111407487cca27b11642c250698116021415193c50056031a82fc78b0ccd417602581490fb5409e10a9371042d3da636184d29e3f1c542684f1b8c7e0862789c251195f05543ed4cad8dda1cf232bc0f125590d8e1b18f1308823c6421f8f170c1e0d8c78984411e3210d42c483631e2610fc78b84411e32059c76484370cae3c52432d2bb0d310d8e1b18f1508723c5c21d8f190c1e2192654c21700665042608c6bd0d9a0ab2436c831101121961b18f15087a3c7c21c8f1708763c6421a88651e364c0c8a7486586c63c5421c8f17091e124c21d8f19086a16240b1886486c710d41f983630822123c78d486582ce067a075c0f901d502ae131913c815302ac05486d88caf12d425c863b9e3a06c46ef436386c65722244c6130b110d8e21a83f306c6569c78d436387e610d478b84451e32111c78f863b008a0d8c244849b0cae18142bf4657888a3c6421a84471e3e195c6088c0f0a8e15243b58f1d2b6a3b240d88ddf10ca047c0d38eb090cb015c26486d903e6029401a436387e610d46088c0f284e0d8a42dc3210069207e38384670dd61b620bec69b02fa00d240dc15924311ffe3d292ee8fdf0c8419191bc8f934a8c8b2868b82ee05cc8d3465981e2029a303c7410a510d8e1b18410894b09740ef42e9810a50b2170c2e90d9a0b82162c6fd0589107e30e86f90fa90d8ea1a915e86c31c4c1e7827f07ce0b9a1a4c3df2631099e10581f48457129425486ef29d5079628a85d90b49076e182920881eb09c447640978fba228c2bd401d882257241fa84cc802b039c913401380260054298801d1dea021c09e406ba43656fa00ac01520be03d4035801d1dea043c7428039022e3da4009808b069200c404b906303b641740f28253204e013420f95cb0fae11e4832921b2bc507960ed905d012e418c00a905f01ea01ac00e8ef5021e3a1401c81171ed2004c045834900623fbc20f95cb08f2419424e8d952b7e1f943fa87db2b1e013482a8257204d076e04b9063003a3bd408795f2812f005404b905e81eb00c400e8ef5023604640ed9061021e3a1404b836320c503ae24980c6812f0074a778ef4802b)) (q (ReplayFast.packedGroup 6 0x5abe3ef888711f65ababa6c3c723394b062e692c0a7e30ef4381827127e14856285856f0fbe4852ba5c2ef0e395d263e78590ae8f1c0cb3ec5cb235528d637086df1469522647888ad0b1d148633e861b0ee61e6c48a8913245e229c29088f0a4f71b7c231850d2c1e49eca44816d2cf95d1642688c2858b0bbc162566582e21e7c9c8965b10a259942cb56818e121e8c3759680ae870c1417057418bbe43528b4d16912255cfe2869702ae7b448c0c3911eae7716cc89157398d9a0ac2a62c5b329895cde20683fcae6b05e423b85aca59b4e9496694acae671bb415846558dfe1952969c2fd07d114f63bb856f0a162254453853d25a64442afcc199033e02740c055f7842a57dcafc57318302065ab97c25506215cb63a8862322ea0d32b95c851114e581c59d5729922622fab93d6032d8d5c9607992acae471b8cb8857218f121daab8fc045008257f262bd6c318ad5c7622984ccae3714542ec85acae3305ec88f5717808601041a957158bb64c62a5ac78929695c4e0b6911eae230ddc202886711164e048ca81f70f220d2c091852eae1f10c43c5870d25715c3621892b8ae174a543d657099f4e3bdc0d48e2eae0f1d743de565fa73a22b29bbc78b26ed4a762e49607253a441a93ac879245e186c371965f24e946ae8d59106ae0b1a449d253eb8d224fac321570382e2172c9ca8590ae03173459856ff84461952b7ec8f126df22ac9b756fb8e0e5be6278873cadef1c0c8ce483990a2244c41c56f5a372464c48853b58d6e4ed2b79d5ef12215bc638491ceab531c24ad456ef88aa1622b76c0c503355bae3758045007e5b52b74c7a10e26473ab73c17b2695079623585b303c94e76555939d15b55b964539110adc71a4439e56e1ac924942b40c46b0b664bc48f4851b0a3a5a0436c56df8dd613c4a0b56dd83160d2ab6dc56f267d5b6642a936cadaf392c79381a91f9d5b5627896d388ce129ab68c45308315b3e0b89618ad9b22acb0c8b18ad97580c95c5281a5024db2b64c3d1252552063bc9480ad8f1c2c33056c58eee4f6c888473f82e21cfab31c50d2cc55b0e02280430c953cde31196c298af315c79b56c38ffe0c7c28b93771e6e05dc106926ead831e242af56bf8256065a454c8a9220d5af607780a6ad7719ac9d252179116229c3cc87970cd61d0490b8642ad73077c0ca834aa55f143495754d18dfa53427dec51d25e135de6bb8fbf08fe3ef29afc50b26bd5ade23584a8ad6b058409656b382f609fc9ad5491a32a1014a4856b1843e48c2b57d1112d5b340c29456ab8ec21d9440f56a9ab92190ab53d1b12d4b1b3c3b556a38ed646c619091b0ad4316c42d4569f89b2185ab4ed69d0bea18047e1569d9f8a183485d569b8dde129ab4cc71509a5340e33583ff0c852fc65f88d02858f013402482c6acff1014b3f45218f261484a35569780aa015c334433f8ef20cfab4ac46309050cfe18a833ead2705ecae2569184462332b47d619034e441a329c6f90ce61dd4329568d820a049ab45c039007a14b2b44c6730eea1e52b43c6ef0c8d5a163b69376802f207400b568382da16a623885d10b515a06140827d0069557eaaf871cac271b7cb099194acff14b49d7967d824659ee0578196a65b4cb41a55679824614aab3bc5271fb959d63728630a90b52149d7474b8a52223c3a5425384a60d2ab39c033081a57aaae5c71508e217442d3827d2b954d76285935ca3cf1c548f35671880a51aab37d0ef08fe3702b36c715099944463bb9110acd7022404386a2a9131014a44946aa4f71014a35927b0a5951c6a38871aacd31b742868463080a583ca35816d119621ec44784850a5a02bc091819c87370e6cb0c566790a21654b32c6b511e1598eb2d9618a9a31b7433e949529a14d1641488b505861c7410f9344a32718743ba95ee8e7f143437e82710f3e1b7cb0c91930e7e1d1cb2d56618e161e1c331565f84d21aeab2ec1110259596e3cf88ad116623c48fe86b70739104622a8410acb31e7c0b8919388c6464ab2bc5d5263159567f38e1d03863b62b29c6c30dae0acab28d3a5160d593e13e823103e908ae256844b045557c6af88180ac9b010c01f81deac970604088819eac93030c05e80d2ac8f1c2c3315643843e198a79bcf372c8619129afc77726bd582e42d960aac8b4c1c9ac964388ae1042b20c6df0dba2c82b1fc031030158f608f8180ac77077c0c4834aac731014b0a51558dd645529cec779273958deae48646ac6b1e2c91856339c6606a477e563181ee031ab17c34b069e096c3b68216a327464cb0c562d8ade2d52b15cfaf1e9606e47624ecd83120d140ef4e119c22070c76656299da6070c70b4e0d9c1a3b240e18fc49c83386476a81c31fc518ee31d81ad03523902a07d40f1f723b1c0e18e0aa81f503c78681b11bb9589e7a68fb903723b1a6e4ce5b1cea070c6e45625a0f606b477e5623844657d282bd057035a3bcaa65c27f074d46bea6591af075118f631e9066997f1db465f56219726587e5c1866f1715127e33e8b8c8917122c24f86d8ac3b18743c0822323b94ac620292b12c331434b0c561ba45e21e493a546f8dba51bab0cc4630b29585e1b7883d11f5585636e867d28d6584ea38871cac231f7c46152b1a91618d21b2c50d0c3610141b25045a55204e4095834e87eb1af436584a286d3) (q (ReplayFast.packedGroup 6 0x2c6413782ef0dfa58e45b784c115560decb1194972bc62dcc335821f2c8d130631189d713b617643c485150f461db43b58321064646c40b688c510a620a446988cd2ea6087c5b9871109813c6eb318b3a8cf30e541d98b01148a2dec33c8b3b1a57598c34dc5cd112a5ca2179d3590426591498384570066146c1f99411254245e4013d6b905e5007e28a93592c8a4c1c22b801f004e00cc23a93550d3532ee31186f123cd2d5e18d816d2386231460e913a966304fc8e18fbc93a30f743dd8efb23864ffa4e6c67d2bbd26f613b8f1a8aaf16ccb7644c1ac0619a21cacadb072a2cc4973855715560dec979875d0f7e2dd4260893f27062dccb118a7889830e54598911502ee4b9c2ab8aab06f64bcc3df8b752de605b4193876729b226f453c84c12c462dca4dec5b9072a155cb798b590a1a1e7459892f30f7e2dd49738aab222a05b418982790ef24cec17e89990b6e12f4931936d2cbe23f46958cbb0e32565a4ccc71323f113063859411098210b441591a12b9e27344cc89bd2c1e2742598c3952de62d5c2db96b12c5e1de4a378b31074e0e9436287550eba291453c8b5916ea2c6455582ef0dc21bf4b34837b292e2dbcb11866b258a2dcaa37c3950aae5bcc5ab96b12c5e53643bc96c923a21d74193816d02ee275c5ac8b7516322aacb66837b11fa5a2494e879516e62cec335972696af5ac4b17839528de534459886ef29b20e9c1d286cd050a1d543ae832716ad2cc62ab8a792b7a2cc2a68d46f2d6258bc5228a7916de2dd455582ef29a151beb58962f072a53642ab87792d9247443aa875d064e05dcb6d8b75148a2dbc555837b03fa51bab79c3950aae05ec1d2875d2e2958be1ca96e7269605b4b1796f3072a0c7cb8b855713b62cc43c4937eade70e549b28a7896630f0459856b18f7e155ab17c39523021b349b285570e9a1db43df87bd0b7229e45ba8b59148a143437e86e105de164445788b50e3a19f45b753eb81020c425abd6c32ce62d5a9aad5c92eae5232931c8ab0a1a165435a95eea0bf0f8cb174d098df659f2534ca690b965c2a683c30b239529b6555831506f61c0c1e1879d0ef2186c8fb939d16e6244c93187b08aaf2dec536879d0a1a4fac9aa858b0aae16dc3bc8a7907865bdc6838d088aaf155c3e24d09a73a244a5abd6b116ad155e536935527d61de4b79935527d629b4286879d0ef22aac53c837b062a0f0cb7b96f512262dcc42088a711e21c14348926306da581c684821f1676198c2ab905eade72aac53c8b6f062a5bdc30d96f2adb74cec377967316ae5b0c38796b1ad2e00d29aac39525be0c4c8e8816d14da14342c5925f26aa16429f5d3eb14d95aa6286858b078a497cba487aca7d70e5418f83a523020a1436b86cd29b24d942c5877902e60f144ed89d724be2cc401a87ad2e1649bc48a8b1911a64fac5b7840d2bef10ac1fe53eb94f256bc2158b730f164ae25abc6ef2d8657dcb39807500692cc62bf91c32db62cea53bc6910e0a1ba495c8a7724612a9637486912d5129dea3c963694e72dcc1b6866b0f165ac2536d76114e62d643e286e9072a05ec1d383a523a21b343aa875d0ed24bf49f58b7b0eaa0c4c2bf87790f365d745368a770a161874b574a738afe0e54bb6925d16b62d5c59897670c3615bc5398aa506f6520447d960694e72cc49b2934b14e6470c1e1933eaedb0e540bd83a523a20c4c5bd857f0ef21e6c53c975d87865bdc489975d16755bde1e196f6aec30e54b8c8b58ab730c2cadc57558f165b2ab57c56f2d5d5c4e17e9760a58b190cae492c4a76b5c4c46253758ee65d5241cc51526e90cfe1bd83b906361dcc3cf8839276a0cfabadc3b9063616942d585b902da5d6c3d6576b8a4253d2bb3c50d0a162cc2b54d6a90cc914fe28588dd12262254453853ead8b057499556638b9a48ca1cacadb072a0edc580453f8ef215bcb03835d0a7d0e561ca8b0093ab5204a60467995b619e433dd76916e519e637f976a872b0e54b31879f15b61de4b628b7b0cf22cec2bf975d122617348984679aed25b145bd89d513b21f1438b8adb0ef2598c3d18b730dfe46e448a8913245e20a446988412ed62914185976d25322dbc311976714f209c4111924706da0b24161867b0cf20dfc06d9204aedb5cec58c576b84de5c4c47657698a2a175cbac911eaecf1c24ad4827528425d968a182e2ad8b2b6cb31879f0f7e2dd4b628b73127e16e42ec8b3b0afe4af2b62c79f0c3a19ccb6295bd16755d8613a9472acc70c6c56d551baa360e721cacadb072a531e5ac8b010ef25d545bd548fa2625bf448986ad11e1498e5bd85b90b8e531c59d439595b6498c3df976116b22c043bc8b752ece14343bc88f1115a5d945229769163216dc23196630dbe441c85483950b72523c49f86f916e55da6286877911e2214499d939114f15d962869764aecf18745b9893f0b725d42bb2c8f110a25d8e13788f2a93b19f4a4e946aaec30c6c580575f864e0e92baec50b0ade3404478575ba23a0e72bacc78b086252b4babd5890ad15d562e59750aea7088c3295751876e0c6c3cf850d02e2596c2cb86b90d6a44ec47952bd863615bc2858779076e4d8468092bcacb70edc18d81712cb55d3e339865091bb1dcc46e47cf8f9e4902b7ec79d0f52244cb7e8910ad8b142cb624d03914e222c2978d030f25) (ReplayFast.packedGroup 6 0x5d84bb3c6e30c3614fc1dc877906361e7c4898841114e23c4bb3976dadda2a9abb3c77906f6565c1b7836d0f2e4a943358533043e2d84b078b34aec3497c898575d8a7e1de499d97511226244445388ab109e5d849a1975caec31de429f933b2ea2244442788ab1226229c48a88d3018a0ee418d879f26862d7c53a861b2b5e15d4bb588f116c21e4c5b1850b0cd6235c59a94792c694d0e9a1853eaebb27144e4827b222715d48898aa6aeaf119c2555751a2625bdc2de8a74ae935cac29f56e38e0a5b8ab95c5e12e531e9c3e25727a6b25c46335921cad730e2cb5c56ed914e5bb29bec70726f95c3623885acadeb1e8c8f34a21826a288229fd375071e14faa16c3b929ea244442789150df61b84a1656f3922222ac4279342a91f1de4a47433f880a1b8c3bc837b067e1e5c48188fd245e22249c0833b0a5d5bb62ba97110f2d5b6e3cf826f0dc21aeaa47c31b0f3e16f4286948ea85b2734a1656cd8b2e1ae447956b9811a0e34060821303bd5ac694a87b0ad532904a3e8aa6ad470c6c1ce88c52d3f09bc50d5685826a28f2b41c135166959a63718632accf15c42f556638b8a44c2b2fc5cd1669596e2de9276ac8f1374a2c5643886215a2b1cc27505c958bea8d8aa2ac2f131436c560f8f161c3c331560b810602041c655e38d9a4ae2aefc50b1689573ea8d8a3c868b0d140cf5383a2fa067a8a2c71d0e3645143c945af822258122b3c7050cc914fe3d3934d0a7e159c2d786b7aa362cd22d7c7c30b5e2d8c1dc94f51226229c553837b2b2e5a2433593828b5f0ee418d85af2ed62d7c3b683b929ea244c45387792b9e0ddca3393a70f2615acaef85d30d6d577e20d843111be2d8235bc561065e41122d7c7c316c5159e3d3853f269a4ddc35b87c32bbe07742d883b929ea244c4538915116a0c6cbb586fb0ef2546c55189b513722d141bd833f075a1e5c51e856b0de217442d795d50c2e2c5413b820b09b21b7c2b382acabbf0ee418d879b0ef22b045a7837b0a16581c47e88fb11de4414356919c8d6f4d343d386b70a7d1d2e30d84050e9516be18d879b0b5d1ade9bb83b90f86546c5a794f5122a22d418d976b168a1bec4dc89b50ef21adc51e935904264c1c13d866b08ae2c54ad992e10dbe0ddc38e82ed004d1adea8d85b10f862d3c37d826f2d0623b22d7d2670b5e14240b688f10d6e23b207ac70301e9573e3bc83c52b664e9e335867327074e945b053738ba64dca29fd383269a1f0c9d38b0f1612573c57d85c70a7e34aaae7caf72a370f1469553a7a74e4e0c9a68b0f0f86077458494f5122222ac57e951b15ea172c883551b8ef253d448a88b51226229c2da951b1606573c54d837b2b2e5a243359650aa371bec33e86dd0ba6546aae7c5b513222654a7a8913114e245445a86fb0ef209ec51886e10ba6546cacec66b0ce65942a8dc7930e3615acb4f54d1817a11b425453558dde46b49aa8034a7074d34a379382a98f209414c4a358ef20dec18a8a34a95309e4a545493aed22e02a37c17b2d414e0e9c193a7878a2c3a9c1d34d27062c3a9cec76d28ce1bbc25484a3017a1034b058034a7071f0c58494f512262254b318afb26ef16c48915355881a128a9a6c2f315b547e61bd93a6a2771db462b4fbdab92504278dc6730446209a5b9c1f702460d2a5b7c26b05de0a6241cc62510712d5e387949289c313847f04a6d8f16590a34dc7050f161a44330439586360e72179c2f3072a0f3434d8b7a94d31de42b785c9264d1a6e5ab850d0f3a0bcc1ca83cb0ef20ecc5348a6d13b6275c34d8a7916ea5bdc48a891311a65d4c5b9878b1f7a44ec5b78f1b15565aecace513b8c36518c9ce82ef2b8a29127dec77902da5aa2539c6ef22c129a65349747163129b65ab850d0f3a0bcc1ca83cb079a1de41d98d072dd63ef4a22869b14f22914b7b8915122620a44698841114e29b45b7913b15564e741bd83152b2e1874539513b84d61c0c4ed86eb063e4d6c3b686cd26ee2dcc1119247058619ac17696f894db234c53c8a6d2b5e4d6c5b986cd0f165c327dec7a5073e05dc0b989db234e207a78dc31f2d092d5e1ca82f3079a2d645bd817b223e1a6a33dc31b0f3a05c4b2d96672a3519e608c813e89831e8c23885d7223e479c16d827d226e10aca7b42f396021de4179867905e61434580831b0f3e0e5426083cf0ef2276c53c81712ea2596c9c896190b72214458c8467269a2dcc485843100565042179c2f316b119e659d85578b925d42260d4c705e71de41ca83b3098219e41e787bf16022dd453c879f063619ec2bf8b3b0a1615bc09a8b5707be155c58c89d116de0bcc555837b146b585cb0349d1880a527233dc6790f7e13045ba85150bb25314b9a85d90f120e541e78b01163229e44e88b6f003e2aac1bd96230cf52746b3888c3109a4ed233cc7c516f619e434dcb3b072a0ecc34d8f1a8cf3130418586ed0f460e541d983d304ea4cec1568b1903ee19e448a922f27662dbc31191e68cf32dec8dc867a898319e43df8b0109822dd42bf879f072a0f3c3bc89db13ae291453c8b3b05de1bf4285856f026a27445ab8b192c722dbc7de8aab0eda44ec51a87692bad44ee1ee8efa9f7b0e541d9837b2e5651f251ac6230eda1e8c3dd87b52d4513061ca83cf0a2a1764a62973516ea28d43c4831b0ef20e541d98a4514f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc8b78a750dfa14fc38e89cd05da290406281dea2df0f3cade51318f822432887c7a10f121dac2b4832f02ba53a2681c7c1269932b6a59921c8cf71de433d4ab38f2e0dec563490d819a2da43a2c7790d6f143433dc3b70cf514fe18d923e8a67174c8e6450f8fbe23f444396ad2439105630d93db294d103e376870708e214542eb911f2e6a05b40ba839d234e09a48b743b98f16590a1bac3f308250cfe42788ab2d990a0617f873c819b14fc2f0833f2ec203341dc831b0a1e09bc9cc40cd819a0c6c1dc8911109e143c137839d0ef2244c42088a7122a20a419f853f14ea1c0c35b921d0cd64e945b0822306e908be38384d0819b0c6c1dc8911109e143c137947d1226229c19f84150a7e1de43cf80cd0c3650b44788281081e142c479862b138a27245b18709060a1bac59a8575243a1e5c335866f06ee1cf45b084ff0a0a583c8ba822f2659103e18d850f07722444427826f11e60cfc0669767162d0a06488884f11e62a9a066c31b07722444427850f04de0e740b6833f082a14fc3bc853311e624444278913114e27144e496a916be1db43778575243a1e5c3358377081e1914a338211041a32fc8d680bd050202b4066808d03aa5afa299c33f0a7e14cca478b168a670cfc29f8533291e1ada299c33f0a7e0c6c1dc8911109e143c137877911e61b9c2f089170fa2244c4538915116a2d7c2ba921d0cd61c54299925f060a1ba42f584d90e7914ce5b186fb09ba4e9c38d450f867e105429f948f14810cfe29f8779067e443c1dc8415067e244442796a30f3e0c6c489850f0ef2186c478850902da14fc48692f10a661b9488f850b162a5bb4551450f8772105419f8911109e5a8c0b68913114e22543d1853f0bc21e9c3bc850f0b664bc49ff85090a3a14542dc95cf28fa1f1437596eb09e25b7cb5594d101861d1495b857125ad1d165a289b915465c4465f450f8772105419f8911109e5a8c0b6853f0a6609bca3e911f2e56143ca8d8b148a1f0cfc28787032a3629c2287c3b9082a0cfc488884f2d4614fc3cf951b02da244c453888b122a234c3bc8a71168a2a8c374876d0aea48743cb866b1a060ddc1bf86430c8a048c082812707fe5724a3c834f0fe214a42b3876910d21d142878b4b2b765bfa527c4dd0dbe1c7a299c3b9082a0cfc488884f2d4605b488f95ce867f14fcb31879f0636244c898861b0ef223c42848911109e1e8c2998709060a0cfc2d9846b25e25d6cb75817902ea09a4a7e9154867f2444427831b0ef20ee4489884122621e7c30d88f10a66229c20a853f067e1aac1378a37149e5bb45154a4f8ef20decacb836d0f2e4a94335821f0ae22934b1a8a3c867f244442791310f3e0c6c489861b0ef223c419f83b9073a05b465691310dca0ee4488884f28fa0c6c1ce816d12261de429f911f2dda58ba19fc779082a14fc51b86e30aea5bb419f8a2a8a6710541dc831b0a66293c137839d02da2aca898c913114e14fc3bc91312439479e37d871aa26319ac89897490dd61c2418296f8a2635d2418287090cd6245c3e88911109e244c45384150a7e0ee43bc831b22620e740b692ff23ce28dc59089a3134e51f43748575153e1cf43cb876d09b20ddc68185eb024616e48d8834ea5ff244c453888b0a7e1de43a985090ed214542ba852b0f2e048c1bb837b069e58ba8f3c53f122e1f44335831b07722444427839d02da244c44a877925fe479c26c873d0d861ba42d685b9223e15d45a292c10bd9479e48b87d11226222c48a88790f3e479c2ba88f10a5617c43538123039a59ec24152ff86360ee4488884f073a05b433589170fa214fc97f85750b8a17aa97fc4d90e7a1ba488f95de8e8b1d1448b87d1122a479c35d86e70a16447c51e51e788c216b42dc9278a2631e8c20a826904de291c31186e923cd32ee36f8a36995b142c88f8b149567142c88f8b4e8a670ee418d976a882b14cc3d1853f0ef22acc8878cad197616cc379846b2ba24bfc2299513082a0fdcae9975b04d212ee25d86d899771de429f85331566443c48a8913114e0c6c1dc8cad121a32ec469879f226203d40b692550c3656bc47885090aea5dac28587930f2e19ac1bb9723164e2cac58a830b2c6a51e40135255aa36447c5a2513195024dd4535490d8ef214fc486910f8772467489896f724aa1704bb48a70995b14fc3bc8913114e32b4b938cbb956614cc52b80f502da447cb174ab38a7e598c5598cad86f614fc3bc8913114e443a559c2750a661e8c65d933b0a6614fc5598cad2cc6186c99d85330a7e1de418d879f1226229c478934326eb1b8cb7653438aea142c3c98b150cde444ebb48b26995b14fc88985752cc60bf43bc8913122e229c3e887930cd617142f584d909ba2e0c38a8cac95670bf413a87a30a7e0ee45598a9f2c8e2b0437682ad03ee171489891e7122a18949178abb0cde59a2889c27526760bf45909473153d14ce29f83b90ef20c6c29991132ea2244c42088a7268629d4b938aa706f6565c1b687970cd6088c2b8977116c14d0e3bc853f22265bccba851138a7e1784bb085332e2614fc3bc89131222229c455884f2686444a299d75d0a7e0ee43bc831b0f3e4dd45af8b170c361b8cbb7975114ea245448988d31082229c47895af16c25db43bc837b2b2e0dbc3cb866b0a665dc69d28b34aedf5d7458b853f0bc2) (ReplayFast.packedGroup 6 0x1f6607487d8a45309f4b7a5217862a23ba90ac5df0999478e88893c9248146c622a804500a203c49075155864e0eaa8a5d195080a5212896c46709e2128a889c42d0f19443e13f91e29a8748a4aa64d3d88c61aea69bc7672e59340e3d296f09a031bbcb394ced8f46455265bc6e92dc520e63d188388cab1dec32a4c698dd65b5262bc6e527412ace0f69568955f0134a2445f1871217c2552c66b0cde19845c84a3581061a8a486c6e5274207f491c474b8f0e5b1a3a2d4dd0c8d19ee27884cc8be3097c1a545098f763d0220ac3ad14a50dbe09a8a3485e70f641a64213826a3d02013c5db2625007e3a2867b05e615d400f857f0426142c2868509004e1de418d87bf169e2cd4551841506f61e5c47d89050b6620f43e88b1509ba1b7c2f585f1195a16e45a5893f076606b41b747458cf60bcc2ba801f0afe084c285850d0a12009c3bc87bf169e2cd420a85b3162a137436f89d1195a2d145a585db0eda452c19087870e1626d44dc97352616216c287c42d2571105698987bb076e434a162c3cf2e29084e01387bf004e007c109867b05e615fc16287450a1e10523a2c77906361e7c551837b0f2e23f44778cd307b21d2a287c74b0f761d12162c2130cf60bcc00f857f058a143c013879f0e8a16e43dd92bc8e8b170c69e450f8cf60bcc20ac77906361e7c62b42c58426007c33d857f05e6009c3bc831b0f3e2d3c20a8b450eda143c30e86b51a6e2d2c3c38745120623f445588890a520ffc9838a3d058a16e43dd858f2e2a2cd2162c787127e4c2c1d983dd07be0b1453847458c3a2d2c3c3870b0ef21e5c3c983770cd6519c3318745069651e41e7874b876e34023a2c191031604ac6348c450276068460e450f882a2d143b688f111de1f7c28788bb11fa221c35e86ef0f2e1e4c2958b1506ee19ac339812309ba0d2c5a585eb042208343c386630b724c2c11946a78ce619bc557467b8f82009a109c0270aea340a013c0cd003e084c33d80270e2e007c066877906361e7c3a2856f121a15fc50a8a11165e1d2c5c48ab30c3a2e443488d430d4e2b1c1bd879719a623f41f183e5111233b465b8c690a5614a41d6824f0296110ca9046a78c3a2e4434887050d6a1a9c3748b2f0eda4d646768aa50c8a190c529947907fe0c142948cb70e7a223414984d92a4d2ace01380cd0ef21e7c2b7831b0cf62cbc3a58b890dd223bcb5788fd0eda2aca486c7c3004d1d160668b548cf7009c3a2890d0b5219ec2d9910e8cf7033433d8b68a21f007c2f0857f0ef20c6c3cf8d3718af23bc4498c218b864d82486c0cd003e2d523a2c5750b531f0c9a6450f8aea23bc28745418b7652ea013c0270f89103e027804b0a81009e00f80cd004e084e2858b54804f009c0ee890d0b62007c066877916aa15bc5ca932d1712084c69b85a92b3604d461042138ade03343bc831b0f3e23c447787df242a214447e88870246581c294837b07fe2b1c9838a53033209bc0b683b70739009e486801f166211ac2d880cd0ef20c6c3cf8b951426285c5aa850b0ade0edc09a8415146a3c9c79f8b89158e0f64307939c803f009c3df8745004e17643c4930b003e1de43e082f30aea084c20784dd0dbe32b4bb4877906362aec544837b076a1e5c47e88fb120a213c41e87d1118a0dbc0dc85ea881f1d1401385d90a2a531453592d72225084e3bc8a8d15820dec3cb88fd109e4ed200fc0270f7e009c3a285d90f124c2c00f85150f461de43e082f32e6a531410986230eda1dac88783230642015c2078c57225a4b5c36f84dd236224fcb0183d926f146c637e8a4d13ee0bbc8d8871f02da238c42788c4a25b015c1908323140244b262bca8d128e1b7c26e9603195a2a22207cb2b134629ac96b9603164d084e3a280270bb21454a6285750ef2084c1da840f18ae2e0c5238f1b2925315e2ba89d125325da45c5440f96562c842058a372c820bbc37e9495294d007e3a280270bb21e2498585150ef21f043df82f30aea5cd4a62801f0426447c0b688c510a2229c90e879708165c8ca4986731705102e595867d1641084e5468a8113a229aa013d23f0f860bcc2ba8027042603343bc8ac714a60dec1db92f928f9084e2ba923f0e8a0c2cb268213019a1de418d8ac706f60edc3cb840f11f9084e0668a16804f48fc97f87c305e648fc374876d2d86188c2ba87450a2a1e8c066877906360e3c50b83b725ee009c529826f0e0e11c42eb911f2e7a1b64b9a816d02ea315c1ce80330856214414384cd242e13041bb94ce804f1ba43b696c30616591498393590426102c34b96b9004d4bde50b92f104f605b40bc817514a632fc137866b073a4bdc90e52ffa47e1f0c97f440f909e103a97fc2f30e8a03343bc92ff17124a649a152ff819a4bfc59753758d22191a94cc66f253251a490e45cf8b9e14542389123295a180c97151458f8e4512981c085260548fe91f87c4a6875da45c8532d93a22cba97fd73b0e8948fe9bb8744a39b082ca104cad8df219cc65651318df21c6a3a2c90d0f7e44c4179890d0e8a2d8c4e491cd16be48fc53a92d716c256f438586230f121e842ee93a508625c3ca5b86930cd200cc01581e903de1d4c8af890b92161b0c32552d78ef219ccba992b5a56a487291fd16f121947362ba890d0e8a1de433e86dd13a2529c58b890311fa48bc45a884f0c66)) (q (ReplayFast.packedGroup 6 0x1df42e693971226222c94695a716ed1ace2e788f91615173e3558a8f0d662d442e6877d272e173c35d8b651226222c2d9825309e211ac37587532242128c5bb83ff25191aee3558a8f0d662d442e6877d272e2444455939a8d671aac54786b316ca172c0b886bb272e1d0c428d6d927211aee48888ab26d91aceb9d85cf965a1d4c4f5861b058a1aac54787030dc659645b2925916ee10142e7891311164a345a8938b223d173e9c991b90b9a17145c68b510b9e2dda296c50d080a14b2355c6ab16161accb9f8b648d671acc12986ab16160b145048a0d077e1aecb40816d073a0c6c57746bb84a61acc27889eb0e9e1d44a278a510dca119c37586ab16161d34429922f0d7619ac31883ff25211aee8fe891910a221041df86bb23722e32359c6b30b9617342e28b6516a24ddc5bb46b393d60b1459686b30d562c2c1298a0b140e1c5c3468b6524ea2e3457786ff0ef61ec4488884f06364d9c1ce850b02da447c5a8527593d62cb435986ab16161e6c129861b0e9a49d491791950cd64e9435d8aef16a24de441f527593d61aac585861b0f362bbcbb4877f06362d4428587e08d774e949188aef16a2087c99946b38d560efc58546ab858a094c4f586ab0d665acc5b246b3965a282c50387170b961a36231850d0dc610143cd861b25fe441c95788af115a48bc43c86bb1116465424284810dfe14b4125844701c6053c34646ab84fe094c17fc7510e9e207a162c2690d661ae41628b650a1a0bfc528826f04d62c2c547932526b60ecc0b68aef0b96165c3bf937085ff094c93a8a8f05fe1bb41628b650d5609a44f582ad056207dc05792c323922cb2961c405290a4eca93ac271161657140b682530dda0b145b2850d0d721acc134879b13d61d443a78595115e49d440f8b2c858b0b14585875504d24b3a162c25304d209c4547826f14a21d4437696f484a7094c9618b65058a50b45bb42c58b8a0b12129c25316ee2824506932f17260b144f5938116162bbc9cf8915122e48bc3e8931d22062cb298ec4dd26394e061298b77058a2e4c37d89eb27022cb426e83bf0f5e245448b922f0fa24c768ca85eb263a4e862b68b50a7034cbc1628b930df61d4c9c092f0a71705b4476538182da4e82997d2c316c9094e961942d16c908d612a87550e9e0d2c12982a503d24cec14f916104694b0e16292c32e514c76335866d274a2e32961c9eb058a5cfc3a8874d17262bbc585850d0df61dfc9b28a8f07864c7459685cb227e2454489882911a62254acc8b8d0e1a4dcc8da8b5114a204d446692c30a854c769b29747151d4bf637d87aea57f142c2b692be91f31d4c97e42c5858a23e45cb52bf8f3e0c6c09a8783265d23e63a988f916ca16cc01348f98a1a1d443a7871108ce1f045bb85bf257e2a3c9c5936514a22c2c13788f8a57f1d343e08b770b7e143498e9319079a4afa98ec7c116ee16fc28687bb0bba2d442b6873f16164d2c0b68591115a22549908aee8e7f14342df873e91f323e457752bf96161cfe98e8aee858b2e5c4f5874d165a1cfc54792bf08c60b145b252bf97261f041e792be8e7f2e4c5cb89eb0dba2cb43a6938116ca118c39f9657257f56f45bb8b5109ba4afa39fc3b3079a1cfc5855381965a27ac3a9874d2e2a11c42ed83cd0b5a53f45858aef02da07dc4629745270153f63a9874d2e2a009c2ed83d92dba16b2a74c50d2cfd52ee2ee930aa96f176cb8654b3a38e21344804ced8e1233b2a4ac7032e994b363a992cc8d47114412f86a2a9271c34a5b548f809e013432a547383060fa2a34c039007a14baa24c42b0ad150b63a99258a84317b42f5815101ce562a9ffc3cd2dcd4f861e691810d9a1ef29edd6e70f764ed63aa875302f60ea436b85aca4b3174492c52558e7a1b0c2664b838e1227c6182873c93df15342bf49eb8eda2e144f593db150127ae3b68b83170227ac5c4874d170a27bc15b93b50f7a27c49a692550aea17742bf8b4527fe4f8488896070cd60ddc33194212aa651e41a554219e4a0f0457053ff826a2b829f0c8fb11064d7c2ee8b4497071db45c289f1269a27ac5c487bf17064b5c57053b58eda27ac5c48b8513de1efc5c192550d9a1edc385871323022e0434c8a81160619cc1dd90dca4ab1db44f58b89170a27c49a6874d0b7e2d7cb8a89ef879a4ed24f5c76d27c22a045c2877313e24d343a685c5272e244c453921d0cd627ac5c1867317024e94386853d168927ae3b68b8513e24d343b985c527c22a049cb8913114e48742ba879704a2245c3e8891111561c0c4f589ef0e2e2b841bf91270bd60744223806f10c649545af850d24ee13a292ac01f160605ec92a53e18eda2e149edcae1003e4d94581534381de034a4f8c76d26861db45c2875513e24b7c9da49f18eda27c45af85cb170a1dcc5409747272e2c8448a891311a622545708a69168a4dcc5c087c32ea62e0a4f8c76d170a27b44f895a7276b2c0c00f8ae0a74f007c57953a1a74223b64768aeea74309c41378a8f267629429ced4a309a14de6285877d063623ba933c7530ba2499a9b0c77327c223728ced1a323394d661bb875525be1f045498b972c462bca9a1c7c117114cb6339866d17091a36a88868ca60f237426e9132a5ff441ca4593b2a5f31c4426652f7889e10ca95ec30b2e654a66054963ca47f045c91cc0a30301) (q (ReplayFast.packedGroup 6 0x18cc38e871b254a09243ec45a98d5602642d48b6913d60bfc5ca86dd046a094c3a987990ef2007c4e8949d0f262c3c59783ff120623ec2da84ef28ee48bc44184ad0d8a18cc534935b03ee2d540c485d32eb20d2c9ac8b908f33026457946ab813216a45b48a11142a0bfc5ca823504a627ac195934d021a139490e877915e5139628685bf0dba240c47e8905245e22d445588890fa218c4319858f0b2214ac2f585ed08061ac408284e5039e1c740938247261116a617f87c524ce27ac04c823504a61d4c59786070d550bfe17f809904a627ac11a8b2f0b52181e8ca922f120615d490e874124fd0bfe27882fe873307ac14342ff8732181c1ff82ff0dae2462303c4f104a61f0c086934d073208d404c89eb2852294cb3a88cb245e223c481860724390e6604c8b6904a61e642dc83990b7e4d323ccc7c30132284450a8a170dd60bfc36b84f1253e143411a825313d61db49a6810d0f32163c9b686a902e22c3c142827f05061aeca4d88f88f33143436b832b115a471c44588a7116e14ac294921d0f32048c1ff84030ef20ddca1084a7069608f4062940092331bac948440b8dae128a11ac25301322524086934d0eda1d344f589192946106c33e8b950cd619bc5c8823508162da24dbd3a7161d102e1298099021a4d3438289eb0e9a4e945aa8777081627d4597440b88e21bac2789290846b1d3491887050132094c4f5850d274a2d542dd93df136e224c441840b111223ec37584f10a56581c39e812306ee08d24fac5c325a927362d891f2936f15bc3bb92d49293094c4f5867d01321f0c5ca49198cde19f45ca8b910e0a2a92205c25308162bd400f8ace8817246458b8099165e094c4f5876d0eaa1efc9b283cd1656102c53583a525ce24fc36e86fd02da28dc2dc936d05de557a48cc09927b62cba290c7530e9a1774a49409984a6026429087530b8a1aae92c934c87270e4c58345218132172c29080990b72094c4f587530e9a2b6453a85cd0f562cd448a949311a656bc5b0452184a64d94288cafd019a2b62232c66f2931100638384cc87331db41cc4297853a038414b4393819a2b9a178d1c725b1078e57580cd161104362ba934c8133094c1c986ab0a1a0bc4129877313d611944c9898f1612237436e86fb0cfa24642909361122a244c4888579245e22d445388ab28d618cc9b6858f080209240f18099021a4512232c2530ee627d4355850d04a614449a687730f3627ac30d832b122a244c488922f11a622d44458895114e23c4455968b26da441c2c78099021a1aa4358846526ca26dc33e891926c21c6c38e86330aee03a4273824d03c6220440887cb03fe0bbc4a449b784a627ac5468aeb14d256bc5a786b317151aae17882530a224d344f586ab139a27e49b289b693f327ac1298511269a0bc435589cd0ee627d646e87ad078e4d9454649cd96122bf446e867d123214849b08915122615bc3a4922f11162beca48949f15e926de1298511269a27ac4fa891505e2094c288934d13d61c0c45a922f139a1b7433e93612ce21c74177863306ee0bb44db81f72c7657124fac913114e24549178a8d14ea19f4b38911114d6527c53849cd9612280450195a716c526de5208a37145e527cae7484988561332359c5d325990bc612980cd0a224d344f582f10cfa2122178c3bf05e2094c0668511269a1dcc4f5832b136e245491788490dba518cadb94590c66091c07486b32d3926de1298511269a2374424c7c315d51ace0a881d323b60e12355c253072714442d442f184a614449a687c313d6094c178857912320e4c12942f193d6094c1df80cd05e2518c57542f184a60cac4f583bf05e20e4e0668aea85e303343b988dd0dba1becbb595b728b224541c9824d22b203a44e682f1109220c417a45118a221aac9b282530ee615d44f5832b136e1eb448989171116225445387d128d248743cb866b0d0619bc3429421009627e49af86b2936f0f1c52f49198ee623749e494a68e9f43640d78e568a23094c3b98575273e244c453879706fe27ac90e86850cde1a0ca5389170fa2222c2f585ed28d2039c28889f900de218cb9184e88a23094c2ba877313d64e7c48988a7294e487433589170fa217ac2f680e711161e5c1bf86850d06245491783c51a560caca3486b30fae484c3f98405292214bc28881268d674e944db46ab84a61dcc4f586ab273e0f140668913114e34ac90e8afb0cd619bcb2846ab93d6094c3558913114e1dcc90e866f0aea529c359870d0e0e2e2a359c25313d61aac48988a70ee64874342866f0d0615d43cb89170fa20cac35989f913ea5082359c74d04a61aac4898773114e4874335853d274a2b5a355c2530ee61eb41df8aca8d1b17149c945cf8ada4efa280c18d09450e6623387070a021bac26685b5294651da162c3bf0731094e1628b970f7e094a162c6ab151e0f1c12989eb0e2e281c50582c50d662d942e5868d165a173c58586ab151e1e9c5048a0d0eda1d443a78707103e46d4142828314a21aec47c84f108ce1c1c37589eb0eda1d443a783ff2946134432c873d0cd64e4c924967491f313c423387070dd61d543a98c69094606540c696490b6a13442ef855908564f2a35dc4f108ce1c1c92884cd2c92528c63446b38b9e2c2c3598b510bae4ed2359c9eb0d662cb420285cf16161aac5478a09141a) (ReplayFast.packedGroup 6 0x27fc0c4834f043628b41478c768f931d9c36883a915c6324435f82892aa20ac44ff87670da20ea457187510f92062498a49ff831255224fed4210c4a27fc4fe938b160d526e607835f19255086a10838f0c4a18a415b823b04460f4c64a54218c4a2e42571d46907b22b8ca4f9421076a526c64a5421a8421b1c1f186d128d20f6417186230c4a2a2c54194a78cde2a42a4fd4210ece1b441ec91190c4618945828b070cde2c32a4dc62529362b8c1118b9095c75084311862515c62ba43378af0a93b0ed4a4e549ba8421b1c1f186d128d20f6417186230c4a2a2c541866f29355276583822314cd50863b386d107b2446436383e328d20b8ca108ca519f2331468782bb14ce29841c8836718a24aac614549b971e2bc41118a90a933037c9134d359a6a3472a42d48518c94f569ea8449088e349a9ead3d51a89524631186272a1934d669a864f1935521662a864f18e951ae22184491a2951a6312862929bd518e31286270bae10caa2cc293052a31ea4c0c98113fe088c4a8544f8c5e321aa16d38118e92fae5f58cb8a7171b443b3938aa84318943148265046e1b1c36886230d320f8c3e183d905c64b34311862517122e445798b9713f22a4aa00cc572e8a51f29fcc26313e94f86311862926654f7e62c828f18b9464636886bf23211f2636386cf0ece1afc54e896d0f9228b29eecbaf19ca11fc674494d8c46189ca8984170b6a4c92345c94d12a21a2a49dcba318b20a446294937927624dc34553db857a31529e5cc03178e06a461553bf88ba27d29dac25511b14eae124824d18f54e9e12680e505f54e6e648864f19994e4e31286270aa210ca9c8cc770c5e325a9c5c68b07514e06a918c52a6ff551462e53798ece151c36886230d7e18a43a8834d28ce25248d380bb05612af6311862515794dc63b38751069d4d9e01d93598492489a534c6cf0d7e29a28f4c6290c4e47a29a6c339190d2af655a866d15792fae5f5852719654d1e0fe8c8ca67f064c25151e9a9ee47a2999c25b042d4cbe63a956718b149161588216867b0c5c13781fd24c2491419e5327991218bc68b53258d9e188c35f862708a64c7625484169a87318c5d98c3d01be052c6a152e9a8ce02ec8d34c83990634943178d10a5b3045cabb500f866e0ce480752d5862a0db2967c45b13e92b165628ab50cde2af2908c0992e2e4dfa8d4c459242119568f591a90ca94b369a68b769ed31af47b452c388ae007295cc7730b7a043417894c0a56b04343cb52af8b7e164a952c7890a2a4922610c47118414a7e388846709ad4786383805700a2119c8f0529180e601dc2c452878e161e1cb4b5275889e11642665267808656b2924c05300ae15a291bc75d2bf548c62f18fcaa427564405340b580ae02d28fdc46709260fcc26840fd81ee03f4a1a51f381de476eb0583e894bb0f141e38a5ca3730edc99f514582b64eaa89dc46709de13421abc20906ad14fe380853ea24313cc30b4e5f84c20c4271bc3b72665372e06992ad268d34ae0d18e4c98431c4426b4b7988ce5a62474d1b9235223a25b9c44d08652d4e3c4930a8b5b1e8cb5285ac8a3b02643d185150bb21e24b53971a881f146c28e86c3081d2a9628688f094d302f425549f58c4a188c34f49eba3b6074a29fc3b50a7e088c91b82c28f9709d43e5494984be085a482c32505060eaa460ce5f0352372a444c2911dbd209e71e8fbb03523c423ecce3703523c02179c09905e51f2e38991fa8edb027401a474ba5d2164a351c21f2d76209a33dc10d16f215b45a945478132010c02083508a43026418f9717298513962a3857e86af08341ab440f88ee11ac89d4357a2ea0bfe33486a30cc5094e2f390ca813319ec12982ff0ade142c3bb809913d60cac1ab879311f6220c20785c9264e25d43e087bf269a1394575435793d6094c33e867b05fe15bc29887770c3602643b685c90f7e14843a5841b264e04d447c889329561f041e695ef06ae15fc99a8f248e97094c4f5867d15d519ee33d825305fe15bc2858777013227ac3a697150f7e0f341ec88f90cfa1b74a53890311fa48bc444863316e614aa33dc25305fe15bc3bb809913d619ec44188fb294e1efc5b1467b85fe094c04c87c1269a142c6108ad88c0f385c0e08ed28af31fd43e5805d024d1486335867d0e96587a232c4670cf50bfe17f80990bba1c4412987d9003e0e3c2bc810d269a230415b89eb0f7e23e429086dd0cfa1bf448c8ae7195a181c23284d9159e106c94347d985fe02643a689050fb22b2a482c253013225244fa890493f31de433792b52b5d27d617f809913a30f34ade494984a615e49a682ff118202643a692d70fb20bfc46082b70132148458349198eea1de457342ff9182026412989eb27ba1e6417f8b4f0f821b7433e86fd079a4d3490e92e7120628f445a974a8f331e6456b49058f7e23e6575801f1611230604c82530e9a23049b288f929762b5a47cc01f29762bea460ca5f14e2007c53287d98bba4f823ccc01f15f51aae12382f5105e20443ed8683800e07fa328c1e127f24f1a318c4030d0618c22d4d653094d15e63e0809885ff1efc04c42358e0a4ae204cc09904a616a42b78b550af215dc2b586ab0bc227ac17f8b950dba284450a82350ea61d342e994ad0abe2e4420d87750df2194446788d111a6230447289032ce2)))) (q (q (ReplayFast.packedGroup 6 0x1afcb1884a3031a064c61e8c63020a2602435c5f9101e51a464b8b050fe601445c38c8110d6318c0a58b0d007e026c8d3810119ca2f8e19d8126961b51a464b85f9101e2c145c38b0d19012e1e02882610bf2486c311862900862dc410b93c506560a245d9940d2a4a050c61e92d9182921ae2fc880f28d2325c640886b161b2ecc4ffcce5052a5572435c9ff10d63392582cd130c4618a407480dd01c6039c6598bd51766318c9e289ff19ca3204435c2892ab91ff621a8be28bf351a401c8c97009a2e1c60a8143161a324c3eb85f9160a344a2fccc97170e30540a18b0d0072013464987d710d617e45d980e101be1ff2435c86b08b2113422d8d151a22346c29c864f08452c1607480e70ffb32cc3afc3e118c517e601f8c97170e30540a18b0d007201343fe8c930fae048c3ac87650ece1d7c31287510bf23454a8f92731a2250641b38cfb07aa32cc07280db18c62f54028809b030a550a2fccc97170e30540a18b0d007201343fe8c930fae05a46078531160a34642fc8580981f040c0a1813706ce33ec1ea8c0f1965324e60a843517c6324c68d843d1a2212d425c8d1903862f52649c265259d2f8e311862517c52e1e5c38cfb19260f546594c93970e33ec6498c0f81ca303a649cc9704822e1c67d8c97009a00e4311862519261f5c21a8aa92b46346a649c14b181f0f5c6314be3ab4655025c3cc97170e325c41683e3196609045f18d1301d20be4604c6230c4a1c5c38c86991a352f8e64b83e31966090402680390c4a451c68d8aa918121f5c0728be29813052c5f1c3e518c52e1e15d83e319652d9e22884cc961b09041228cb3157a346a582c5310c4a189c29b853b1a2a4bdc6884ae3809a09143eb4abd8c461894aad4aa9886a51ac21e8a8ba7263442541c7670ea20d3ca124a33886a4fe4aa049ff8d9e1afc99f94129303052c093496781b203945e749378c4a188c34c8b93171a294499693468ce319bc3368b928a8f19c40d081a31789055e0ab8af31302151c1d986d10d7e0edc1e08a6712ce24dc17e82ac926f055c2a3898115e60edc54e893706f62c324c0c15707661b443b3911892db014402a82ea92cf1b1c368862522865094171454792da1894314823b02ae2bcc4b3835b06ba302402989810a8e2a2a4c0caf30782055a4b3c9ff0da2055c1d991810c4a18a44b6823b15c62bcc648949d12ce50849f0496792da188c31286d102ae0ecc8c08af30c5208ec5718c91293a2a0c5458981294e259a4c0c62512da18a411d8ae3192226049bc49ff95c61d9c3a8834c92db055c1d98ae30d8e1b443b386250ea225b41719143069925b60ab83b315c60bf44b649fd86ce303249bca330c462c145718629043624dc54e496d8d8e1b443b387511a6e0d349f082e292cf337c1ad8ca492a3188c31287c30d311f26abd8c5e82af055c57946b78c4a18a412a82368d17325462d4671980a06d45e44413808218a431380a3022200d21b2c6250c52096411b41578f9227f41b28ce115c6331c20981570ce2490c9c5467195c619c4663841312d24e2a338c767198e18943a8834d069e450c4ff415795c61d9c3a88671181e055ca0e834e82af055c563467182ae2b8c66387670c461894314875100960d7c0a38c93046e08ec16e9141228608f412c8bd319560d3467c80db12ce2ad455e86712535055e5718cc708261894314837902ae324c11b823b05ba45048a1808717a632ac63f956f2836303c0da8c3729f22ebc14880912941055e5718cc706f60cac311862906be303c3458139010e055c10c954a8d170cac5718cc70c4618943148627021e045caa58c372a32086467c808b0c9e339c219911f16ce05c4586441380a60154a4d436595c6188c4a88365004601cc926896d025a55ba1b2c95113fa1e043e486c70da21d9c31186bf0c4a18a4313868b2aa2538c54992df05fa0ab48a1951904320b940458087013600d41b28a9d0d6e53dc20946b795c61b3c3b286b7032a50742d58c0302e22aa235bc7650ece048409e911f08271adc55443658d7e1b44aa886230c4e031420983650c462e245878b87283a518a5c3cae30eca1d9c090813d223e2da40b88be3066e30d21b2c6230c52189c0b6818d245a53dc92e8b89165e0d945b4468b8da21d9c20a92df0d160ea220acb0f082a2b1a4a8c9fd0f922b8c3b38751069a25442a3c75115c61d9c1a692e927c22e1c312875115c61d9c1a691430a8e1b1c368938b28ce299c8d380d105c94bc66048c290c9e305a5c3c75115c61d9c1a692e927c218948a1834f0a8e1b1c368838f170e04448d380a305ca0f4ca394b8795c61d9c3a8834f283a2b8c31287510ece0d348a18c030c52188c9748217011625243b28171170e4bc45b44b8795c618943a88767069a450c1a785470c46007c5c3946395c6300c0b8801f16ce188c31384130eb21d943b3875123d216b4a318191290a2cbc0d0840518294ba657186d10d7e508497482b0980730c4601835f18694ba63b385470ea24ba2a10c2fd1525254631291430d8e1b44311862900ea01444a8821705fa0b9264ad50918a927fea0e949a93fb1f243128a8b0ece4b7c583801f171d24de0fe8c7c8f9350843128629056e08ec4fe8223192a0f745878c93191e1b443b383a90f9227fc5d38293126d27fe6498ae319221d9c31186290ea2) (q (ReplayFast.packedGroup 6 0x18a4313943718d605543c88ae3278a4f845d18289082e528c071847918ca013c4844ae38d8e1afc997873d1725080663a8aa918ce188c314862704ba2dc4a9a821706562f94a1b8c6b029e3024a9d80390512111c36886bf17460ac4071940d15c6080462a4c098d9e4b744ff4bf384ca45f255cc62515722ac25eac479082d2ece1208293057a52825ccc35f28852e1e05b8aa9016e03243638b738d9e23fc2684981831e06444c04b6b8c46189c20b8d2d08f212741ac8bb687b706ec1ed8bb0961b1b1c36784d08e73188c3128738960b10ec6574aa988a6544a39cc73924ad2a2e31186272bc1289669c8539184527fe3118627082d260636786230d7e189c98e48ff8c46528a440cd23110214d429b8c169103347c29d8c1e8edb014c08b876c908f1b3c36384d28fd3113c9c940b7816e2fcca0e87e890671d643b2805300ae15923afc75f16ed1fa660a8d17016e2fcc0c887e918c5206e028936a901f11645a647fd88b2161a3f4c0b717e606840d48c3d02122f523afc6230c4a2daa209c10f234d059639a86988213014420941078c4a189c5b940dd821a15ea05bc0b702ca332c091824d049232cc5418c80816f02dc6898165199605340838c150206211c09387f70212204c06e41098206012c68981651996053401c86250c4e1fc43fb87fb0fba10d4aa084391a2210cc298813706be0d9464b4107816e344c0b28ccb029a00e4029810702121fdc3af87e917aa01243eb880f1036320419c958f024e30f4080801103fe1db43fe8bb28edb18a4313803f0ed9206e05b8d130ebe041c0b287e917aa048c3b38751069e05940918a8319660124665814d0072188c31483552a32086c64b8d1b051220ca3f4c1090fee014c0b28ccb029a206c640804325b230f408287e9024d206e08487f7103632cc05b8d130ebe041c02981651996053401c83392b1e049c61e800500224b643eb803f101e2ecc14881fe9037014c0b28ccb029a048c5418c810672563c0938c3d02024b6403d81388ebf03a40738cb307ce318a084c0b71a26204c08480dd81d203745828cb317aa325c30cc25504030b4446c4109816e344c08381651996053401c86c70d7e1f74027804d0092344464b8bd50212022c227845111b2345468d82d10f2232cc39e87191725042601c80b71a26041c0b28ccb029a1f740248bd5009e34449c984c71a2a34642f1804d192e0594665814d17321864311810906aa320419c820112b6074c0ee8c628213048c3b386250ea2450c1a84107886a111421c8a8b1a2902de0b2875f020e30f405b8c63034e068c40d40b787ce32cc47f8c81020e30f408281651996053442381270ff2212c3fb88130212220405b828f19c902de3118625144a289c9e380b7192e0d9468d488191fe220205bc1651996053405b48ff820e30f408281651996053442381270ff2212c091862315060d546598c9722b20d6c1ef8cfa90d7024c07080b0908f05943f48cca820f041c4c08c62820f041c06f80d917662f5401f8051097a4b6468c81ad1829041e0b28ccb0212041c3f4c33719c904263118625047a09441268d1b19661ce422d869c820f0594665814d020e21ac67d81d302121f94417884707ba059409187670ea20d446408ccb029a32cc44087e91766063468b47e980720a44058940d123a00343f487d691031b4435f82ac908f059409186230c522a0c659884704360d5414488ff192e0bd415b82bd255a2f52423c1650ebf048c9b8410982ca332c0a688470fea0e1c093857502063454ac48c14820f05946658b990c32201c404883104023204084832b020d04260b28ccb02462a0c659824d029a00e431186292a32086c1aa8d1b0512325ca1182f51a220af425c8bd4820f059466581230c322e641008c81150632cc1268807108e20143f9814d0072049c1c38385000a040c08481070ef21f6c60a88ef0aee2aa4318c8fd0f2508064038847100a203c3f9814d0072092419c8127070e0e1400280110212041c3bc87db03fe08043ef86e5118618c20b2c75f02ca318c1ec8cfb10d706cc0d7881b9a3212f45ea4165930205923fec29519c917e616992ac82cb1ff463185f9243630f40b28bb310360f84659481b81c221aca9247fd987a052c40d4165987a1ff44408cb302ca206e67281050bf21fcc093832b06762dc4640416582ca1d7c07c803f0bf2203c0a781431a2a305422c915b1036325c12e8c8119ca0a3caae48818ebe00fc08285f90fe609844408127029e050c68a8c1508b2206a440c6290c464f14640833b19c91ff66318c3d0ffa068c5ea47fd98c630f43af84bd034e34623afc5f9101e00e4a348c97009a2c143af8cb3048227fc631814b161a0adc15e8bd52aaa22044ff9469192e1d7c6598241009a1ff401c8bb310d6350a440c75f196651a464b8039009a17e44078b05048227fc631814b1a261ff458682bd17aa0adc60487db11024ab4042808127d213ac68a85e10b112c366898c090ffa4a6a4ffc75f196617e44079469192e2c1490d89ff1766064c68b49ff90d6549461e8981830e345a435c6230c520a2414893ed19011d7e2fc880f28d2325c582921b10d62f543af8bb3012202c414493e113fe32023afc6290c464f146409469192e17e440787f319ca0cecaae82891302027461e8105024e052c3af49818d9e) (ReplayFast.packedGroup 6 0x4f5447f89ff08f2544c0078c47034256fc60f87e50fb65074aac400f816e24dca4893d5000220545dc800b06ee253447f89ff08f2080469380e70c4618a4045818b2ab21f5c90d80b90512085c64382952a89000600580b7126e524410080010bd2003c07283e31969003e1008001001602dc49b949127aa303447f81530c46189c27380390fae01bc90d885d082e02dc49b9491181a08042f48d1d08f212745db80b3001e15b420e44e7840200042f4800b016e24dca4893d5181a23fc0a983770c46189ca9d8417169225345db847900d701ac3eb4001816e188c3138bd5126e02dca4893d5001630340004359900e074c100400191fe08040a98377016e524402286230c4e544c20b8077093a54fc4a687d700de486c43184e71a3a2edcadf8c4101660d640008bd90a724b6460c494d807200ec01b8b73173923fea348ae2902b02dc49b86230c4e54ea005c0b7126e188c3138815001623fca9d8bc091ff02dc49b881500160804a4886230c4e105c24e8bb9176e2eb43c885e90b6a2dda40ac6d10c461afc3128629047a2054128824b048a31f4648916d042d205611e86250c52337c12182371949002e5a08201157202dc49b949127aa002c10080df006e02dc31194a3102a3492005c0b7126e52440058b410402037c01b8ab927aa23fc40a8ccc80172d0410080df006e2ae405b89370c46189c005894d17f2105ca5184791a3e508c3f28b8696932fd40c58c40929b1e445bb80b70c46189c2da841680172d0410080af157202dc49b949127aa23fc0058791129a2dda005c00b1a3d2d061008ab9016e24dca4893d50c4654cc5b6952b1682335400594a31a3d002e128820101be00dc05b804f28461f9401b87d70fe6188c31486272a26105c0458479016624240058289024e085c9a64b41840202dc49b94912a66037c01b8759157201143b286250bd2333c3c882511812303468e94230fca15b45b5951317b201dc04592d91682159469a8b48981b23fc05b4c09840202dc49b949101be55d460488ff1a39302604980370c46189ca1187e5182d2db610080df006e2ae405b89372922188c3138417294611e40c59575012602cc3f28b6d2846347c2f48d1c96db2db412895709807093c123824d191a54d466f4b8781660d640498bdb0212311a5b9cba52a6a2eb25b6c2510496333ca9a8c848827014c2094937816e188c31395e1126d2aa611f8c8e90db074c43682f4926f02dc5548936968f039406f8ba89687054c0a28c1e926f1b1c05b8b73016e08040e6804500a224dc8d3809b0146066a571c04f009a326249bc937016e544c04286c70da200a4a3483e307b20b8c0694a25944a34824ffc9ff016d2606a349234926f24dc4c04ab982a62abe0a88cd491b308f446c923493e3039cab649818c461b3c05b86c7273924de49b80b713fe1d9c3a886290c46544c04586cf25ba085c1a893252c9255bc4c08ab11a95260636386bf13e124de05b80512a26022c04288ff008a080436786230d7e18a43138109082e4b74a688ae3042e4e2c8c38b411302034c084918713fa1b1c35f82d30e7a2ac436792dd126e461c5b689fc93031afca6880d3130227f662881a11851260636386d105c618944c089fd18062e340d092f093fb188c3128ae515be0c1433849818eb21d942b28625157227f4557898115a61e449cd49fd8c4a007c4fe8b070f224f4a5a0c6250c5208da55fcd452afe34924fecc9113fa3322557cab913021e446668539181926060d08c1e840302dc1008981155e2afa49bc623126e2e12571c7670c4618a43a8834d042e022ca894abf8d8e1b44312862913fe544c04593252c920f9c1ef823705c52ae66238c510f2230d255bcb43168e19cc3378b40955f080405b949115c61b1c31186bf0c52064c0c8951301160f9c1f293710e7a0864ab78ab1198a2f0466f8cf9191a0a4c5578c00956318945588ab90ce219f455b498195c608045c380b713022f74a1b949117b62f0c5f086c70ece1afc3a883e707ca2f4c1a7873d17a20cdc55f498195522602571ca8b016d08065c380b70c46189c5e495e104012abe36887670d7e1d440fb833906a20abc5154201955231d41008c53049600ec02880450c4a18a46338447181250dc6358aaf18b22b8c0748c0f10224174602810f234e026c49d94df18aa4f1c1959186981f042461587e518da188c313953b082e2e8c23c80932b192abe63386230c4e2abc0718c0f17452abe1008c530c3231540f080f1181250dc635810918ea319c223824b0076014402286290c4e30545d1809b006a043c6028149155e0d9c1af8c5f07b2316a60acc55009a30ac63a8c67088e314c125803b0c46189c0498c150fae486c60bd173082d3056a1b8c6b02aa0f8c62d4c0998ea319c2238be5182a2e8c0718c09182e05340a78c5b236231aa60bc20118a6186462a81e1009a31d4125803b008a188c31387d72436305c6158bd52b7d305e30c8c5501e2014405192d9180a2abc1b385f918bd30266338c151746038c5f28c75088e0804629824b0076014402286c70da21afc997873d12760abc4968c0925b230140a186230c4e2f544844c09925a2e8c5f28c2b2a4a1f943ed814f181130563138623181f105c24e8c6c981350dc6354ae398b631d43c88ae2840331d41008c5b04a22aa463384470c46))) (q (ReplayFast.packedGroup 6 0x42438c8efe83a301246f6804d1de2253c6138c2505b2564a084c717009237b40268ef1129e309c61280f104aa0b4418881092b2645c40268ef1009237b407882d1184a309c4a781090cba029a084c717009a3bc40248ded05a20954078831102120f8c7864109854e35bc0248ded0512000c02d805f280a253c0038c27184a0a240e89593053e04220e8c289054a042678e8ee5066a07fa083d45727ee563a080c6e3290d004605b8011020230140c98c228203004405b8101031e06546364101802202dc0808185031a31b2080c011016e1d943b3812100ca04043b28767024200440c98107036a312a083c19300ca2f72031cd3900c62fea080c5471855019e635806317c9019601f86290c4e206a031c5270001004605b800107fe040407081090022316465e819117d500460e881092a3e041c08080d7016e035400083ff0c46189410081e100221adc1f08c05179231ac63a8c55290a31941b3853918be2cfc1699381255a54d40cb401183c2040406b80b7002218641f08bc8802307840e882010212547c08380b700c6019c032800107ae0f846358c55290a31941f6853908421354438801104510f5e0f080b707c230120f0c1d104020424a8f8107016e1adc0f083e718b618946358c75290a1e4457241e18d6e0f9c34541d183a20402084c1010212074607180b718ce03841f38cb482130f5c08080e101ae2f3c25c81d102ce116408481e087af0f9c0e843d580020ffc31793912a020d7c60341e18eb21d9425e85690b01074608080e101ae02dc5e48c59097a12e405b82010c32521463a8c6500a2301422c80d500020ffc3ac87650c46189463885690a762cfc4d69381241e096c54181632351042608080b702120744308860318d9074607180b70c26319a084c7590eca04242e985628213040405b810903a20f541eb81e1180a182c61143d798d6182c69c43d580020ffc36786bf0c1212aa0f0c0e101ae02dc00086230c4a18545e48c5918ca080430c8539290a2c442028b3e83a3042408080e3016e1b1c3678c671a5a17dc26641098202035c0718001020e30645ec8d27098e34c40dc8c410212149c5fa410182022ed40e88bbd173e02dc5d181e11742061c5dd41e1836a131c5cd41d1973e02dc5d18bbb030e0782080cb9f02022e7408181d103c20f540e18b9a87ab14ec00083ed016e2e8c0318067299a10740e2885d1762200416e8137174e0d7c1eb8bac83c306e45d041d182022e7c0e88b9b03c22edc0748ba90c322e9c5ce8103016e2e8c03283e115062eb4ab78b9883c32ef40e884bd173507465dd80b71746036c5d4818703a104060808bb701d22ea405b83e71745040605b8ba302022e6c06d8ba9030607461ed8ba082032e7c0848ba10372078205bc0df01b20404a9f8b9b016e07445cf41e1897a2ef20e8c4bd035a2ef205bc0df020202dca9f8201178203645cd8619174e12e45da864f03a2014496c81e083a300043118625008607444ef41e18202037c06c8b9b2a7e2e8425e81a7177907463178ba482cb2e840d28bb0820302dc07380d502ca27c4028809b0c3233a464d810103a2310427381a519f907463148623278a321400083ff0d9e1afca7c8bf52aba0a2428080c68203039c0b28629016e188c9e28c8513e2186464d81e100a200fc04d91a70202018c03280d5101a204c3fb84ed183250ec0e8835f19fa0f5466744ed99d200fc2098be317e9074603280d506ce50ea0b2c0d902ca13b405b86290c464f145e5803f0d8e1b3c26b81d129da03640b28bdb0002149c5e1819517b9074606c8bd7000202dc1008be10c5e1d643b28623178a1ce422c84f317b6159429c81d116711ce606c8bc5000202dc1008be10c5e188c312873917b6547c29c8b3f0c9e1adc5e6473981b22f14000862f016e019406a86230c4a1adc5e695950c9e21c44f1881d241e4fd45e844ed816e03640b287590eca041c22684b517ba13b42b186030e7650aa276c0d902ca11345ee939317b600042938195178505960b2818d097a1db461181ad1a8d059604d80b7040212f40b284ed0bf3069c62844ed8c5202dc31193c5013612f425c816501aa069c30c80010eb21b1c36887670c4a30c46178c3f2b2a0784273864f10e21ef41d58c39160e20740ab83bd2881139e16980d282cb02dc06a81651899080622d873882cb069406982d31a1502de0728b4712ce039c65a80b7035a12f466040b798161db425e8c33034e3302007c23d049e092c273400b8c4618940b24001816e50dc05b8a8b001600040078d45048a51a464e400f816e24dc31186272a76003a034c6230c5254bc9e29234801f00042768245001e002c05b8937292208042fc8c9b0bd201a22fcd4690015139e36886230d7e18a49228c7a80d301a4032823d0c4618a4a348be9174e48d45b8821706560a2427344ed801e00040348065047a002c05b89372922080431186292a6630044c08b71042e0cac14488151782139ea0695b086b303c42fc400f8002002ca9a89808003002c05b893729224f5410086230c4e00046938d4501ce003c1ac953b082e2ee40c58479188e56fc3f5886309da1c641f18cb886b300046068d1f001e080405b89372922349c0738d452ab22fe401c942306b1003e05b86232946002c1bb8815129a00045dc8201016e24dca488d2701ce) (q (ReplayFast.packedGroup 6 0x185408484ed85de15a2084c10900fe18543d38a090f8a1dcc23d868b11c111ee301877300fe280430a87030f36010c022871d0e3e19ac27686130c8e14044d186f108fe11ec4988cb12681180e03f8a010dc215a6b2689308a03140447d88870e3a1c7c33586730c2627dc4d1847f26ba1acc4da450180860114b6186490db65772084c07f140218540848041007e010c0ef893105de356c6ca833b0c150426020803f00860f8c1a589630212357c19a8d5c82130cec19c8da280ff1404084865b00f600fc03f8a090ad20a443e18589021a36aa2b4c5010ad201ec021807d071a0a947fc45018212196c0208043051e0a4c504860312c6026489585008c070cac30141098082010c084860b92c611f604c912b12ee26440668a088213185432d803f008a0f1c08481cd03ba275c34685c5122222ac63489a308fa2714b9e8977136a1dfc09a93a888fb596c3a0910a8213185432d8109075a26441e38703008200fc022819702da05ec4e285cb0f5e2444455859308c631a44d141098c2a196c1358569021227b4305847d13ed1a2e88294948cbb0c5c9f8447d94121dcc4b1870312ee0a941e183152bcd04262b489630c2a196c13587030f361b940fe92610212208c433911b08c200fc02180451fde361439d873108fa129c4d145698c2a196c13587030ad225dc8c689908cb700fc02188d71261185603089468c27010c02296868c171ba43054611813244aa305c043008a4dd22b4c0992475135618a84d4855f010401f81dd0b62067a0e8c6fb0e39018603081d1007e010c4d1893104ea1bcc17e82ae80c328242b4896303a2268c01f80450c1626443d2827f18d201f403f8977140256944f68a7300c1182e1c782f68a4b0cdc80041e18a4e438a0e8ca0903a21dcc23c879b00f6010401f804500fa25dc17b936512c60e34152860b03c2369c6ae8bab0a4a149c4ea460b80f601fc2c4971f23da16da0f0ca0905ee4d94152807d00f60e3402281e12126010402295fd08fe183c84c41e194120bdc9b282a500fa01ec1c689630c161814308847f0082184c29381e08c271824745461180820114744833b20fd182e504807b0082010c022807d00fe0bdc9b2838d054a180c73c8ffd0a4e11fc800900322ee3ffa301c07b007e010c03e838d054a360a2bcc2e723120b822b4c1d126ca14064c880cd12ed13b64f6867d1401139e025928a89ab186c478448985263fd220ec1bd036a3b5a1f0ce1b0372375a1edcf9306763ec21ebcf5127723b2a1bacfd52cee39ca0e8ca0903a20bde4bb801f13210b4e3ba8673243907460e883d100f6006c03e807f26ca0e348e881390f821624169818714120a940868f09211606ac7db42d380f601fc3e0858926ca01f403d838d00820114afe82a592ee258c1bd8a0883a3283c03d8041008601f403f897d26ca0e344b4837b03a226ec2c2856f20023a340f0c33b210507464be8a0f26ca25a41bd807d00f60e34020803f008a01fc0e895fd0912067a0e8d1d102f6272c0b68a0f26ca25f44b4837b03c20c543bc81d124c623f42fa92b483c301ec00d813883a301ec03f92df0eba1da42b186050b11042630d87d510424982030c043008a1bbc350864680bb101488d405b80aa014436b86cb05d501660268049129e3bc46f681d100b201746b781e100b61bac377917500c23b947a481ff1dfe0a444968927021218bc79d84911e5d07fe078972e80b707444a7805b0dd20a940ff8f3b009a3bc40f081d100b61ba48ba8ee500ba35bc23f8921133a0a443178eff0e5a3d220ffc04d1de207840e8805b0dd245d4772805d1ade253c22687330e560dd477f8f491e5e0a44317892680b701246f6894f03fe01746b7894f05a63d24084899f00b60bda169c2d303c201746b7805903a201246f6804d1de2096431b86391e5e3b9423f892105223bfc078831085ef01746b7894f133e11fc9fe8f2e85a7078402e8d6f009a3bc44a7917500c23b947a4810913ca267c317805b06ea3cba0f0c05d1ade07440268ef1129e1bcc37686f100c23d240f0844d00b63cec084899e83c3074437886f3009237b44a783751e5e07fc4a7804d1de2074437686f100c23d24379805d1ade042423f899e80c30964228865b0d3901760248ded00b2555202dc44d08963cec23f8f2e80b301246f6804d1de20b7479482d11dfe0adc02c805b00ba01840f091431dca0b4c1448f1d03be1aac19d8e650312063c17b42d3809a3bc40f091431dca01246f682d11dfe0b4c1478f1c85ef3af40d28ed685a70b4c0f080491bda013477882dd03a21af44a78929125a0bdc49c87bd0f1224bc8bd86731e910bde026804f0ca90b4e0268ef103c2450c77280491bda0b4477f82b703a21b0c001805b00be309c61287172b521baca098d6f05220bda0f0c04d1de201246f682d11dfe0744361894f184e309432d8f4903c256a437586e922ea504c7728d6f0522249c31782a59e5e08a6225837483c3253c0268ef10cb63d240248ded05ba24fc79482d11dfe078438c81ff89723cea0f0c973078a28120e8c0491bda074406780491bda07440798f3b01da35bc0788eff01060134778894f046608e4a3c81ef0cba196c77282af1e921cf41488109125907460248ded129e309c61281d10992029a004c0590012001c002800300b60cec2bc94028213) (ReplayFast.packedGroup 6 0x340401a49f79b7a36443278dc493bf1b844ef49f1806e00ec6c48d8b0a72359a242c037007a118c36f848493c70c9c49c488581ee0c4243bc1132c0920d618a934e8d1f1a3c44288348a5f00f401c810d0a5d121624288771116278a4f6c31f00f24a5a4f1c50d2d15277e01b803b16dd275e120835f08270cdca2140198032104a4eac0192351274e00c938a939f00648f4451d8032147205ac0190169272e00c912e938b00649be44c1803213024e1c0192d95270600c9354937f00648d749bb80325a024dac0191e6d26b600c95d493470064b01499f803232fa4cdc019224913f600c84fc93330064ae545a78032169a4c8c0192b01263600c940a8fdf00643f7427b803209ea42dc01910b505f600c817c9317006496349898032440a4c1c01929ed02ae00c80aa93030064a5e497d803251924bbc01927e525ce00c93ba92e300649384969803249ba4b3c0192509258e00c91ee92bb0064934494f803249b24a6c0192479251e00c92029287006488049078032241a4a0c019241924e600c91bc926f00648d649318032469a497c019229900d600c8034811b0064046423f851e08fa496c47f1ad9249e1499204924b565ca4088fa92431e84b9048e780321d8c193832504f24df2471c61b242d238600c845923fd236e2f092b891ab03c48f948718b864afa435c79d1549219e0278b0490bb0c7c90848238ed248da410c6fb23c51a7636a869c8ca31e94887433d875a0cf211fc23f0ca12076371914a9037172499048158dc64ac2406c0992291200608295608fff10dcaf247cb863e0bda0ffc2d103fd002614a80088f5f145cafb476f8bb630823b6c3cf0f950b4e1e782d28e93026498a473981321ffa399c09928cd0d4e04c8352869f02641a7472d81321dba02cc04b00b11cae2ec92a48d73026495946b787765992359c09920891aae3ba8cac8d531df4960469d8d8a4ada32ec78123ed164e04c95d68b23544c8af458d8f16524a29fc7732b650cc6594800085a709d44cc429b80320a8c9e2809d2c6206349aa429988fe14fa012c05100ae133c01285df08e213443838a0313b6015c02884cf004a177c14c942900ae014426780250bbe11c450b8f1f09a21bdc14d85b923d624544898895116a20a43bd89b9129624d41e391390dc20bbc2c888cc8533014402b8a17099e0a6c2dc91eb122e1f4414c89a68537009402b8051099e177c23884d10e1a27ea14cc4dd0cb9009601291231391009614c80252246285c0288057099e16e4011802105360604169807300a601dc2318589066226343b9810d2e163e2c0db8f3e8537014402b8a17099e16e4029869d09a20a6c23086d70d522444455859302da0e9c1ef858d24951aa68f5939f12e11a7638387c48b1b014402981a10953068c6f5433182e24e548f842d3930605c4b81939526921632012c299142e266c0288057004a1c5478f805b0dae0f74932429b8f165a5a012c019224626fc0118021004a250414d89cf0e1a5d5214dc77b2e8d0a6602b805108ce134438686cd0d1a3c7c8f09123142e1e6c26785b9053227044a18b8b0a1a0f1c30e877b11ce244c48888ab109e4db4480816d0536262a14cc4a9015e0a644fd91eb1226229c169833113851646327871c866347ac48888ab12261dec30e879b0a1a4db4b81816d132a0a6e96d83a885331e6c4df89d31282273c1e3861d0ef6143447389151226244441288ab109e16442c7890102da1ae4354898926b64b744ae892505de0a64478833105351a3635e86c309a11a2e0d781c11da1197602880531e7239440d485ee8cb735f47ec847f1fa918560a981510f2d184e0d781ab1bd9182e2779289099e5384a134603a20e522c8ca45a9822e52bc95645958996585a1a8c09906a1156e0ad8139027a156ca28458d877e1d043a493990f59089e149886a802f013400b822680d700dc0354569806e035c3e64541810a020c350453f81be56fa280c2bf057a4102276ce331c520aec725447d89ba150446a447b85fa4e341709185182111b600c87632406473a1a6c31506f64e1a17bc09906990abe06d80e11aad0a960a780e729c9042608692cd0ada2be203ec159245901ee13f82e280f30f6497940618032014c8a94043805a11b4a6895070955010670482c11f39006600c80990082010c89582f7141100fe36b84a6803300fc509806109da0062030c07d1401006e0d781c11d890066152807d140201844a3807b003600642ee89b502761eec4bb83c1026a3bdc1f18f0280330064030807901a6251c37e807b003604241d983cd12ee04e44c882af13ee1e1c1a483d9281d0abe3c095e8821301844a3893f14121f044fb897725ae275a03fc5130b2901f63df803f14250116138853e807f0104021847d12c6180c084807f1402185438187a70f36018403c8041007e010c03e8a090ee60114498831104d61b8463c8e771b021f147f7847b0666239447188e1055e23c446d9105138a163446e40459412180c03f8a010c2a1c0c01f8043008a15a428094f513da245437888b50c8e19ac38e87210dbe13642d489a28c0701fc50084ed8c2a0bb42764569878625da084c07f1402185403080790082010c022807d02120c441f1834b12c628243b9850113da1bc432395510cd609e44c883bd0cba0cd4ad94501ab4225da084c07f1402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4672075c0f901d524d6370893499c35d5c2834c5f80a213142638c5e99bb18dc37a4acd82962b3266ac0db1c29334635092870119332621c90ea8897015c225808c998706a475b4ca397c6450c1a94c499e8e06ac86d4c43a1ee17a487d4bc580aa2f12613c2910171306e0248de4979f0a445e74bff81b603846a74bf78f8a161c1ec95bc97eb17742c3400d852600325efc1b103523d225e2c85b006a07a41a94bbf836206a47324aff835235ba566c14f02863b4a52cc14502a6398a510c1a9035e3982425c1ab1bdd1fee0d481af1e5503ae1a380ea8fe303cc61e47638892553a364c1ab1b99000e90d800301611a5e2ac813e889f1ccc09c41598dd644b209bc159026e113c2f3869717ee062c0d38c42889f04dc0ac8cc90bc234cc5ff85e91a82113c5a6413782b233242f081370d9234cc2f495291a811b262f085e50bce54a4694413782b204dc66e85e719a104de09b86c9026e056469985e91a8235240918763069e1fc498f8c268fe333dc19b814b0daa1b0459c81ab035206843fc8d0d17be313c4258359031a330c1588bbf052628848ac413782b2052c66487a10f4a14c452c8d330bd235042a88c27020633dcab087f10ff606ac0d481371a1a2f7c1af83d305ba328a52cc5e50bce34a42a881ad183505660ac8c730f461e842e28a198b7e2da23fac15d0b0d1a5e2f38d2e82b305643d187a10bc22cf40ac8cd50bc2296450c86971a8211e46a481870322064c6278bff177e33ac08280e3012602cc3f287f52ac20f9466e4a599a921e8c36986c10b6e064c2534a1982ce571a364c7a30bc21e8459e46978f4617842db8d490bc634ea0acc3df0da61b2426980ef099a10a43b08757249233542f08a5902b2178c5668c490ac6059c04686970f421f1234bc0ef0f421d8c36a86c90d821e94186873d24ce2fd417183e50d2e0bdc15694cd082a338c36086d5055a1e843d28a1917892b363d187a10f4a2bfa0acca590da61b2426980ef099a10a43d086c10f4a17846868ce107ca33741f387c50e7a2b341ae835b184e328c0ac8bf499c334341db87a115e5296636986c9099a106c97185c51a1a0efc3d28b071a1a0f1c1e286d50d921e9432a83e7043e0b8c52c4c498aa2341403e8c49072233c257fc5bf15fd335666a83df19fd335669981c5037e306c03e8c42999f1b4c36484d2999b1e843d185de99971afc36784a699931b2436984cc86870d0c3b54cbf854658c265cccb9197e093c1209034997f32e4812824520b132e61218251049a40ba65ac33706763fea659c15126cd32c61688caf84aa08ca656d68d07221fe442b83ae99370a4c51d4c998ae2206a46dc50d11b5208e1938822992f3f3472481a91e492ae62868ab8992b1e2c2b249e386f6088c5db465187964b7c32894d913c5324e30e8673124932067598f51035237e263ccc79037606940db8dd698f30f5c0d181a11bc110761f0841d0342069c6f643e198f210741f04c799be23aac0e18f5a98c709041268ee698bf0ff442d4c4d8e2217744244c3f960a5bf261ec4530a0d30e607b8e5e986b24dc8d04c3384ea188c37886d888db1d9c2364c2fa6a61eaa614c77d0b821eb24eac05113a93096229942e984307ac10a4c178d921b4c26843fb8b6e147c1fd819507ee129a60ac02901a5304601c953c883b068c20e4c0f810e4faa606c02f00520a1a5f1c1f1046d2ed6097924b034206a47004a43a4e62ed42194a3f9ee639a419c8f60947328fc2de85c1147128fe52185bb147d2d6e3bf877b0efa2b4a022c2ef00892cf659b8be3167a17245ad4c0b8c7e520a604c4670e1a1342603c8b70bd92fe62df81712db24e225fac05504b20232114c2292e3a10625f4c71f2346467a27cc1ed04350e56137839489e713e4279808c97c7172cb8049eb9b5a1226244828f052a3682244c4891b190e1e4f5838697ab0c6cbb148c9a70e232488d4bd1852a2f3e3178a46979b0214045831097970a446d54b378b8a170c2df8b3692db1b1435e896c94ab0f141e38a549433286452dc3c107760f1c5664a1994ce0edc52a8a1903fa296a533ca67078a29625e2cf5f036e3b725e1d4dd043a0c041714bb78efe0db25dac03100660ca25d6cebd0352380a5d5c62f08864f425cfc2db09661b625cec70729cd2e6e804907d06723a425ccc321042d248628a8920970f0c6c71b8171067e20fa5b9c7012dfd2dbe18f95c500f2062c3a448a9915249e25b6ce99067240423cbc37b0ef21e5a5b5c50d08c610149d992ff1692232c2f1887b09012d26202927d27652d1e2a4857e9683118c95749ad8ba226b259fc089262d206636f84dd22610bd62e085bd1669099e13b8266844b16ac08a812c801b0aec06f824129420bd4006882f1032089259cc1032ac12ca61d494450ece0c9c4e24b1181ce1e5c3c9861525d52c1635886ad291104eeade813a939705ec4e54af980aa07a42d34ab9941e16f49684aa5831a448a545c25b05ed29ce13f83cb05cd1ec63bf8a0f116216f43cd850d0b1e1ac435a87b11427485c4884a0f8b7a245c45fd3ad117e2bba31ac61b06760cccb08863483af075c0b549f1813e031a4c2c2ef2c19255e3ce8d3c924700ec01b89f11b0a248c4c283ad12ad282624980bd1381281623483fc940300dc01e8dbb1b4e1e446dc49ff8dde1e9436c91a1050a) (ReplayFast.packedGroup 6 0x3e040dc90d89a1b38bc6ed81b71be9313e7208e931d0530ee62781a7036630ea627cd0d034a313a00dd7090036376c0d58e08911322246b54e93835a06c46f5474f8e9e3f8a700c1a703623802425c4bd0a8d19fe33f87fb109508b611682e29a2f013c749401d88aa007268acd171a290d76a2a81ef05690d6e1ae835b1ddd363e15e8d8e9b5b1c546d64633a8e218ca773d0f51b8611fc8714edd85b245aa58fd2cb25de45d4a3a4b1b96362c7a75bc3ff00020b7c16d848a83a3467c8d181d09d2f1af436282e29d1f3f9c7d787191fb53a267a58f5d0e323d52741ce571fc606a47a24e7fa8f208ec73cc32105ed354e74b8e8f066a39fa050c057014210b46a940fb81f6505273bc6fb16b6397ea2f871e9ae31b743708a469acb2e6410e4b259ae235940dc8d7e963f2c9458f4db788ba45e26c0c1dd0afd2f7e5ef9654973f2e7c0534bff9b0239e206ccbff01b1348e691962a98cb31946db4dfd879a4bca68ec001244e15a421b8d1c8b0305a42c045a18b4257c228fd5cd0a3d379e756819e87ef0fdc28f4d2983de08ca66ac4671e3d31966328e83066a39da2a3c5472795330e9ed8bc897ff03945ff47238e4633525dacbb51a52068c6614d299bfa06846f345018a023adc6fe81c11ef9140669485011bcd34a60dd81b51e450ca607b8d2883e307c419481f305c91ade28986b69c8f01dc03985869c2b13149094bb59da238540da8f548953397c5da84a9249514060db8e4689db14042768e8920d53b6e0d08f449bbf06ac0d78dde9db316cc94c49d78206275a76aced50382386272ccfa7036e3d2a6f7c47108ce16da5efcbdf1cb237ba761c09d018d00fe362803e9d5b166c2db4e999d1a06546654e9380963cd2748d0671f4a06b477a4e8d8d7e1b3c2514e8b8d7e1b3c2554b9997320d3a6e6cdcd1f8d2e665cc834a9d130b0481549318ece1d944984e8590b60d3a73ec7c10afd39e676c8fe703723d72569c7770ef21dd45694c659b6e0cec19b8fec98ab18946388c5b18ca301462a94850a760d7c5694c1b8096306a72cc1ad1cb1398e0458e629ce70c841a84e6f809e012c7674e6d810a02042c24e6b997231e43ed4d1b807a00dc68d4e63810e161272fcbb51d750a866c082a11a453506ae98d849a4735040d681a11ed9345668a8d231fda092c82c4d5b9ab63f6256fc08b28612b765728add0ce62b7a71bc6f129ad38a676a8fcf036e3d62280c50109d92c36a878b0c9c0f0aec15f8e0697c705448c1425584aa2f8a159c6bf0da20aca70ec6bf0da20ac26e6cfa50e323efa6e2c6c32645339635e97388c6323bc3184b1b8cfa19cc58d414399ca050a6dec93f0e265d926ddc1eb04350d1ead58347030136e649c84d09b6f3fbc82a83391d092ab638c90bc8a470aa429146a78e2e1a9c33e8aac9b5b0b9c36b84d09b57110c21e90de87b70f6c7358e6d066a39ba6d3cdab1b4e3a4c19c900a9b57369c19b83351cf932ee3708cba893f4cb424f8b809b4f3ffc745833b2101359e0158d669ac300e401e80371ac12fd622c8bf49af7095c5f14ceb99d635ea6d1c1ab0352391a60dc04f1835050e0a18e5b028e39b26cdcd9b034a068477b4d9b9ed606ac7564d99809e012c7984a4b8cfa292a6cac1b3035a3caa6c8c23d047232e26b4c14502a235a476d8f051e1e2f447804d5d9b22357268acd231a2936460a281511de61c647874d1b9a3636626c6c7170c4a1a649974ceb81ca33aa6bdcceb01d203846bd4d8983563a726c2c02d2c7d2b96336867d15c9360e0d58f4483e307c41944d819b0206840d38f489b033afc0d68f909aeb06e476842a18e320a8249dd42d1276291a5d4c00103be2ea46558cc517a231ea33fce1d0cfe3b625bfc46709a119fe0e08fd28ceb19fc343867516fd342e685824904a240826b6c35d06ce40c2640c35d06ce3e7a1ebcc8107ad32feb188cbf2609359e017818088171b142054d5d828a05447834931824224c2689c1b71e9d0a8668981a1034e3cea101c2a90542080c49c86d89ab73eb438c8fe49a23012c6884d57836237526a9c1f100691a2e6f3868b1e45353e0738447244d344e7c481ad1d6d15a601e80e70ad131e60258d128e47039439143d787ae31e46f881c11d55350e1ad8ec299ab33543914d419d5a069c77f4d3d834206ac0d68f829a6b3c340d38eae90db03944364ce582963392699cde70e3237ba66ac0e919a934a61318cd09a47093c123824d1a2e401a68dcdbb0e3236da065c049012200dc3ed80cb0fca0bbc0584d159a2e3452054c0a90069346627c821b0c521daa68bc23d29e232e268ac24904a23fda2b4c43f244d032e06585689a27013c0268eec9a2301340248dd89a17400c12590a29a0b341476d833b1e010f6e1ed833706723e52682c33706723b7267fce390356377267eccfd1ed607047564cfd837606d477b4cfb8bce17a483c4cf78d8a09f413a902699e309443b147ed9d7206ac7bf4143829a052c0a18ec68d031a24340867716fd032e3f680ca990331e464081af03563752530c3b714c133ae67580df01ce366a675cd7501c63ea206cc0d91c12035c6ba4ce79c2a1a2c7e54ce582a2051472e4a2180a203b40464723a7b24f5c71846c994421b246e340eb88a603aa06cc0df01b2354a390c45d0b0d1a9639186a50e41338e37d91e716b6)) (q (ReplayFast.packedGroup 6 0x10d60d581af1bd10e761e28aea86bb3f7c0d58f4083c307847534343a1a617947e74323833e50cc0ef42e594c2299a16bc15519e109a607c8ec2847f051c76942058aea15b453740a5814a1f120f8cbcd285d02964c580a483b709fc1e581da82130e6414381f305ed03d6229844d07f9029607a86eb03e25adca6894290a0a030c05281090dd65adc061942929a211ac25187a302ea06243838205060a33b46fd89831382115c2f891fb17320e2c51040a583e2141407a86eb2d6e030ca1494d1014a04264dd86eb2d6e11ac3d18204814b03d40f894291e1e105437596b701861414a68846b09461e8c0ba81890e0e207c102830519da37ec4c189c11816115c75b91fb07d20294ad191450c9a3d4c1df8109209a407c83b8f3f1d460d9c19d823e840b207c38386eb0946555404f82870d3a47ec47a916729461a441ae874d22c507c627880f48393081417b40f581ea066c0e48198813f1b6404f839883930724a0995530951072638384710dda241a07ac0f504d207c40e483d9136e3d4c162c3bf078a2b2a0e4c7070a0a168c0bc87a303920c1439886d906460e6417b41c98e0e14142d181750b4216e40bc816d0f460fa41e989b705ae1b14374872903922c7c263842d05ca08c44c141c9936e02643c6876b0392073e5838b8d003e2b9a0e4c7290dd214142dc83b31e8e245c401891511a60adc38b890f291e0324a0982dd039233ac1628cb918be41cc0e7803b083210d494d42d787661c1cb7a873d05b609f433584d11306106c21688de858b244c4458915245e1b6c37482c505ae4e145908b450aea59bc94642d7964e4ecc5c042c5965a4ecc5c241f184d214142dc8f0f01ea05d4798841503e20f8c1ec83770e0e05b416282d72dea1cf413e826513060d0c6d682e1083610b410f86551dd90d0ea0980cf27050b5ea798e972826033c12b9382858b3d241ce41f181ea09a4787841502ea3cc428287070b4616e43d182c5060a0fa41d981f10e525bd416d827d09a2243c4c1842d1dd907c68e183b30e0e14142d0816d0e7a1b14374872d08320b5c0f882dd098e19920f8c4d105ca07c432f876a85af3454383873d0dd214142dc8f0f082a3d1c48b8803122a234c15b87170f1a3bb45218d19121e523c0649413039233ac49190731ad2310c626929a858b3c3c20a8f4907a63d4a134c0f502ea09a427a84fb12ba05848be8389025909a607a84fb1d86257427a870708e21cd4a6783b309b205d40b687a31eba0c144db872f1dba2e7c13482d704fa169c4c185a1096a0ff497784190f1a0b1404c83430c890b162e28f47122e1f441ff95531dda0b1437f85c5278217ac4fb8c9b2c653d761e994ce81ff030407f40f59eba0ddc0b687a308e23c34ad482770b4e16e407a89b7936e2e5a07acf491e8e03d44898773114e4ad246fcf4711be244c5c696e516953d7618583e90f4611c4ad483d2858b3d1c48989111116213c162928d15f53d5657a8b2d019a2b3a7a9d0d3219a17a47e74f49877e0f1c532439d9e8e244c1ce88a715f62c2c3be93689e8f1eb49d6877d16a10e764898911114e213c1ce8f470e862a8c9b48ac29e8f0c5c1ce490f8e0e1344487841b0cd6195439e821f1e771b14172439da31e5a7c1ce4eed960e293455d8eed17193cde3b994610f2903d65858a8f01ea2bba79ad47f2a161cf23e7c6fb0f9e165a798c085011204b44ae4f2faaa602a40cc4ced84fa33b275bc70708e21e8c27886eb09465adc75b91fa9e3f42dc7e185e521753c3e85b8fc30bd242ca282c5051e1e17942f390ee8a0b3f747f185e31fb113fe28284ff01192eae1258baa9b7f17a46df4f0fa1ea17a487c4f0d8f46475a783ce1b03823b5a76ec7251db93c1637691be9b1f179c86c42358f1608d26a8cd8f05760afc6a84d8f9b1e35526f9cf0505760afc6f94f059bf20af47b24f0186720a4450f4eef8dde57aa776c5c5077e3bb261fc5bd187d3bb6a3e911d275930fe2868c3e9dbb1cbc36c40a99ace361408b80a89d5f3abc6fb81a91e993aee22e84590e7938a675d8e289d9f3b3c0d581a91c953b3e79381af1bd53aee75d81ab03423e0275dcebb034a3c9a232c46528263682732cf3b0356433a6c4cd891cc9368638384d681bf039406f8da09b3f367c7d680e11af9367e07280df1b3d14465b2851116d13ad60b196ee9a4b000422184371a493a4e3b9958706f64cf2744cc23189606846364e7f80a2015c2674e139cae068c7c7432386420c8c14389c49c1b1c1c92a4dfb8dd65bea6f2c5ed0fa2283a4fec9fd18e92de6233959116f135d621580349aaf1c4c13f825505d534360de8e0e99fb33f46864c73927259b2630c17115712eb688f85b6884321a4210441d883a384c76781b51ea5107620e8dfb03523ad220ec1a3034237921f0c41d07c22eb40d68d569877119c97c4c2d987631cc61681bf18c12ffe1508d2317fe3a2474787191ae9239e3b388e6808702f4021463b8c7638324ccc5b1133136ae98d8e7e984f0384613441d82da10725eac3b717a92a96552911e930b1b844c240a5814a3b72586cb0d108d31362238daa94b311bc626472b82962962155c453055511a6234973688cb1c1c232451d8e5614723d7c46f0f5d3a0e37194e89c831bf49a2406b81be01aa4e1c78b138526663d18998931b1b5c4c64ddb9e4e) (q (ReplayFast.packedGroup 6 0x1fd27a3c43f24093c7e3d191569d8b131c2b2421999ca077c6e2882b0431396624d8cdc9b37366c72c8ec48feb3aec3fa4eaf9ee206847844ddd9d5e377470581b51d8d37760d181a11bb9344e2588edc9247248c78f8d131d913cc67d9835f1f411f663ec8fb08ff7393c3fd8fd29e5f0224045838c9e3f06ac0d28eb0955b2ab48324d1f8f760fa221bc4370882347a664ce3d1e2206d47ba444d9eaa2cba188c447088a332211fc44d062208fc7db45678e6a12d42b34f1595be57b24dec1df137a0ac2785cc2123360872556caad21653b5661994dc9d9f0b6c2ca42bf857e3b3a574c77915d1330e6618c589adb09441258ff886b735b41ad8f0a95d31dd457442bf85760afa755d03720b60af471e4acda1623b54755472b8e562b32743c3270241396e01a89692891081e75490fb0a4e43920fccd01006a081c0fc4d9f8bc63eaa566cacd1b3e052472d4a019402281a226c153089939eea3c9185232d350e6a18ec69c4b3d3c2f48f78996b32d473d83351d0d0afe15f8e249ddf13e40f68eee9d2b3a548414eed84be0852772ca5f003e299253dc6730cfa29ea71fd03b21520b0471f4edb888a15ea76ac5e50bc63efa74ace9506724032769d0b90a723c72767d4db1c593ae6a7d8b92853b07f4372829c980f0bc46034eb78ae21e5a755d0b50bd23f12750cb0b14a22e4c022ca8f15de01145c64e718ce6206229dc5350a763c62319c6dd0c65368602880571b411f3e28987ce9cc31dcc8d548918ce62242380c61d0e02255a72ecb5106f62b5a56ac77d15a913563c184d488db1c3c2364ad58efe2b52184c30923b5394e1bd83152c392cce37d8e5295a32b4400f8b329ca71df42e396b08f331e645a844ada84e12b489a928886d3127cb10422986d208a2728c15b28a52b563b98ad48a6f42bc85685371e2918c618b86309c931c3c118866891235d4c44889849c2f224438d4dff90a61c2c720486b922624449b7886a9bb71c4c03d4dc3843e1db25b6cb6d210d36fe141832503e92c7e7a781b91d911a3e3478b1f1fa136b65908f51038a3aaa5d9c0911765367e3958acd1ce1356601c93091001332e01b824d052635624c0c00107fe332a2d5c9810b5536762ba93a0868335941a0821c9abf00e401b8d5e9b17097410a4b138ada15d45894d83985606ec5e44aa18aea15b45504d7da996372a6b4c7ed1eae3f340db8ed29abb1d246c28e849a5f34bc6ae8f25036a39226aec1b7037637a2695cd2b19aa06dc6f64c33986609d4a7f4d5981d233b426e9204924f09344934d3b81c2093468c41eb83d64cca537ca6f1a763f326a4c45325c134ee5378f570376385a697cdff1efe070475c4d2b8376335268cc2930fc6089a3f3c8010fce089a365c6c30d961cf2678c1af03763d62676c0e9049a2422347cb1f0d1d33567268f83036a3ca264dcf8f1e8a06dc6ed4c6fa1aa3d040db8f8c98bf05240a781551cb9313607080db1aa9310e0a4814f1cc1181e21d844921910b2e0f782cb050d10d621a8606981739540d18f8c9797125c09b9446968b2d140d28d2a968b3e0c0d78e02963f2c7c5a24b81860a195a5a2cd3d1d7a06cc7594b378d8a1b3439e4b21837206fc7654b1f834a06847944aff899603c43988e148fdb4ce43f64a6f94de3dfc0d18e4894df06940d78dfe94cf2efc6e940a594ce029459e85df1a8d299e4e780a494c335fc57f8d58948b393479481a91fa1290e3d283cb05fa4b7c1f481df1b8a33946198ab28d7319f435c4a398cfa1bec46e9361122a0ddc45a947b07d128d617e80d293ef3b3c76a96d692473eec78881a11ee912ee39883e88923124425d490f9aba489a433caab148a0eb458040a5814a4b323f2cf8d1fbe06847a0444d82920554763431182a2051478442ab889a40345e59062814b0294155955303310566187815884c7098c4978cd506210c8e1918e52868731bc1a18d2e8d1f3d6c0db8ed6814b243c15580a5166e3e3c76d8fe2868717a469d43239ca217a470c42ab814a0aac347890f23863c7c23c832303121f941a18b371b063f8a3f2c923006e14141ec83dd1b3e27dc1498a39017243e485087e5049a219c62784b921d90c8e282819f09e20c8a510c28f1377388c77281a91f350566233870702b20c3422584d08d1f0aac487850504d2067c08889bb02ee1a3c07984b301a60f2c949865129b21da4397803501ea141a4ddc90f05561414134819f0222029491c89ba93ef41ec83b85e51f5926ee48782ab0a0a09a4347819e9247370c6e085e51af91a3eaa98c4e85570aac3e243238312541449142ab814a0aac2ef8504855713c418586ed014a1a3c48783d906460aac3d2817304f253644e242ab937636141554323833e044419149bb8312248e59b81e183c243e2487c0a50bbd1a3e05286ed0bbe1c943479165238612cc627468f814a177c39a830b0e2e0a24491862b166e243c85090ff20f63f8c87c93a7049a11243474923814a177c392873506161bb438b82892da22cdc8508d4921fe41ec7f190f921c605441268f2f01ca112401e80592409243e85090ff0f2243e21a1c34321b1241e38a8c3291eb021451a48dfad0a28ba32fc673160d19366df8d7c887b10f487345f198863f922d1d0ef21c2149c750444d889a367414a8ff28b43420c81c835f1e311136149828f1b15) (ReplayFast.packedGroup 6 0x2ac45148a1f1032289a150c7670c4618a463f821a8177019c14c80bb0a9a1afc36382a10e7a00041ff85ef18d22f5a2f7c18d109502ee03382a105320b9c05d829900ce1f14173816917ea17bc30ccc41032d17be03382990bde1b4435f82ad00ce0a644f78f91161902ee6538e1d017606344f789308bdf1164a1542a18532019c082c45d266227d2033c5b90532019c0c986d10d7e0ac40e687670c46189431483e5069e086cab792cd020a0f7c15084d90bde22dc88286190f7e055c8f58aba8c3332ac00042a1a59a00041ff86c70d9e1afc39e84a70f8a2ac42db94b515423512082c6290da21afc15886230ece0d3c10d956f0c4a1a641ef87bf02ae0d9400083ff0d8e1b441718a5517e1019e14c800107fe0a841738067031a31a46d040678d7e1b1c033829905420b9c39e8197092e03e42db81052826031c0148547154a04fa082c29905420b9c0cb86bf0d8e019c39e84970b6e4b3425a84370e2e00041ff87510ece0d3c68a8f810c460a248c8835515c612f4b1c85d7020a000401e83ff2a422faa173cd1f0f890a86033829900020ffc36386d10c461afc3128629054206347568c41056211e425e8ca717522f3c1ec8c6905ce58041b48c1e85430f6415084bd00020ffc30c8bf085430a64033819707b21b1c36887670d7e1cf43e282a106a6329c8e480bb0b6e24c4a5a94b085430a6435f86c700ce1cf43e289d3032e0f643688b71055a0a847c8943d05c6555443f42a18eb25c542db410598d6330c10240679f020a6400083ff0ece002c62082a1069e5464ab78067259a0414aa28c85051e2faa150c62305320f640058f810ece18a449d832b06a62524966828926fe0a8442387c8927718943118f2f2b4521fe5e988670c321f22423ccad1f1a30aa40bcf890f8918666c181a5035e2f1a150d52b17c90a66304860503ba16d469385e10002188c312884712b2062c14c8abd07c60a846338ba3190e30ac63a847f27c2024c58d828910fd0a865578abd1a4e17843b380b703a620142fa83dd2436205c150893b27c20bdc8c385470c3233a44f485fc92770a24a718bdb06562e845d88391075d0a8661b81a719e901ae643800107fe188c9ee8c0512aa2674035429992b2062c42385b50bc2188c4a882a105322e8c62e8c2b1b1a316469d8c5a85332abc36886bf056231f469381d3100a486c14c893b1a6e32e42fe804d174e323c1138c3092771afc363873d0c4618948c3836913f90a8635f89510da20ac42f0800107fe188ca9a8ba91276300c2fa941d0d7e1b1c39e8c7d0542349c311814913fa17f419889e495533d7c5548c7a92b3211c2d8876712b22af41f1834f150655bca718c870bea1f0c1ee8baf1562257c0d98d0e92b33e0469385e1000200f41ff86d10ece188c35f86290ea231f4158895118ee0d3c10d8d150bea1f044b0956f1276489c4af81570b96256263bc6bf0d8e254439e86d1056200041ff8ca7190e2ebc2fa83d912be06cc5f849e98002188c0268ca5192231dc4f48c9c908f00043b386230c4a18a40ca88472ab64f141a987c307c655bc655cab11a8a149c60048478b6a17d42f089511956504c4234cab98fa06547c08d27000200f4144955700d232acaaa82b700ce489c436804d191d32ae63e8f811a4e000401e80672a62489a63fcca7069d2f4e62e8c3703462f4a5f7c001007a02dc9134bd198ba2f4c0d88cf4975f260400083ff0c4618949ee895519f22c6c58e4b3992be33d24b0c767069e538c4c0800107fe32ac5f78c7f175e4f747808cc692bf00043118d4d177a2f446454955800231fc3178cf887ab015c02a80530ece188c3128a8306a255bc4aa895f12c20f549788cdf19f22ce46004ce999d209441228c9099d3337c1218ca480d7000467c8baf186e110c0354299800233a45d78299186d3e4605e818d12613e3e2d99730984f17140ab4c1f978230046468ca5184e0a4ca03955c9833000401e8c6d17c633625f6c28f05262e925ebc6290c4e16dc4c18196961b504c5864813829605445f647f397ae18645714683aaea06848c38127983217a460f41059a4e000401e80b72a5655d46428105024e1fdc3f988130d060924ab946838d061f5a7c6c1a52ae9314e629942d27be291a7b2c05300a2151a643c2b30002188c7b24c85990e17a46424f8b87b244625e7c0010c462ebc63f8bcf19f1368636786290c4e16dc7568da113053e263ac87650ece1d442db85db0b5933be05b8c5901c22e8a620cead031a26025edc0012a4a558c6204bd9aafa2e8a5e4cbc917b217a45ed4ca780020ffc35f862904ba409a63ec0b718ce03a462c4437886e00022fec001007a1f5c913921b18ce30ac2fe8ba2980b31740a98cee968730149d5824718f905265a18148955f329c5578c6a97af013c0248bd69a4f000421f84411a4d3e06aac95649eff351c69685e718d93dc612f82f69ecb314c62e8ba317a231d2140c6c70d7e0a02653c15502a6316a602d3ab194d0526635814918093d7e123824118ed148e03b80710a0d027e291809e9ebb15fc0524f578c9e26ba2a6c6c70d7e1532799c07700ea27d2737c70921ad14e683785391df13666027804b1b3239bc2f48f329eab0c3427f4a6394c62baa7a7c251048609247f54e73806e0b5a3fac3991ce60a1a1c2c24d05f2488c1c2454d8a9a)))) (q (q (ReplayFast.packedGroup 6 0x24ac51d93d28013000c14c807300ee1624001805300a202b4001829900ce0024368876700ca1eec3df91190046008403b85232a8e3e3a032c2990006019c3e2806523c23ab2032cf650005002600182991e6601d400083ff0d8e1b443b386230d7e18a4004873d00ca06540c58e9907520c2c1f1821700d5019635f86c700063ccc004873d0532014c0a4806700ae34940088055008e000401e8c41032e01a43ee87f707c60f52004c0030532019c02880530da21d9c3e280090f76446404783e300ca02b60c58546811f014c0a48f3300ae004402a804700a2000401e86232a5e363468e812703522f22033cf3300ae015402987590eca188c31292491c8e22044d989a9135626bc3379579290900264198f3300ae014c31186251362279c4f98671157d000e0338759011e0a643638009000606540a540098e760022047c003032202b400180670532000401e83ff0eb21d9436887670c461afc31486270ea233bc0c582b10b5a052c4078165017654d4813821b22ea2abc11e832b025216dc01a894f08f2023c25c8d250abe2b8c3eb955302761f6c90d8807016631540e985e5177102ee36886bf0562188c05d8ba916722f3c5f68a4702424b320b2c0ad0016052e3b387510eca019c3ac8003031616b414c89810b6d04ee000803d1a9a336c3b18d3e82430004abc85e5289d02b60ca8003815a0f9c00140ad8006019c14c87590eca1b443b386230d7e1d4405682b102420a845d48353179e2fb44af89d3030e219c2d683e52ade16fc51141218da21afc05682b10006019c14c87670c461894314869912920d4c00583e5130225844e988670f7e055c2e28bfd1982322c66d8bbd02963c02056c193000702b414c8067000604843ac86c7032e04ec5418c8710264c4464382b300020ffc3e28b81060a1cec9da88d9146654c45f78bd1184e257a0a5c0011a6211fc5de41218d8e1b3c1008b6727f102b60018067031a048439d829900ce000c0c680ad02421d9c3a887650eb216b436785b7259a3e44a9687e908c904ee1f180028243188c31493c5157a1d9c1a983e32ade2ac46a685f918e902b614c87670ea21d940338759031a16b436880030c4618a49e288c70b6d002698887c48007000401e86d10c461afc0568121056233bc15080bb17522f3c5f68a470012110c007813b0c5e1c5c5d28be705f6052c41680032a4100265f68001191a30045e093c3048e00240a5840318210486056806705321d643b286d10ece1d4409082a1031a47242d685b6824302b43a881210ece019c14c87590d8e1d9435f818d0b5a0594ab786d10d7e0ab43b3834f00020ffcab58ab1198a33e46468365051e2472090c7670ea21d940338759031a16b405682990d8e1afc09081658e7a125c2db412180ce1d6414c86c707b21ef43e240ad80ce0a6400589d302421d9c31486230da21afc158894906a6189434c8717000200f405689612ade2d0c43387bf184e31c46608d3109122594409843f2a41048600587670ea21d940338759031a16b414c85b7259a3e44b62952c815b188c31295a308a254da033c06707ce019c0908201096a34943f9829905ce089c407819503162abc39d83dd086e4f8414482fd102e4ed4056847919d200444848165174510de09082e7044e1d9c17b818b230e212a113c2e700ce0484100937115061cec1ee956f156231d468784bd035e2f82056c6cf0da202b2090c06707ce274c033829900020ffc1738abd00ca06540c58e99024250949f0812b0e6625342db894f00020ffc2eb84c70afe117a090c00107fe0a6403389d305ce019474c818b032a2af40358bad0afd01ae1598c870ece0bdc0908cf91ada01aa090c68310cd019655e861926e20f740c6822713de1d943b3812100ca151a1b2ccf918ea337c6468c0118a202dc40982491ab1089e541956f00020ffc31192cd044e4dfc3e483911f1a50b454c42e787c6019a113d5751855043e0b489d480cf019c0c8810e8277188c3128a470ce2292c524410f80ce0a6400083ff0d8e1b3c35f818b021e203c2bf8b4d1d323aec2db971b0f89043e033819519de1b4435f82b10316274c14c86230c520d9408784b5086e04ec55782e70e2e089c10d8129097a253a113c6d10d7e0ac4000803d07fe188c5d48b43179e2fb45239205009e320a09dc29900ce06544e9818b06ca043c25a843719de1b4435f82b1000200f4311953511fe02ec5d48c03179e2fb409d871705f6481441681532436311c1138bb8827712d447f84370316065414c87c50f7604ec23c85ef02cb24240b2413b83160a647c4410f8d8e1afc39e82e70d7e1b1c39e86d10562188ca9a816117522ebc6018bed0f8a1eec499854d0292043c09d43658c46189434c87350da21afc0ca82b10c52188c4a486250d3219ac0c5876706ca2abc17b8b430a9a01341f487bf0766055c4748965160e24a4a0089e086cb189431186bf0da2065415886291292062cad1845111fe0d942a685efa83a05221b2c6290c4625241b28aa88a9b349c6778001007a1f5c2fe921b26fe2f64a2c8bda815b006425e80ac81771b4435f82ad00020ffc3118c5280cf019c14c86c70d7e02ec4e9854d1d7656d22a6c6d10d7e064c1588167039a15ac2dc87670c46189434c82a106a62ea45e7886717da17b43e283e5117a2fd4ab788b51302) (q (ReplayFast.packedGroup 6 0x29d42dc824b08070f2c8e892df29b205cc0bb8d751045018e2da856900c61434201970315e9100e28685cb2e06441c58488b1122e23745854299877e172cb81817108c61d043a540638ad218242fa85b50d9e2cac2e589a5134214342f08b2d0ee6100c46e8063162a244418988ab25be163c23092e305322c9a367c5690b96441c4588917273e2bbc46e8aea8ad326dc30485f50b6216d42f08b2f172a2e5c93d8b890a1a497457985690e722b1c6498b910d274e9497186930d8616b4367473995e62e5c5ca8b6f26ca294c549889117224e9434986ce8ad32e5c50a8b550276092c94e88f71fbe43c41bf837d0ad11b663bc91f88da3172c88388b1122e4bf2367c78b086252b4b8793a5236e5234900875300565364b35947912151b1e2e58e608a771d1c4ab45378a6e14ec76946bf8e2a01ea000c0011e3d1abe0008ece8d0f0004689468380023c2a33dc0012d7919660008e508ca300045e5434180020d02327c00115fd124600084908c530004914462780023b72312c0011e19188e0008f04813f000404f40a9800202a230cc00116f117f60008b9e8bf3000470a45ef80023b62101c001040516b600086508b57000461a4595800224822c9c00113e115be00088768abf00044ff455b8002156a245c0010915153600085948a8f00044e244c18002130229ac001236913a60008d0289cf0004b7444df80021962255c0012de9121e00095a888ff000440f446580021ce208fc001023d117e000959288a30004a2844438002511a220c001090d029e00080a682270004089443f800245fa21bc0010db11086000876a853319cc14c440784e24a0a201c7730a1a171c2b7882105e243c47ef86890d0e23ec0738615244d0fee5688af687db0dec41a43d5a66a3baa1c9c86b227d0da647c8b928497092c150436588e259b2198c1af1e050b9e71c8e2706be3782159c241048e3fa2005c6ed04f2002a150cb550b922da214fc39317210a665978b27159e30bc53542278eea089a140c673248e565c53a9365154d093e5338dc88497172cb2f42278df25d3a100d40f17be1e440f5c1eb2c5206c40d68de883d74c3c7ef4167838a06cc7684165963e069c0d68eb081671a3c0598dad1a7a3aca0abd2a122f20fa20a9cd891ce9052e3b98794829306cc6d64141828205240df81b3038e37c20a4c141168a3d6c0dd8e1a828305040a48d0d1ea105260d381b11bf105065a28fd0827758b45cb41298b8e1f3a093c16d1a5504862d591d2822b178433d41058aea4c1a07dce7f18e5006618a8018817719e42c940b78eaa3bba059c1a7164102b62e1932881431bb4473408f8ee62ba2035c29f03d501a604c89b480cf05a45fb4065822a0fea031c0092df900661e189e2802336ec5e1400f893a2822005c7a5165100263578b0480071d740504001800201dc03980110b120022000c0110012000c4e780010016059c36386bf0b120f9c75d4001800604146a5800b00020ffc36786bf001e063c2558bbb01f6019c23f8d2c801f000c6a5875f0016059c00083ff0d8e1b3c3118bfb26064cc42c4857f016a11642988d211d1a34b4033833109ba137c0348b5d1726053446d92750bba055a004c003001600646a580090306063c62580650e2e0f9c0018bbb19e632f4007806280cb189431183688033000c69c800b0002188c31286990e2e00240c1818f18962eec04980651a5a11fc07195c10fd6218c00c4065800633cc31286230d321c5c10092cf197a08f4031c0e11a310066000844109d100460ee800b800631b4005806300ca00442988e4680233ccc02b8d2500a6004402a80470006000401e8c23194234846a58145048a0fb432784210f99002e0018c6d016e002c031800107fe15fc98193310a624efc9668019011a02d422c8d211a5a3dfc02783ed13de308c0a280691d1a01aa034c04f0002000c6a58443007a1894314847f0ffe2eec43487cd046e01a2035c0010006352c2218c6d016e0ffc36386230d7e18a4033873d011e409c834806b05120a045dd9535276a33a4484408f8002110c001803d07fe4c9c64484070496217a035c0030c4641a40cf40198002000c9df8d4b088600f431286290282058c0b4815d17f63364611810304a2139c1af82371941002e00083ff0006002c7458d390a4e2feca7c8a6900323a22005c00b00d6000c03186231a7200040868405170901ae00180630c4a188c966951d18da34e42f28d47096a34840278153016e0004221803d0eb21d940338b1b16261cec293810d0aca32f45fd8bab049e461c644832b2a6a3062005c00b0006352a005c00b00c6000ca8e92cc80cb20cc799805700aa014c00186251a9632846908a251ead018e031860f00c9019e312862316362c743388b2280cb000c0318c6d0bf6351ca9b87e9035a308a031c7c3000631b403185ff1a8e019425c81b117b901960018d470c4a188c34c8d4b1a721d643b2855f1a4214d455b40638006189431186991a961f040ab8c6d1a72054c0008441001217841ff8e8d0c2e0cc42dc941d1846018c025841b17de1a04122865516f9018e00186250c461a646a587590eca159451295388013018c001c00300ee0024ada800310660024799805700aa01d436887670c461afc3128629053206440c9818707520f9c158821706a62ea45e78bed10ce) (ReplayFast.packedGroup 6 0x1f6e0108bf2881f00842074521804214822a3c0210a8d130601084c08f9f00844e047a9804226fa034c02100d11df6010899e89fb008427e476f804226622d3c0210b4d1d9e01089908e9700844c6472380421fba13dc02104f51c0e010885a82fb00840be47018042262a328c0211311190e01089828157008405545d5804225f22dac02112ed16ae01089728b4300844b84587804225a229ac02112cd148e010896289cf00844a344618042250a21cc02112811076010893886ff008449b4367804245f201ac02100690236010808c868f008442e42538ca21104282407799f641c203ac07519023cc203acd431d9501ce67d907480b716ac321909a80af015c86a85e9219d015e2f2825280a743346c78fce80a33ebc47f8fa8808f070475e4025835a383a011c6fb1cbd008601081dd004a014402986090bfe313a010c0211372016c3be80230b7200849668921004a136402b85230bd60dfc45b8703220a1eb41d980471295015e02d87a708c1008e01092cd124201cc01287fd00b6014402985c503d63d0472a83df03824352010c025083a015c029802125221582010c02103ba276c0e685b9004a13649b1802280e320e448e402393b6016cac3897a8043174c1b3802509e2174c01284b10a4610e401080230bae06043d28ead00e601c4028805300ea01dc1a386268873009420e85d700b61e9c21c8461a3c21f1221cc05100a61fa220ec60f0bfe1d9a1bfd1330f51016e02d8a1686cf1f1402dc07300ae008c010805100a601dc02d87c10f7e239c3b787bb0bba06042c383671a5d016e3e087bf00b64a1c01284d900e201dc28387110a6a280c49a89fb12f6252c2f98a0c80b70f4402d437d826a1f3a1b3c9db137215c4506405b80b625b4273405584d61c02023c05500a25d0a012c5d51cfe16e402b8051141a0d9c4958929142e1dcc2da83b307be0f741ec8723004a25ec023816d0b36272411784610e95011e1c789db123601cc02a804700a2014c03b841d1bba2ed421c837d06f60dfc3ed8859076216242ba85a08b6b01440ed8a170b72252c1e3807100ae0144117869d08c211c41d385b5139124a63df836793b601cc038805500a601d403b8a030f8a4a1c3dd87b719a227ec494867320963cf4868836712f524ae4ca87bf142e03344bd492980ae014426e8b7f134d17562ea87c3140517565068e7f0ba624a42ea85b923d6244c4538673222226e22eace7f0baa285a494c7c313f64a1c50b8e7f141a280c02b8051181216e42e889a713924a5446e4921821a15b44d9491da36e177a485c6dd1471107602b805100a610722d2c4710b4a061cb86453d8f0e14f2484c78116e516be0cd85af033d1b0e70881b1035a378a325c773294a53d22bed6271a6a06b40d08f7287730ee43e1857c8773192c1dc815d26564e92325d3a5265614643b091b70f161c34b4b80810c96133426786c3127208c4053464ba74a1cd4288c7610ea64e948db870d2cd62cfc23386ef09ae10dc16c85108afb4e9422e91b704b21e2c3869697251215f49d184f3011a133426792c30d86033c2c694790ea6192a1c9d13507251fd63a487f491ff179c6cf44ad89de12b247bc09910b61082474d06720c617947d242778de609dc21b48e780a2015c73f929f0a45236652c842b2e4a1dba463d41d033922f62df94b288db0f2c2369292913305c41df8ab885a71e841e782d304ea0bf42a68dbd0559018e0318616910306fc0dc8f108d17339c6d1868a85432da4150910690ab05c48fa8855072921fe38a8a7282933d240a448779f0a21ae79581b51c9d217e42a91f490973e9c71781a31ed5211e7b78f03036a38e2004c50d0efe0c5400445539e3a06847e2445188a2154c98f48358d6a5322094c463025120ce3a48183269520b638395049033125c40c942a9047077c6728dc5186520862ba8be2903f164c37492ba9033555425984872825205e132892e9027427c19b8ea48c8717a484f45ab8bce179484b44b7896e472c1ee94d8896f0314379880f04f24fbc4c685ab26ae341c0bb8035081a129c3218753096d190e20686f3094e09e43d2864308b6458471b44b7896e11a2407c32702e64a8a3fbc26b05de39022f9c6fd0ce6385cba945118e1a46dc21b91b31a5112a62f98510868f12a44fb839f068d1fce94f8b3e8fe306a40e18fa28fd316dc25447dd8ada2dd23e7c37b1e111f3609a86d88d6f172435b445188a248923e4cafd14820eb4553479588b250223b5c5110c2d1d9e029925a8ecb114409f439389ae1fc4266400980120e4a19fc1710a1a172c19f47418ada1d023b1c21f05da376a3afc50d0b7a301a3acc19b03325554a0e84a88ea309bc18b83ad17f11d1e3b993ad279248723a0c8b10fa22264a8b938f0bd9171e3be92410b8e144c8b447399cca3f6a338c7390ce22a1433e8a868e7329fc53d8a7c8083381c02046cfac62065a347c2572bfd0b96a3c82f68293296c17240b38d1e0524059469395b22d9400f8afc8b6b05b43a5458f9272212401a45698a3208c407d45118f86018a140c43125c6480426786c30102029a031c7c10b6216d403185f50c122d8c58b8b650b1e15a448a8913245e234c453967116be14445b28b6315b20a043498b608ad32da43b9919f0ad20efc57e458f96d22cd4a8d8ad88ad32da43b9949511ba))) (q (ReplayFast.packedGroup 6 0x8bc3d7854b0a8a164c23980210b5d18ae3158163032a10e422a8c688c571f0c2bf818b1759183637596d280af015c7e692311fa1182699b83ae8c07195c0cd45f98f361dfc509913e8bc73c8472181a91f9115ee6aa8d6b035235e22afc78d08c914b62898b868a5313c4b6840a78e0e029a209c103082514468d28f4f2121143e3d1851082fb1da40be44e991b2447a265c3b710a90cfe1df833e8923119c24844178996105a26ac0330a1d10ee21d860c890b1b543044481877252b212cd3a5236e096421883b90e1a135c16e82330f164804040958481c3038449344238f3e18c2131c0ab04c5036e1e88d568197036c06541f98efa07e20acc91b02b1107e3ce8c3e882f03c42fc437f86fe157a202c17700690fc66f3819687d72e2402e8b68877728bc56583ad15290e6e56583bb14bd0b3e03e82ce86f30f141db8a9c86d70edc1e08a6484bf0d6c12f433394aa2a5a18cc3c707822bc2167c3a5064e4c32150ccb517350a361468f1d1ef606dc855428d91023dd40e28eb085172e0c3e2426d82c6560a12fd04106b63c9c1af908c846b55540cb4221823e06020fdc37f2d3506e638b8b3e831f097c31f8ca881f3124c22980f9105a207ca82414f85a2195a092d41d031e0f5a080ccd5012f025c0de81b91bc1025e6fc81c31d65025637c949680df1b7435c405d812a1f0c02e80950dd61c1c278806f018a0c2cb6989bd0e7901be02e80950b1618ac04b806f2599025e23386eb09d21aec2ef809701bb1e9423f82850506161c27886eb294610ac2ac91df18d200d40ca818d1d0d025e3d2847f05061bac23384e90d7613c4383822f0d3a193c04280830e7a08d434f406f958e01bc5874095958e2e545cb850d0c361e7433e892515e501be3a88a5280bb2b1c597850d080a01bc02e8095012e14a413c84630f3a040433e878f01b904060808ac70a1a2cbc037866b0f3a162c5c78af3274a2d5426a88ad054104062868b2f158e01bc02e809504f2118c3ce866d2442037606e961b0dda2e5206ec61b0fc20c54579409784f2101437184630a1a19ac30d879d111a221c91788792c36471c9d993af0d7a1bb4b0c81f7015e05b40ef92a3222a5114189875d0fbe0b3c3318b910cda1e045764095961e2cbc04b888710ea01bc06e862f158e07ec316803b062e017414484630a1a4ebc296814f0a521204071833b089228543eb921b2a4a02c404a839a81bb025c46193b3165d025e59791c72d9d01765638b2f00ba294c0fe86e316d62dea02eca53165e077456381fd00ba2054465816d10f6223c741406f965e180c2e48ac708c6040426c80dd0e2e143493f856b0c0616e403786ab021901be3ce850d103a180c93f84630202038c26e8445232a230c8e396191196223c296814f080a049404984d90b72121430d857b114a227444f887310d2486c05881bf037201bc04b87df062a0c64110842307e225fc3e34221a32a230c36e8220812f46542bd88a511861b7438b8743121a025c3c282218df2107c1459612812f15ac1bc80970d562772037c869107a1b74146863506660cdc20f878508460dac1f8804d0f8e0884037423d8ba62474a5640dd965e1434231881d0c06465493f8101119611142f1888f029e08f445488a30b92037211ed1951196223c40e850d029e180c93f84630202178c22280e3006e08f450a922a847b465440e88c3238e5864286860324fe118c08085e3088a038c11e95250fd6218c275423d8f3a186c2868463080a1b8c40e8603158e04048ca88c3119649fc22285e3111e471cb0c80930a5a04940fd823d0b72038c01b862b05120874275887d04da1f5437b82292d1e24d2136c23d0512087402f826d0f8e5a3c1f58417126b07747cc48a981c621bc27546ab83ba018a0a7c50d080a14b40a7852887f74b342df85c307f500262e580088bef0a140bb83a68b1b4744af183a684271f042c685f70d5622a457d87bf042615c45854213961239f426e8afb159611e48788b3f027a084a454c5f716a51aae2fb858d0b862d4c57d45f78bee1efc58445f79616176c2c684dd0b7222a457e458d8f822c02288c5152e6a0082254c5f709510a0638587a10f16177421883b90b1a480428882808bab1b7c26e86aa817f02fc2ea450f8e1a143a499d41d032d24c659f85048d4f1a9c561492fac96066a495d129141d204e40990b89253177c2ac822e80b7016c7db8fb50bc63ee2490c6cd0f7246022fec0f30bf920ce10585aa8ef75374b1b440f8a123c920bed1c50a36103c2da817c8dff1f0c2fa42c987ca0f7c41942c391a620a4383877b0dfe09ac1e1822316e6491c16482c3083619ac06482ed0d1a1cf248ec5d3077310c41dc40df81be3ebc0708d7e8c1b111422490e88c131b3436280f3014d17d62fa86090c1a1814031439786360e5a47bc57f0a09044e08996b48043008447b446d804211b2031c02100c512a601084a88ed700843b544b7804212da2c7c0210b1d100e010840280170084005491b80423d5247fc0211b71239e0108f5c83f300840fc48e18042396a090c021024121760108d5c814b008405244ff804213fa054c0210151216e01095f29073008474242038042080a2d6c0210b5913ce01084f2801f008400747fd8042272a3f7c0211359157e010855e8143008405047e98042238214dc0210535) (q (ReplayFast.packedGroup 6 0x1b84b1195f5292e1d8c53844498f121d741e692f3147a1e1c5a58ad716a24d9453887bf11222d3a179c5bf24ed030606092bc847b08f417944478be62c1a21ed4d10f9d06fe0df8b5483873ce44968f2c804b070c012443383ba0662217c42f19290c8622e816901190c262808cfd0e320c241908e05036e34ca190c1c103763afa184ccfd0a021c64435832081eb1da48c0934b29b20d1c362811f03160fdc07a428b897a00fa12bcdcf0bd237420b2c1650aa63dea128c5d1224108de7718ee10bd23b020d0cb250342069c25741a19ade06846b9415ba1a643042938e9a824311844828121075611d423b8141864e00d2076c447089210f204dcf0f0b362b32018c031185a0504059941d032e0664aaa809b29c203b40ad80c704ea0bf433683e904ae52c4954802f0236120411b415b8dfe125c23384a10c3213341f4815b102e0a2a018cc2d028202cc49f941d032e066404d80ed2b7a1f0409f813d0062022440c84331876031cade80bb027e52c41848029146a0fa20abc45b02ad03a612b95ec80db03a4437883109d601b417d415f83120f8206bc15f04a102c6a628f41026a2b3a048c09101ae1f8c05847258e2e1f12373c56d026a1c92351ca9b1586007c54a46998f824b32331d1c327f65c322b4c6631aa508f611e91b70862174c2b4429185221a646cb828f1b0d1a6614a82931fe10a46804905b052236a22f2c177254506fe09a8af280ef38947bb40738ee606fa028c05100e6179403b40558dce0152346c5c321e10b0616086988cc31a8c8db433186623b1c70581c11f6502563ba809481b71a3421680da88af115c43240958ce60252118d60f16ae08c44d142678416099c3aa943e8007000c3304725983a21c20e4c02b03920ea40b188388e431ebc01a447b879611ea371c3150f3a1de409a85130db220fc455883511dd1ade3bb86b685470a8c44246b7862e1ada315c62b118d1b760f18b94857f3c0c7d981ad211d072604683a90391084e1098a64824f0afc7554047824e04040238e028c4f1c4c8cb45fd835e06946fa433199fe06a419845b58b6a37dc7b981b11e9916d62da8e0b034e38ea2dac1a3037a3ee22b3c7330ef914aea0e8139022e0662294c1690e41148e0c38d4080c71c5c03144ff8bd2179c38c90fc89f708c401a407380e63eba27bc10d05e1107e1e283bf15910bc63b985bd083e143446d831305e20ddc1a788872cf112c60668ae0895f06b46b14459876e1f32229c50b16910c867c28f7d0e323daa0e4c32103910b066f98f63058237d21c5ce3b1ba60ce4711438996da0e4451f42f38ba610c448e970f0ac2512c3b5408b811a1f6c7b8403d85921f0c39787350e761c949b287bf0116116418f832b0f4a02941c4874905ee533c2fe955328f234441c582f30b6e2cf4247849701be00f21c5c389299e1efc22c87c301160294397872507161ea42cf852287174d9418f838905ee51e43df808b0b6a159c2af43898f7e11643e1808b014a0e2c1ec838909fe5b9c2db43a987160e2404642f389ee177a07ad02706a5022e18f808b075214ac22c87a5245a189c25784b10ac1022e39d831f0a561b1413c828301ea022c27d831f0a5603d436282790506022c142808307120bdc39985290069022e045845b08a6409c17940f58a564d2c14182850b0e1b5c36e8173006a03d427d46dda6960c7ca0f8183101a09741a74529811a084429487ae8dab12f425c85608a570e2c29546c38f4a151c14280348a5704ac3a4445988b20c7c295834f02d20d4c12e84fb89f60232295c1630f290c761308a8a84a3058c05241bf8a1a16f417888fb110e043400f88db243a107c2958251062e0c74a214097812e07140e381bf1ba91b060e381c51bd51aee0aa814d1d451ae635e8f3a8d5743640e18e4a8433536410c46999be63daa336c2e129c20b8a158c27505621b044114663a01e400c19d908486bf3d14828835f214118d62a290ba8c5f05ec3d445459d4e0cdc85040e1806e038216bc18b014900f65ef81eb281e0b5c34c803d0d8507a60ef86350c5e1d242a2827903d21d741d48ce51b8a082408893650cc65ccc0c1866c8cc7028cb928663006a444c266469997be07ac7398a608cdb1f142fa941d189d198e0519725109200d231ac27903d21d741d485452e664b7c31a8183283a597404092ad0c62313a202caa715b20dec5b241e984f25ccc2a281e9074e0f7c318819a83d318d4a0e880f04f25ccca5481df19ca10141aa82ff0d3207a42a2818314861f14b0280632e4a2f7a202c6350a8a09e4b998dc519ca077c3d2866c83d309e4b998ce52952077c3d2866b0cc60bfc330835503d20264ae28465023e0fe420246638c6a151413c97331b8a3394a5481df0f4a198c316866d81325714107820908ca047c095818b030605dc01a858707f2239c336860f099919b647384f300c5198e2a282792e6618d43e2832b0c62203c0ee941d1486066cb0280632e4a313a31ac2792e6618d42a2863f83ba1f1231ac2792e6615140cf86318dfe1f12317c2792952077c5598f8a8a8b33941e685448c5b1a9c75c462b80fa50740cf454ba55a5c94736876a849f37245df8dc7035a093a2a2d70725e5133e0b0965c88ab1bac25344398c561f0c0b1843908aa0c343f4830f016a0c2c1f3857f0e4e1cc426791df182e) (ReplayFast.packedGroup 6 0x13c0039047097200bc0678005009a4124027904700b2073408d94ef0ed62762002c04d000e013c823802f054a017c0028f670992046402580c91f46072c40189c7009a410c0b883cf03ba265c5078986823301341d98119034a3e8c81e83e7205a0b8c13a891f20a20a4c0c98d928237013c026904700b217842f4904f02ba02d42a88ade823301341c8903c805f01340038059005e0b647d1402f809a001c0179043000a06947b3402f800e013402c95551b2600147b3941d1d020f7481683d9207a1f9c819400780b2001c16e83bc800f001402c804f000e3e1c863838902324aa4017811b0902537a08cc05f009e001c86380051f0e0e24ade83b501a20164a0e8e9f212a08e4a25930d0b0e0464240914306a2406c19c83788473013c11c90c68713013c02c93bd047306947eb400780b2001ca5893bd027e00bc083ccb107d1001e26184b900b2507402f8005000e56f49719143047200bc08c8cb129be0d441e183891f0642ac74e906d211e405c147810687130164a0e838906f30de44a943c3809a013c5838655132d08e626184b925c6016498692a90272021c11c82d107d10ef61de80d3005600a4239823b04b204fa1dec083010208cc017813880bf001402c91d100be0b660778c152619017e00291d100b255544994005854a016491f8005079616a2002c00500b20a9491f805f0992028c08b94d90b1e470a02fc059054a045c91f805f29b2107202fc059000a133438a85a8800b0164152923f0f4a001402f804d009e12e425f84b32e4a411c16882d90746507416e92ab23023a7c86390951daa406c19c896b078a510a152c3bd223e01649558471077a46ec88f805903165cf42ae8005009a013c1f4814f208e3a047d19033097215442fe9049054a413a1dec66300b10ed649e83b512de0ef44bf43b5927a0f0c1da89968abb016433180590f4601340278515223e028c955941d0b5256249bb807d05ba413c7d19033208e12e42ae842b209200842f485fd12b507f65c48a5303fa2b1a301d2fd275a2e4a116c6c50d7a08b22fece81066e40f2121c243049a40aa1d6cafb147a0eb455145ef960e2aec1d68a4c808b011477845538b7218bc59e4311864a0c4229cc0d10e4114c667b95fe8a5716f46f240d999d612f406c45279b3a4b32218c303019e21fa16bc18305ad0ee62f0848108620ee412c85190ac204e46f78467261a24c2075c4932b3e03aa28ec6ab1e4d140e86690f503663f62275d5c50f963b34308427b82e6570a061c5030186216a021c27b0de60314021892e895f05ec2db44a5833e17bc0cb44778c2a353a1cbc415019a0eea18cc0ad14a106f618c8f591c3206f47f143199c02384a05fc6f325ca02fc01a426b8e2211248e040fd90be23ca07ac5e10e49011615e8dec8027294400982ef151d004e02287170c62011407e8717002603d4135831907c60e5caaa8602872f0a246078397158602b4a6c852b24d60cc419a8394872f0a24607844f13ed0e567cb8edf0352388218cc0f5008a03f4835426b808a1c5c31f40f587be0f7402283d30dc20f6407a941d0e922b0c63281f715de2a3c5cb826b0c561eac05794c7122903d67d6962507b2011438b87c50bfe17ec11f80f520e23be40d48e31098e174c29c8b5081eb011438b87c50bf641dc02287170f8a178407381d3100e228407e86e11db62bbc09a87831de6281c5058b971e260742009c04501fa0a2438b831901ea1f142ff85fb0c020f641ee85e120c2418c82a80131f4a039c0aa81d3100e228476d8531027e3bd409a8aee86331c5c3e2905b181e0f9c0f886570062248c2e9813c83e33eec71e8827034648b47ba40fd94ba0c6454840f587be0f747d28e9120ce18f42d481b11c5902b61d68b0a808b011407e804501ea2a3c13582ef072a1f045bb86e115de0ed40f8870b1c82225cade80ad16a107c654780f515de0ed41d68ac30dfa0bbc1ca87c116ee0a243708717171a36ac111969120521f4c5e68c0f07ce23ac2c48fa10e3e17a481f404581ea2a3c1ca87c116ee1e243c38e7d008a0eb45618aef171a36ac1da82231b3a40fa022c787008a03d207ec0f5071e2a3c13582ef0dc20a2438b8aef1d420ed46ff839681eb0e5458595bd1cfa2a3c17783950f822ddc3d082890e2e1124a6c84771586026418f934b23021194b73876502e60fdc28f93b101ea5c9425280fd00360f940c1874881fb1b145e681f101fa417c0c48ce0894b061c0c5905f003503d636b86cd08ca0264268869d0cae5334041854101ea4f3a23bc395151e11245a88aef062a1e0c3889715266a2d941e081350f3a144c60984a50fc10e561d983cd07ba1f043dc87bb07be1ed45bb8a8f05de11dc58583ad15862bbc2528853112e0e545ea80ad02da2d9428e8b50894b1b8441487f72d222e3223bc8e90026489474844758f822dda230cef71bc235ac444809088774aac8aa92a884334b9c252821886231da41938a05006903b618880ed087643ca0ddc84b0bfa3d2c42585fd0376382222ecfad1dfa06ac83544498f82112222dcfbb1d921ecc0e28fc488934b3422d84490ada11242e1875d2d921e243d987b521aa0e9499a8f41035607047ef94cd1ca9116e3c48e7c88931e243ae83cd25e628f42248aa31cba116c3df8b4e88b71e1c3c48b4b15ae2d443b886730df2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b141fb82c9003612f402c845c84830e3c1cb41c98aea0bc2001c75d000500ce01981c8846b172429641e384c21a3a012c1c50049074e28b842e82c70f44313415984ca0c8209bc5bb0e810476377820d0879046e2168668821309dc2d3407390b20eba030c50b2971014e0298b63023a2c240b8810926da01841d9811b16ea014c5b188b1141e2e5445991fd023a2c240b88aeb079e2314546406197260474584811b16ea014c5b180612b7a01cc5ca411d80c227445758b9502362dd40298b63023a13dc5c9411d972a046c5ba805316c60e743d88ac082371f045ca8b9303c62bac3e08b950212046c3018913114e21044888b9300a62d8c0308137151a074c9b2929323a2536456083130ed204740bb86d90f2e00d4097856b085e464c5c541378f822e54084811b0c0624544698b930ee617d40298b6300c25d1c59581371716242420d85d30c1504de9b9806082371f041ce8b948213014c5b185cb0b7e2e543e08b7480a7014c5ca811b03c62e4a029c06100a656f2030c06115d5037633682b080c30da406e8b950f822dd45a7806126ca2e4c3ee8ac10f2e23ec8f6888319322d8a030c0dd172a04245468b8b04460f0422487c116ea2d3c09a83cd2e2a2e4c5b18c991136211403083d482132a341e080dd172a11243e08b75169e04d438581090bb61eec5b18b930fba326444d88450f9a018499a8ac10cd23c942728464821303741358b9481bb0f145a785cd1726037456087cd1082244c30140dd81ba2e4c9b281e281bb2d3c5c98a8d0b9a1e0c9cb8913026a22549af40618f9a2b0409a8783043e0dcc1bb91e506264d94172405397260f3447c40018002014c0c580610b661f0c3df83dd07ce03742ef803081bb03740008053032a1f0c96687270e76018437583050212137c30687570ec204dc75a8ec482130374000805303160f741f383d681bb5074029c061000216cc3e187370e4e1efc3758305061e0f741f380530f4a53643a58dcb086e0a140848197074a1274188918b24a203742ef410980a61e9439380610dd60f74a6c874b086e0a140008305061e372c39d818d02e6115401a83f3045d014e03080010b661f0c96687270e761efc375830507ba0f9c0298657021202a43698929026d04261828061000216cc1f383dd061a1efc1f1873b0e4e1f0c02986570dd60c3c9288def09a201645a3816b0895014e2d981972aaa1234b70892907ad0006186830b00c21cdc375873b29a20f8c182830f01a61f0c96683e70002141421c8109033e06641ee80530f7e56240a494d902e60a6c657856904be0cca000c305061e0184375873b29a2034c3df83e70f861c9c1f183dd0002119ca0b815909a224a45a3816b03120492000c0610dd61ceca6887bf07ce1f0c473872707c60c2c18287a328b61c0423596b70002027c0c487f50ad21a8a084c5671731018603083dd021253643d2873b06160c1418783e71b96058c39387310b26066c0b986c302ff10ac47f416382120f7403087c30b6e175c3fe406187ba04243e180610f4e0c1418783e7022a05ec0bf80d3266a0f5a084c73b0f864b3403087a706160c1418783dd07ce0424761865702c63ab41f8843902923d4a0b1c3050212195c39d87c3259a0c2c1f38163133610e42824163973a16da084c3dd07ce00c439d87c3259a0c2c18783e702c616dc383899b046a066c21c87310211058e3e1830b060a0c3c1ee83e70f461c9c39884df0b260fc4a0e83d68137175c2bf406180c2026c3d185b9060a0c3c383873b0e62029ca73409b80c216e404d41158b6e239a04dc7c306160c1418783e7259a16dc4cd873b0e6204dc28280a70871018608a87c30e76026c1f3830b0b6e266c1ee92cd061a0c3c11a84391ea60c8c678806113ed04261a185928137447c398830f060a1e8c053872707ba0f9c04d84370002167c3a7409b82f205ec398830b0e4e0c3c3d185930e6e1cec1f192cd0f7e0c141f38109050e0b2c1cc8415006658d404d84110872058c3238b6d158a42fa11ac30b07ce504c11a41158f86045211cd5550335045618283dd07ce4b342bf87bf11ce04542db87a30e7608e4756864f14dd08e60068b9c80c3093c08b8707048201842eb8559299e12ec47f8c170471093e044922c84831c1c08b8061299e12ec2698b9d199e107411cd4d9015108d65c0819a84671d241e941d387961b72056c0ad14a105160a2863a83970f6c3ec88c1067234140d48e1e82c716bc2d983f0828b503c19b824e82371c040bd85830f5100e619b80390aee15cc1c3403980722084913411982c602d2056c0ad158503ce12d82a281ab3bac15e8de080b30634b6985b6801b00346e580f107d200c402f80a32aaa07a407980d50102020c04294d9000a16a408c8233145e046c6d98fd120da3ca482181450482016208dc3c50782287208cc9eb1b16460436686d7099a03260b980b9806a163c036c42d07f2157a02fc449263100360179555000a00c4b928657255a037c1f480850102013c0068f291b663f448368145052601641208247208651e480b4059806e433c7e8805903a6489c4028809243601b426d80b880b3433c2f0805700ce5bbc38b8f47218500361b581490f7e24fc53192a126363a3c0d58d6f1de2003477f404f9e3a42ac0d58fc4805f50742d48234800f1c5c3184005809a) (ReplayFast.packedGroup 6 0xe4a1d1d1d500a50e8620080528017002c029439d8d0e014a1ccc7171cb108be1178052872f1b2c0294391966e014a0edc1db00a50e2638b88f484c71c5c13143878c4a014a1bcd2bd00a50dce311805286d73cd402943699c1a014a1b0cdfb00a50d5e38b8db686a31c5c90443478e2e30f21a1c71718710ce638b8cdc86671c5c61243298e2e303a190c717179902860508052862756e4029430f8e2e15020ffc71703fd0c3638b835686175c140294307996e014a182c54700a50bc653b805285cb58d402942d98d36014a165cc6900a50b062438052857b11fc02942bb8e2e551a153d4d500a50a8e38b917885371c5c92b428b91ae014a13bd20b00a5099638b86a084c31a44029425b8d2a014a10cc72f00a5081e394805283f31c2402941cb8e0e014a0dac70500a5058e376805282af1ba402941418e2e141a093c4f500a5041e278805281e71efc02940eb8f86014a06dc7170de9035639e80528157290450d8a53146e172c37e8e6080f75974baf812c80d71efc00740678856159202cc46709de182c115955509a61c3489a83f480830774018403f8f8a003e01f8041079a1f04007844900a65c54ade8a8f00d60164033807b2599019e2fb844900ce135402f83a480f719ac56982050f26295c53a8a5f151223f418a919280b30f3422495bd2e2a00fc02087c10f4a0264232918126960b2408f83f70a3e1b140ab8059081501ae3e08a79151e29d4538847d14d500fe1e694d900f605cc20e85f7006a1f0402084492632019c03595bd266a39f4b8a8711001e1e9496682051e8619c4055882b031a16dc3be86ef1a02103421b875307fa12d401f40ab9fba3cfc0d590d280f701ac1e695bd266a39f402087c1001e4b341028d6880d70f34ade93351cfa01043e0800f03b2372c03592cd040a34ba035c041079a0f941f395bd266a536473e87c1001e019c0c1818704763644966820504be427479f90b708263a8a020c3cd0f821e94029871307464d9413f94cb2d921da419385f700be01041f3836107ca060c0c3930d030a131c03d84bd098a0ac4a6e94eb0a9a0ff473e80ab01da4b3468b8aad0ad22a8484e907721de370435d8cca80835b241e685f700be0c9c3b494cb04fe4d941d187130f82003c3d387a500a601ac26284c729d615341fe8e7d0cf202ac001804101aa1bd4245849b097a17dc19394d9050e4b34267810701d503563b682fd1af60fa2020c5f7064e000c46a84c7097a03b40bd875529b20e3c378837f0c82031c14392cd0b6e133c7878d9900823d4c68583e9047e095412f83c9145e202c14a9439203902ae31b845680d70f342fb96c90e2609fc1e682eb02c6095402f83270ed2536420e85ad085a000c06d83fd0c6e486202fc325028101063268dc0801f01041f183cd056e1124007809908ca0c7c9ff9301068e460417b87330a3e2f341fb86c529ae01aa007c3cd0082536415b8caf07c60f9c3e080d5001e02ac02f81730cae12bc25b8c0f179a49ac09c92092cc203bc316833107b6072c19b86c881df19fc3fd405f879a010415b83e7222a0e941d38c0f064e1b3409c805e8157003c06a8041079a17dca6c83e70f820adc0559115074a065c0778c0f179a22143aa8327065207e2055c173095e063401a84b70e961bbc2068c0f24d6129c0558646801f035402083cd0bee536415b8caf07c60f9c1c7819f033255540798173006a003c4cd85691c7e0a246fe8307054e0ebc3aa88591022049c65f8fbd222d049e65781272ab648242139410824f59843168ea920425574829400f80820f342fb94d907ce03540cc8173056e0f8c0cf87c1259a32bc02984b70e96303c5e681390b120ca4b30800f01d61264388918b093e081a075c5f10f9e049a007c00f01d617c4093c25f15b903be1f391150d9d03561e6844926320104a0e83cd056e0f9c3db805f0cae062c4fb405f8f4a0e9c1eb86c509bd01061e68041056e53642248127074a0e9c1938285006a017c26a823a80bf014c07782ef0082049c1e682b703b2372c167805f145e0f9416083c105ce06d406a4127879a0adc0ec8dcb29b2061c130806782e653640bb80350892135202fc3cd056e4454a66818503be39ec0c384ec80830f34020805f08921ef4366843b07d1017e02087a507d2156c3aa92ab0749010603383d700a603bc17787c1056e11241c7817702f605cca6c83e900be00d42ee84d51cfa08ec093804101aa0864195846526020ebc1fb93b1259a28bc42c85e3147604d443087ff218908660298f2f2c164a843fd87190d16141c25b88de808301040d581af05763762033c449263212f415b955500a603bc17787c108921e941f48dcb0432021446a8a2f013211949ff834723024d2c03383c1023e0fdc96686c500b23d4a077c3cd01dd069e0d181a71c6906ee3f9920081df03bc12d801b03764aac1f4425b81de0adc13b8d9b02f61f0407782b72aaa09dc6cd84492632096c0b992ad010204b414395bd02ee1e94a6c83f1223200d414583f7081a0992143c4c5098e05cc0bb87a50ed20c941d08035033e0fc42a6849b07f909deade826b827a04fc0408c1481df0adc13580ef1b9509ae13582cf19f909ae03e81871c663bf40e0906a84cb1cb42104261847613b212dc7c108920264232831f27fe24841e6934b230216843de81732386)) (q (ReplayFast.packedGroup 6 0xdec1dd406388e25a844e691c303ba037c92c875b0ed217442d895d32d4205e40ba8471139a1fbc07580250a961c543b78145029e018c307836525ee0fc415a964f061a18e417f40638ba25a8423889cd03ba037c012925901d6152c38a8145019e1fbc3b7814f011a09f436d875b0f8251bc03184d90972392403f816b07c603a4171414f860208b203fc025011a0d9c09583e905da01fc0a78075038a06cc0278e77082907163518241047901d603a83bb009e3eec0e28ec8828b07742d884710ba249d412840e9ad42037c2e881dd004a053c3f781ef0b622be423881752ba603ac0bc87a30bc20fa40cf8bc51e5e03a4aaa94e10b22018c39582b7289a13bc13491470512241c22e837510da1a041238d952045037e3e0946f07a60f640ee92590eb61da42e885b12ba65a840bc8471139a1fbca3780eb0f461c543b78663028a062406f876705ee083418684ad01b5037eb5087a30ba211c4a3785b10fde27340bc95d324b21da40ee83d90e2a1dbc331814503121b6c1ee875b0ea605d4075856f2cba018c128808709de352406f913707e21ae206fc06309b208fc351827d0e2a0adc1d987c10bc20b7425c81f518f219a40fb82651402345411e82410512241c1278b51172e17340af8ce301be19d47f0424f853e1be433983551fca0dec43690568483105418c82410cbe338a11ec5370f31051613e819f10721a8c0a282dd03ea4574154876b2826398c34142359e4606b47e5420f878e0f1452f420b8582131413b420996ee2d6459d8a790d6e2aaa0dec71109a637bc0de41eb951207ac53542038eee155a0f4c7c116ca07a41018b770b7e003c585817126da22cc8fe820914a22f5457742098de60b4a101cb7716ca003c585873f151d07a65968b6503d22bba0f5c6f90c3a05c436f846309ba2d044578879116a255cb6d9695149e1c6c13882730cee52820f4c00f16160c6c1db81e9151e1f048b78b7716a2132c11a8dc314a107a613880fd08e9078658a86e7159d01ce7728a8e804b009403941c786ba43520d8c52703d5067616d92ac820b01ec0ce40058092001470140ff8b724c4c59e40c18d9a1b5c06040dd8d9a1b5c13f80c1890a1332012c1c70049028621a8c96804b00946f081b11d95025e1848390808f025c02340958b36029203fc2fd0cad01e659e85df00e71004522403f80fa4554986400b801600fc9b2827923020f742759479041e08248e5831f101e1acc03595c502ee5a4c4f6832b071e0a24392807907be178442e812b031233940f485fb0bfe036411f807f01a602141c484c7083203b463c8d1b00e501fe6e2803501fe023421284d080e732e44878e6b00e6373201fc31f2b8a09e41bc818900f21d22005c06b007e002413c8387001500665678019164d002e25b85b700fe4b342e2800906260254a3c87a504f203040b180a706f2000440781cb06e6002c18280a108de080c0c28189239a0dac08a872d236e0374627958903c103760538001073a0ed41cb83230b460dd434f81a90bd2093c79f40af87b20fda03fc009172e0c4c03f809582c616b203fc4b704f20e1c5798a9307822b1c1bd8315165e49745b483eb0a1a4a74105961d16aa2e443c582f0807f03ac004c07f007e51bc25b800916ca2cb457785cb0efe51bc5b286fb2355002603f803f28de037405780dd012a01fc01f8105096e099c11e8009159d099e33e866b28de203c56c8b5f062a0f1437894f5081a244ca8d85e510822cd45db878b043e199c13389a2847b1dcc68440dd80fe1dcc08286fb007e51bc25b840506f659f45674095820a01fc37d803f28de12dc1448095080a0e0c1c0837b0b962b3c4ba897915ce237436f861d0ce6245446988b512ae194c8f3871d0572136c2704095a8de02bc3398095164d02be205853f078a2b6204ad46f15ce2d841e286d080ff003c08284b7172e2cbc36f807f17222bcc1bd9623012a57d454982ed043e0f2c06e407f801e04145cb803f001e12dc5978af300fe003c25b880f04f21e94335867d17121bc420692f307ba20cc156407f8ef2003ca378b6908c6497440782790f4a565c47e88ab015e136411e8b550a2601fc471816d1712511437885aa815f003cacb8903116a21e436f846309061c6c35280af0d5a0bb40f489250ba6144c5aa4105801e12dc5618a9f158e109c555842102f61ea42dc810488432b0c25b8421153d109e25b8a9f158651bc210c00f158e1dcc37d967d154d10363aa875d2589102e37d85cb1e6d10063098f0687f339f48918e7d0bba003c1fc8c4f001e39f4ade8401014624bc8b795548803066c1e7955487f350740cc81172bf10d565708ae50c650bfe1aa82fe87e3454421684fa82bf1bec5ad8be882a3209c6ef83f0829b50740af414782a2051c0a68ed7283a39d21fbce3b066e374a1fac51d0d82395c0e08f4487e352fc76443d5892a06e20e3c0250366071c6eb43d194322dea1e6c12b09f90f2608e8e790f9d0f0e52982ef152505f601e800126ca0c1c2af8dab02fa08346df43bd89ae5c9426643b9840e000a1dac43f0bbd031606284a484eb3084a6e83a281bb09d406e403f8e2e00fa007c717001d06ee38b81ba80a71c5c1dc40018002014a060c0c100a500f601e805285ff1c5c17f43af9cde014a053c0a700a50b0e161805285031c5c14043938e2e) (q (ReplayFast.packedGroup 6 0xca6c80b7072a0ca40f8857b052a0f8c03d8a2a8013011c004830105fa4d9496f92c9064e1da41f380eb29b21bfc2f0804100061e942fb80350bfe17ec1f1802d047e00fc0c4805f011e00dc4b29015002a369414a8a2a802b092400a8a2b052a36c42228dae802b00ec00a8fcb293236ba00ac03b002a3f3a01bc23f1f7642948538f111b5241f480480e7088a012c01b9358811f08fc03d84c5098e105c0ff83fd18f20ce40768511011e00ec04b83352151025e7d980152111023e7cb8d872026039c01b922680f70e540a883350661017ea6c8327006a1d743aa85e1025a139c680808906a208ac07692cb04aa31e424f90d11fa6424480c8db501c632ca01fd4d925be0c9c2fb803505fa0c0c1f3800303ae257429a840902b500b602380090dfe0f8ca6c92df064e17dc01a830105fa4d94964876906060f9c17680eb0082000c035941d23861a5c31582a112ba2b0c2348a05005a35c41ff803f04621bdc04786a72c2a074455a40478dfe010400181dd008e0094916941d2b1202043b5800b0c562574249815a808f010403580a3008e017c06994d911aa460436680c90181017e03d936500821bfc0ee80470c2e562400580eb0146000c0ff80f105aa0f8c18094d9016e4b7c3aa875d064e017c08d80fb06ae0fcc08c864905421a9c7e98d9521b9011e02087a50c1e5c9425c92df00f61d543ae832f0eca010430786d5001603ac2778cbb2e4a1c549b280a309b20774031816d000601ac17681ff07c64b7c15f875d00be046c0af840504962d540948b970dc62b1a020c047012e12a40204097808e030c04b91d103ba08e2061c047283a10ca04bc0470006040430083d6808f4d2c482911500d61e948e885f7074a0e9c02f83270d9a030c0ea9343059e011c04b81210bbe1ebc21588ff01f2041204bd11501860f9c001819326960e941d386c5120a1d542fb805f01ae0fccaf584f9052228bc0c88d6123a24d0c1678cfd189a011c0ea81d90eba13543d784b52332360428080971a220acc6978445102e310c7f0920505ce032c6a840d7818647442fb9343074e1b5c36684d1074e1b3436b91d10bee030c9a182cf074a1da402f83fd01ae24143ae858d2332306c0c9819107ce33f40018cc903aa07641a396ef07ca453c6978565108e317c43b86070f2203845bb8d510409035e24784d081870e9c36b86cd0d8a0e9419387690bee017c8e891150f4a00c406180d7032e55541eb81390d2e02041fe849d0b25035e9a5941d07ae23546be40c383360664aaa8124816f362c93583e88007000c035816a813b4aac916832907d1020e36b86c502e650d425180c3031210241d48748805b00b48e8922d01120c0417e936525be4b243aa800104fe1e94a69831105361c3c236848b073218aa03dd36500161bfca6c827f03ba0fa407481e32c1657b479785ad0ed60d9c9f3819e807f09fc3d2848b0105002696f83270ed253649b2827f0f4a12a4300800b07d203a438a843101a2131c26281e3071a00d41fe81610225000e04e80030ba6100c001d2df007e02741d991ed01ae4744051832701d6002403d806b038a017c1928769238605b4125936503ea1bfc46a8715083a16b405b819f045a0fa418081192512000c1fe4119897204643b540b7a386013c9b2827f0f4a0624041844102a6122c3b5833b066e02dc73195ed200900269b2800880f71da406b84c5007e02748e880a300be131c1fe84310e2a12a413f87a500f6044e0cf848b12b901ee3b480d700d647b426283b3007e02748e880a300be131c1fe87a504fe153438a84a9064e03ac1928755238605b412593650386000c1bf83eb078a242c5704003864e1d743aa83b30f4a0ce4001807b0226021c884835b02532bcc56c8ad702522b3a06bc03f04fe0ecc06b81450755035e04e83b304fe1c54175887f08f6076c0b9817725be53642d68035083a1da412a842d00060ff489d8338813b47b401f83b300d6474404e80d7238601e206bc09d07664744201817302ee536401a841d085608343d7409d813a01ac01f83b323da474400581c503de07dc8e185df01ae08b613f81e326ca4b7c02792c907c612220fbc09d007e0ecc0fb840281af01ac8f685df076600fc8e891c30146002c0f7936503ea4b7ca6c83e90ed2017c935846f035e062c06b82d724a614d20d7c3b30459027601f83b323da4744005806b03de4d940fa827f0f4a062404e808302e6063488c94d9006a1d543b48d0109f206bca70848b140a14e42638425238602942c0822da49e054c0d58d04835f4d9401f83b323da4744005827f01064464a6c809d02e600d43aa8d0109f2062403581ef03ea08b41ed81af0716177c38a91fb0f5d08b613f94d907c603a607483e88107027413f80c72c62504c04194d90af1083638a827f0f4a076c43f84d109220cca0fbd4d923a205cc0bb92df0eba4d9414380350b0e5074b028066807f47b401f41f5958e0f1454a403f876609fc01f83e7039a4d9403581dd23a205cc0bb816d030e06140c192df29b21afc01a82b10eba1da4a6e81c503de27ac2ef80670ad60f940fa83c516d24a045bd41f58ad22a520f7d25f07a1071651783c514a5070e5cb83c515dd05ae1078af307822a4a0a7c9490721051633c83d681d3078c2bc4091848e024206fc65b1dce06b40e1407f8632) (ReplayFast.packedGroup 6 0x2cd42e1801909ba39f403390f10f76432a033c56d1669017e2e485bf1675014e026879900321f0402981e908fa080c580405395b611f4577404d8f820132028c3c10735012e2ee87890095013602685d92b7a0ecc3c480190e22447cbb4847102da0f3c27483bd0a1e106c03992cd039e1a8c02888cf11a2213c47284071ce22c2a028c22712122bba026d5bd003201441e785dd00321b7c0268b5914ea13740298ad903d217cc5b040518bba1b7c580821309ba014c565844703d1013600c804d14f20a040f5404d87661b7c13886fd259a47d407e853b115d007e5158a5711222aea00cc019165e01ac57a8acf003e2cb2025c4e90a1d01262db936d02da1d6200ccacf00921e9c596844d001600e451b8a6b00322244593951b0cc22c5200cc01901d62c6200ccacf00921dfc3d38b2d089a00e453587ab1226229c07a800100322a7c01e81c9243a2c5c335817b07224d6a00ccacf0f56244c45388410efe0064acb8eb706f606d43358b1514da4b52024c003083d011e10d8eed02ae0352022c31d283d01067bc8f19036e429a01dc3f90e4900d60b38234803b0084392809b0afe00ec2d9804102f606340c5859f02ea1454b9a92cd09b20074a7783a0803b008400093032662136400e83e92a520e8200ec51507b2007441c92530089007626c8ceb0ad61e8c023863b01a6067416e82df003a0dcc25581570d46113410e8b6d006a35da023c6a307a60b0420a80ad1d260eea022c4d9006608cc0fc858e8083026c886857e807f000406a403bae7a15fa01cc3cb002900de250809e80431364010973b0bb653143ad85b300710086079800f0bb6136401d94b7004e062c01b87870f465cd423892f9085a0084bb48e7d127e4b3435184dd007e0f645898812807703cc01b97691cfa176c49f878709b21c44a73803b06924c2c1ee83d9259a4fec691857d047e555426e84e3159a00fc0d082a5052633b201fc4dd0b862c5201dd7690f0e167401cc5db259a0d2447b4037806e03cc2ed94b7007200ec26c85db0e22539ca5b874d008245bc98192ac8073009c07985db09b21c44a7394b7031a05d4238973525f21e8c01f875d2e2a0d6401c84290b1e07b40f981df08be036cb04804526620992022c5db09b21c44a7394b7007e1d74020d3e322de16a201cc5db296e470c96680f31cfa00e201fc0f3001e52dc2ca8e7d23864b3426e81e115e900ee9668e7d238600e626e8b150b8615b4058403789b2176c079847125f21d6c28a851b2e2a39f4aed83dd259a13741a48b15162601442e184ff1fbd00d60d681431d220d8c6af8f171dd2318c2f3804d244d00b6aaa814c800b006c00a83cb005a55540028e751ba6068c734818d1d4d001600a802d0796555400d83dd000a3ebc0d38f6d031a41ea002c01507b200b401a83cb2aaa006c1c78037028e00eca2281990dfe001401f8f5a800b0934072803f000a28ac01c828f18163d849988214807f20043fc8857076100ee00a801b07b200b41e59555006a00dc0a3838f007600fc515828f137651e402081a913ae38aa020c04514ad00fe76b8e1b13ae040c3f8860929ba288201dc02d031a005400d83d90796555401b95891fc6093400d814701ca43e401c80491cad00de2da818d214100d600a83cb2aaa006c0578037066e00d42da4037803639d40d18e69006b06342a2402d8036065c00a819f0dfe05ec1cf806b0f4a1c9415e85b680370f7c00ac00900d600543928000802b0024020806b002a00b400d93652302507c01e86cd05060a1469483e9255600dc0bd817300f205fc01a403782e64d948c0828501a602141f4803d07220a0c366941f063e0264001806b006a00dc34f803b0172030201dc7a5098e05ec2ef83b50b0e11a42578f53259900de36b86cd236e10b429480dd012a485200dc02d002a010400d80a329b20fa446a92ad04fe57fc96f81f90b5a537c19383b8803700540ed802d00160024020800300d61e94a6c83e9016e4aac1ca80250036054401d8247051e28bc2fb817b02e601e40e58035138610ac3d788ff01f2451c06c857b08c203bc17d8091026220bca118e44805b00540058009008201f41f294d902e6061c0ea82c9005a15ac6c0803707ea15240e5879511fd00de0c1817b030a0734001806b299a09fcaff94dd05220a845558a2d0a56288a016d4d90bee01040b980350592061c0bd800b030a01f4004800300d600b4a66827f2bfe4b7ca6e875d0ed20a4403380ff259a28ecba0402da9b217dc02081730306061c0bd83e500fa0054004800300d6076c1fa81cb0bbe270c11d8e9b211a090c854825f08263c9a00ac06b0e4a0026020800300d61bfc02380090bee05ec0b981dd01d6536401a801507d217fc955800b13ee555495688d523020d140418013052202aa00ac00b0082002432b94d90bee05cc01a80eb03ba011c0018321013a005401680b707c617ec198807b0142074c56182a30f2203ba016c015001207740758041013a0c8432b80470f4a026418f8521087e0a8c05083e301de004c3c88330802b03ac00483290082195ca6c85f702e600d4035846f002a0c7c8c0831d0d9a13cc03684d0802b011c020800903ba03ac04e83290cae53642fb8003016e00540c49631068603dc150833104c617ec0778ac30f22028200ac0410012195c0ee80eb013a)))) (q (q (ReplayFast.packedGroup 6 0x1d6007925c80e7003c50a406d801e2e22030c00f1421017e007878c80b3003c1e94051801e177a027c00f15e501360078b968097003c5494045801e2d52020c00f161d00ee0078b90806b003c5294033801e2da2018c00f158d00be0078724804300541ec8748803f0dec3bc822325a9003e07987c10066007c01787bb0bb607a4018802f0bba007c01080330f821eec2ed81e90076470c007802f004200cc3e087bb0bb607a40868a6e801f007c0198021005e003c3e087bb0bb607a401d84bd247e4b3403b81a5006900ee018803b021a3c6201dc1ab006b04347e04031821a429a017c021003e00bc01883cf2616013c22d81b3035a3c42018c021003e00bc31d81650f8200ccb928acd259900be01787c10042554c09e91c3011200c40cb8199079e5554020402f8e221f040198021003e003c3d0878922de00d4a0e802f007648b40448081008a07940a094e6808b045cafc80a907aa3da201dc02122de003c00f80330f1200d4017941d0f82065c0cc803b2d8210a4020c2bb037900ee3c480210aaa06ec0de4035a7c618ec2b181650a3248e2019c021003e39f43e0803b26064cc438885dd22de37bc93a808d02ba18ec9568164804300843dd8021003e177473e85db03d20754019813d0082061c85b403383ba0432010c3df0042075403d813c8043007c0ee800f051a56f40c3920707f642ea00fc00f003e013401987c1017600841a4875d0eb616941fd83e5069e06440c183df1935008601987c1259a003c01080278b861e62010c04d006639f400f87c10176008429387e48043009c02680331cfa007c3e080bb07b21ccc1e7800f0a4e06c4b929239004243c2013c033003e02ec02687110f8224fc0189319004a1d743ad804500960084a6280270b3e0e4c0c5834f06a6328c02880350e7101461f19725228e14c2025c033003e02ec02687c11cfa003c1fd80378a4e071a019c04d003e1e24985804b003e01343c4930b0132003c3d081e90e221f041a495bd05020f641ee87330066016422786b3283a021c391832f069657e421585b7017e00dc0288b9880b31ccc9e68561069e10a402c8201247212e45ff405982560c3c04540338e66026401d845126064cc42db8def24ea00cc5a688e1069601b405e821700a31bbc252404d8f7656f402687b3003e1eec3e085db03d2003c3d08e7d01760434966809900a222ec45b889500e61e64349881b117a2b2a028c5b900a217b408f87ec809b45bc73e801f0f761f042ed800f009a1ccc05d92cd0b72149c3cc869300a222ec45c88951156206ca8a8171159501462dc85ed039a016491c8d68809b007c04c87a10f6619641f287bb0f82176c007805901a208842938d68803f007c028804d0f4211ac2d987110bb60422028c01f00c201443d3800f00ce1f04580933b041101460078061003e017c54d800f15f61e9c033933b03d22994565805106dd017e02f800f0d25017e2f0805f0f4e003c033933b02e201d45518a71062e214203ac7a7001e019c99d81e90406297c35b8a9480c31a648b7800f009a1774ade846704b20ecc0f48ee512321a8c34981cf0c3a19cc1f68acb0aea1434211401f801e01d42f08061001e02b48b795bd05020ecc2f783bb0ce6007c1f6807280f71e242ee834880c301f400783ad010602b42b88061025e1ddc02685c316621f248ec807b112605b445595148107003c03a4061801e01d400783ad1cfa170c03083bb026a1422030c00f075a39f403e80a10776018409a808307c63bec518828f010a09747714085801e0eb42e1807d0f4e019c73e87a11e820f8c3db8467097a3bec341828f046d020e09a83b707b23c92030c00f075a39f43e080ad10ce01842e18135076e103a030ca9b1d6e0dec47d8cd719a6018203ec00f075a39f40ee886707ca01f40568a9b0ae24ef41be83ba80fb003c0ee8867075a39f41ef80ad0ae24ef48dc83ba80f7003c3e088671cfa01343d0807b00621edc03e81992aa638a203ec07d0a4e35a4aa981972aaa110c16694b107d101f62938a6e80f739f4026800f0f421eec1e783d90f720eec03d83e1027e554c6068253032d01ee135857d06f61a8a026c00f009901d63e0886680b3177c3dd802d014204340f4402d8afe03ac2bf860f0c0a17ec6c08e6d00ea00e4005931f00b2257400c826d005a037a03ac57f0bf61f0403a83b300c615ac03d87150d261e644db8b330df600642e3841b251101ee2bf80750f820f4a03ac57f1cda398c03d8d8100fa01d42fd802480eb018c00a80830146060495681110bf618143078075010a4f94a3b86ef17323594351808f07b501d603180150106361405185fb030204446b3841127ca0fa442e926b05a21a8c03a808f854206cc0d740858032037c96980c6810717ec059407d8afe3604acd85fb006101ee03d80eb0afd01ee03d8e7d000d01ee0b485852bb20f942bf913d0bf63cbc1f183d90176356c2818c490e32117203cc2570bd2068c733406d8de60312035c50d0b7a24aa033c04d136d014e031824a809b1f0496687c100a600840268e7d0032019c0dc813d0e22176c3cc85270b863d0409a8aef0baa599c573853d1175019e3e080530042013473e85db0f32149c34640538f8201340298afd16b22b6459a9683076e019c0dc813d0ada2cd42e18e7d081d019e56c83b716b2) (q (ReplayFast.packedGroup 6 0x24543bf800f16ca29d45208747256a19ac2028009007a51e417282c316c1003e003877f0016006c01c92cd0b8a005c00989170fa224444558913114e222c48a850d05e601ac55c800f0f621ac40b69445006a2a3c52881072e1e0b0c5c64035800e4b342ba91270a5e49e40e48965162100c600392cd0b8a005c00989170fa224444558913114e1a4c8838035113201ac018877f131e264c358857525da449a021c00301222e12020c0070002507a01fcc29259900ee0ca834e806b000c1628c61159500c601880028067000c1628693039200c655c81711615007e0018ac31546546c54a4013917e000a004c0130f95000e026804f0012011400f803b00fa020c28580390006012c11180330e0251bc0bd87a90b3215fca228087047600c464f8e528067001c03e80390096000c0268009008a142c00f805f007600fc0ab804f00ea394c0188041004200f4164846500ca020200fc007007e00041838009008a0134027807d000600f41b780308013001c021803f02ae01f4004801f007609843c582d905ca01a43bd401f800e002400c807d0072012c001804d009e1de401988431206007c0188041007a4b34b8880488067012c021803500aa5c640194049800e000401f815703960352004c00700fa00e40258003009a0004021804f28ba01d4019850d0012012401d8e530062004c3e5818f06c10126003830b007d0026003807d28ba00cc28680750072012c001804d008600fc0ab804f009202f402e80090062394c01d82610e8a0b92004c007007a004c004405d800e00e402580030002013c3bc803f092e06541838021007600c430e8223062a0dec8ee4049800e0b2a021c00b00f900fe03e800b0086001c024803f000201f401e80210f96062c9ad9445029d0126036803f0086013402092cd0132013c03e803900420c7c16487cb0e02012ca0e808122ea02744fc803b00e20d7a021c01300f9010600380ea807f0124022804f00620c54046806d006a01341bd8779008201dc0018043043e0db4421922f007e315a021c0070062013c026837b008201dc01c804b062a000c32e803b036a1de401a93510cd651b462b4041800e013c026877900620dec18a80350dca186c0398061069a2324486883b106e19ac342866f104a20f4426803b05ca087c1b8836d0006027c0208043056e1e7c137833d02161f7c14e829703ce0be41f780932a050126046806d0092013c01a8031009a0d3441b883d00a61164020405380061f32024c05d006601dca378651259a00642b68452808700c4020803500ee4bea01fc66b0cde4e9401d402f800e055c0e5812704b600fa016c12d0541008e321911e802f000c162401387b20052007c58b0091002639983c8800f001c004803900f90026003804d005e012c004800f009e027c009800b006a198478d803a8013001c017800900164f940334009800e005c019804b009a00d404d80130006013c78d803b0012225c33080450106206a004c007009a004c001804f1e3600ec3bc802f00120f7441488b5119a261410f866b0cc21c340168045012e1994289841b0a86226c42287cd006202ec0418efa802701f4003c02f0026001c58583bf00a64bf40118911151e22ac42789010085014e2e580428047008c99d80190026001c585802f0532010e0318b648047004c0038b0b0df62944137801716ca05c4476401780c600ba003c02f0026008c1df800700c653d44888693243e0cfa003c023019a005c517802f00c6008c0098007005e077402180a90031008e00b8013000e1bec01781dd1462008c0318043014a0062011c02f0026008c16288dd1226229c4208a9b15961f34acb959d15f5005e00982c5002d008e2e58052802f004ca7a89131222229c427801700461a8ca3e95971595008e00b94f51222213c4898841002619ac33986a3039e51f456587cd0045005ea7a8913114e1b84009801706ee052cb4496070cd6073c011d3a50f31005ea7a8915116a004c003802f002e0064011806f0cfa02462588b0280df53d448988a70026001c01781dd0c9644442b585330f31008e399809903ba1bbc011866b23ce136408e94d105ee534c38140238dde02643be8645017a534410883cd033d005e01780130da2018c3494013800e00bc01c80030e02002c00994f5122a244c45a8895002e2b6453a8a411e3626145b0866b274a003c9198b34802f000c0058039002653d44898895122a234c01785cb0156006400b8a1b145e48ccba98a3d26e6293200bc02f000e00e4001800b0026002405580190b9653d448888ab12261dcc37d8023128a297c037850d0b96229c42087730f360dec36c85f925aa565c9db81330d6a187c3108245002e05bc2cb406f801200e40ee8a57063e09ec0378a8107b21f2c048811d04220f32011c6e107ba00bca7a8913114e245445a8829104a1dcc37d81dd0bc2277c177898500463eb4163868908ed02ae00186d081530a6434940a596161b1c57e40a1a59a022c013405380c62bf2007c00f00a5027e007816a813b003c0f7409b801e0f0a04bc00f037d0256007817c800f003c0034091801e08ca047c00f0229023600781fc8117003c2a94089801e0b5a043c00f0abd0176007805c810b003c0a44071801e01c2041c00f0275020600788e680fb003c4db407b801e029203bc00f0829) (ReplayFast.packedGroup 5 0x3404083b3259a004400c85b300062b5429382f50f5a001448b8799026e1a4a002c00f07be00340408011003216cc028808b001615fc85c8005230e062c3f24011801e003423c83b30006007c009879900224dec01f4013800e4b34007800d07be007c293800315aa02042bf83d90766000400584af011651143d68913122e072c42087d10bd617b426c80470026461c0ca8eaf05563974517805314a1004e26c81971d2a504c03c833b0a490046001879b001a149c56a800f07be11e4040857f07b20ecc96687990a164bd42e785c1007e048c489832d102622544788ead0d523112007c00300220054007800d259a014405d80130afe1e6429392f521a6073400d401180220f940068f1500f6003c02894b1002e006e2cd8d68802f00342934011800e0034007805108e2005400083e903aa36043518011011206441124011801e006c00b801100260a82008c00703960004a6e827500220b841d184bd054d006e003800107d20054042801b030e060c351908d21520cdc74d401b800e00540428017001a00041f48d81277a075400781cb199a1a8c00d867b2686055c0158029043600b200dc00d0035005e003800d00020fa46c093bd03b2003c66681630416029c00b801b8a4e34ba00bc00700020fa40ec8163001e0034666820b014e00540428d81277a061c0c18185051651e4846906b2152434c74d82af04be13b40aa83370709003e00a8007001a0004966800f07d24ef46c08017004e149c6374017800e000400783e9002e00346c093bd259a009c2938e5521aa07047a040178a46061c0068d8101124b3405188390d46009c31a400f800e003400083e5002e003c1748adf02d2056408780b506d1005ea588024801f003c00680a0801f0f9400694b1006d00360038001259a003c006911f2e7a175c00b83e91e5e4aac95380250daa004c02b4017800e003400797190d46448c88f818b0a2a175c23887a300020f6402c84c10582055c103821906d2005c998801d0a9e0d046d34017800e003cb8c80590982086423887a305820f6400686a30bae5cf49668acd00fe016a009c017000500360038003001e000496681cb2e325cec88f976922465cf42eb8aa502f205d40c585c5001a004c11487af00462f1441c862907b23a5a009c007001e175cbb497192e7a2a9400192cd0b8a00340ab802f0982001c000804107d20ebc06783a8801b001c000820f00b236ac006906d215636cc8218bb31c99003e0018007259a171400b80131226244448b88a711561f440078aef15b225d44bc87730aea49e428682f316221d7a007c0070062002c01c92cd0b8a005c0098913114e))) (q (ReplayFast.packedGroup 2 0x4966800315aa149c3d689170fa217ac26c8011001600240109553031651143f2935b00a20e4404a89488023001c00692cd0a4e003c1d9800315aa1eb448b87d10bd61364489889511160f7c04087992272106c00887a30b66006494780431bde08bc0ab83a10d5e0162008c00500664b32002c00f07be) (q (ReplayFast.packedGroup 1 0x3c1ec80050e660f7c00680810002002c004831f007a008401d818b288a4d6c1c88949031e02540fd808e8007001c002800f07be0034040857f0766) (ReplayFast.packedGroup 0 0xe03ac00692cd0002009c0014001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36523 : (runProg 6 (evenMask 217) (s36523,get4 s36523 0) p36523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h62 h64 h78 h91 h94 h96 h103 h106 h124 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36523 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z7517,(R u1 Z4 1)⟩,⟨Z888,(R (R Z4714 u62 62) u126 126),Z888,Z888⟩,⟨(R u42 Z1720 42),Z6162,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u128 Z2490 128),(R Z6928 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u68 Z168 68),Z3691,(R Z7691 u94 94),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z5301 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),Z6370,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2679,Z7104,Z2679,Z2679⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u96 Z1213 96),(R (R Z5570 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2070,Z6581,Z2070,Z2070⟩,⟨(R u53 Z2819 53),(R Z7238 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4368 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1409,(R (R Z5855 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2290 u106 106),Z6794,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3014 57),(R Z7366 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3527,(R Z7562 u46 46),(R u65 Z24 65)⟩,⟨Z919,Z5079,Z919,Z919⟩,⟨Z1789,(R Z6217 u46 46),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6950,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3727,(R Z7727 u46 46),(R u65 Z208 65)⟩,⟨Z1108,(R Z5387 u124 124),Z1108,Z1108⟩,⟨Z1970,(R Z6434 u46 46),Z1970,Z1970⟩,⟨(R Z2717 u124 124),(R Z7159 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z436,Z4143,Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5696 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2138 42),(R Z6638 u46 46),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2884 u64 64),Z7257,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4505 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1490,Z5966,Z1490,Z1490⟩,⟨Z2334,Z6826,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7414,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R Z7601 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5170 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6270,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2605,(R Z6998 u94 94),Z2605,Z2605⟩⟩,⟨⟨(R u78 Z268 78),Z3763,(R Z7772 u46 46),(R u78 Z268 78)⟩,⟨Z1146,(R (R Z5413 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2014 103),Z6482,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2739 117),Z7188,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z4228,Z546,Z546⟩,⟨Z1316,Z5803,Z1316,Z1316⟩,⟨Z2213,Z6680,Z2213,Z2213⟩,⟨(R u57 Z2921 57),Z7284,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4636,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1570 15),Z6022,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2407,(R Z6874 u46 46),Z2407,Z2407⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7448 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3620,(R Z7646 u94 94),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z5221 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨Z2660,Z7044,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3826,(R Z7804 u46 46),(R u4 Z346 4)⟩,⟨Z1176,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1176,Z1176⟩,⟨Z2046,(R Z6534 u94 94),Z2046,Z2046⟩,⟨(R u53 Z2757 53),Z7209,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4296,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1350,(R (R Z5830 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2237,Z6740,Z2237,Z2237⟩,⟨(R u121 Z2940 121),Z7317,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4675,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),Z6094,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z6908,Z2454,Z2454⟩,⟨Z3359,Z7481,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R Z7522 u94 94),(R u1 Z11 1)⟩,⟨Z895,(R (R (R Z4722 u62 62) u124 124) u126 126),Z895,Z895⟩,⟨Z1739,Z6182,Z1739,Z1739⟩,⟨(R u128 Z2494 128),Z6934,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3708,Z7699,(R u68 Z172 68)⟩,⟨Z1076,(R (R Z5305 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1955,(R Z6386 u46 46),Z1955,Z1955⟩,⟨Z2684,Z7120,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1222 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2083,Z6589,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z7243,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4396,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1431 96),(R (R Z5862 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6799,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7385,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7569,(R u65 Z28 65)⟩,⟨Z941,Z5084,Z941,Z941⟩,⟨(R u103 Z1796 103),Z6226,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3733,(R (R Z7737 u46 46) u94 94),(R u65 Z218 65)⟩,⟨Z1121,Z5396,Z1121,Z1121⟩,⟨Z1974,(R Z6453 u94 94),Z1974,Z1974⟩,⟨(R u53 Z2724 53),(R Z7168 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4171,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),(R Z5702 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6656,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u128 Z2896 128),Z7262,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4596,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1498 u94 94),Z5982,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,(R Z6839 u94 94),Z2345,Z2345⟩,⟨(R Z3232 u64 64),Z7428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z7620,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z5183,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6276,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,Z7004,Z2610,Z2610⟩⟩,⟨⟨Z281,Z3780,Z7780,Z281⟩,⟨Z1155,(R Z5419 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z6498,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2743 117),(R Z7192 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4247 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1334,(R Z5808 u124 124),Z1334,Z1334⟩,⟨Z2220,(R Z6692 u46 46),Z2220,Z2220⟩,⟨(R u57 Z2928 57),Z7290,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4644 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1575 u32 32),Z6042,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u15 Z2414 15),Z6886,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3319,Z7453,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R Z7650 u94 94),(R u4 Z155 4)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6329,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z7065,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z353 4),Z3830,Z7821,(R u4 Z353 4)⟩,⟨Z1180,(R Z5502 u91 91),Z1180,Z1180⟩,⟨(R Z2053 u39 39),(R Z6546 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2780 117),(R Z7217 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1361,(R (R Z5837 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R Z7333 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4683 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6118,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2472,Z6912,Z2472,Z2472⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7528 u94 94),(R u1 Z15 1)⟩,⟨Z905,(R (R Z4729 u62 62) u126 126),Z905,Z905⟩,⟨(R Z1760 u106 106),(R Z6196 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,Z6938,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z176 1),Z3716,Z7703,(R u1 Z176 1)⟩,⟨Z1088,(R Z5311 u124 124),Z1088,Z1088⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨Z2693,(R Z7128 u94 94),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,Z5675,Z1231,Z1231⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6602,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7248 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4414 u62 62) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1450,(R (R Z5868 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2318 u46 46),(R Z6814 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3072,Z7395,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R Z7584 u46 46),(R u65 Z32 65)⟩,⟨Z956,(R (R Z5113 u62 62) u126 126),Z956,Z956⟩,⟨(R u103 Z1808 103),Z6242,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2581 u58 58),Z6976,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R Z249 u14 14),Z3739,(R Z7754 u94 94),(R Z249 u14 14)⟩,⟨(R Z1126 u94 94),(R Z5405 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2005 103),Z6461,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2728 53),(R Z7178 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4182 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1293,Z5789,Z1293,Z1293⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,⟨(R u128 Z2900 128),Z7272,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4608,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z5994,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2378 78),Z6851,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3237,(R Z7434 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,(R Z7627 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6286,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,(R Z7023 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u103 Z323 103),Z3787,Z7785,(R u103 Z323 103)⟩,⟨Z1161,(R Z5473 u91 91),Z1161,Z1161⟩,⟨(R u103 Z2026 103),Z6512,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2748 117),Z7196,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4252,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1338,Z1338⟩,⟨Z2224,Z6718,Z2224,Z2224⟩,⟨(R u121 Z2932 121),Z7298,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4658,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1594,Z6058,Z1594,Z1594⟩,⟨(R u103 Z2429 103),Z6896,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,Z7673,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z5283 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6338,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2669,Z7077,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z366 68),Z3837,Z7834,(R u68 Z366 68)⟩,⟨Z1189,(R (R Z5507 u91 91) u124 124),Z1189,Z1189⟩,⟨(R u103 Z2059 103),(R Z6552 u94 94),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2786 117),Z7224,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4352 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1365,Z5843,Z1365,Z1365⟩,⟨Z2248,Z6764,Z2248,Z2248⟩,⟨Z2999,Z7348,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4688 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z6134,Z1680,Z1680⟩,⟨(R (R Z2480 u46 46) u64 64),Z6917,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,Z7503,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7537,(R u65 Z20 65)⟩,⟨Z914,(R Z5058 u91 91),Z914,Z914⟩,⟨(R Z1764 u106 106),Z6210,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2507,(R Z6942 u46 46),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z193 1),Z3722,(R Z7719 u46 46),(R u1 Z193 1)⟩,⟨Z1099,Z5334,Z1099,Z1099⟩,⟨Z1966,Z6422,Z1966,Z1966⟩,⟨(R Z2713 u124 124),(R Z7134 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R (R Z5691 u62 62) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),Z6618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z7252 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4486,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1471,Z5923,Z1471,Z1471⟩,⟨Z2322,Z6821,Z2322,Z2322⟩,⟨(R (R Z3078 u58 58) u64 64),Z7403,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,(R Z7592 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),Z5157,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z6258,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z6983,Z2599,Z2599⟩⟩,⟨⟨(R Z254 u14 14),Z3759,(R Z7760 u94 94),(R Z254 u14 14)⟩,⟨Z1130,(R Z5409 u124 124),Z1130,Z1130⟩,⟨(R u103 Z2010 103),Z6474,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2735 53),Z7183,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4187,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1302,Z5796,Z1302,Z1302⟩,⟨Z2198,(R Z6674 u46 46),Z2198,Z2198⟩,⟨Z2904,(R Z7279 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4616 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1566,Z6010,Z1566,Z1566⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨(R u128 Z3246 128),Z7441,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3601,Z7641,(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),(R Z5208 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6302,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,Z7034,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R Z7791 u46 46),(R u4 Z339 4)⟩,⟨Z1167,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1167,Z1167⟩,⟨Z2030,(R Z6518 u46 46),Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z7200,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4283,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1344,(R (R Z5821 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2233,Z6728,Z2233,Z2233⟩,⟨(R u121 Z2936 121),(R Z7303 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4667 u62 62) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6078,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2439,Z6904,Z2439,Z2439⟩,⟨Z3352,(R Z7475 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3675,Z7679,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R (R Z5296 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6353,Z1924,Z1924⟩,⟨Z2674,Z7084,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z373 68),Z3856,(R Z7843 u46 46),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R Z5556 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2065 103),(R Z6562 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2807 53),Z7232,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1396,(R Z5851 u124 124),Z1396,Z1396⟩,⟨(R u42 Z2258 42),Z6784,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3003 57),(R Z7357 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z869,(R (R Z4703 u62 62) u126 126),Z869,Z869⟩,⟨(R u65 Z1700 65),Z6150,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6923,Z2485,Z2485⟩,⟨Z3418,(R Z7512 u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7518 u46 46),(R u1 Z8 1)⟩,⟨Z891,(R (R Z4716 u62 62) u126 126),Z891,Z891⟩,⟨(R u42 Z1726 42),Z6170,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2491,Z6929,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z169 68),Z3692,(R Z7692 u94 94),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z6374,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2680,Z7107,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1216 96),(R (R Z5575 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2071,Z6582,Z2071,Z2071⟩,⟨(R u53 Z2821 53),Z7239,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4376,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1410,(R (R Z5858 u62 62) u126 126),Z1410,Z1410⟩,⟨(R (R Z2291 u106 106) u124 124),Z6795,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),Z7367,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z7564,(R u65 Z25 65)⟩,⟨Z935,Z5080,Z935,Z935⟩,⟨(R Z1790 u39 39),(R Z6218 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6956,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,(R Z7728 u46 46),(R u65 Z212 65)⟩,⟨Z1114,(R (R Z5388 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1971,Z6440,Z1971,Z1971⟩,⟨(R Z2718 u124 124),(R Z7163 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z440,Z4153,Z440,Z440⟩,⟨(R u121 Z1271 121),Z5698,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2140 42),Z6642,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2885 u64 64),Z7259,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4506 u62 62) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1495 u94 94),Z5970,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,(R Z6829 u94 94),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7420,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3577,Z7602,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z5171,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6272,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,Z7001,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z269 78),Z3775,Z7773,(R u78 Z269 78)⟩,⟨Z1151,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z6484,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2740 117),Z7189,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4240,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,(R Z5804 u124 124),Z1322,Z1322⟩,⟨Z2215,Z6681,Z2215,Z2215⟩,⟨(R u57 Z2922 57),Z7285,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4640 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1571,Z6030,Z1571,Z1571⟩,⟨(R u15 Z2408 15),(R Z6878 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7449 u46 46) u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3629,(R Z7647 u94 94),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z5231,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6318,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z7048,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3827,(R Z7812 u46 46),(R u4 Z347 4)⟩,⟨Z1177,(R Z5498 u91 91),Z1177,Z1177⟩,⟨Z2047,(R Z6536 u94 94),Z2047,Z2047⟩,⟨(R u53 Z2759 53),Z7210,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4306 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1351,(R (R Z5833 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2238,Z6748,Z2238,Z2238⟩,⟨(R u121 Z2941 121),Z7320,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4676,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6106,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2459,Z6909,Z2459,Z2459⟩,⟨Z3373,(R Z7483 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3483,(R Z7525 u94 94),(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z4723 u62 62) u124 124) u126 126),Z897,Z897⟩,⟨Z1741,Z6186,Z1741,Z1741⟩,⟨Z2495,Z6935,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z173 68),Z3710,Z7700,(R u68 Z173 68)⟩,⟨Z1079,Z5306,Z1079,Z1079⟩,⟨Z1957,Z6390,Z1957,Z1957⟩,⟨Z2690,Z7122,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1223 96),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6590,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2843 117),(R Z7244 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4408,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1432 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6801,Z2295,Z2295⟩,⟨(R u121 Z3039 121),(R Z7388 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R Z7574 u46 46),(R u65 Z29 65)⟩,⟨Z942,(R (R Z5086 u62 62) u126 126),Z942,Z942⟩,⟨(R u103 Z1802 103),Z6234,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2560,Z6968,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3735,(R Z7738 u94 94),(R u65 Z219 65)⟩,⟨(R Z1123 u94 94),(R (R Z5401 u62 62) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z6454 u94 94),Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z7173,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4172,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R (R Z5703 u62 62) u126 126),Z1288,Z1288⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6657 u46 46),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z2897,Z7263,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z711 15),Z4600,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1499,Z5985,Z1499,Z1499⟩,⟨Z2346,(R Z6843 u94 94),Z2346,Z2346⟩,⟨(R Z3233 u64 64),Z7429,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z7621,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z5184 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z6278 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,(R Z7005 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R Z304 u39 39),Z3782,Z7782,(R Z304 u39 39)⟩,⟨Z1156,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1156,Z1156⟩,⟨(R u103 Z2023 103),Z6502,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2744 117),Z7193,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4248 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1335 u94 94),(R (R Z5809 u62 62) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2221,(R Z6694 u46 46),Z2221,Z2221⟩,⟨(R (R u57 Z2929 57) u58 58),Z7295,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u15 Z730 15),Z4646,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1581 96),Z6046,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2417 15),(R Z6891 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3321,Z7455,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R Z7656 u46 46),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R (R Z5256 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),Z6330,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z7068,Z2666,Z2666⟩⟩,⟨⟨Z358,Z3832,Z7825,Z358⟩,⟨Z1181,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1181,Z1181⟩,⟨(R Z2055 u39 39),(R Z6548 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2782 117),Z7218,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z595,Z4311,Z595,Z595⟩,⟨Z1362,Z5838,Z1362,Z1362⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨(R u121 Z2945 121),Z7334,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4685 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6913 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,Z7533,(R u1 Z16 1)⟩,⟨Z908,(R (R Z4730 u62 62) u126 126),Z908,Z908⟩,⟨Z1761,Z6197,Z1761,Z1761⟩,⟨(R u128 Z2499 128),Z6939,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R Z7708 u46 46),(R u1 Z180 1)⟩,⟨Z1090,(R (R Z5312 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1963,(R Z6410 u94 94),Z1963,Z1963⟩,⟨Z2695,(R Z7131 u94 94),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5677 u124 124),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7249 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4415 u62 62) u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1452,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1452,Z1452⟩,⟨(R Z2319 u46 46),Z6815,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7400,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7585,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),Z5114,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,Z6246,Z1815,Z1815⟩,⟨(R Z2582 u58 58),(R Z6978 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R Z250 u14 14),Z3741,(R (R Z7755 u46 46) u94 94),(R Z250 u14 14)⟩,⟨(R Z1127 u94 94),(R (R Z5406 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2007 103),Z6462,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2729 53),Z7179,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4183 u62 62) u126 126),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1294,(R Z5793 u124 124),Z1294,Z1294⟩,⟨Z2193,Z6664,Z2193,Z2193⟩,⟨Z2901,Z7273,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z715 15),(R Z4612 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z6853,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3243 128),Z7435,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,(R Z7628 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5192 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,(R Z7027 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R Z328 u79 79),Z3789,(R Z7787 u46 46),(R Z328 u79 79)⟩,⟨Z1163,(R Z5476 u91 91),Z1163,Z1163⟩,⟨(R u103 Z2027 103),Z6513,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2749 117),Z7197,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4255 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1339 u94 94),(R Z5815 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,Z6719,Z2225,Z2225⟩,⟨(R u121 Z2933 121),Z7300,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4660,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6062 u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2432 103),Z6898,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R Z7674 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z5285,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6340,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2671,(R Z7078 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z367 68),Z3839,Z7835,(R u68 Z367 68)⟩,⟨Z1192,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1192,Z1192⟩,⟨(R u103 Z2061 103),(R (R Z6554 u46 46) u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2789 117),Z7227,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4355 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1366,(R (R Z5845 u62 62) u126 126),Z1366,Z1366⟩,⟨(R u42 Z2253 42),Z6776,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3000 57),Z7350,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6919,Z2481,Z2481⟩,⟨Z3413,Z7507,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7549,(R u65 Z21 65)⟩,⟨Z915,(R (R Z5071 u62 62) u126 126),Z915,Z915⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6943,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3724,Z7720,(R u65 Z202 65)⟩,⟨Z1100,(R (R Z5338 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1967,Z6426,Z1967,Z1967⟩,⟨(R Z2714 u124 124),(R Z7141 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3966 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5693,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2880 u64 64),(R (R Z7253 u46 46) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4488,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1472,Z5954,Z1472,Z1472⟩,⟨Z2325,Z6823,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7408,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R (R Z7593 u46 46) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R Z5162 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z6260,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z6989,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z262 78),Z3760,(R (R Z7763 u46 46) u94 94),(R u78 Z262 78)⟩,⟨Z1134,(R (R Z5410 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2011 103),(R Z6477 u46 46),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2736 53),(R Z7184 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4188,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1305,(R (R Z5800 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2207,(R Z6676 u46 46),Z2207,Z2207⟩,⟨(R u128 Z2905 128),Z7280,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4618,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),(R Z6014 u46 46),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2402,Z6861,Z2402,Z2402⟩,⟨(R u128 Z3247 128),(R Z7444 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3603,(R Z7643 u94 94),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z5216 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R Z7792 u46 46),(R u4 Z340 4)⟩,⟨Z1169,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1169,Z1169⟩,⟨Z2042,Z6522,Z2042,Z2042⟩,⟨Z2753,Z7204,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z4287,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,Z5822,Z1346,Z1346⟩,⟨Z2234,Z6736,Z2234,Z2234⟩,⟨(R u121 Z2937 121),Z7304,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4668 u62 62) u126 126),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1640 96),Z6082,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2441 103),Z6905,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3353,Z7476,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3677,(R Z7682 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z5298,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,Z6354,Z1928,Z1928⟩,⟨Z2675,Z7086,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z378 68),Z3858,(R Z7844 u46 46),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R (R Z5557 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2066 103),Z6570,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2808 53),Z7233,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,(R (R Z5852 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2267,Z6787,Z2267,Z2267⟩,⟨(R u57 Z3010 57),(R Z7359 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,(R (R Z4704 u62 62) u126 126),Z879,Z879⟩,⟨(R u65 Z1703 65),(R Z6154 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2486 128),Z6925,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7519,(R u1 Z9 1)⟩,⟨Z892,Z4719,Z892,Z892⟩,⟨(R u42 Z1729 42),Z6174,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u128 Z2492 128),Z6930,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3696,(R (R Z7693 u46 46) u94 94),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),Z6378,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2681,(R Z7108 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5576,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,Z6584,Z2072,Z2072⟩,⟨(R u117 Z2833 117),Z7240,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4385,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z5860 u62 62) u124 124) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6796 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3024,Z7368,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z7567,(R u65 Z26 65)⟩,⟨Z938,Z5082,Z938,Z938⟩,⟨(R u103 Z1792 103),Z6222,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6961 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3730,(R Z7735 u94 94),(R u65 Z213 65)⟩,⟨Z1115,Z5390,Z1115,Z1115⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z7164,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u42 Z450 42),Z4164,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1279 121),(R Z5699 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2145 42),Z6646,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u128 Z2893 128),Z7260,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4507 u62 62) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1496 u94 94),Z5974,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,Z6830,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7424 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3579,(R Z7608 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5176 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6273,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z7002,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z274 78),Z3776,Z7777,(R u78 Z274 78)⟩,⟨Z1153,(R Z5416 u124 124),Z1153,Z1153⟩,⟨(R u103 Z2018 103),Z6486,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2741 117),Z7190,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4245 u62 62) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R (R Z5805 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2216,Z6682,Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R Z7287 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4642 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1572 15),Z6034,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2411 15),(R Z6879 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z7450 u94 94),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,(R (R Z7648 u46 46) u94 94),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R Z5233 u62 62) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z6322,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2662,Z7050,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R Z7813 u46 46),(R u4 Z351 4)⟩,⟨Z1178,(R (R Z5500 u91 91) u124 124),Z1178,Z1178⟩,⟨Z2050,(R Z6538 u94 94),Z2050,Z2050⟩,⟨(R u53 Z2760 53),Z7212,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4307 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1355,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1355,Z1355⟩,⟨Z2239,Z6749,Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z7323,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4679,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6110,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2461,Z6910,Z2461,Z2461⟩,⟨Z3375,(R Z7484 u46 46),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R Z7526 u94 94),(R u1 Z13 1)⟩,⟨Z899,(R (R (R Z4724 u62 62) u124 124) u126 126),Z899,Z899⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨(R u128 Z2496 128),(R Z6936 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R Z7701 u46 46),(R u68 Z174 68)⟩,⟨Z1084,(R (R Z5308 u62 62) u126 126),Z1084,Z1084⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨Z2691,Z7123,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z404 1),Z3880,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1226 96),(R Z5585 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6592,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7245,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4412 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5866 u62 62) u124 124) u126 126),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2306,Z6803,Z2306,Z2306⟩,⟨(R (R Z3050 u91 91) u124 124),Z7389,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7575,(R u65 Z30 65)⟩,⟨Z944,Z5087,Z944,Z944⟩,⟨(R u103 Z1803 103),Z6236,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2573,(R Z6972 u94 94),Z2573,Z2573⟩⟩,⟨⟨Z225,Z3737,(R Z7749 u94 94),Z225⟩,⟨(R Z1124 u94 94),Z5403,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z6455 u94 94),Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z7176,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4175,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1289,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1289,Z1289⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6658 u46 46),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z2898,(R Z7268 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z712 15),Z4602,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1505,Z5986,Z1505,Z1505⟩,⟨Z2347,(R Z6845 u94 94),Z2347,Z2347⟩,⟨(R Z3234 u64 64),(R Z7430 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7623 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5185 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6282,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z7006,Z2613,Z2613⟩⟩,⟨⟨Z310,Z3784,(R Z7783 u46 46),Z310⟩,⟨Z1158,(R Z5430 u91 91),Z1158,Z1158⟩,⟨(R u103 Z2024 103),Z6506,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),Z7194,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4250,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1336 u94 94),(R Z5811 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2222,Z6702,Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z7296,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨(R u96 Z1583 96),Z6050,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2420 15),Z6892,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3325,Z7456,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,Z7657,(R u4 Z157 4)⟩,⟨(R u53 Z1030 53),Z5278,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),(R Z6334 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,Z7071,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R Z7827 u46 46),(R u68 Z361 68)⟩,⟨Z1182,(R Z5505 u91 91),Z1182,Z1182⟩,⟨Z2056,(R Z6549 u94 94),Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z7220,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨Z1363,Z5839,Z1363,Z1363⟩,⟨(R u42 Z2243 42),(R Z6760 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2981 121),Z7340,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4686 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6914,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,Z7501,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R Z7535 u46 46),(R u1 Z17 1)⟩,⟨Z911,(R (R Z4731 u62 62) u126 126),Z911,Z911⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2500 128),Z6940,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3719,Z7715,(R u1 Z181 1)⟩,⟨Z1093,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1093,Z1093⟩,⟨Z1964,Z6414,Z1964,Z1964⟩,⟨Z2704,(R Z7132 u94 94),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5678 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6610,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7250 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4416 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1455,(R (R Z5871 u62 62) u126 126),Z1455,Z1455⟩,⟨(R Z2320 u46 46),(R Z6819 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7401 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7586,(R u65 Z34 65)⟩,⟨Z966,Z5131,Z966,Z966⟩,⟨Z1818,Z6250,Z1818,Z1818⟩,⟨(R Z2585 u58 58),Z6979,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z251,Z3756,(R Z7756 u94 94),Z251⟩,⟨(R Z1128 u94 94),Z5407,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2008 103),Z6470,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2731 53),Z7181,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4184 u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1299,(R (R Z5794 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨(R u128 Z2902 128),(R Z7274 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4614 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1564,Z6002,Z1564,Z1564⟩,⟨(R u78 Z2389 78),Z6854,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3244 128),Z7438,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R Z7633 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5193 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6298,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z7028,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3799,Z7788,Z334⟩,⟨Z1165,(R (R Z5478 u91 91) u124 124),Z1165,Z1165⟩,⟨(R u103 Z2028 103),Z6514,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2750 117),(R Z7198 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4256 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1340 u94 94),(R (R Z5816 u62 62) u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2230,Z6722,Z2230,Z2230⟩,⟨(R u121 Z2934 121),Z7301,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4665 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1637 96),Z6070,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2435 103),Z6901,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3341,(R Z7464 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,Z7675,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R Z5290 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6342,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,Z7079,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z371 68),Z3840,(R Z7837 u46 46),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z5530 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2062 103),(R Z6558 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2805 u126 126),(R Z7228 u94 94),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1367,(R (R Z5848 u62 62) u126 126),Z1367,Z1367⟩,⟨(R u42 Z2254 42),Z6781,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3001 57),(R Z7353 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,(R (R Z4701 u62 62) u126 126),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6146,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2483 128),Z6920,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3415,Z7509,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7553 u46 46),(R u65 Z22 65)⟩,⟨Z916,Z5072,Z916,Z916⟩,⟨(R Z1787 u39 39),Z6213,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6944,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3725,(R Z7723 u46 46),(R u65 Z206 65)⟩,⟨Z1101,Z5339,Z1101,Z1101⟩,⟨Z1968,Z6430,Z1968,Z1968⟩,⟨Z2715,Z7142,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z430 65),Z4127,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z5694,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2881 u64 64),(R Z7254 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4491,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1473,Z5958,Z1473,Z1473⟩,⟨Z2328,Z6824,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7411,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3572,(R Z7594 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5163 u62 62) u126 126),Z970,Z970⟩,⟨(R u4 Z1828 4),Z6262,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,(R Z6992 u94 94),Z2601,Z2601⟩⟩,⟨⟨(R u78 Z263 78),Z3761,(R (R Z7764 u46 46) u94 94),(R u78 Z263 78)⟩,⟨Z1135,Z5411,Z1135,Z1135⟩,⟨(R u103 Z2012 103),(R Z6478 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2737 117),Z7185,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4195 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1310 u58 58),Z5801,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2210,Z6677,Z2210,Z2210⟩,⟨Z2908,Z7281,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z720 15),Z4622,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1568,Z6018,Z1568,Z1568⟩,⟨Z2404,(R Z6865 u46 46),Z2404,Z2404⟩,⟨Z3263,(R Z7445 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3606,(R Z7644 u94 94),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z5219 u91 91) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z6310 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z7042,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3806,Z7794,(R u4 Z341 4)⟩,⟨Z1172,(R Z5494 u91 91),Z1172,Z1172⟩,⟨Z2044,Z6524,Z2044,Z2044⟩,⟨(R u53 Z2754 53),(R Z7205 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4288,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,Z5824,Z1347,Z1347⟩,⟨Z2235,Z6737,Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z7305,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4671,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6086 u46 46),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2444 103),Z6906,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3355,(R Z7479 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R Z7688 u94 94),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z5299,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨Z2677,Z7089,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z379 68),Z3859,Z7846,(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),(R (R Z5564 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2067,Z6578,Z2067,Z2067⟩,⟨(R u53 Z2810 53),(R Z7234 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z644,(R Z4366 u91 91),Z644,Z644⟩,⟨Z1403,Z5853,Z1403,Z1403⟩,⟨Z2275,(R Z6789 u46 46),Z2275,Z2275⟩,⟨(R u57 Z3011 57),Z7364,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,Z4706,Z882,Z882⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨Z2487,Z6926,Z2487,Z2487⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7520,(R u1 Z10 1)⟩,⟨Z894,(R (R (R Z4721 u62 62) u124 124) u126 126),Z894,Z894⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨Z2493,Z6933,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z171 68),Z3707,(R Z7694 u94 94),(R u68 Z171 68)⟩,⟨Z1070,(R Z5304 u124 124),Z1070,Z1070⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨Z2683,Z7119,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z395 1),Z3866,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1219 96),(R (R Z5579 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2082,(R Z6585 u46 46),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7242,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4395,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1420 u32 32),(R Z5861 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u124 124),Z6797,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3036 121),Z7380,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7568 u94 94),(R u65 Z27 65)⟩,⟨Z940,Z5083,Z940,Z940⟩,⟨Z1794,Z6224,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3732,(R Z7736 u94 94),(R u65 Z214 65)⟩,⟨Z1118,(R (R Z5395 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1973,Z6450,Z1973,Z1973⟩,⟨(R u53 Z2722 53),(R Z7167 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4167,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5700 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2151 42),Z6654,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 Z2894 128),(R Z7261 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4508 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1497 u94 94),Z5978,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,Z6831,Z2344,Z2344⟩,⟨Z3211,Z7425,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3583,Z7615,Z88⟩,⟨(R u4 Z982 4),(R (R Z5181 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6274,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,Z7003,Z2609,Z2609⟩⟩,⟨⟨Z277,Z3778,Z7779,Z277⟩,⟨Z1154,(R (R Z5417 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2021 103),(R Z6494 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4246 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,Z5807,Z1329,Z1329⟩,⟨Z2217,(R Z6690 u46 46),Z2217,Z2217⟩,⟨(R u57 Z2927 57),(R Z7288 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4643 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1573 15),Z6038,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,⟨Z3317,(R Z7451 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7649 u94 94),(R u4 Z154 4)⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6326,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2663,Z7063,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z352 4),Z3829,Z7818,(R u4 Z352 4)⟩,⟨Z1179,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1179,Z1179⟩,⟨(R Z2052 u39 39),(R Z6542 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2763 53),Z7216,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4309,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,(R Z5836 u124 124),Z1358,Z1358⟩,⟨Z2240,Z6750,Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z7329,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z833,Z4680,Z833,Z833⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6114,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2463,Z6911,Z2463,Z2463⟩,⟨Z3376,Z7486,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R (R Z7527 u46 46) u94 94),(R u1 Z14 1)⟩,⟨Z901,(R Z4726 u124 124),Z901,Z901⟩,⟨Z1750,(R Z6194 u94 94),Z1750,Z1750⟩,⟨(R u128 Z2497 128),Z6937,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z175,Z3713,Z7702,Z175⟩,⟨Z1087,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1087,Z1087⟩,⟨Z1961,Z6402,Z1961,Z1961⟩,⟨Z2692,(R Z7124 u46 46),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R (R Z5586 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6594,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2845 117),Z7246,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4413 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,(R Z5867 u124 124),Z1447,Z1447⟩,⟨(R Z2316 u46 46),Z6809,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3060,(R Z7392 u46 46),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7576,(R u65 Z31 65)⟩,⟨Z950,(R (R (R Z5100 u62 62) u91 91) u126 126),Z950,Z950⟩,⟨Z1805,Z6238,Z1805,Z1805⟩,⟨Z2576,Z6973,Z2576,Z2576⟩⟩,⟨⟨Z228,Z3738,(R Z7751 u94 94),Z228⟩,⟨Z1125,Z5404,Z1125,Z1125⟩,⟨(R u103 Z2004 103),(R Z6456 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2727 53),Z7177,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,(R Z4179 u124 124),Z493,Z493⟩,⟨Z1291,(R (R Z5707 u62 62) u126 126),Z1291,Z1291⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6660 u46 46),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u128 Z2899 128),Z7269,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4604,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5990 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2376,Z6850,Z2376,Z2376⟩,⟨(R Z3235 u64 64),Z7431,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,Z7624,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5188 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z7007,Z2623,Z2623⟩⟩,⟨⟨(R u103 Z317 103),Z3786,Z7784,(R u103 Z317 103)⟩,⟨Z1160,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1160,Z1160⟩,⟨(R u103 Z2025 103),Z6510,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2747 117),Z7195,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4251,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1337 u94 94),(R (R Z5812 u62 62) u126 126),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2223,Z6716,Z2223,Z2223⟩,⟨(R u121 Z2931 121),(R Z7297 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4656,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1588 96),Z6054,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2428,Z6895,Z2428,Z2428⟩,⟨Z3331,(R Z7457 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,Z7667,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R Z5282 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6336 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2668,(R Z7072 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R Z7833 u46 46),(R u68 Z365 68)⟩,⟨Z1186,(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2058 103),(R Z6550 u94 94),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2785 117),(R Z7223 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4315 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1364,(R (R Z5841 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u42 Z2245 42),Z6761,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7344,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4687 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z6130 u94 94),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6915,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3393,(R Z7502 u94 94),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7536,(R u1 Z18 1)⟩,⟨Z913,(R (R Z4732 u62 62) u126 126),Z913,Z913⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2502,Z6941,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z186 1),Z3721,Z7718,(R u1 Z186 1)⟩,⟨Z1098,(R Z5326 u91 91),Z1098,Z1098⟩,⟨Z1965,Z6418,Z1965,Z1965⟩,⟨Z2705,(R (R Z7133 u46 46) u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5685 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z6614 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,(R Z7251 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4419,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1469,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1469,Z1469⟩,⟨Z2321,Z6820,Z2321,Z2321⟩,⟨(R (R Z3075 u58 58) u64 64),Z7402,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R Z7588 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5136 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z6254 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,(R Z6982 u94 94),Z2598,Z2598⟩⟩,⟨⟨(R Z253 u14 14),Z3758,(R (R Z7759 u46 46) u94 94),(R Z253 u14 14)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨(R u103 Z2009 103),Z6473,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2732 53),Z7182,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,Z4186,Z517,Z517⟩,⟨Z1300,Z5795,Z1300,Z1300⟩,⟨Z2196,(R Z6673 u46 46),Z2196,Z2196⟩,⟨(R u128 Z2903 128),Z7275,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4615 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1565 15),Z6006,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6857,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3245 128),Z7439,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3599,Z7640,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5206 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6301,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,(R Z7031 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z335 4),Z3800,Z7789,(R u4 Z335 4)⟩,⟨Z1166,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1166,Z1166⟩,⟨(R u103 Z2029 103),Z6515,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2751 117),Z7199,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4277,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1342,Z5817,Z1342,Z1342⟩,⟨Z2232,(R Z6727 u46 46),Z2232,Z2232⟩,⟨(R u121 Z2935 121),Z7302,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4666 u62 62) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1638 96),Z6074,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2438 103),Z6902,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3674,(R Z7678 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z5293,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z6350,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2673,Z7083,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R Z7838 u46 46),(R u68 Z372 68)⟩,⟨Z1205,Z5551,Z1205,Z1205⟩,⟨(R u103 Z2064 103),(R Z6560 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2806,Z7229,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1394,Z1394⟩,⟨(R u42 Z2256 42),(R Z6783 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3002 57),(R Z7356 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,(R (R Z4702 u62 62) u126 126),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6148,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6921,Z2484,Z2484⟩,⟨Z3417,Z7510,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7557 u46 46),(R u65 Z23 65)⟩,⟨Z917,Z5076,Z917,Z917⟩,⟨(R Z1788 u39 39),Z6214,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6949 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3726,Z7724,(R u65 Z207 65)⟩,⟨Z1103,(R (R Z5361 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1969,Z6431,Z1969,Z1969⟩,⟨(R Z2716 u124 124),Z7155,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4135,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5695 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),Z6634,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2883 u64 64),(R Z7255 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4499,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1487,Z5962,Z1487,Z1487⟩,⟨Z2330,(R Z6825 u46 46),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7412,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,Z7600,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z5164,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6266,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,(R (R Z6997 u46 46) u94 94),Z2602,Z2602⟩⟩,⟨⟨Z264,Z3762,(R Z7766 u94 94),Z264⟩,⟨Z1137,(R Z5412 u124 124),Z1137,Z1137⟩,⟨(R u103 Z2013 103),Z6481,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2738 117),Z7186,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4199,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1311 u58 58),Z5802,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2212,Z6678,Z2212,Z2212⟩,⟨(R u57 Z2920 57),(R Z7283 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4624,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1569 15),Z6020,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2405 15),(R Z6870 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7447 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3613,(R Z7645 u94 94),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z6314,Z1865,Z1865⟩,⟨Z2659,(R Z7043 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z345 4),Z3823,Z7797,(R u4 Z345 4)⟩,⟨Z1175,(R (R Z5496 u91 91) u124 124),Z1175,Z1175⟩,⟨Z2045,Z6526,Z2045,Z2045⟩,⟨(R u53 Z2756 53),Z7206,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4292,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,(R (R Z5826 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2236,(R Z6738 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2939 121),(R Z7310 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4674,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6092,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2450 u79 79),(R Z6907 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3357,Z7480,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,(R Z7689 u94 94),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z5300 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z6362 u94 94),Z1937,Z1937⟩,⟨Z2678,(R Z7091 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z384,Z3860,(R Z7849 u46 46),Z384⟩,⟨Z1212,Z5565,Z1212,Z1212⟩,⟨Z2068,Z6580,Z2068,Z2068⟩,⟨(R u53 Z2817 53),Z7235,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z645,(R Z4367 u91 91),Z645,Z645⟩,⟨Z1404,(R Z5854 u124 124),Z1404,Z1404⟩,⟨(R (R Z2289 u106 106) u124 124),Z6790,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3012 57),Z7365,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,Z4708,Z885,Z885⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u128 Z2488 128),Z6927,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36523 ok36523)
