import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s16378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117018059967332436) (lf 90117) (lf 90117)) (lf 797232803100295312) (lf 14967087265) (lf 3473785)) (node (node (lf 112711552835723) (lf 1022407285298987028) (lf 112711552835723) (lf 112711552835723)) (lf 138551150198956) (lf 8389501029) (lf 16912859260)) (node (node (lf 3825475609) (lf 1022431476434206768) (lf 3825475609) (lf 3825475609)) (lf 13893198019) (lf 1135043461982748852) (lf 136355548954736)) (node (node (lf 11342766243) (lf 6789122476433113088020) (lf 11342766243) (lf 11342766243)) (lf 52232775720983) (lf 3326229) (lf 1135043457217167480))) (node (node (node (lf 7158066364012550996100) (lf 9298276023513268551766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 33538661720085) (lf 999920078052524192) (lf 1089620)) (node (node (lf 2214731789) (lf 1022425977131155478) (lf 2214731789) (lf 2214731789)) (lf 1613893) (lf 7584211023) (lf 16912957564)) (node (node (lf 102264984453258) (lf 1044959920737026108) (lf 102264984453258) (lf 102264984453258)) (lf 8707800064226900869260) (lf 16712016089) (lf 7600977387255553949740)) (node (node (lf 12416524455) (lf 8191075029336124031002) (lf 12416524455) (lf 12416524455)) (lf 1777753) (lf 3277113) (lf 1144046258827952180))) (node (node (node (lf 1630343) (lf 1022401787203895308) (lf 1630343) (lf 1630343)) (lf 12013854871) (lf 108203214782563297027211302) (lf 963883579015348302)) (node (node (lf 1204243) (lf 1022439171539320858) (lf 1204243) (lf 1204243)) (lf 963880284776317062) (lf 132506789224625) (lf 131955220676686)) (node (node (lf 6375563287) (lf 1022438076188426328) (lf 6375563287) (lf 6375563287)) (lf 8781587041621250719886) (lf 16980549821) (lf 112162669707340)) (node (node (lf 26941055082509) (lf 8560289137286418513952) (lf 26941055082509) (lf 26941055082509)) (lf 122610379350227) (lf 3424599) (lf 963882477289128012))) (node (node (node (lf 1646761) (lf 1022401787338113038) (lf 1646761) (lf 1646761)) (lf 103916399648923) (lf 909387) (lf 11678351404)) (node (node (lf 810731505810817156) (lf 1022418281489170468) (lf 810731505810817156) (lf 810731505810817156)) (lf 14564270279) (lf 2007157) (lf 17047404630)) (node (node (lf 88253503491431971867082756) (lf 5903651735997144842254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6107603027) (lf 3514795) (lf 1080981569990950998)) (node (node (lf 97318524477583) (lf 7969930289725995352120) (lf 97318524477583) (lf 97318524477583)) (lf 16980353229) (lf 3408231) (lf 9150611994532729618510)))) (node (node (node (node (lf 548875) (lf 1117024657037197396) (lf 548875) (lf 548875)) (lf 1080961228892078224) (lf 1827025) (lf 3391869)) (node (node (lf 918828891447050372) (lf 1022424877485293588) (lf 918828891447050372) (lf 918828891447050372)) (lf 499745) (lf 8389500973) (lf 125356405981236)) (node (node (lf 10805780631) (lf 1044959919931719728) (lf 10805780631) (lf 10805780631)) (lf 14698504331) (lf 7986798679) (lf 17047715964)) (node (node (lf 1384489) (lf 7231952420594004721684) (lf 1384489) (lf 1384489)) (lf 103367511432038939215151126) (lf 3178789) (lf 1144026467618357300))) (node (node (node (lf 565253) (lf 1135032458745266276) (lf 565253) (lf 565253)) (lf 101716973625493) (lf 1859779) (lf 16912539772)) (node (node (lf 5436088337) (lf 1022439171270885398) (lf 5436088337) (lf 5436088337)) (lf 918844288368394372) (lf 17114718415) (lf 117661435084876)) (node (node (lf 2214813719) (lf 1022438074846249028) (lf 2214813719) (lf 2214813719)) (lf 52232238784583) (lf 9187586568371679461560) (lf 1135001672419541036)) (node (node (lf 15637749925) (lf 8117360113933724549152) (lf 15637749925) (lf 15637749925)) (lf 12691760790363645214744) (lf 3342661) (lf 981897980947415118))) (node (node (node (lf 79791760605869320014184452) (lf 1022413881831981068) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1107986675349635222) (lf 57731273498665) (lf 136348502523988)) (node (node (lf 10134659219) (lf 1022413883174158368) (lf 10134659219) (lf 10134659219)) (lf 4899528773) (lf 2023669) (lf 14362001492)) (node (node (lf 6375530511) (lf 1044959922884509788) (lf 6375530511) (lf 6375530511)) (lf 62127843434573) (lf 17114783967) (lf 927853685101936716)) (node (node (lf 103915728511141) (lf 8560118009296671146032) (lf 103915728511141) (lf 103915728511141)) (lf 9224371956933029675210) (lf 3277145) (lf 8855464088253328293964))) (node (node (node (lf 1812045835) (lf 1022413881966198798) (lf 1812045835) (lf 1812045835)) (lf 9224218816401005428890) (lf 1941707) (lf 17047060524)) (node (node (lf 1237015) (lf 1022435873675477028) (lf 1237015) (lf 1237015)) (lf 15638012101) (lf 8121131061) (lf 136354072559706)) (node (node (lf 125905692565667) (lf 6493974567954688507918) (lf 125905692565667) (lf 125905692565667)) (lf 14430134419) (lf 3227913) (lf 1080983769014206554)) (node (node (lf 1071953480082866342) (lf 8191345269503022563398) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 6376087631) (lf 3342697) (lf 9298239990318203011150)))) (node (node (node (node (lf 1138823) (lf 8855464093750886432854) (lf 1138823) (lf 1138823)) (lf 12148170915) (lf 1810649) (lf 3506557)) (node (node (lf 927820697673220230) (lf 1022438071625023508) (lf 927820697673220230) (lf 927820697673220230)) (lf 3825606689) (lf 16980484325) (lf 17047126068)) (node (node (lf 12416393365) (lf 1022435875017654328) (lf 12416393365) (lf 12416393365)) (lf 51132727140365) (lf 2023639) (lf 963865989312331820)) (node (node (lf 3288670245) (lf 5903651740395191353366) (lf 3288670245) (lf 3288670245)) (lf 122609976631447) (lf 3162407) (lf 1026919677798547508))) (node (node (node (lf 1613957) (lf 9298276031209849946212) (lf 1613957) (lf 1613957)) (lf 9002857885867424759956) (lf 107598678076773038304280612) (lf 139650057412660)) (node (node (lf 11879456911) (lf 1022408385213284378) (lf 11879456911) (lf 11879456911)) (lf 1630279) (lf 1974385) (lf 136353133035596)) (node (node (lf 2214780943) (lf 1022435875957178438) (lf 2214780943) (lf 2214780943)) (lf 100949364644899552838074382) (lf 2089211) (lf 981879283612598316)) (node (node (lf 1400875) (lf 7305739403486046912544) (lf 1400875) (lf 1400875)) (lf 1117012018962432152) (lf 3457357) (lf 1026940574290968666))) (node (node (node (lf 1646727) (lf 1022425976460066828) (lf 1646727) (lf 1646727)) (lf 8120639541) (lf 62129454227529) (lf 125353251881060)) (node (node (lf 12013723795) (lf 1022425977802244128) (lf 12013723795) (lf 12013723795)) (lf 5436416069) (lf 2023651) (lf 16107044948)) (node (node (lf 10805772432) (lf 7674638245168773726220) (lf 10805772432) (lf 10805772432)) (lf 14027448525) (lf 2089209) (lf 963883581632593998)) (node (node (lf 103915460010125) (lf 8117450194722365145136) (lf 103915460010125) (lf 103915460010125)) (lf 9224371956382669815962) (lf 3473755) (lf 9150666036628746534988))) (node (node (node (lf 11476787339) (lf 1022431474152505358) (lf 11476787339) (lf 11476787339)) (lf 8389107765) (lf 1958059) (lf 13825851470)) (node (node (lf 963853893275631750) (lf 1022424878693253158) (lf 963853893275631750) (lf 963853893275631750)) (lf 1663051) (lf 7852564565) (lf 131956697071716)) (node (node (lf 125906229502117) (lf 6789194530728616263694) (lf 125906229502117) (lf 125906229502117)) (lf 51133264076869) (lf 3195149) (lf 1117018063591374948)) (node (node (lf 1071952929991475342) (lf 8560289170271767347292) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 17114587355) (lf 3457393) (lf 1026938369496236116)))) (node (node (node (node (lf 1597579) (lf 1117010363385954390) (lf 1597579) (lf 1597579)) (lf 12550824083) (lf 1777873) (lf 1425541)) (node (node (lf 1140973581) (lf 1022407285433204758) (lf 1140973581) (lf 1140973581)) (lf 14161584323) (lf 16980484269) (lf 14631256154)) (node (node (lf 7969822190145161576596) (lf 1022424880169648188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 114912724033677) (lf 13872496543863466164280) (lf 139649655078956)) (node (node (lf 7046832169) (lf 8560009908611962896406) (lf 7046832169) (lf 7046832169)) (lf 9076798002144061571270) (lf 3326247) (lf 1144034164199866420))) (node (node (node (lf 581639) (lf 9298276037806919712880) (lf 581639) (lf 581639)) (lf 12416606359) (lf 9003074083391570215076) (lf 963882479503720524)) (node (node (lf 14026940557) (lf 1022425977399590938) (lf 14026940557) (lf 14026940557)) (lf 98531217821732469624815622) (lf 13577312605488510795824) (lf 117661569302606)) (node (node (lf 6375612431) (lf 1022435876628267088) (lf 6375612431) (lf 6375612431)) (lf 122609573945487) (lf 14020088513050675347548) (lf 963869287981432884)) (node (node (lf 12550791339) (lf 8191183119025716002848) (lf 12550791339) (lf 12550791339)) (lf 104576584825608357357961242) (lf 3260753) (lf 963882476215369804))) (node (node (node (lf 1384593) (lf 1022439170599796748) (lf 1384593) (lf 1384593)) (lf 16711622837) (lf 1117024664621449384) (lf 1135032459483644004)) (node (node (lf 7748434236364146507923) (lf 1022439171941974048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7047094345) (lf 1859795) (lf 119861129461846)) (node (node (lf 11476983971) (lf 5903633721598635327502) (lf 11476983971) (lf 11476983971)) (lf 14027432137) (lf 2072817) (lf 1117005968963469390)) (node (node (lf 8707709976289488486540) (lf 8560262124484747264048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 68725718605901) (lf 3391845) (lf 963883576800755790))) (node (node (node (lf 9887652990688889487364) (lf 1044959917650018318) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 139100906021037) (lf 9224444023323630321834) (lf 15302246500)) (node (node (lf 5972893719) (lf 1022438072832983078) (lf 5972893719) (lf 5972893719)) (lf 6107521091) (lf 16712114357) (lf 16107044966)) (node (node (lf 8412526040113556504708) (lf 8191246159524894654478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 102762974726248130400632900) (lf 3178773) (lf 138550143058022)) (node (lf 7583703057) (lf 140202699612375) (lf 3375481) (lf 1135024762163740756))))) (node (node (node (node (node (lf 90119) (lf 1135032458745249876) (lf 90119) (lf 90119)) (lf 1080961229026328744) (lf 14967054545) (lf 3187075)) (node (node (lf 112711552868493) (lf 1022408384810631188) (lf 112711552868493) (lf 112711552868493)) (lf 138551150149804) (lf 7315693645) (lf 2080942)) (node (node (lf 5972959257) (lf 1022435874480783408) (lf 5972959257) (lf 5972959257)) (lf 14698537163) (lf 2023543) (lf 138554572243056)) (node (node (lf 11745435815) (lf 8117288049742616723476) (lf 11745435815) (lf 11745435815)) (lf 48934106488855) (lf 3162391) (lf 139654621151352))) (node (node (node (lf 106501) (lf 1135026961187127386) (lf 106501) (lf 106501)) (lf 103916265447589) (lf 827491) (lf 1106022)) (node (node (lf 3288473613) (lf 1022431474689376278) (lf 3288473613) (lf 3288473613)) (lf 55531042086981) (lf 7449927759) (lf 2080954)) (node (node (lf 119857170497674) (lf 1022425980218163268) (lf 119857170497674) (lf 119857170497674)) (lf 8707854109071898132620) (lf 16712016057) (lf 8043699245025388494892)) (node (node (lf 15637749927) (lf 7969786158045244817434) (lf 15637749927) (lf 15637749927)) (lf 66526426882133) (lf 3350935) (lf 1144050656874528820))) (node (node (node (lf 204817) (lf 1022405085738827788) (lf 204817) (lf 204817)) (lf 101167016493206) (lf 1908841) (lf 117656804573268)) (node (node (lf 1543675923) (lf 1044959918455324698) (lf 1543675923) (lf 1543675923)) (lf 963883583378350214) (lf 16174948529) (lf 136353267253326)) (node (node (lf 221199) (lf 1022439175700070488) (lf 221199) (lf 221199)) (lf 8781650092566125297806) (lf 16980484285) (lf 119859251101786)) (node (node (lf 90673421238059478307651620) (lf 6936768495413189017636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 121510733373595) (lf 3490135) (lf 8412697194487219961932))) (node (node (node (lf 7379454317793767374980) (lf 1022405085873045518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 103916399583387) (lf 614443) (lf 12483657772)) (node (node (lf 83572884127876) (lf 1022424878559035428) (lf 83572884127876) (lf 83572884127876)) (lf 15638012103) (lf 8389599349) (lf 125358956118106)) (node (node (lf 88255274378863047984037892) (lf 6789095451536813932558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6107619411) (lf 3547567) (lf 1135024765519495254)) (node (node (lf 131403519221927) (lf 8117540271112959230008) (lf 131403519221927) (lf 131403519221927)) (lf 138553297944780) (lf 3424615) (lf 1144039663502917710)))) (node (node (node (node (lf 286739) (lf 139654620708948) (lf 286739) (lf 286739)) (lf 1378130076700524562) (lf 14966988961) (lf 3416479)) (node (node (lf 918828891648401540) (lf 1022425976996937748) (lf 918828891648401540) (lf 918828891648401540)) (lf 466993) (lf 16175177957) (lf 12080431156)) (node (node (lf 12416393367) (lf 1022424879901212728) (lf 12416393367) (lf 12416393367)) (lf 1679437) (lf 2040055) (lf 102266259734572)) (node (node (lf 2751782949) (lf 7969822183543728963604) (lf 2751782949) (lf 2751782949)) (lf 103367511432038389123694614) (lf 3195173) (lf 927840484922605620))) (node (node (node (lf 1155205) (lf 139653278384228) (lf 1155205) (lf 1155205)) (lf 134702859460757) (lf 1859747) (lf 2080901)) (node (node (lf 5436219409) (lf 1044959918186889238) (lf 5436219409) (lf 5436219409)) (lf 8412634141899923931268) (lf 17114718383) (lf 119860458373196)) (node (node (lf 2214813711) (lf 1022439174357893188) (lf 2214813711) (lf 2214813711)) (lf 44535523106831) (lf 1024123) (lf 8043744281021662281772)) (node (node (lf 12416589993) (lf 8191147090228696973344) (lf 12416589993) (lf 12416589993)) (lf 12691900403601495359512) (lf 3162439) (lf 113262180745294))) (node (node (node (lf 1187975) (lf 1022418279878557708) (lf 1187975) (lf 1187975)) (lf 135252279607446) (lf 66528037642343) (lf 1026938371845161046)) (node (node (lf 10403094675) (lf 1022418281220735008) (lf 10403094675) (lf 10403094675)) (lf 5436416071) (lf 2007267) (lf 14630469716)) (node (node (lf 778263) (lf 1044959923018727518) (lf 778263) (lf 778263)) (lf 12396576851988690042896) (lf 17114718431) (lf 981896880630480972)) (node (node (lf 97318390243469) (lf 7969840213335401267248) (lf 97318390243469) (lf 97318390243469)) (lf 9224371956933029675162) (lf 3359067) (lf 9150611993433217990732))) (node (node (node (lf 9597722763) (lf 1022420479036063758) (lf 9597722763) (lf 9597722763)) (lf 1126002723126591642) (lf 1941675) (lf 12081020980)) (node (node (lf 10256777027746147745798) (lf 1044959919126413348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 14564335817) (lf 8389566565) (lf 138553095848026)) (node (node (lf 125906229436579) (lf 6789122473134578204686) (lf 125906229436579) (lf 125906229436579)) (lf 14698569923) (lf 3260681) (lf 1135026964542750810)) (node (node (lf 8781442908838841073806) (lf 8117540284307098763344) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6376054863) (lf 3285391) (lf 9298276019115222040654)))) (node (node (node (node (lf 1204359) (lf 9150611998930776129622) (lf 1204359) (lf 1204359)) (lf 1532083) (lf 1810641) (lf 3539325)) (node (node (lf 927837190414786694) (lf 1022439171136667668) (lf 927837190414786694) (lf 927837190414786694)) (lf 1441184869865881632) (lf 15906676941) (lf 13691732044)) (node (node (lf 14563877013) (lf 1022438074040942648) (lf 14563877013) (lf 14563877013)) (lf 51132458639373) (lf 2039929) (lf 981880387821846572)) (node (node (lf 3825541157) (lf 6789095455934860443670) (lf 3825541157) (lf 3825541157)) (lf 118211661586583) (lf 3211559) (lf 139650057011252))) (node (node (node (lf 122887) (lf 1135039055815114854) (lf 122887) (lf 122887)) (lf 9002839869819446395028) (lf 128108474179749) (lf 113262180548615)) (node (node (lf 14026940559) (lf 1022413882771505178) (lf 14026940559) (lf 14026940559)) (lf 56630687948871) (lf 62129454063665) (lf 138552156323916)) (node (node (lf 270359) (lf 1022438074980466758) (lf 270359) (lf 270359)) (lf 114912858300559) (lf 2056411) (lf 139649520287788)) (node (node (lf 11745468587) (lf 7674674284960909033504) (lf 11745468587) (lf 11745468587)) (lf 1794139) (lf 3490127) (lf 119859250511962))) (node (node (node (lf 1253509) (lf 1022431474018287628) (lf 1253509) (lf 1253509)) (lf 8120639529) (lf 66528037642313) (lf 125353386098788)) (node (node (lf 14161207443) (lf 1022431475360464928) (lf 14161207443) (lf 14161207443)) (lf 5973286981) (lf 2023635) (lf 16643981396)) (node (node (lf 2617548835) (lf 8117360102938608271372) (lf 2617548835) (lf 2617548835)) (lf 132505178595533) (lf 2089201) (lf 981897980142108750)) (node (node (lf 6936768500368374268044) (lf 8560181059691454447664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810525) (lf 3490139) (lf 963883575726997582))) (node (node (node (lf 13624270987) (lf 1022435872199081998) (lf 13624270987) (lf 13624270987)) (lf 8389107757) (lf 1859787) (lf 1425492)) (node (node (lf 1253401) (lf 1022425978204897318) (lf 1253401) (lf 1253401)) (lf 5302231115) (lf 7852564533) (lf 136354743648356)) (node (node (lf 6641602578041397330052) (lf 8191147080333092323342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 51133264076821) (lf 3244301) (lf 139653278974052)) (node (lf 1450033) (lf 14967038159) (lf 3482023) (lf 117654589980756)))) (node (node (node (node (lf 1335443) (lf 1135024762163871830) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 14564335777) (lf 1425543)) (node (node (lf 2214731791) (lf 1022408384944848918) (lf 2214731791) (lf 2214731791)) (lf 13624729795) (lf 15906480301) (lf 1523814)) (node (node (lf 1269787) (lf 1022431477239513148) (lf 1269787) (lf 1269787)) (lf 121510062301325) (lf 13872496543863466033208) (lf 918836590108311596)) (node (node (lf 7046897705) (lf 8191246163922941165590) (lf 7046897705) (lf 7046897705)) (lf 9076798002144061571222) (lf 3457325) (lf 1144039661758087220))) (node (node (node (lf 1171591) (lf 1022395190134030348) (lf 1171591) (lf 1171591)) (lf 12416508055) (lf 57731273252903) (lf 1026932874287022156)) (node (node (lf 11879587985) (lf 1022431474957811738) (lf 11879587985) (lf 11879587985)) (lf 98531217821735768226848774) (lf 16175177905) (lf 119860592590926)) (node (node (lf 778273) (lf 1022438075651555408) (lf 778273) (lf 778273)) (lf 122609439695047) (lf 14020088513050675347516) (lf 981883686490947636)) (node (node (lf 12550758563) (lf 8117450185926272122912) (lf 12550758563) (lf 12550758563)) (lf 104576584825608357357895706) (lf 3342673) (lf 1026932871938080844))) (node (node (node (lf 1646737) (lf 1044959917515800588) (lf 1646737) (lf 1646737)) (lf 16711622825) (lf 1080992018976014504) (lf 131950455947366)) (node (node (lf 1220629) (lf 1044959918857977888) (lf 1220629) (lf 1220629)) (lf 7047159881) (lf 1859763) (lf 125358687682646)) (node (node (lf 8338730055520019054755) (lf 6493929531958414721038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16174948557) (lf 2040049) (lf 1135020367472984142)) (node (node (lf 8707709974640019669132) (lf 8560289146082511536176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 68725718556749) (lf 3424613) (lf 8855401038958056620110))) (node (node (node (lf 9887797105876965343236) (lf 1022399588717477908) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 139100905971885) (lf 7584194661) (lf 1425510)) (node (node (lf 2214797333) (lf 1044959919260631078) (lf 2214797333) (lf 2214797333)) (lf 6107521035) (lf 16980549861) (lf 16643981414)) (node (node (lf 1368103) (lf 8117504219226196017166) (lf 1368103) (lf 1368103)) (lf 102762974726246480931749908) (lf 3195157) (lf 17047076966)) (node (lf 11216124826914660876304) (lf 140202699612367) (lf 3408249) (lf 1026940568519524436))))) (node (node (node (node (node (lf 155655) (lf 131948912361556) (lf 155655) (lf 155655)) (lf 1080961229026328720) (lf 1827033) (lf 3219847)) (node (node (lf 774698310208405636) (lf 1022413882368851988) (lf 774698310208405636) (lf 774698310208405636)) (lf 499769) (lf 7315693613) (lf 12483723316)) (node (node (lf 5973155865) (lf 1022438073504071728) (lf 5973155865) (lf 5973155865)) (lf 13893197963) (lf 8121147495) (lf 17047617648)) (node (node (lf 11745419427) (lf 8191075026037589147668) (lf 11745419427) (lf 11745419427)) (lf 52232641372183) (lf 3211543) (lf 139654889586812))) (node (node (node (lf 172037) (lf 9298239996915272777818) (lf 172037) (lf 172037)) (lf 103916265447573) (lf 843875) (lf 16107233392)) (node (node (lf 5435957261) (lf 1022435872735952918) (lf 5435957261) (lf 5435957261)) (lf 97926090784102505085681668) (lf 16175194319) (lf 113263388508236)) (node (node (lf 119859250946194) (lf 1022431477776384068) (lf 119859250946194) (lf 119859250946194)) (lf 8707854107422429315212) (lf 16711884985) (lf 1144026467081486380)) (node (node (lf 11879653541) (lf 8191093047033168429088) (lf 11879653541) (lf 11879653541)) (lf 66526426865737) (lf 3522881) (lf 981896881435787340))) (node (node (node (lf 335889) (lf 1022407284762116108) (lf 335889) (lf 335889)) (lf 135252279705766) (lf 62129454243941) (lf 125353386082388)) (node (node (lf 1812111379) (lf 1022407286104293408) (lf 1812111379) (lf 1812111379)) (lf 963883583311200390) (lf 8892402629997261095088) (lf 138552290541646)) (node (node (lf 778267) (lf 1044959922616074328) (lf 778267) (lf 778267)) (lf 8781650092016033906830) (lf 16980353213) (lf 125356809240676)) (node (node (lf 90673421238059478307651596) (lf 7969822198936891752496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 122610245066907) (lf 3178841) (lf 1144034165810479180))) (node (node (node (lf 1138699) (lf 1022407284896333838) (lf 1138699) (lf 1138699)) (lf 1126003273486450858) (lf 1958125) (lf 112161729380396)) (node (node (lf 98966046916740) (lf 1022425978070679588) (lf 98966046916740) (lf 98966046916740)) (lf 14027399365) (lf 8121131109) (lf 14630568026)) (node (node (lf 88255274414891845003001860) (lf 8191048001141289992206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14698602707) (lf 3178761) (lf 139652339449942)) (node (node (lf 131403519221903) (lf 8560262128882793775160) (lf 131403519221903) (lf 131403519221903)) (lf 1826911) (lf 3457383) (lf 1135020364117360718)))) (node (node (node (node (lf 548883) (lf 981902373356781654) (lf 548883) (lf 548883)) (lf 1482931) (lf 1826977) (lf 3441021)) (node (node (lf 1171471) (lf 1022431474555158548) (lf 1171471) (lf 1171471)) (lf 466977) (lf 16175177933) (lf 131953475846196)) (node (node (lf 14563877015) (lf 1022425979412856888) (lf 14563877015) (lf 14563877015)) (lf 51132727140421) (lf 17114783959) (lf 918829993038544940)) (node (node (lf 3288670247) (lf 8117396136133673811988) (lf 3288670247) (lf 3288670247)) (lf 119311441748119) (lf 3227941) (lf 1144027567130001460))) (node (node (node (lf 1220741) (lf 9298240002412830916708) (lf 1220741) (lf 1220741)) (lf 6936804533563976614036) (lf 57731139018789) (lf 2080903)) (node (node (lf 9731956877) (lf 1022405086678351898) (lf 9731956877) (lf 9731956877)) (lf 1026930679425286276) (lf 16040714415) (lf 125358016593996)) (node (node (lf 270363) (lf 1044959921273897028) (lf 270363) (lf 270363)) (lf 52232238784527) (lf 1007707) (lf 9298122878036193493036)) (node (node (lf 15637815465) (lf 8560081971703559094304) (lf 15637815465) (lf 15637815465)) (lf 12691900403601361141784) (lf 3227975) (lf 981902378993926230))) (node (node (node (lf 1253511) (lf 1022420478901846028) (lf 1253511) (lf 1253511)) (lf 135251876954262) (lf 62129454243913) (lf 117656804704342)) (node (node (lf 14161191059) (lf 1022420480244023328) (lf 14161191059) (lf 14161191059)) (lf 5973286983) (lf 2007251) (lf 15301640276)) (node (node (lf 778255) (lf 6789122472035066576908) (lf 778255) (lf 778255)) (lf 12396716465226540187664) (lf 1148555360443678942) (lf 1080976072432812108)) (node (node (lf 103915728511117) (lf 8117414165925346115632) (lf 103915728511117) (lf 103915728511117)) (lf 9224371956933029609626) (lf 3391835) (lf 1080976068271980620))) (node (node (node (lf 10403029131) (lf 1022424877082640398) (lf 10403029131) (lf 10403029131)) (lf 1548349) (lf 1958115) (lf 1523886)) (node (node (lf 14429659287) (lf 1022413883576811558) (lf 14429659287) (lf 14429659287)) (lf 15638077641) (lf 8389566549) (lf 17047437402)) (node (node (lf 99517413531813) (lf 8191075022739054264334) (lf 99517413531813) (lf 99517413531813)) (lf 14698569875) (lf 3293449) (lf 125356003344484)) (node (node (lf 1071953480082866318) (lf 8191345275000580702288) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 14967070935) (lf 3408241) (lf 1144050658619359310)))) (node (node (node (node (lf 1204363) (lf 1144039664039788630) (lf 1204363) (lf 1204363)) (lf 1466515) (lf 14832771233) (lf 3383707)) (node (node (lf 927837190347636870) (lf 1044959918052671508) (lf 927837190347636870) (lf 927837190347636870)) (lf 4765294659) (lf 15906676909) (lf 1523796)) (node (node (lf 12416458905) (lf 1022439173552586808) (lf 12416458905) (lf 12416458905)) (lf 100344827939109294114947140) (lf 66527500640313) (lf 1116988376643207212)) (node (node (lf 7046766629) (lf 6493974572352735019030) (lf 7046766629) (lf 7046766629)) (lf 122609976533143) (lf 3260711) (lf 1144031965176578100))) (node (node (node (lf 188423) (lf 139654083772518) (lf 188423) (lf 188423)) (lf 9002857884217955877012) (lf 9003074085041039229124) (lf 12483084295)) (node (node (lf 10805715085) (lf 1022420479841370138) (lf 10805715085) (lf 10805715085)) (lf 98530627489893313900199942) (lf 13577312605488510992464) (lf 17047322700)) (node (node (lf 6375612439) (lf 1022439174492110918) (lf 6375612439) (lf 6375612439)) (lf 122609573945543) (lf 2056379) (lf 1144046258291081260)) (node (node (lf 11611234467) (lf 7969822190140798730272) (lf 11611234467) (lf 11611234467)) (lf 52233044189211) (lf 3211601) (lf 125356808650852))) (node (node (node (lf 1384581) (lf 1022435872064864268) (lf 1384581) (lf 1384581)) (lf 8120639513) (lf 108807751488355205487591464) (lf 1080989263955099748)) (node (node (lf 12013756563) (lf 1022435873407041568) (lf 12013756563) (lf 12013756563)) (lf 7047028805) (lf 2023603) (lf 16912449620)) (node (node (lf 3422871587) (lf 5903624714399380570126) (lf 3422871587) (lf 3422871587)) (lf 14027448521) (lf 16980582641) (lf 1026933976415895630)) (node (node (lf 8707709976289488486564) (lf 8117504237917893689392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 51133398294605) (lf 3318163) (lf 1135020364117213262))) (node (node (node (lf 11476885643) (lf 1022438071222370318) (lf 11476885643) (lf 11476885643)) (lf 103916399665325) (lf 1859755) (lf 14362722390)) (node (node (lf 1677910037) (lf 1022431475763118118) (lf 1677910037) (lf 1677910037)) (lf 6107537483) (lf 7852433461) (lf 138553766936676)) (node (node (lf 8412490009117514285188) (lf 8560081961807954444302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48933972254741) (lf 3260685) (lf 131953073193062)) (node (lf 7583703085) (lf 17114587351) (lf 3359091) (lf 1080981565829988436)))) (node (node (node (node (lf 1597587) (lf 9150666042126304673878) (lf 1597587) (lf 1597587)) (lf 33538930286613) (lf 1777825) (lf 1523847)) (node (node (lf 3288473615) (lf 1022413882503069718) (lf 3288473615) (lf 3288473615)) (lf 14161600707) (lf 1957999) (lf 16107651184)) (node (node (lf 120409073868947) (lf 1022435875286089788) (lf 120409073868947) (lf 120409073868947)) (lf 121509793800333) (lf 13872496542763149099064) (lf 927843789363068972)) (node (node (lf 11342766245) (lf 8560289131788860375062) (lf 11342766245) (lf 11342766245)) (lf 9076770979996205891734) (lf 3309873) (lf 1135006070466199604))) (node (node (node (lf 1237127) (lf 1022398488668962828) (lf 1237127) (lf 1237127)) (lf 16577405095) (lf 108203214782563847118798918) (lf 112159246565452)) (node (node (lf 14027071633) (lf 1022435873004388378) (lf 14027071633) (lf 14027071633)) (lf 7896134315035445444742) (lf 16175145169) (lf 125358150811726)) (node (node (lf 1812127759) (lf 1022439175163199568) (lf 1812127759) (lf 1812127759)) (lf 122609439662223) (lf 14020088513050675216444) (lf 1135006073821823028)) (node (node (lf 12550758539) (lf 8191246169420499304480) (lf 12550758539) (lf 12550758539)) (lf 104576584816600607743361050) (lf 3424597) (lf 112157031825484))) (node (node (node (lf 1384601) (lf 1022398488803180558) (lf 1384601) (lf 1384601)) (lf 16711622809) (lf 1117020815994978472) (lf 136348502524006)) (node (node (lf 10182836929063844724740) (lf 1022408385884373028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13490512069) (lf 1728691) (lf 14362132566)) (node (node (lf 1351717) (lf 6789077437138304417806) (lf 1351717) (lf 1351717)) (lf 14027432081) (lf 139654890193136) (lf 139651802579022)) (node (node (lf 8707709976289488437388) (lf 7969876246530466807864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832853197) (lf 3457381) (lf 1026933971584057422))) (node (node (node (lf 81000834017446539126980612) (lf 1022401787740766228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1135011022429913260) (lf 8389533805) (lf 16107552880)) (node (node (lf 3825410069) (lf 1022418282294476848) (lf 3825410069) (lf 3825410069)) (lf 13893214411) (lf 16980549813) (lf 16912449638)) (node (node (lf 1324080283297005574) (lf 8191345238716696985614) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 1761367) (lf 3227925) (lf 1135039059170656368)) (node (lf 132503030849709) (lf 1144036915530088654) (lf 3424633) (lf 1135026961187029076))))) (node (node (node (node (node (lf 155659) (lf 136347495743572) (lf 155659) (lf 155659)) (lf 1080961229026295952) (lf 14967054497) (lf 3375485)) (node (node (lf 918813498284261508) (lf 1022418280415428628) (lf 918813498284261508) (lf 918813498284261508)) (lf 499761) (lf 8389501005) (lf 12080283700)) (node (node (lf 10268893333) (lf 1022439173015715888) (lf 10268893333) (lf 10268893333)) (lf 14698504387) (lf 8121147479) (lf 17047683192)) (node (node (lf 783718705347707014) (lf 7969786154746709934100) (lf 783718705347707014) (lf 783718705347707014)) (lf 103367511432038939215151174) (lf 3326231) (lf 981886985428484148))) (node (node (node (lf 303109) (lf 9298276025712291807322) (lf 303109) (lf 303109)) (lf 134702859493557) (lf 1876195) (lf 16644104312)) (node (node (lf 3288604689) (lf 1022438071759241238) (lf 3288604689) (lf 3288604689)) (lf 97926681115943860034904068) (lf 16175194287) (lf 13690896460)) (node (node (lf 119859250946186) (lf 1022435875822960708) (lf 119859250946186) (lf 119859250946186)) (lf 1695823) (lf 136904835801273) (lf 1144027566593130540)) (node (node (lf 12416524453) (lf 7969786161343779700768) (lf 12416524453) (lf 12416524453)) (lf 66526426865689) (lf 3260741) (lf 963883582437900366))) (node (node (node (lf 598033) (lf 1022408384273760268) (lf 598033) (lf 598033)) (lf 135252279705750) (lf 66527500755045) (lf 9060532308)) (node (node (lf 3422773267) (lf 1022408385615937568) (lf 3422773267) (lf 3422773267)) (lf 1646665) (lf 111830139851395718072385586) (lf 17047339086)) (node (node (lf 188431) (lf 1022439175968505948) (lf 188431) (lf 188431)) (lf 1712209) (lf 9335178535360133824700) (lf 12483674214)) (node (node (lf 103915728511147) (lf 8191183127821809025072) (lf 103915728511147) (lf 103915728511147)) (lf 122610245001371) (lf 3211609) (lf 1026932872072429644))) (node (node (node (lf 1006739467) (lf 1022408384407977998) (lf 1006739467) (lf 1006739467)) (lf 1126003273486450842) (lf 1941731) (lf 131952938975276)) (node (node (lf 98966248267908) (lf 1022431475628900388) (lf 98966248267908) (lf 98966248267908)) (lf 14564270277) (lf 8121131093) (lf 131956025983066)) (node (node (lf 99517413499043) (lf 6051252710184853962766) (lf 99517413499043) (lf 99517413499043)) (lf 14430134467) (lf 3211529) (lf 119858445205594)) (node (node (lf 792729753094504590) (lf 8117504250012521594950) (lf 792729753094504590) (lf 792729753094504590)) (lf 52232909938767) (lf 3506535) (lf 139651801989198)))) (node (node (node (node (lf 1204357) (lf 1026938369630568534) (lf 1204357) (lf 1204357)) (lf 12550840499) (lf 14832836817) (lf 3473789)) (node (node (lf 783705509597364358) (lf 1022435872601735188) (lf 783705509597364358) (lf 783705509597364358)) (lf 401441) (lf 16175177901) (lf 138550545711156)) (node (node (lf 10805780629) (lf 1022431476971077688) (lf 10805780629) (lf 10805780629)) (lf 44535388872717) (lf 2089207) (lf 95669055029292)) (node (node (lf 7046766631) (lf 8560289130689348747284) (lf 7046766631) (lf 7046766631)) (lf 119311441649815) (lf 3260709) (lf 963869282075836468))) (node (node (node (lf 1351813) (lf 1144046262049177700) (lf 1351813) (lf 1351813)) (lf 9002857885867424759972) (lf 107598678076773038304280644) (lf 12483674119)) (node (node (lf 10805715087) (lf 1022407285701640218) (lf 10805715087) (lf 10805715087)) (lf 1026932878448541828) (lf 1144046262788145326) (lf 13691043916)) (node (node (lf 6375612443) (lf 1022431477910601798) (lf 6375612443) (lf 6375612443)) (lf 52232104501263) (lf 2072827) (lf 1144031964639707180)) (node (node (lf 15637881001) (lf 7231952427191074488352) (lf 15637881001) (lf 15637881001)) (lf 16711885015) (lf 3342663) (lf 117660227256406))) (node (node (node (lf 1384583) (lf 1022424876948422668) (lf 1384583) (lf 1384583)) (lf 1515577) (lf 66528037642341) (lf 1080981567373705302)) (node (node (lf 10403111059) (lf 1022424878290599968) (lf 10403111059) (lf 10403111059)) (lf 7047028807) (lf 2007219) (lf 835668)) (node (node (lf 1318945) (lf 7231916387398939181068) (lf 1318945) (lf 1318945)) (lf 12396716465226405969936) (lf 2089213) (lf 113261375291470)) (node (node (lf 130304812916909) (lf 7674728336952530599984) (lf 130304812916909) (lf 130304812916909)) (lf 9224362949183415074970) (lf 3440987) (lf 1117004865827815500))) (node (node (node (lf 10403045515) (lf 1022425976594284558) (lf 10403045515) (lf 10403045515)) (lf 4094074925) (lf 1958091) (lf 13691633740)) (node (node (lf 14429642899) (lf 1022420480646676518) (lf 14429642899) (lf 14429642899)) (lf 15638143177) (lf 8389566517) (lf 15301656676)) (node (node (lf 125906229469349) (lf 8560009904213916385294) (lf 125906229469349) (lf 125906229469349)) (lf 981902380672499858) (lf 3326217) (lf 1080989266572345444)) (node (node (lf 1071953480082833550) (lf 8560289168072744091736) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14967070927) (lf 3441009) (lf 981902372551442516)))) (node (node (node (node (lf 1335435) (lf 1080981565830119510) (lf 1335435) (lf 1335435)) (lf 12550824099) (lf 1810593) (lf 11543830572)) (node (node (lf 1187857) (lf 1022405086409916438) (lf 1187857) (lf 1187857)) (lf 13356277955) (lf 16980484301) (lf 14362820694)) (node (node (lf 14564139161) (lf 1044959920468590648) (lf 14564139161) (lf 14564139161)) (lf 121510062301381) (lf 13872496543863466164312) (lf 1135002775152721964)) (node (node (lf 3825606697) (lf 6789122477532624715798) (lf 3825606697) (lf 3825606697)) (lf 135804116066455) (lf 3309863) (lf 981883681659109428))) (node (node (node (lf 319495) (lf 1135043453861691494) (lf 319495) (lf 319495)) (lf 9002857885867424645268) (lf 9003074085041039229092) (lf 927853682484691020)) (node (node (lf 11879456909) (lf 1022424877887946778) (lf 11879456909) (lf 11879456909)) (lf 98531217785703672605851654) (lf 13577312605488510992432) (lf 13825114190)) (node (node (lf 270351) (lf 1044959921408114758) (lf 270351) (lf 270351)) (lf 114912858267791) (lf 2072701) (lf 102266662404148)) (node (node (lf 12550774955) (lf 8117396142730743578656) (lf 12550774955) (lf 12550774955)) (lf 104576584825608357357961290) (lf 3244369) (lf 927853680270098508))) (node (node (node (lf 1253521) (lf 1022438071088152588) (lf 1253521) (lf 1253521)) (lf 11511308765289616048152) (lf 1117024664621449416) (lf 1117018060974129252)) (node (node (lf 14161240211) (lf 1022438072430329888) (lf 14161240211) (lf 14161240211)) (lf 5973352521) (lf 2056419) (lf 2080852)) (node (node (lf 11208532131) (lf 5682272792713718054926) (lf 11208532131) (lf 11208532131)) (lf 14027448465) (lf 2072825) (lf 113261375438926)) (node (node (lf 8707655931444491223180) (lf 8117540266714912718896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 68725718605909) (lf 3514795) (lf 8412679181188222074958))) (node (node (node (lf 13624369291) (lf 1022439170734014478) (lf 13624369291) (lf 13624369291)) (lf 139100906021045) (lf 1663147) (lf 14631157850)) (node (node (lf 2214797335) (lf 1022435873809694758) (lf 2214797335) (lf 2214797335)) (lf 6107553867) (lf 16712114405) (lf 17047519332)) (node (node (lf 8412526037914533249156) (lf 8117459183229922230286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 51132995510293) (lf 3326221) (lf 136351119769702)) (node (lf 7583703081) (lf 17114587343) (lf 3252619) (lf 1117010363385823316)))) (node (node (node (node (lf 1597603) (lf 9298239994716249522262) (lf 1597603) (lf 1597603)) (lf 31339638464533) (lf 1712289) (lf 13825531982)) (node (node (lf 5435957263) (lf 1022424877619511318) (lf 5435957263) (lf 5435957263)) (lf 14161633475) (lf 7584211047) (lf 16644522104)) (node (node (lf 120409073868939) (lf 1022438074309378108) (lf 120409073868939) (lf 120409073868939)) (lf 8707854109071898132676) (lf 16712114361) (lf 981886984891613228)) (node (node (lf 11879653543) (lf 6789122479731647971354) (lf 11879653543) (lf 11879653543)) (lf 9076798001593970114710) (lf 3277107) (lf 139650057158708))) (node (node (node (lf 1368199) (lf 1022399588180606988) (lf 1368199) (lf 1368199)) (lf 16577405079) (lf 108203214782563847118798886) (lf 1117004866834595916)) (node (node (lf 14027202705) (lf 1022438072027676698) (lf 14027202705) (lf 14027202705)) (lf 927851487757353094) (lf 16175145137) (lf 13825261646)) (node (node (lf 221207) (lf 1044959922079203408) (lf 221207) (lf 221207)) (lf 8781650092566125297862) (lf 114852565098911132447113276) (lf 139650057748532)) (node (node (lf 1417261) (lf 8117540257918819696672) (lf 1417261) (lf 1417261)) (lf 104576584825607806998102042) (lf 3408215) (lf 1117004865827668044))) (node (node (node (lf 1646745) (lf 1022399588314824718) (lf 1646745) (lf 1646745)) (lf 1116994424494424216) (lf 1117024664621220008) (lf 138547525812326)) (node (node (lf 10182981044251920580612) (lf 1022413883442593828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 14027399367) (lf 9224480056518695862450) (lf 138552827412566)) (node (node (lf 55528894341157) (lf 8559964868217642598414) (lf 55528894341157) (lf 55528894341157)) (lf 5839167571) (lf 3416479) (lf 138550143058004)) (node (node (lf 97318524510351) (lf 8117450199120411656248) (lf 97318524510351) (lf 97318524510351)) (lf 16980353243) (lf 3359079) (lf 8855464089352839921742))) (node (node (node (lf 9887797121270329483268) (lf 1022405086275698708) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 138551150198964) (lf 7584194605) (lf 16644423800)) (node (node (lf 5972893717) (lf 1022424879364341808) (lf 5972893717) (lf 5972893717)) (lf 14698520779) (lf 16443547829) (lf 2080870)) (node (node (lf 10847144904496058220550) (lf 8560289127390813863950) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 52232775721031) (lf 3277077) (lf 139654084280432)) (node (lf 132503030833297) (lf 1827037) (lf 3449251) (lf 125351171489876))))))
set_option maxRecDepth 524288 in
private def p16378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14622e1c1af08bd16ce28d838b8b76173a198c2f706c617842f385cd0b66170c1df8331027a0e2a2e0c56d0b2205f21c3c363074627e41c385c10b9d299e0dc826494b701bc04a45ff888e120e24185fe86f30f541bc852c8b0703ac2c1856494a701bc52b4a3980de0242507c4e3090e0f645078a2d945a14e2515c30307be0f22507c36307b20bd41db49f5856210f24d2c3dd079118560d6845a8c170d8417b83b686f30de42d485ce8c070fb41b283c88bff0a8c21145fd852e0b022fbc3a30a2d14b617a852c8beb008c5334073807601ca2f9c215134917c65328a5a83ab00fc0ea45eb8a6627d22f4c50914a50a6e020829a8bbf14d453545d9807a28aa296c52d147110be05b8a0e8847108c21740dd804a037221ec4250879058e013816282cb009c0b24161804e0582152c029054901f6011807c80f3008c03c407b804601ea03fc02300fd03ae01a80ea82ff00dc0bf417d806e05f2153c029054d037e01280de856f00e415b42b980720ae215ac03905690aee01c82ba887f109421f45d78c161762263c615098d175630a85de8b4f17ac2d345958bd616522c7c5eb0b1d15d62f585748b7317ac2dc457d8bee15f22d6c5f70b59170e2eb85c28b7b17cc2f845bb8bfe17f22d4c5ff0b79168e2d185a88b5f168c2f4459f8b4616ea2cec5a30b5d165e2ea859c8b2317542cb456f8c061642263c5f5098d082e2cf820a809315bc024456d8ada01222b3c567009115962b280488a7314ac29c453f8a5614fa4fdc52b13f50eee29683ba877f14b41df43b78a5a0eda1dcc52d07710ef629683bc8863108c2184a5d807629d252bc03b14ad0d4e1a98a72946314cc5184a2783662972510c03d1441021605b80848ba7109c2e94a258082289a511c5331449286e29a8a229417067450d40e1805a03820c3c03f030d0b0602082c0858b010416242bf80820afa15ec04105791536298854c93e714c44f94175805e05d21e6c53307990f2e29983ca84d714d413543d18a660f421e4c53307910f3e29983ce811300ac04440878056021a0adc42b02b5039601680e481c700b40714095807602522a3c02d141503c601e80f0812700ec049408f8076023a048c03b0121022e015808a81cf00b40734437884e10da0b9c02f02e505de017817682f300bc0bc42ab80620aaa154c03105510abe01882ae855b00c415642658a6a0992133c53504cd09a629a82688873109c21c452f8a5e151a199c03b066529be2478a6e94ab14cc52a42c3807e0b0a039c08f00e201cc23c47178efa07d438b429d858210a414e84de86d311d40de81bb09be0d9e1b3836900410cce059833314eb01cc04846eb807600fc0f546b38dd61aca539c4a505fa0d0a4d2ca650036033c0c3824c930b26944c2821f137129c6008801302451bae36a83d50dd514ee295853a8b3717cc2cd453d8a5614f20e3c1c708f129be015802f03fa06cc0eb495589f229ba13fc96b043e25520edc27f03b529be016802f041a09641194a6d831623ea535c1df04d5299e0248a6700fd29a610982448bbb17cc2ee45698bee15a40244a5f8092297c0b045db8bb617fc30646058216018a2c1c6030b05171e2e3857b8c0a15ea533c5710acd299601e803f0499298e2da85718c0a15c2530c04902c6297e00485668dc70f5c371456b809215ac2e441ff83fe018a2c6c5f70b19049e08b8062824b049c00a812494bb07f425381ec94b7093412280cf021603c2518c303146117062ff85c08b67175c2d945e58be6179252cc061041128ce2128a3294af02c40484a5588e613641e74a53856610f2528c459149f06ac12f4a4585fa0c7a4fbc56b0091182629a8477037606f44fb42198a6a137410b8219148a0f422afc55f0c1129361a484b89403123c1ad83228b9718542e542058a6a2802101c20500b2080a525c53513e5292629a854c860b0c1418080208883109422045d38346067421b42c38856061a0eac48f058607540fe81868ac315842e945cd8c161732523c077023a2916183802094870074091429f80ee0a7c06b8020948307d425b4a3f885210ac0104a3d8a6a084c13545b18be616c251dc4b70bdb182430585ec9433126c50c4a3986c20f541db4a37837207b251ac427092a28622f1c5ff0bc528ce1598440945f11b42328a2e94630d941e44a2f89f610da516c5cb0c2a181a515c0950126005402b80f08ad717ac2b54a29842a137c0698246944f0a5c15f4237805e06740ab8176845b08b42678236810b00ac0e68084944b0d941e54a23841e0992510c51101e1287e1068246943b00b408880629437055c0ba42c3833e06740ea429b85360cec16182c1066a0a5c18f433b85ba0b7c18f429b86760a6a50cc535036e11e250bc2fd08f1038606580e0942b0f1c23c4a1385fe11e2508c11502a1283e0e68208941b02d40a8458b80560212004c6050b15000600480030002012415a85650b57180c2d5435986b2018a505c0c901c9281629983ef140927d64fa83d09413083c11a4435884e10d24fec51109bd169629989fc8ac7158c2d24a078426137a502c3030791280e29a821304c9280610981b904c927fe174845e93fb0c0c1b283d093f7138c243853a93f314b41b083d7076d27de1e789f586d60db4010429b85360b124f9c50f0a99116602b805d0411115e22b806108b1) (q (ReplayFast.packedGroup 6 0x21e20bbc8db084e10ac34886fb02ee06944a14ad5884e155c569c55908ad2b4617289bc958f109c0d7845d00be097a33bc427085619da562c015010d2b0e21688ce94d709443444a49807200d445048e9884e1fcc22387f08df31be44a2479189a21364214839d07360cd415f46f9884e249c4748911111e2504216821f06ee1e42378c4270df2111c37846ef8896113c3774a31884e10ac0d4817693f3233c1ba88d493eb0ce455849bd884e10a41564317862e0b94155499b83460912337c02d0cdd1bee4758895043e245a379c4270de61c0422286fa92f30444073468d884e1b4436784450d991a26213868d0d1611143444943922e0a4448448a9884e10a417382ac8cff235c4898291120919ee08b8063035619e60d381d68cef069c0bb46759196231410f887e8ce324d44a18383115119be065806d147d19ae27d852e82e313fc0b8456b8ad60ea2330c2d706520ad42b0834a8c370a5c15643978b4e17221c9c393072e137a120ca21048118660ab81728bf302dc2c545e9842e06ec13244e5887206a421a442389ca108a2f3c0b506450f3617f83dd0799086626e82188b6311dc0dd81bd0bd50f2e2a9867c85e70bcc33e85530d050f0621285e885e70bcc1e5867706ca19d41b6836b09a6137434186190c360f042a68471095219ec162826b0ce20acc52d83eb12f2051c09b899b137a169608480f0878313741e083c50c1209aa1e5c3cb0b4a1a0c2548ac4879716941f283ca8b4b0bcc26986830bce169430385cb15961a0417b85b08b4b2b2c340847d1586122426a853b0cc219ac13689a487970bcc2698a490d050bce179867a870f12242f68a4085e717e45658681079619fc2d286750a0e0bcc33b8683093e112c3378679070e2b421f3c9f5067d0e1e28383e705660e1c33946798a1e1a0a337c42507ca0fdc33882b314d517e6341850f0bf1173e29c85cf0a2d17e634182f30cee0bdc2f3c6710b7f12a41fb8a488b6327e433945a58d060fd434185510d061434561867f0b4a19ec24f844b04261534238846d04ca27f413685410d0211f429d860f0c1a17942dd843d0a2e0ac41d0839882c706540b145a58a0a19ea1e8c3f90a990f2e2a88682862b1284212844b0bf10bce341831505e6154433f42f385e619d434183f1079619c425489f287970fc44f98acb0d0211f41f88ac308de0f2433d83d3084a112c29c85e70c1d0bce1798315893e19ea179c2130d060fe42868535062a0f2c1e885a508e60bfc33884df0cde0d24179431584261a0c1fc850d0c32186c29a811d023e28fc26f86110cde2b4c1798309879211bc2a642f38d060fe45658681061219c4179847d15860f4c29c86730c1e16c42de8315096a0a8c33c84f7158e19fa184c47d158628c42df83d306112b4e34183f90c2219bc286834915a319c42548a48861312d42f6853884330f44184821894470d941cc45bf8cf6112c222867f09ee19e21c4c5bf0711281e29a8a06890b0fb45114431890a09440af8430959f0fb43084acd87ae1a04565c54f0d052b262dd85ee838707d40e14ac7889619ea520c47f14812b161f4867095872b14340855715852b162768672958719fc2738672948b0d4452245d7841e2824117811101c510c621885d70a31108e22784228baf175c2fd4a1f8b7a12da24ac50b04b2287a0b8c49502e1034606980d109bd285e17e84ad1501168e05781508b030b2414a80df0b020a922ccc10f01c505fe21d817e8b2f02a42db834b064e2ac215dc43b02fe0aec2ce85988acb0ab41548493142d11462b3857b01bd11362358477064507ee2b6859703f5058e01b802702a611340bf856f0b12159422881628aef0a942d18576952b017454a4ac188ca11bc1914a8189362a022c0c5a30b0129862228818889b009c226844514c12afe2b7817c9477032407148f788fa28ea277c2cf0ad1135623e84ef04e214ea125c20d11ed090e12584d504852af607f80c3070603aa06ac0d509bd2aee06e800700f108fe06580e2847308fc11c84de8483090426f4a97952e037a219c43305592ae606280de956f01b40434ab580ea048a559c57100f52ac603580ad0121092626d84d104912abe0d28176947728ec29c4aad834e05d247bc50b0489202e16b893e8f47054c0bf4793926223dc21d894489eb0dcc06f44e989d21e8c27a880a89d3139c2748792955701ac04745fd85ba17f2554c15302c1072e0e58174954f00c4015832093fb14d410989fc954b044c0734aa384262a4a550c2710d192a7e05a808a953b01b40914a9b80de048a54cc213048d28ce2848a32952f15d42bf4a9580ae081a549c1b904d52a4606b8a8f86de00640914a8d814a0d3c531807c9517033c07845f38be6061c00b8122951306cc0ec4a87836607b2542c4ff09bd2a0e0678246950306cc23c4a7f86c20ee253ec4ab0a9929ee13084de94f301ac010417182e210da53bc171092a10e2275c20f09bd025624084eb0a7101c60388094934b06dc50d461185fe26922d6c2990551122624482730a7515862d685b6845b13ac24085d10ac2177430884310a7e0574136822c86f313941b183a306f129d6136826494e7033c5104a6b866217a22fcc5e90a2e17562ea85f88b7f157c2df45e78bca17a21bcc2a306f11786037808e8b9f157c2fd445b835e116a2e6c4e5088e) (ReplayFast.packedGroup 6 0x141421f85e30bca17bc3008a410a2e0e8c3964509904e1fac410850908830acc19884408e7b109c29a84ff041a03545474439886e27fc21c438b86c21cf456682510715266e21b843905d227fc2e1899a87170ef41c58518862b139c18a45b19592290210cc5b1043209aa591c43909ca05ca590c21315460d9408f836b0be206140104b1f8aa21c22535c3e90771125e24684a505fa0d4c19f8af50c360c821f0c3e1092d175e27e85e9041e269413385d70196282455682308baf083c2eb817500ba069c5354647821603c2183c1b91435059e1b583070791056e0b3815a86bb191c51f435986ba0d6258ac1b714052b3e0d9848f08f11f461b28ace802f005c00d812289e7113c3e842a585a60a92218c4f308610cc61f4833086d314d41b4429d80820a72582c2db16291d5e23e875695e303f4578407d814601f257bc2d515ed0836213820c8347068c5824ad983162b620bfc18f02fd173628285cc961b09dc5864afd820e2bf2554c18b1551108e23d84228497096412543c189460f020e5c1a5039528ae1f78a2a885f06ac217466d85e619b257ac06b15e92c76087823e8c370b7430d4a7789fe29da512c2dd1449282e0178a0a8b8f03fc2e34b1b82f60912544c1fd1511049e0d58126892f125c2974b19806a03e42b44b1780c2016c10084a7041102ce0598339147113d606280ff09e92c560cd8b13820a15a2588c48f09892c3e05b89c28bc302c42f045eb88e211dc1a2431b81720c6c55b44eb894a0bf42468478872f17ac08e802085a30b441b8830d054b0e5c15241df8a6a13aa039c48d05fa0d4c0ef80b100e51d5e0fa84890bda12e2226c2df057d07be22682a883cf07bc23881e6895312a425587568cd712443354b0d943613f4235852e889b11342b24b0b82d2056a1fcc36507f20f22066c10f01c608fc06683ce961302d44e1c06d0b150c5628483a30629057e0af89c2875727dc2e483aa871f0e3c1604921876a1b6215dc091064e0aea06ac0d701a90bae188811380ce026403d400f8026003c08982eb00c5077605c892083a7074c23581dc960f0c9c0484b05830e129c22f4397872e0ea2156c2e905592c0e17182c0950b0b7c1604087863a021a08bc1170a4e0bbc1d8420d841a2a12580c06900f52bfe06880f0815b01ac056808695fb03240784ae981962ba2277c03909dd1abe1658329069515de2b886ae801b003400383130aee01ea57dc1af08b92ae607d8ab888670ba42194619833a1862228c02508a12be601280ff05ae114257bc29508760ada086c10d15152bd6056858a95e712a42a646b389c614ea0f2c6b303ca2bcc1ed86aa95e71b2c0f2c3d707b21a9a0efc1df03ca11e2578c0c5043e037203ec1c100f92bbe02e805f08bd2bb606280ff06e6171e06f85c707512bae1c880d301e12ba608980e295cf06bc0d3843695cb0cf451c4ae3870622aa03fc0a100fd2b860378a3e95bf026c43840558aae015256ec4b311a52b6e12c867694db0dd434648059476225a3ffc87f01fe23523e8c44b0ffd1ef640287bd05461f443e7c4450f9d201622784470f9a0a8c40248fb91f624b4168893e921f243c53688ea95b3088455444bf897e115a56bc10301f6223a555c0ad15552b562ac86ee95a7028455dc06900f12abe213842b155d29ae071823094c320741184a5f8a2a236a40eca3b048d204e213881d14c2204a51dc10714750926084824882db01740b680e680ab01542138ad292430c6c0434915884e10a4403490f832a063c46e490d8052009c47148fb85b20b54492449982a6297a13dc111047d015624c84cb00aa14bc20b855904f523b62138429055d205e05080a910a51abe2bd8aba8d5b1abc22386ac900f0c7415746f18512248233dc0110096021a114c2290ced09ee24c84cb00aa14bc23a84db07be099409288170dde04b446141fb896607ea070c0e11212063447d40e18332063c476405588da11cc23a84270852126413d80e10de2045c2a285250ab2153c2028419158e2064400825f009e015433d8807057e0d0c156806b063e021a403c90d08e611b419f88070dde24fc19486c6921b1bbc4a548098982116a400c05900ae097a378c0e104f6134426c84290a8a155c2ac8ac70de2202440c82c1057e0fcc400839a9033017c030825e901309ec07085450aae156456386f10a9e134426c8809073a20060748800902f1bbc46d4809958e1bc4400880707061b82403c6ef126d2006563846d08ea1bbc4a488ab0216151c11d825f112a06ac1b981e90ce51efe213880f1032113c40b46ef884e1bba378c4270dde25120bbc32906fe1f4a070c0e1083a1bc4070827b0a8a155c2ac842708ae1efc0bb89448f7f1efc213845702ee252444a83730da6094434347bf821e039a3dec42710121bce4008445100d1bc60708473084e12642a285570ab2103420f841d1226115c4878911122e1bc4379890b063e0dc43ddc7bf0f7a111c3dd46f3921e244448a84d108da11cc26c842708520abc156833b0646243419f8399039a0ca41bf88fd09661f6a378c913084e10a4185830d055e242a330c37f0cc103862ac80e1084e155c22b89170ddf1bcc37786f081c309ec07085570ab205da072c0cb01c905de53586f281c32b5446d827b0a9e05dc2a388ab005a04a446180e10196013451f806f0262))) (q (q (ReplayFast.packedGroup 6 0xa7c128828b0f36113c4ec429f938a279425989e0848320543ca872f089e09440fa89c881db03b43bf41ef87da0d941e4847313f9007e2ab854f0e0e153c2ab827709d209e42a285430a82007c127880114a22b2c0dc8aa30dfe1414218843502f606f60f481e7095a28e2076c73f0eca141c38c83e10ee5007e10980ed080a106420e8aa5003e06e4551817308ae05e40de8511048e0e344fe86910dde1bea0dec45709d20c1408686ff048614140bd84310716112c145828d1359007e10984e90efe1cfc128801f0a2209140bd81ee803f0e8410984e90eca141c28d86010bca007c135810d09ca090a00fc47108ee1bfc00f849f08960f9a076c21309d214d407681bd0a22091c122854701de05ec12081b91546060c091845700de0de437f81ed0a0a11b425683930862112c1c5829f04a20a2c3c68975065e274a1bcc379041202fc210424184261444122817b0efe1cfc12881ef87161bfa0dec535092206e4551870504820de437f81ef08ae112c128828b037a27621bcc459017702ec0a841ef89d21bfc22b801f08960e2c256891702f607ba120c42109c2116405f820903062a2c12140ed842613a429a840d081215940dc8aa302e603940bc83790a22091c122839101da03bc1208457024610a41b382af0df20ff4443837512150ff61468a5e86f32a8c0dc83e5042614d41fe8705095a138422c8a8b048e090c28184d102f610d423c825105fa1e6c3cc879506f21e222b2c20309221dfc0b58511048e09142a3839101da03bc120867f0cd20dcc0fa8884860b116418283b0803f007c27dc5050dfd13960bd843489c305ac257c3a30dc112463b283a30922094434844918406271433481f50efd10c63d08735105e20d42238430886b0e2c3cf873310560f86227843082d705ac145828d134d0d9e03b806d06450c1602d8a588603278c4c6837513bd05ae4e2828f1369007600e816a803f1c1c37f84e9003e1b8214fc98f13de0dcc4f841bd87461e5200fc49f08960e8c18a85170b621c9a00ec5570a9e124427d801f0cd60f841ff83df0826081421387830efe084c501826708e211dc0de8ab5003a035c4fe85d306de0d0c02d808e834707a452b81f082e7085c00b826a803f09e413b85450aae124427d8535042605cc0dc8aa3003e068c0b3830509a628ac1e4861108de0dbc02d806106ce2974104818503d5068e24884fb084e005c5388367053e14440d181ef0b66090c06780f10246116403781e683df11e403b8123019e07a452882428347060c30c845f086d007e55181b9042609e413b85450aae153c24884fb084e14d420481ef07de0fb408f811d078e11e400f805b162e0d9c048818503cd007e24884fb0346007c0c2836f15822bd42fc81e6834716cc0d1824301e2015c22c809103cd07be24884fb084e005c5388b2306ce0a7c28883fd095a11e4180856482e7084c13c82770a8a155c24884fb0a6a07bc0b9816709c2047418284d30c220dbc02f806110322884121861908710dbe15484e508be10d2182c49109f6109c26f83650be218644cd41738a9e1dfc2ab878303de09e41098277092213ec2138535095e09ac00b8a7116460a7c28885c30ba60c1423c85b30486033c078805d02e627fc517429f892213ec591803106ce109c26f80d5053e0a6423c836f0baa09140d1c619034628ba2eac4fb09220d9c573817304be28bc07681a3049912be3bf878308e211dc0dd81bd095e2c8c28885fd0ba60cfc2f58357011d174e3bd8765062a1d721b3cb2300c20ba41b344af83762c8c01881bd0426109c29a84df14ca0a6401080d11452093440c880115ce18640318aef086d07be13c82770a8a155c2a7849109f6109c29a840903de0fbc2708263078e12bc23c44e1842609ac23b81bb037a0f3c59184d306da0dac0188a65004107be109849109f6109c29a81ef04d6005c5388b2309c214441fe830508f216cc2e18243019e03c4091805f003201b456082a88b87174c0c345b3892213ec40c8ae70b8605cc517430580620bf418083050552033c0308819030e090a270c03114e2005c26f80d5053e0a64091847906de01b41c88ac1048e20642d641ef8426109c29a847108ee06ec0de8b2303de14441fe85fd0682023c02d805908be0d9e0b9843683df00c426f8a6506ce0a641fe802114522064400858b03dd05ae0b5847f89c2154458a847e89c308143c2447f8aba11fc251ca0308e227ca23fc55d081a10141fa82050e2e080c3c087630746272c14489a682d72c7c0b581b70aba109c29a82130a1e09ac34084ab14fa28d41fb83f507e201dc2f8812302f6033c06a824709c2093c37e8703093e14241c5c505093e112c21f85d50a3105be3c0844b0a0a139c362876b05ee0e2a0b5c55d0a6a084c2878a6502de0fc42a6828308ca11c423784ff041a09ac4cd836b023e00bc0b5839682df157428784a30f02080c38b816f081a10141fa85b30ec60e8c4d1812d134d071623f81c48b671cf4141416f8aba143c10984a30a9a1194238826b02de0a0a220c5f102f611020b7c21309fe266c0b782230be60912251c55d0956084c2878a4b15460f941fb83f507e2046c2f8817b0e7a110441b88230fca1e7440d84e706c20bdc12883a30a0e16cc1df44418bc6209441c87e9103e141425184408bc7127c28484e70896) (ReplayFast.packedGroup 6 0x12dc25a817b03e60d1c0e983670c3a1a140ad802083c711f427681e307ea0fc417c83490d66122413682050e250be61f883f508fa0be21a4c60d0b760dea17cc4ed162a09b429d860d0b76007c36c41e388fa13b417c860d0b76007c23f81e30fa21b7217cc2f90d6509960db847d02a9078e3b381e31019094e0db861109ba09920fbc0c7003a07dc12983ff080a10241fb83f507e21eb43d287a907460f6c1a489ea84a713b4129847f03f107de23e82f307ea0fc41d385fb0abe07dc0db8154874f13b41bdc01f08fe203217cc26d09450716276853907b60712179c2a905e505560aa86b284ab13b429c848907b61c6a129c47d09da17ec2af820b8a720f6c34941f789da14e424483db0e45078e2868a7c838b122433240c7803a11f427683d706c214e4307860d0c0e166c2de85a90b960ebc18582f903ee082c1d3825304aa031c1f283f70c160edc31981c50e39031e12a825309da0f5c1b0847d0a7218342d482f90c0e172c2dd860f0b7a17942cd837b0782071406383bc838b07d4139846308c20bdc0e287571482029422981e287830aa438543a784160074276847d07ae14e430385cb0c1a16ec00f847f07aa07e2105c3af06160074276847d07ae14e430385cb06c2082c272849107ca0ffc2068405076e118414588f70a2a0a344df420b803a13b423e83d70a72181c2e5860d0b760d8400f847f0416046c13b83e507ee0fd43058aa30ea1082e1de83b905ee0f9425441f7875e082c0fb40c7818e07e21bdc2a90c5d0be6012802906f507e6154874683ef0074276847d07ae14e430685bb06c2181c30785e503ee031c34d41f789da11f41eb85390c0e172c1b083bd07720bc423082f905ee07dc1eb8361061613b423e85390c0e172c1de846105f20bdc1dc84e105e207e414588f683f30f941e041f789da0c2c27083e508fa14e430685bb0b52183c2de83c111ee12d428e81f703f20e941d3834b0b6e10d41bd8025084910d601484258c6a15a2105c43509cd05561368a02818f14ac212849f0896141421f847f098e05541288253018e05f42ca820a89cf0ebc185801d09cb13b423e83d70a72181c2e58361077a0ee423082f905ee0f9425484e188fa14e430685bb0c1e16f42f2844b0a0a10f447b84b50a2e07e433044a98952292a1e0c44f0781127653a829288ff112c282851887ab0f941fb83f50c161e9a1e0c4a90a620f043a38a81084e1ed21e0c4a9078228642688a7c878312a451a876c875f0074276847d07ae14e430385cb076614dc1f183d507820ebc24e849108fd12761f283f70c161a921d7c3d5078213b423e83d70a72181c2e5852d07ca127415483ae893b13b423e83d70a72181c2e5852d07ca124608d8276878313b423e83d70a72181c2e5860f0b7a0d840f783bd08c20bdc1e0447f85521c6c140820304e607d44e643d587aa10d434984ed08fa0f5c29c86070b9614b41f28441855219b221ac11b036e28f2211c1710e890f56276847d07ae14e430385cb06c207bc1de83b905ee0f9428782a908621d2213bc21304ed0f0628784310e421edc2258a40875f143c276847d07ae14e430385cb0c1e16f429683e50e1627cc218849d0eae29041a4844b0f550e4e4eb841d13510836273820c803f139c00f4303895a0c0c23c42118546108a05cc2ff064a0c7c20480b913860f32106c5070bed0076106801d0d45056e108815a83df0f540f7433185660cc41e04301875e0e4c180443187ee2bca1fec9c112de05244cc415b836a056a182c2fd0609074e017802b03a50aa625589f2841b00742a786a082e329dc0b8820d05320ba415443e786a20bf419143e1891a284a1e2c8011421007600e85530ab21c221dfc4eb084e125a1d7c30106e60ddc4ee439393120dc44c54391836e083c13a8268871b09d44d2437986c20fa417b83be86cb1284526430586a20d0a17ac839105a111c419429f889e20da13bc26b048311c452541ef86c207ba11eca95017507be17a83bc83cf1f4409140198032290a0f1c0490b3e0d2a086c247075e04320c1c05b02df017c0a8415f8e0e1b8400fc5070746146a00ec01f003a153c23f401d803e2c5400f801d08fe08142f485d702f2080c39f877f0e321dcc0fa826f02bd05ae0d08186803f007400f81830aa205ac13a81b70a0205bc25582130a1e2a8c52583f707ea0fc42f8817b0e06078c41b849f0a11078e27386fd07160944347416f8f021df4109850f04d6046c0f189f315e61de4236816f140e0d943b183150eb5078e08d83f707e205bc3bc41bd8956292a0b5c50f042615440b58aa314fa0fdc1fa83f108821bf20b5c2830a1e084c2a8871704061e043be816b13e62bcc22b877908e2112c13589db14b605344ba416b8aa21e0427383ff081a10141fa87630a0e0e8c4eb816b049e089428d89870c020ddc2ee84230de9060e00f870881db10341e44053947608ca00fc01d0a82153c2a185570a8a09dc13c801f0e0e07bc07681b91546047c08e8183100229440f18167037a00fc0d0818504be014c01041e3954606e41f783c51472079c0f6823d08da281a0c1c1ef0e0a03b4551811d023e06e410984e90a6a060c202810d02ce091c121850302f600fc0c2843500420944318418381da090422c80f1048e090c268818303c628541bc424188ae09041d1816b083e)) (q (ReplayFast.packedGroup 6 0x13fc0208af5064217f4288836881af007427683d70a7a181c2e58535003e154c06b80c7818e1b1a06bc48d06b6129417e83bf01070ffc1f9829b07ce2bd41a04073803a13b41eb853d0c0e172c30685bb0c1e1794107853506c2007c246835b0ab6154c08d83bd041a0714178846107ca01cc2538205037211e413a83bf084e13443f687e70fc614140ad4073803a13b41eb853d0c0e172c08d820d06c20ef417881c5003e020c0b8847508e20f9429a848d06b6154c00c8ab501ae1d7424b833f00e613fc26289fd160505c608d8083003e0d6c00e83d709da14f430385cb041a0f940e285350aa60efc3634083803a0f5c276853d0c0e172c1b083bd05f60714106801f06b6156c2a984b104ea05c4041870682e306dc29a84eb0d8d020e0df830b123e246c2088417123a23341d28a8d0272213443580818102020c047415d871a06f2086c10b149d03a600f85530d6a007c2a986ed003e154c351801d09da007c2a980e9021a14f430385cb03de046c0d8410d81d213b40b886ed0d6a046c2438a2d03dd03a61ed83d70f89014e0db8282803f014c00f870480a7014c00f86a280a7007429b801f0aba014c1ff815d07da0fbc285821314ca04341358267036e03a4304410d8426142c08685f102f61a4437086c709aa128430786ff0bca28ca0aec15d03632a8c336415d803a007c276847d041614e430385cb00a60f9408d820d0dd903a64aa828280a7007429b801f0aba014c23e84ed0cda078c29d860f0bba142c1d980e903ed043608e811f0a16084c532895509f2096424a824b147e281c51d836b0466055c01040e58a1613e412c852880a70074276847d003e082c29c860f0b3614dc2ae821301ca05c41358aa304ce06c40db87190506070c27c8259092a057402940e5803e1bb400e8537003e1574109810d0032046c28584ed08fa082c29c86070b96183c2de836103de0ef417884610d060814072828309f2096424a824b0a5228ec06784430466048c52084b5141610cc0368725068e124c19040e5803a13b423e801f041614e408d86070b960d841de85370aba084c086868305e20714106838d01ca094420b841307c604ec29a86c7095a285c51a833f10fe186c4fc4251871a039400e801f0a6e1574109810d0d06078c105811b09da11f429c86070b960d841de846105e2071428586130ac6183c2de853504a2053c20f86c7095a28d419f861b04a60d0c149806f049e2a0c091425383e60a2c54380af14220c02128c50b14ca10841a384b905160a3c4c189b711ae26fc1ba851f04ba096c4dd84df00620b941ac85ac84230d2c55985b4821b142c292810c841b0f5c53f420b87ae1bb20fbc21314ca2a8c08e862b0d6a2c8430841e384da081434140e98a16084c5328aa30a6a1bb431586ff023e04745908a3f09be13dc07486f6837b09cc334417184e209cc348866907221a8a063c3d703ed007e00f80c70d39056e2e68447049e2c6c21f40c7803e007406381710a6e056c14182050cf9056e10781e30c0e172c33e8a93023606f41fb815a83f314341fa8a7c83ef0fa430541e389da122433340c7803e0074179838d09da2a84063853d0c0e172c0db850f042610c4135811b0dce1b040e2c36114d5056e37383790d81031e1eb86e6803f007400f8551018e1a7a0aaca630695031e0b880c681d3111424140c7818e154437440c788fa154427683d706c214e430385cb018e0f941fb83b90c16046c5518758818f172c28782770862046c1de82f70d85007e00e847d018e007c127825102aa03a40ad860f0d6609b434c83f10c22134c26e84cd14c21a120adc5e502b60fc430884d309ba0aa4122817b038a1d1a0adc74305520fdc1fa87a90f5a0c543d940e988fa03a430782850d6503a6127825102aa056c29b80e907e21f4430884cd09ba134c1b68a7d0946091c122828301e228ec02e823303a7055c0c340e98bca093c128815b03ee0f942a483f50426091c12280e902f607142768731101a12241af850707460e220e2c49f0896141421f415b82b6183c132415b88fa13b42f2815b07e2094c13682750a7618342dd81e30d15056e2de85e502b505560aa817187e211020aac47d02aa09440b882550c1a16ec30785bd038a0fd40fc87b2838b16f40e987b282e311f4276817107e20714307820a838b14c42ee850f05521d0439b8211084505c623e853109da1e943c383db0a1e14e40b8860f0f621774108415588fa05540e2860f041a0bce1f882f2841b16f4127847d03ee15242a583f707ea084c123820d03722a8c545805708b228e40f6420d8e261d2c3a981f506c907e624f844b1482083439541f78b7a074c154876683a7127c2258a4105521c4a0aac25108fa06dc0aa860f0c1a17942dd81d307e2078c1c6868a83c713b424f844b0a0a10f428b820d05620e841c681e305521ce20f1c50d1445074e23e81b702aa183c2de85e504a2056e0ad838d0f2d056e0db847d093e112c282843f096e05ec0f9815b095607a20adc38d0e75007e063801d09da07dc0f1815b03a61f4400f84ed0912198a0e9c4ed0e3e122430685bb08fe1eca0adc1e309da1a643e8815b003f18342dd801f08fe1eba0adc3f10c220db41e683dd09da074c0ad8ac9003d056e23e86b304da13540b3815b03f1074e3e8869682b7126c24f844b0716) (ReplayFast.packedGroup 6 0x2ac04f80a511fe21b4427831703960c6448c88e3037e2b620a5c171124a0684161814b0156027c47f81e110d905c6163817c8297052c11d889f018603d412480250b0605c44958133081a233a0a5c1a1058608ec44f814b11fe07841b1414b884e0644471823704460a1c48c4117804a11b423a858502f6068411d836504920b0c44f818d11fe07b407a80c3029604cc09f80eb1256233c45b837d015e02cc5728925124602ac55e8567124e066408b892c831b227c21482c702fa06340d2892d059e248c15f833506b106960d78527042d063616384d109b6135c2658927059a1e4414e417d884e249416b88fb124e149c57d417b91e21344236836902f615340fb417b82f603ec07f88cf080e249a0bdc593004a109c215817b034a24b41a4836102fa054c4718677034e05d41c6836b10da027404c818c86d710a434d843b12460cf41ca82c4834b0694085803d006e164c1b581af084e10ac0178adb00c6085c16389250ace0294055818d909e072c47f417b831a063c47f817b12590696085803d084e016c1b6818b031a063c47188ff125a069422d436d812e016c01b8593084e159c1a4892d15f62b6c1b5c8e302a605f21b4c4d109b609320b8c37d08520e041c2892702e2248a1b3ca11119d0d960d582c30476078444f8363828e21b21b0c037031e159a124c037006a23c411d889e82f7109c29184be817705ec05d824f04910d7e01b88e3121a054c2e04359866e24ac0a4886c86a7111c4964349858e0bdc167833384ce248a118c4db099607241188aae8527144c14943318836249a18cc06b0bf10c5e0358084853b0a7449143158136029c4344309888e1114380413d827a04a4095885e834712dc2f681a2860701740a8413d912e04f44314301805a10ac214806f0196008217fc2fb125d0be617c88d085b70bfc16d82d912710bfe405894485fb109c214831685f724fc21d88f485f3231c21d88da85ef0b5416d892685e7248c21688e485e3213c42a837510790b9e2a2828284b7096c46d415789e2055a160c42705da20220d6c2ef03590aee51d825c835b06b40d4424b884e10ac125429b909e0c444924293884e12fa0abc48102ad0a1642188c90382231213cc1750446076213ac115017509c64558129118507fe18c82aa834b109c215802f034a07fc0ba426788520e3a132c8dd085a23c212ec4d109b6091a12dcac31189096624f838684ab109c21482ac84a7134426d81e10489094626884d9081a10741cc41c9884e10ac0e4824b834a05d2116c8db15ba2322115c323055d089e0678ae0842f0bb40d4405380a6099a106c9ed12fa0cac4f441c389c6070a0f7c04d00a20ec20f1c03d00820e7a0e2c01d0da106c60858a8a8353109c22e41a388fa14ea063c1a902e902560368020803f007434a81f7003e154c368401f89fa1b5400f81f70962068a00fc1ef099206c40fb81e3038a113c04a860f0b7a0e34063870f003e1d3a0d8c1b10da2082e2a981f6836307bc0e2844f096207dc26781b10d9619b453381a3044e08ac116820c836307bc0e2844f08f607dc27e84c90ebe1ff453e838d03620fdc394820d0faa07d410585d0841b07dc26784c914fa2a4c1f2811b07ea0fdc1dd83b905ee0d8c3e9420b8942287a102c48f1511080623b831e83ef007436b40838162078404141ef89f207a600e86d283c70fc453e415787b6055c2ed853e838b007427f86cc8387141423e844b0b9d06f627986f28363154c00e81a387a6061436584c9086213fc27c86d10da61b3435b844f0942068c1fa86c90a0e0cc436741a3899215342558672830b133426483f1061105ce2258445106105c617082c082bf062c24c415d839a2c3a093c2e7006200ec058812682b706ec0b9415789e2120a0a7c0370b8104760c782ba817302e423783f8818f0fec57940b98a1a0f42041c19f0401020608f811d147d014e029826a80e709e458a401f8942290200ec01d003e156c2a98706803b007c2a986a3003e19b425380730a6606e40ab801d06b612341ee82ff01720f841918429084e29541568b0f0989007600e84ed003e154c039866d02ae06f4040860f0bba020c0dc84a70a6618ac31686b51546047c08e83c3147e11e424586f70bfe1bfa041c01d003e154c041866d0372129c03985330c5618b40a78aa3023e047451f80c7060611e40d18185148d031e039801f0aa611a425d8603095e031a0a7c01d003e154c316862b09da055c0de80810c26158c30685bb0cda129c039855b02be0fb42428603148e056c0a7815d074210842618333146d057627d851a82b7085c0dc849d03e606140f44157803e01cc33681b9094e07f43758a6f0a662a8c0f4811f023a061451f8a47159d03a60ab81d681af0bfc19140c7851a0a2c1c9408387b61ad2040c48913f61c92039c01f0aa61bb400f85530d46020400e80730a6e0a0c102866c810303a4039801d09da0f5c00f8553010614f430385cb018e06dc109853506b6156c25282fd09d628d42688081154607f4513806f02462c440678ac7048d020617e84a5091a0d6c06b83ff07e60a6c50080810681035e17e84a5091a0cfc1a9861b01020c82041c2710d2101ce074801f003a154c0ae80730722035c27683d70a7a181c2e580c708ee11c4246835b0106123423b8aa708e2083c24b833f06a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae208ac6bf084e1af426884cb11b60be422386c3047614a2033c06708e60ac4236808d068e0d040018417081a22a44a382b109a213644a0839906fe1ae2045c9410706229a033c2b10596000c045806707a611cc158846d011a0d1c1a08003084e119c21486bd0d7e045419182ab0d4a0ba4188885b02c3111422386c10ab61b0a08ac00308e60ac4236808d068e0d0408a83d309b211cc1e786bb0d7e109c35e8429055a1adc46183d7088e1b142ab86c2822b11cc158846d011a0d0426884d9017604541ce86b9081a033208ac8a90005019e239846d011a0d1c1a088ad00ce187c33788a910fe23541b986b680cf027c421806706220842045c473056211b404683470682045418883d309b20c2c239811b079e058421384290556017c02d86c500aa022c0a8884282c30f6435d411585620b2c04f834b0b6e15f4239846d011a0d1c1a088a907a611cc233811506461a9208ac115011a04f446a84f5147621fa0a5c4270c35045e02f89bc822b02d40b789bc81eb109c21482e503fd038e4a38933070a229a06dc93d065624d2066c671019a0dfc1c088a0819b24c41c288a4818f042454540bb807a033c04a402d8a42115a004c9bd00be038a002c32d065e24ba001c009000a22dc0018ae9111100160048405001210640028929005a21b449583b509b211cc08d83cf08da24941a1832d0d7500b6004802d080a24aa016c005125200ec0018889060222dc1da846708e600b418f84d9079e02b414d86aa81130b84133402d88320026493800509b2000c4448a3b113e002401684730112032c1e788b71252134405d88cf081624ac1cd8920805b0df41c1802c8113000c4448a3b113e166404440098006222451d889f0012022605d88ce801300142338473063e24a40018889019a2c742cc81e5116e005402a8089081a0a6c49583b50d55001600280c7116e0ffc00440c787fe05c2062c4d109b200f4020839c817f00ec53c40bb800622240948131116e01bc43640af884e1ab203cc21b0a8d01be01d8300805b248c005c429150900264958003111200b409a8139113e21b401e8226800b105c4674003800601bc48580db032e064c47f823111c5000e037825d015e2494037890b01fa036c01284db099600f407a80030b4215fc05d800510da00cc2b3800900f2238c119821f15e2037445b80c1001605840b28095109e070447f868b04ae0a4c1a94095885610a4015809480f302bc49280bb004a03d4037890b01fa001443680330ace15c4001857f007a036c2368475084e119c2158429005e08c447f80bf043603740608007018a008445b806d109e01e40df80c7141624b426281eb096619f205fc06f01b608c447f8033121603f40128427085628c40bc892d037e07ea002c0af124a02ec001857f01ea00f4037890b01fa0094213842b022a23fc00288e3005e089c45b80c501ba086c10e8237146205e448c88f1125a06fc0e88361109e15c405f4005800615fc08a88ff015e249405d80f5007a01bc48580fd004a087c57880dd116e001400582270ace00ac004884f0382058208ac06f1216036c11888e315e222dc12985e0817701bc48580970156027c05280a911fe21b442788cf017601ac47881e1011d000e05789250b1e000c055809f02f623fc43688f101f7067c041c1e10585000e057892501ea01bc48580fd004a13442368467099627dc01c80370066248c478886d0006018417082e30586249c496852903c2145447f84c509661c02001c025015e249407a806f121603f44fb803310da00e449180030aea16e421482bf064e0d341a5830b010601e4056884e810700cc436803711e206fc0fa808311fd03d616382d705960ccc49340bf80d2028c03c40af815e107c46740af80de0a34485406f80de23fc0a5841f015d01be05782c1125a05f406d84db084e10ac265806f109e072c0ae88e3123208d411084c30d1101be05781170ae201bc05f886d00ce062c03c40bf80de063405782c1125a045c2bd80f511c6065413a88cf01f615dc06e81bf0186227c1a4808306be23c2037c18d015e02fc0be81170af6134426c80430142026406e88cf10da03040618115016601bc44f809101e2106c19b8398831b02bc05f818d01420d9a0c6c21b015e05f408b8571031a01e4003806710da02cc4958191149e149410d867711c602bc160892d032a092449382f701fe11441b98413125106460858115113e04d4467418d815e062e0df818c82fb05f40c888cf022e22dc06280af0af606bc06e417d822e15c445b818b109e05f40d288fe835f03fc198417d814605f455d41a58322233c10d8677015e02f40c5847508ce06ac0c680550986081c55181da832322dc0c5884f015e045c2b88ad3037e05f447f818d835602fc2618208831722dc0c580af022e15ec20d8415124e13d4494418b919e22dc0c5812b10d9062e46788b7015e27d40b8c12f125502be0b888ff015e052e14788ce815f04540b888ff022e00240a588f102f615c40578a0d109d02be0be807900ce21b40578a1082fb109c21581bf03822ab4471417182e209d4467417182e204dc4364171829623c408b800902f603d40b88275119e03ec471818b06bd03d601d81ab022e15c4213842b005e19dc0ba81cb043606fc4278577157603d445b8227113d05ee49284270856) (ReplayFast.packedGroup 6 0x24213842901b602f4042880710b5036e26884db01b606640cd819511fa238440e823081b7245c0cb8193121223ac15d8230817b001406d800300120bf416d8085128a24fc48b80050142008c0018427085226f4157861b00b601841858937007205bc2fa85b7128606fc1a784b10411022e446823f1175021626884cb0a52082c37740838296000a004c00315a2002203cc8450452212a004c003084e10a4233800908e608aa004c0050006136c213842b099603d400480a9014e023449d8939120201ac0e5808511ce246c12a8079111a08d41b982210d0d01e607a8af500aa03ec49d847309b2109c03783cf0c360bfc0724009800a000c07a842700f20b6c00488ed061626f430d8051010625144a4893f126e22541b986cf011601a415980bb0696230c2db857d1571022e1b985c715da030404a88c28107109c00184d90012186c4de88ed0616001407a807908e6022c04183cf017a03240728447003a1a342ad86d281cb1bf436783d70dc9032636686e30de902f62ab8ad48107014421380bb012a29240608083126224bc44583730d9e1b342248af88107016c4e180bb15ae0b6c23684db084e119c21584cb016e131404181cb02ba144c11a881904b902de37780b18aa207da041c46d08ea109c233842b096213140e5815d03fa020c0ea80b10092167c2d7834f05f61152045c42700061364004861b000a2b5c07a807905b613444a088911266009401c80bd117e02ec1ce808b016d02f621380030012186c4998039112200944a080f5127623b4185800515ae01e416d80bd025621d42cb84ef160a063c489823b11f102de21386dd016e1b6a05ec129114d02de22484470755023e21387f30fe223a43fb84450ab61fd2004c117047e002201bc427089e112c3294009822e039c0048225000603d403c82db000a03240728037147603da01bc46d08ce000c07a84c5016e136c23a822504d2132c297821b0452001405e811d006e01ac57a81fd011d00de4328867006e21aa08ec0fb047604a442f40e5851222d201bc027006d032603c80c901ca230a01bc03702be09cc35040c980f20324072c0e50ddd03260018031085610a408e803d019202f4010806b10f100260018079000a00c4268842b0852132c294814f0012049c377803d0192230c010806b025621e2004c00301ea11b426d842708ce10ac26584c5039608bc04280150011053e08b80e6824f1bbc08ec2710009045e08b8002821f029c050884881ef040c07b88a482030e0c2b540ff807200dc47940fd811624ca06dc1030202244205ec12b000902c60c482c3121d02360548ade81070094013888080d325145718936800b000c034808d0009019e40987bf0896111c408400580060014034841700ce21d4476885d08da109c20f841d081a21c44398877060a0dcc30d886f04a205da03ec6df07ae1b62033c417021e0544213842900b6019a03cc255000501a60028003084e10a443182ad15a2236c04188c5032a009c01d803111a60b6406d88a911aa02c4464822d017a02ac034858d1632225c0648a3f00d60a1411d88c700f22aa2034c0ab00de22b42b985b700d203f446b4069884e10a440382af10860c2c034807c81fb0d3c1858311015a210a058c0db11a600ec018842b085203f4052884300d60084064825d01b600ec214842b0062234c07e80a5108601ac01080c9112e22a446a8083118a03ec46381530162236c16c81ab143a0b744688383023903f604180fb01b6231c01b88db11a60b644628195004e03f42b68591118e236c0ca84270c360be43d140fd9152235407c880481b7236c46982d910fe036c42180a502c2053c07e80ff1196049c46a414f8106231407d88c702a6236c0ca802701f6053c463416181b6020c236847508ce08b4262828503ae199a082c30b055d036e43f810501fe036a082c03b085210ac018806b0042030443f88d311b6020c46284db084e041405588c901f6231c0a98aab02f2089c2ef817b01ba15e42b7817f02c105ee43f88c50436088433a88cd035610bc08581cd04be155413e417981f60da2082c0ad11b6020c4628195004e234c16c810513ee17242b485b706160c7445488d710fe0b6421388d506e60d3c27983ac820b109c01c816081b722a446a40bd9196236c26884cb0742145429480bc8107236c04188cb03362b4446982d909a2109c2158429099622a446a8529020a145405e81cb0496210c0df82af0c36029418588d1007217d205ec46d08ce08b426287008107236c56888d3084e10ac0d38677045205d410d822310fe22a446a80ff017a020c18e80ac810700940df82d908ea119c42181d9014a15dc1b08083118d02f646a887f11b611b4239842708ce10ac46b88ed06e60c8c34681cb1621019e03382aa811b045c2d1406788e6119c05e85e6800b000c0338327144a02344de82e5000a103406d4171927e0cac49b416588162162046c327144a2344195816480cf019c04641618c362342046c00315a2109c2148003055a0234236847302960d0449b842702c1019e046800308da11cc21382b100ce09545688341127e058635f81610d790456213811482df0b34589416595a2234a08ac4c10c29019e158808d08da11cc1a3834100ce000c45482b1084e10a40b282ad0229059646a82b109a2136444b839d0706)) (q (ReplayFast.packedGroup 6 0xc4e18055000e000418d88d7005e032c43f83770da900be00380950056014401f80410cbe218c17c809d022a2322001c009000e22b4001800f805604f2001c031000e002404b80010542136426d801501b2162c0ee805511ae003c01780390006096a017c00111aa00bc1b8800b0ff20e0c468400f800e00540ee88d7012e162c02a800102da003c46a83710da900e621386f48063001c00484d909b6109c215802d91a6027c0558863119200ac57a81cb01b206fc0188007118a03ec4638153008a086c0168aa8806325e412e402b805610ac21480be805f134426c802f0739002600480a3013202940038001054211cc2338031008e00e420d800b081e100c44b88631192234446b88d9004603ec1c2831305f20c943e04039814a001c01c40478072134426c841b0806218c012839e8073107446940318012029400384d109b200c41ce839b07e6009c20688d2806300240518099000e0004018803900b601840238897081610540668049114d018600088d510e6240c2058415004603ec06689410f260c4c3e0405b80020a84239846708260c92023c0a30132001c02180470002109c20f88631192234401180fb052a0e0c17c82b90f82203c2d582a30b8a0ea201cc03100120264052800700020a84236847308ce0c8446988a3125e21c449c838300b6100449e833f0071016e49c80011276012618983710f7100e604b8141147222ea018c00901320294000842900162c0c16288a310e224e449f833d127a0e040a088bb00de22341ba808e8013001c421800910a200c4429809f007220ea018c41b006100e641f800910a200e40038843083a00041508859107e134426c842910aa0e6c1c08b0310b60504420806f05e2023a01cc0071086025c2058853013e20ec572813f108100c6005802f85be1e42004c83f001220f4061802f006200e40a4883a80730e1400082950086011c04b8a39064e0ad42ce858701d500c60a08840805f00240008295107e001c42180430542216401788530802101c42b82f110aa0c341c182a4805f2164003840b1085002641f8007108600241c28383005e2162004c001052a20fc0048853013e20ec03788410062050442c4031800e210c02180010802215c168802f880e2152004c0071086002441d809d10920594011885b10760ac4268846d08e6136421383e5065e0e7c1a287d70fb2111426187da8013001c421883f00de21040a08164800f028404d8007102e20ec004883f005e04a4420402f816604d442c40098142001c00488170046216c04d883b01f6211c0128851087600bc01d8227006100be0008427005e1944216884480630284003812d1081001e00480a9000e023418b8289123500b655f8588800f026c003802d017604b4430402d8266217a003c007004b0cdc013400788ce0024012815d09960c6c2978001007619bc26c847301660f2405d811b005601ac51f80c101f6008c21584270396026c268839f005a0c9c0038039006221ec44988811106222c216843b070a203a01cc8a7026a251a018c043008e0004213837701be15e42bf85ab0b4e00c43fd880307b20a9a018c00105420bcc57b8264800f22ac09a8006805b00240358a56804b01ac004802514ad009e214844c804b00240118339004a009c09788c2804f002419c8337004a04bc07d847509b622c445c843b04d61a6a012c12d1181008e17681148013029c18a810f01522404004813515620ce44834009913a02ec4fa88b3025e241a001c4270005001e46188790166252a001c4bd0059000600188a90006109c21482ad000600242138429100e0002002c427085603840e5890e80030004003818f010a00140118001000e065404281890332009c11d8024804f11d421384670856237c13c8676804b10ac0c38005004a04cc44c4025884e10ac0ba81c915b608143774023804604cc44d40238476038411d890f03920a2447740078002021400280070cee088c3784007800a243c11d81331155000604280050002001c088823f117a04a451d88a4800f00040418931010a02f4002800300120bf449c80a9128a0b6c213842915ae223c01284ef0ace15cc2db857b055e0c2c18e834b10aa0c9c00340018006109c21481050006002417e8005010e002400182fd05b6021401c8083000202f40028103049e00c40328023004e159c02485710b3e2c0402d888b04f622e202dc2fd00f208a408889bd011608fc02d8061069e0cac4578861096212cc459820901f606fc0b188b080f30c9c446887d069e0cac259885d14a62212013c0bd000a040c12780230092167c0134065922a000a018c00900060bf416d80850106000419380bd000a040c2138429004a159c02485710af6167c0038807004f000c17e885310a21abc1ff8858800f0024002800300fe01ec08981bf00ca001c06e821b04de26f402d809105ce21aa000c0bd000a040c127800305fa00c42138429137a0abc028831d102e008c2b380490ae2167c1a5892f10a62c0445d807b022600044388383044e228a011c025004e008c03c883c817b03fc11d8a48810f025c046881700d6021a01cc003084e186c002800300120bf449f80a902060b6c2138429126e00e405e885b0046159c02485710b3e26f4157805b061601ec089834b00ca2c1c43c40bd8006245400440858006) (ReplayFast.packedGroup 6 0x144020803f007a000415081250242032400280030d1a00dc1b887930cb9000e0728003000200a44a288ab006a24da019c0c501620144020803f007a045c4a488f9126603f40824025800e045c00082a101a20184012803300c619ec07340638162109c31f863d088e18ea030c11700020a8406880b100a20104072803d000600fc01480c5022603f401380e7061a001449c892f006a228a013c041007a02c402880c5022601a401f863f0c7a009c1d18792806700ec0208099022e000415080d10162014449f8879061a05c431b4025800e00ec0208099007a045c26884d9080a251c07180d303c61902003c11d000d002e08b800105420344346803306e20092003c00b0832001a019c0b1084e02fc3e483090f99001e0058405000e11cc26c811707920004150810e800f045c00588d7000e00cc202894700c2022409a88a680c3045c4a3847308da24cc19f820b022e24ec194894900020a8406883a10162109c0548061017e06f415187e103861f72030c001052a02c421387010196111c3ef4033822e02c421381ad05de241457d810a804f02c421387ba804b0c3449c400b8416045c058800109a211cc26c842708ae01ec05b806108120f2403e800b004e00941be839b06a2041c037806311b625140c4800705a60dc4081803280fb018420480b700f6134426c839908e6045c1e48a3b00f9018605b811700020a84068806103ca045c23984d90852180c50282c480df02c421380a90d1a01bc1ed83d70f85018608b80010542034405b807b08e6079451d8a550c06018404580e70162109c22b86ef00d21aa2033c117128e02c421384571292250426884d9073224cc1bf8066816f045c058842708ae02dc4a4407b8162109c22b80010222033403d81150d1a251406184091296046c49b8127052a0dfc18582a48237009408d4127929611cc26c8117079225142688399126e0dfc3dc87ef07b21fe2061c0b1084e115c08b80cd022a1a3444a800105420344061893e819b02c42138457022e0332092c03d008202c402880c5022601a42138121006e01bc32b4121818a02c40288041007a109c32786550cb60c240344117822e04762a781f6823704e443c4033800200a44a28879006615aa08bc3ff041602c4268846d0a9a1572076c47309b203b40f2403586e200d208ac115000101ee46a887f00f6236a08ac37106ee223a089c001084e18e432182a30c9503364a0894900f6224203ec0cd00f9044656b87fe821f03440f2410b8522244a082c43b0c990146028804f0351035e06b843705550406080813f0266267a080c997025a264a07bc0f7048d01de03b83c70245015e02b80ff95160292065c2cb056e15841a6408b8196022a07dc33b057d03a60ac80e8817702ec38040d381a60ca4196897681f3112c227876c812b013c026825f012902a605482f481ef05ac12640a78896029a075c0eb12d503d6096813712c903ae0a1899e81cf0004189830d10a5039600082d5059224da070c1210141037e0678a9c80cb137403240098596002206cc0b501b102962878a9880130294004402f805e256c099896881b7049429a8a7a817b02f44e3828f137102fe05f80da81bb07d438840db8f9e1f2a06ccac50b31034e06989e68147028c1fe40d3865e25ea03ec07d0d91030e1bb830d0d4d028e05180c312bd00660b3801881a3119c239831e8193119c2398324818704d44bf40c1839e071a05fc44f08961f1a05ec28b051a26aa05dc1f50e2902ce4c2814d04fe259a054c173053e20a2050c0a9014102b62358200814302844b08147132102ae099895c8153028409b813312ad029e23e84e3034502060fa8712806b00d404040a3827204c44ce40a1828604b409f8958813b0ddc18986a6813707d4387409988e611b41a0409781a2169204ac03d007e090a031c35706aa018a048c1b51615023e0fa874c811b06740e9408b80da0482024ca3b0091003e0078218810f003c1ae4085801e0e5a041c00f148d0086007802080c7003c031408181f20402011c0810046275418789d080470c4c011408192a62544186894e80ff12ac0c3407b94da000203cc01f03bd01be3de800080d712ac5434065849a0914069864680c3003c0408a5480b70a0414182610093007c119404782162bac11c4045876a0c44355404380da079c55b4039801e00f4302403187ee0af2017c137028e2652016c50f0b7d00ae2878a6880470c444e74015803e2822007c01d0c410026089832b02a9000e0038003112e002400082a108e6119c20f88a3013e217c0568417063d000e001825d012e2842001c009000e136426d8427085600ac01680070012000c01588ad001e136400a847303ba0f3c29b8023119202744318025002a077446b89f511a2134426c88d9073e0e14490402389b211cc00a81dd079e235c00082a1084e10ac0e5802304b60322007c0070012003c456402b8012001c00082a1084e10ac01788d300620254015803f0082218c04e88c90396008c12d82f90ca500c6003802f11a60024213842b019600e4431809d1192072c01840398002001c004802f11a60c6c46b80cb10fe0ddc0608097156e0c2c02180250b022342018c0010636235c43f83770542109c011825b0d9900be003802e8007001c00188d3005f027c055886302f22322001c009012e))) (q (q (ReplayFast.packedGroup 5 0x2c54136802103e6154c00e86d10a9e154400581e900aa1b3a010c551005a084c0db826b100228e4035866c80370004013855113e611c42328553055209dc01682130a1e20040028a390032006c05c8185004206c401f803d0795006e00d88011032048c00b806d01ee043433c8038804f0004251854f0505004e009814d027625a2009c973026e26aa003c2a9005a296a001c20f009100062208003000e007c2a483f507e2004c0004015826e02aa009c5490052007c298802707e20fd41fb840907ca0e342a980050a9e15440dc807504c606ec03882030026005414c8afd015a00bc38b80bb008a011c507803a8003000450d4003800e00cc04680610a920fd4001802880c302341208a1b044600aa019c2a9060e07e400f854907e20002003c20f04d62a4c00f8531000e00b40384007800e0284019804a8087033c02180c680b30c9c15f8064809f292c03f802a807703743b04021804200ea00dc2150036033c07b404d80b20c0a021c0b50085012e075812d026e258a01dc11f007500fe0b48091030210e201ec4b108ae028c2588050804b10341544011804a003e008800e8077004404240218022020a009c021002301340258151007e004c008803b007a038201fc03f0c5200ec01e80610142013c3128067161a155404a406794e200fc1ef8628809f00fc3148073009601340a884b1007600f40278617041207d4017403f8c5a00fc2a98624807f19b42a8862709c6188c22582590c2e00fc01d84ab036607c2032c0d30419018e54b82ea80c30134025815080630fd40184055893e029a028c05106121dd4227877680a31dc407c876e80032a44000404781021da2022c08f0e19001608e80048003000406d404180022bfa01bc001018100d60008096806700040234029800201e2013c00101a900960678a73144603c2002c1f70aa60012005c01d0da9001e0038145027605344b0400781ea26840a1896c800b02c41ff84410ab9000e269806480030014001811700020a8420f80d0800b000c20e8005000602c4213800700aa156420f8a9f081a115c005847309b2045c1e48003000224fc42d894b013a011444a8b1d1185001e08b800501da000a002c003022e0004150847308ce10a40038949004a00140688a4508160d6c07d8066800b00040018117004e215c002830f083e24ea013c00301b2082c0664025883a000a003c0b1084e082c22b4005815e02c435840038162134426c8007004a000c20181e303dd000e0588051008200f40008427018a00cc001835b004e044c034800507b60a8c2ac8658800b004c00880b1084e021c32484470c89000e01981170162) (ReplayFast.packedGroup 4 0x2940fc83f5017203bc51d815b149609dc2518ab5009e023423280df033e075c02d400987e2003a000c009041e0e3400f8001081a107420f8553000a153c2a8850f005a009452582770946001c1018465161209b456080190306013422f800b014a03dc111801701ae0074353802301360712005c019057e007c084801103ca0dbc02c80510eaa1d3c3a481570eb50026000840d0aa6153c2a88025149609dc2518465009a0f1411e8283009e0294015804301d1000622080091546002c1fa8001001a25ac00d8a8b0029006e000800d001625ac2a58009037228dc2a9853108b2006c00ac147132d0036005854b001206e451b84050002154c298800d08b2005408c801b819e006c501401580160fd40008afd0029006e03b8036801b00041fa80fe80131024202800b0002154c002801b07e20fd401389b712d626cc4da809f028e0b5c4cb8a8b15fa017c079898101be0dcc4a6831100c6002400689b1004226ba013c3f5002a2a2c54a8137051e25c2010c2970061006e00580010095002e000800b00360fdc1fa85d914b6040200dc00704ed002e1548aa303f200041fb80571471000600085511002084c016800b012628e4549400b8002153c1098053000215442a9800b14a2006c2a58a3707e20fd4109850f0be206842f9400b8002)) (q (ReplayFast.packedGroup 2 0x28ec01a8041000e023454a80030026003c00e80bd0f160fac3c7400f849e0a44059400d8a9e0014000824f001600ac05282130a1e14c4007854b001a000c0468033152500361098053019e003454d807714ce28dc01b8282801f143c000824f014a00ac2a7800500160aa413b800d951601742f9400b8056) (ReplayFast.packedGroup 1 0xfb801d0d2a0004127802b014a154c2a7802d0a1e0014298800b001a0fc40c280090552)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16378 : (runProg 6 (evenMask 217) (s16378,get4 s16378 0) p16378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h31 h32 h64 h78 h79 h91 h96 h106 h112 h115 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5776 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1229 u96 96),(R u112 Z2484 112),Z3862⟩,⟨⟨Z264,Z6114,Z264,Z264⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2758 53),(R (R (R Z4782 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z563 4),Z6470,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u117 Z1909 117),(R Z2998 u106 106),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨(R u91 Z945 91),Z7071,(R u91 Z945 91),(R u91 Z945 91)⟩,Z2196,Z3420,(R Z5310 u23 23)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5814,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1305,(R u112 Z2502 112),(R (R (R Z4010 u14 14) u78 78) u106 106)⟩,⟨⟨(R u4 Z345 4),Z6206,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1712,(R u53 Z2809 53),(R (R (R Z4824 u14 14) u29 29) u78 78)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6562,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1973,(R u128 Z3095 128),Z5127⟩,⟨⟨(R u68 Z1004 68),Z7304,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2242,Z3585,(R Z5414 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5966,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u91 Z1381 91),Z2639,Z4520⟩,⟨⟨Z387,Z6282,Z387,Z387⟩,(R Z1815 u115 115),Z2904,(R (R Z4855 u14 14) u78 78)⟩,⟨⟨(R u15 Z718 15),Z6674,(R u15 Z718 15),(R u15 Z718 15)⟩,Z2026,(R u128 Z3197 128),(R (R Z5223 u23 23) u29 29)⟩,⟨⟨Z1088,Z7486,Z1088,Z1088⟩,Z2322,Z3719,(R Z5675 u115 115)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6038,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1479,(R u53 Z2728 53),(R (R (R Z4751 u14 14) u23 23) u78 78)⟩,⟨⟨(R Z487 u78 78),Z6358,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u68 Z1853 68),Z2946,(R (R (R Z4875 u14 14) u63 63) u78 78)⟩,⟨⟨Z885,Z6917,Z885,Z885⟩,(R u57 Z2089 57),Z3337,(R Z5281 u23 23)⟩,⟨⟨Z1161,Z7718,Z1161,Z1161⟩,(R u112 Z2388 112),Z3786,Z5740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5783 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1234 u96 96),(R u128 (R u112 Z2488 112) 128),Z3874⟩,⟨⟨(R Z279 u78 78),Z6138,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 (R u31 Z1609 31) 32),(R u53 Z2762 53),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨(R u68 Z577 68),Z6486,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 Z1917 117),(R u57 Z3013 57),(R (R (R Z4903 u14 14) u63 63) u78 78)⟩,⟨⟨Z970,Z7120,Z970,Z970⟩,Z2212,Z3488,(R Z5362 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5855 u115 115),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1328,(R u121 (R u117 Z2550 117) 121),(R (R Z4044 u14 14) u78 78)⟩,⟨⟨(R u4 Z352 4),Z6222,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1760 u106 106),(R u117 Z2846 117),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨(R u15 Z706 15),Z6614,(R u15 Z706 15),(R u15 Z706 15)⟩,Z1982,Z3102,(R Z5155 u106 106)⟩,⟨⟨(R u68 Z1012 68),Z7430,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2264 u48 48),Z3641,(R Z5534 u29 29)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5982,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u91 Z1391 91),Z2670,(R Z4580 u106 106)⟩,⟨⟨(R u65 Z415 65),Z6302,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u4 Z1822 4),(R u121 Z2930 121),(R (R (R Z4859 u14 14) u78 78) u106 106)⟩,⟨⟨(R u15 Z723 15),Z6694,(R u15 Z723 15),(R u15 Z723 15)⟩,Z2033,(R u128 Z3243 128),(R Z5247 u23 23)⟩,⟨⟨Z1113,Z7641,Z1113,Z1113⟩,Z2342,Z3729,Z5694⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6054,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1498,(R u117 Z2740 117),(R (R (R Z4767 u14 14) u63 63) u78 78)⟩,⟨⟨Z493,Z6382,Z493,Z493⟩,(R u68 Z1860 68),(R u57 Z2950 57),(R (R Z4880 u14 14) u78 78)⟩,⟨⟨Z897,Z6934,Z897,Z897⟩,(R u121 Z2125 121),Z3353,(R Z5288 u23 23)⟩,⟨⟨(R Z1177 u95 95),Z7827,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u15 Z2416 15),Z3800,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5803,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u121 Z1270 121),(R u128 (R u112 Z2492 112) 128),Z3878⟩,⟨⟨(R Z329 u79 79),Z6154,(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 Z1623 32),(R u117 Z2784 117),(R (R (R Z4798 u14 14) u63 63) u78 78)⟩,⟨⟨(R u68 Z586 68),Z6514,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1939,(R u121 (R u91 Z3041 91) 121),(R Z5064 u23 23)⟩,⟨⟨(R u4 Z982 4),Z7173,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2228,Z3498,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5860,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1337,Z2582,(R Z4310 u63 63)⟩,⟨⟨(R u68 Z366 68),Z6242,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1765,Z2859,(R (R Z4846 u14 14) u78 78)⟩,⟨⟨(R u15 Z710 15),Z6634,(R u15 Z710 15),(R u15 Z710 15)⟩,Z2003,(R u121 (R u117 Z3142 117) 121),(R Z5167 u115 115)⟩,⟨⟨Z1023,Z7437,Z1023,Z1023⟩,(R Z2292 u106 106),Z3675,(R Z5560 u29 29)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6002,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 Z1407 32),Z2678,(R Z4674 u115 115)⟩,⟨⟨(R u65 Z427 65),Z6322,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1831 4),(R u121 Z2936 121),(R (R (R Z4864 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z6823,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u112 Z2058 112),(R u128 (R u112 Z3296 112) 128),(R Z5259 u23 23)⟩,⟨⟨Z1119,Z7663,Z1119,Z1119⟩,Z2347,Z3738,Z5702⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6078,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 Z1513 32),(R u117 Z2745 117),(R (R (R Z4773 u14 14) u23 23) u78 78)⟩,⟨⟨(R Z541 u79 79),Z6418,(R Z541 u79 79),(R Z541 u79 79)⟩,Z1871,(R u57 Z2954 57),(R (R Z4890 u14 14) u78 78)⟩,⟨⟨Z908,Z6971,Z908,Z908⟩,Z2147,Z3373,(R Z5300 u23 23)⟩,⟨⟨(R Z1181 u95 95),Z7849,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u112 Z2430 112),Z3829,(R Z5755 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5808 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1280 121),(R u128 (R u112 Z2497 112) 128),(R (R (R Z3982 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z335 4),Z6178,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u65 Z1694 65),(R u117 Z2788 117),(R (R (R Z4818 u14 14) u29 29) u78 78)⟩,⟨⟨Z595,Z6538,Z595,Z595⟩,Z1963,(R Z3074 u64 64),(R (R Z5072 u23 23) u63 63)⟩,⟨⟨(R u4 Z989 4),Z7200,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2236,Z3506,(R Z5396 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5869,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u91 Z1370 91),Z2611,Z4480⟩,⟨⟨(R u68 Z373 68),Z6266,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1789,(R Z2883 u64 64),(R (R Z4850 u14 14) u78 78)⟩,⟨⟨(R u15 Z714 15),Z6654,(R u15 Z714 15),(R u15 Z714 15)⟩,Z2012,(R Z3179 u64 64),(R Z5199 u23 23)⟩,⟨⟨(R u117 Z1064 117),Z7441,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2318,Z3692,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6018,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u91 Z1424 91),(R Z2714 u115 115),Z4688⟩,⟨⟨Z436,Z6338,Z436,Z436⟩,(R u4 Z1837 4),(R u121 Z2942 121),(R (R Z4868 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6902,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u112 Z2067 112),(R u128 (R u112 Z3304 112) 128),(R Z5265 u23 23)⟩,⟨⟨Z1126,Z7680,Z1126,Z1126⟩,Z2356,Z3776,(R Z5720 u115 115)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6094,(R Z249 u14 14),(R Z249 u14 14)⟩,Z1535,(R u117 Z2752 117),(R (R (R Z4778 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z555 4),Z6434,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u53 Z1888 53),(R u121 Z2976 121),(R (R (R Z4894 u14 14) u78 78) u115 115)⟩,⟨⟨Z915,Z7019,Z915,Z915⟩,Z2157,Z3412,(R (R Z5305 u23 23) u115 115)⟩,⟨(R u32 Z1202 32),Z2439,Z3858,(R Z5759 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5777 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1230 u96 96),(R u112 Z2485 112),Z3866⟩,⟨⟨Z270,Z6118,Z270,Z270⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2759 53),(R (R (R (R Z4783 u14 14) u23 23) u63 63) u78 78)⟩,⟨⟨(R u4 Z564 4),Z6474,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u117 Z1911 117),Z2999,(R (R Z4899 u14 14) u78 78)⟩,⟨⟨(R u91 Z948 91),Z7078,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2198,Z3422,(R (R Z5311 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5830 u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1325,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4032 u14 14) u78 78) u115 115)⟩,⟨⟨(R u4 Z346 4),Z6210,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1729,(R u53 Z2818 53),(R (R (R (R Z4825 u14 14) u29 29) u63 63) u78 78)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6602,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1974,(R u128 Z3096 128),Z5130⟩,⟨⟨(R u68 Z1006 68),Z7338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2245,Z3613,(R Z5416 u63 63)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5970,(R u4 Z152 4),(R u4 Z152 4)⟩,(R (R u91 Z1388 91) u95 95),Z2666,(R Z4556 u106 106)⟩,⟨⟨(R u1 Z389 1),Z6286,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1816 u115 115),(R u128 Z2905 128),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z6678,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,Z2027,(R u128 Z3199 128),(R (R Z5227 u23 23) u29 29)⟩,⟨⟨Z1098,Z7502,Z1098,Z1098⟩,Z2330,Z3722,Z5681⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6042,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1481,(R u53 Z2735 53),(R (R (R Z4754 u14 14) u29 29) u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6370,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u68 Z1854 68),(R u57 Z2947 57),(R (R Z4877 u14 14) u78 78)⟩,⟨⟨Z887,Z6921,Z887,Z887⟩,(R u57 Z2095 57),Z3339,(R Z5283 u23 23)⟩,⟨⟨Z1162,Z7723,Z1162,Z1162⟩,(R (R Z2399 u78 78) u106 106),Z3787,(R Z5742 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5787 u63 63) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1256 u27 27) u29 29),(R u112 Z2489 112),Z3875⟩,⟨⟨(R Z280 u78 78),Z6142,(R Z280 u78 78),(R Z280 u78 78)⟩,(R u32 (R u31 Z1611 31) 32),(R u117 Z2780 117),(R (R (R Z4794 u14 14) u78 78) u115 115)⟩,⟨⟨(R u68 Z580 68),Z6502,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1924,(R u121 (R u91 Z3029 91) 121),(R (R Z5059 u23 23) u29 29)⟩,⟨⟨(R u4 Z973 4),Z7123,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2215,Z3489,(R Z5363 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5856 u63 63) u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1333,(R u121 (R u117 Z2551 117) 121),(R (R (R Z4046 u14 14) u63 63) u78 78)⟩,⟨⟨(R u4 Z353 4),Z6226,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1761,(R u117 Z2847 117),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨(R u15 Z707 15),Z6618,(R u15 Z707 15),(R u15 Z707 15)⟩,Z1984,(R u57 (R u53 Z3110 53) 57),Z5157⟩,⟨⟨(R u68 Z1013 68),Z7431,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2267 u48 48),Z3642,(R (R Z5537 u29 29) u115 115)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5986,(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R u91 Z1392 91) u95 95),Z2671,Z4600⟩,⟨⟨(R u65 Z418 65),Z6306,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u4 Z1825 4),(R u121 Z2932 121),(R (R (R Z4860 u14 14) u78 78) u106 106)⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z6702,(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,(R Z2052 u48 48),(R u128 Z3245 128),(R Z5250 u23 23)⟩,⟨⟨Z1114,Z7647,Z1114,Z1114⟩,Z2344,Z3733,Z5695⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6062,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1499 u95 95),(R u117 Z2741 117),(R (R (R Z4768 u14 14) u23 23) u78 78)⟩,⟨⟨(R Z517 u27 27),Z6394,(R Z517 u27 27),(R Z517 u27 27)⟩,(R u68 Z1862 68),(R u57 Z2951 57),(R (R Z4881 u14 14) u78 78)⟩,⟨⟨Z899,Z6935,Z899,Z899⟩,(R u121 Z2126 121),Z3355,(R Z5290 u23 23)⟩,⟨⟨Z1178,Z7833,Z1178,Z1178⟩,(R u15 Z2419 15),Z3823,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5804,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u128 (R u112 Z2494 112) 128),Z3879⟩,⟨⟨(R Z332 u79 79),Z6158,(R Z332 u79 79),(R Z332 u79 79)⟩,(R (R u32 Z1632 32) u64 64),(R u117 Z2785 117),(R (R (R Z4814 u14 14) u29 29) u78 78)⟩,⟨⟨(R u68 Z587 68),Z6518,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1942,Z3052,(R Z5065 u23 23)⟩,⟨⟨(R u4 Z984 4),Z7177,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2230,Z3500,(R (R Z5381 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5864 u115 115),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1338,Z2602,(R Z4379 u29 29)⟩,⟨⟨(R u68 Z367 68),Z6246,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1782,Z2878,(R (R Z4847 u14 14) u78 78)⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z6638,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,Z2007,(R u121 (R u117 Z3148 117) 121),(R (R Z5186 u63 63) u115 115)⟩,⟨⟨(R u117 Z1053 117),Z7438,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2295,Z3686,(R (R Z5561 u29 29) u115 115)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6006,(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1412 32),Z2683,(R Z4676 u115 115)⟩,⟨⟨(R u65 Z428 65),Z6326,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1833 4),(R u121 Z2937 121),(R (R (R Z4865 u14 14) u78 78) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6825,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2059,(R u128 (R u112 Z3298 112) 128),(R Z5260 u23 23)⟩,⟨⟨Z1123,Z7671,Z1123,Z1123⟩,Z2348,Z3739,(R Z5708 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6082,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u32 Z1515 32),(R u117 Z2747 117),(R (R (R (R Z4774 u14 14) u23 23) u78 78) u106 106)⟩,⟨⟨Z546,Z6422,Z546,Z546⟩,(R u53 Z1874 53),(R u57 Z2955 57),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨Z911,Z6979,Z911,Z911⟩,Z2149,Z3375,(R (R Z5302 u23 23) u63 63)⟩,⟨Z1182,(R u112 Z2432 112),Z3830,(R (R Z5756 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5809 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,(R u112 Z2498 112),(R (R (R Z3984 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z339 4),Z6182,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u65 Z1698 65),(R u117 Z2789 117),(R (R (R (R Z4821 u14 14) u29 29) u78 78) u115 115)⟩,⟨⟨Z599,Z6546,Z599,Z599⟩,Z1965,(R Z3075 u64 64),(R Z5103 u29 29)⟩,⟨⟨(R u4 Z990 4),Z7275,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2238,Z3531,(R Z5407 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1375 91),Z2623,Z4492⟩,⟨⟨(R u68 Z377 68),Z6270,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1790,(R u128 Z2900 128),(R (R Z4851 u14 14) u78 78)⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z6658,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,Z2014,(R Z3180 u64 64),(R Z5200 u23 23)⟩,⟨⟨(R u117 Z1067 117),Z7464,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2319,Z3696,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6022,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u91 Z1429 91),(R Z2715 u115 115),(R Z4696 u115 115)⟩,⟨⟨Z440,Z6342,Z440,Z440⟩,(R u4 Z1838 4),(R u121 Z2943 121),(R (R Z4870 u14 14) u78 78)⟩,⟨⟨Z859,Z6905,Z859,Z859⟩,(R u112 Z2070 112),(R u128 (R u112 Z3307 112) 128),(R Z5266 u23 23)⟩,⟨⟨Z1127,Z7685,Z1127,Z1127⟩,Z2365,Z3778,Z5721⟩⟩,⟨⟨⟨(R Z250 u14 14),Z6102,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1544,(R u53 Z2754 53),(R (R (R (R Z4779 u14 14) u23 23) u78 78) u115 115)⟩,⟨⟨(R u4 Z557 4),Z6442,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u53 Z1891 53),(R u121 Z2977 121),(R (R (R Z4895 u14 14) u78 78) u115 115)⟩,⟨⟨Z917,Z7023,Z917,Z917⟩,Z2161,Z3413,(R (R (R Z5306 u23 23) u63 63) u115 115)⟩,⟨(R Z1205 u23 23),Z2441,Z3859,(R Z5762 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5779 u106 106) u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1232 u96 96),(R u128 (R u112 Z2486 112) 128),Z3868⟩,⟨⟨(R Z275 u78 78),Z6122,(R Z275 u78 78),(R Z275 u78 78)⟩,(R u32 (R u31 Z1607 31) 32),(R u53 Z2760 53),(R (R (R Z4785 u14 14) u29 29) u78 78)⟩,⟨⟨(R u4 Z566 4),Z6478,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u117 Z1913 117),(R u57 Z3001 57),(R (R (R Z4900 u14 14) u63 63) u78 78)⟩,⟨⟨(R u91 Z954 91),Z7079,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2207,Z3424,(R (R Z5312 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1326,(R u57 (R u53 Z2518 53) 57),(R (R Z4036 u14 14) u78 78)⟩,⟨⟨(R u4 Z347 4),Z6214,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1734,(R u117 Z2835 117),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6606,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z1975,(R u128 Z3097 128),(R Z5137 u63 63)⟩,⟨⟨(R u68 Z1008 68),Z7408,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2256,Z3619,(R Z5524 u29 29)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5974,(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R u91 Z1389 91) u95 95),Z2667,(R Z4568 u106 106)⟩,⟨⟨(R u1 Z392 1),Z6294,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1817 u115 115),Z2908,(R (R Z4857 u14 14) u78 78)⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z6682,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,Z2029,(R u128 Z3200 128),(R (R Z5229 u23 23) u29 29)⟩,⟨⟨Z1100,Z7638,Z1100,Z1100⟩,Z2334,Z3725,(R Z5686 u63 63)⟩⟩,⟨⟨⟨Z175,Z6046,Z175,Z175⟩,(R Z1495 u95 95),(R u117 Z2737 117),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6374,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u68 Z1857 68),(R u57 Z2948 57),(R (R (R Z4878 u14 14) u78 78) u115 115)⟩,⟨⟨Z888,Z6929,Z888,Z888⟩,(R u121 Z2121 121),Z3351,(R (R Z5284 u23 23) u63 63)⟩,⟨⟨Z1165,Z7725,Z1165,Z1165⟩,Z2401,Z3789,(R Z5745 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5791 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u128 (R u112 Z2490 112) 128),Z3876⟩,⟨⟨Z281,Z6146,Z281,Z281⟩,(R u32 (R u31 Z1612 31) 32),(R u117 Z2782 117),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨(R u68 Z581 68),Z6506,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1935,(R u121 Z3037 121),(R Z5061 u23 23)⟩,⟨⟨(R u4 Z976 4),Z7124,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2219,Z3491,(R Z5372 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5858,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1335,Z2576,(R (R (R Z4048 u14 14) u63 63) u78 78)⟩,⟨⟨(R u68 Z361 68),Z6234,(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1762 u106 106),(R u117 Z2848 117),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z6622,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,Z1986,(R u57 (R u53 Z3122 53) 57),Z5163⟩,⟨⟨(R u68 Z1015 68),Z7432,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2268 u48 48),Z3645,(R Z5551 u29 29)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5990,(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R u91 Z1393 91) u95 95),Z2672,(R Z4604 u115 115)⟩,⟨⟨(R u65 Z422 65),Z6310,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u4 Z1827 4),(R u121 Z2933 121),(R (R (R Z4862 u14 14) u78 78) u106 106)⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z6782,(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,(R Z2055 u48 48),(R Z3263 u95 95),(R Z5254 u23 23)⟩,⟨⟨Z1116,Z7648,Z1116,Z1116⟩,Z2345,Z3735,(R Z5698 u115 115)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6070,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1500,(R u117 Z2742 117),(R (R (R (R Z4770 u14 14) u23 23) u29 29) u78 78)⟩,⟨⟨(R u91 Z529 91),Z6402,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u68 Z1863 68),(R u57 Z2952 57),(R (R (R Z4882 u14 14) u63 63) u78 78)⟩,⟨⟨Z901,Z6943,Z901,Z901⟩,(R u121 Z2128 121),Z3357,(R (R Z5298 u23 23) u115 115)⟩,⟨⟨(R Z1179 u95 95),Z7837,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u112 Z2428 112),Z3827,(R Z5751 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5806 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u112 Z2495 112),Z3881⟩,⟨⟨(R Z333 u79 79),Z6162,(R Z333 u79 79),(R Z333 u79 79)⟩,(R u1 Z1663 1),(R u117 Z2786 117),(R (R (R (R Z4816 u14 14) u29 29) u78 78) u106 106)⟩,⟨⟨(R u68 Z589 68),Z6522,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1945,Z3072,(R Z5070 u23 23)⟩,⟨⟨(R u4 Z986 4),Z7190,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2233,Z3503,(R Z5389 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5865 u63 63) u115 115),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1339,Z2607,(R (R Z4403 u29 29) u115 115)⟩,⟨⟨(R u68 Z371 68),Z6254,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1787,(R Z2880 u64 64),(R (R (R Z4848 u14 14) u63 63) u78 78)⟩,⟨⟨(R u15 Z712 15),Z6642,(R u15 Z712 15),(R u15 Z712 15)⟩,Z2008,(R u121 (R u117 Z3149 117) 121),(R Z5189 u63 63)⟩,⟨⟨(R u117 Z1056 117),Z7439,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2299,Z3690,(R (R Z5572 u29 29) u115 115)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6010,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1413 32),Z2691,Z4680⟩,⟨⟨(R u65 Z430 65),Z6330,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1834 4),(R u121 Z2938 121),(R (R (R Z4866 u14 14) u78 78) u106 106)⟩,⟨⟨(R u1 Z825 1),Z6886,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u112 Z2061 112),(R u128 Z3301 128),(R Z5262 u23 23)⟩,⟨⟨Z1124,Z7674,Z1124,Z1124⟩,Z2353,Z3756,(R Z5715 u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6086,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1531,(R u117 Z2748 117),(R (R (R Z4775 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z548 4),Z6426,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u53 Z1879 53),(R u57 Z2956 57),(R (R Z4892 u14 14) u78 78)⟩,⟨⟨Z913,Z6980,Z913,Z913⟩,Z2151,Z3376,(R (R Z5303 u23 23) u115 115)⟩,⟨(R u32 Z1197 32),(R u112 Z2433 112),Z3833,(R Z5757 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1300,(R u128 (R u112 Z2499 112) 128),(R (R (R Z3996 u14 14) u29 29) u78 78)⟩,⟨⟨(R u4 Z340 4),Z6186,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u65 Z1700 65),Z2806,(R (R (R Z4822 u14 14) u29 29) u78 78)⟩,⟨⟨Z644,Z6550,Z644,Z644⟩,Z1968,(R Z3078 u64 64),(R Z5104 u29 29)⟩,⟨⟨(R u68 Z999 68),Z7290,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2239,Z3550,(R Z5410 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5958,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1376 91),Z2634,(R Z4496 u115 115)⟩,⟨⟨(R u68 Z378 68),Z6274,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1813,(R u128 Z2902 128),(R (R Z4853 u14 14) u78 78)⟩,⟨⟨(R u15 Z716 15),Z6662,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2021,(R Z3181 u64 64),(R Z5206 u23 23)⟩,⟨⟨(R u117 Z1069 117),Z7471,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2320,Z3710,(R (R Z5667 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6030,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u91 Z1430 91),(R Z2716 u115 115),(R Z4700 u115 115)⟩,⟨⟨(R Z461 u14 14),Z6350,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u68 Z1848 68),(R u121 Z2944 121),(R (R (R Z4871 u14 14) u78 78) u115 115)⟩,⟨⟨Z864,Z6906,Z864,Z864⟩,(R u112 Z2071 112),(R u128 (R Z3312 u96 96) 128),(R (R Z5267 u23 23) u63 63)⟩,⟨⟨Z1128,Z7707,Z1128,Z1128⟩,(R u112 Z2376 112),Z3780,(R Z5738 u115 115)⟩⟩,⟨⟨⟨Z251,Z6106,Z251,Z251⟩,(R Z1548 u96 96),(R u53 Z2755 53),(R (R (R Z4780 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z560 4),Z6450,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 Z1900 117),(R u121 Z2979 121),(R (R (R Z4896 u14 14) u78 78) u115 115)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z7031,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,Z2189,Z3415,(R Z5308 u23 23)⟩,⟨Z1212,(R Z2453 u79 79),Z3860,(R Z5766 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5780 u106 106) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1233 u96 96),(R u112 Z2487 112),Z3873⟩,⟨⟨(R Z276 u78 78),Z6126,(R Z276 u78 78),(R Z276 u78 78)⟩,(R u32 (R u31 Z1608 31) 32),(R u53 Z2761 53),(R (R (R Z4789 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z574 68),Z6482,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u117 Z1914 117),(R u57 Z3002 57),(R (R (R Z4902 u14 14) u63 63) u78 78)⟩,⟨⟨(R Z966 u115 115),Z7113,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2210,Z3430,(R Z5332 u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1327,(R u121 (R u117 Z2538 117) 121),(R (R Z4040 u14 14) u78 78)⟩,⟨⟨(R u4 Z351 4),Z6218,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1738,(R u117 Z2836 117),(R (R (R Z4839 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6610,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1977,Z3098,(R Z5147 u63 63)⟩,⟨⟨(R u68 Z1010 68),Z7429,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2258,Z3637,(R Z5533 u29 29)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5978,(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R u91 Z1390 91) u95 95),Z2668,(R (R Z4572 u106 106) u115 115)⟩,⟨⟨(R u1 Z404 1),Z6298,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1818,(R u57 Z2929 57),(R (R (R Z4858 u14 14) u63 63) u78 78)⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z6690,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,Z2030,Z3209,(R (R (R Z5230 u23 23) u29 29) u115 115)⟩,⟨⟨Z1104,Z7640,Z1104,Z1104⟩,Z2336,Z3726,(R Z5693 u115 115)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6050,(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1496 u95 95),(R u117 Z2738 117),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6378,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u68 Z1859 68),(R u57 Z2949 57),(R (R Z4879 u14 14) u78 78)⟩,⟨⟨Z895,Z6932,Z895,Z895⟩,(R u121 Z2123 121),Z3352,(R (R Z5287 u23 23) u115 115)⟩,⟨⟨(R Z1176 u95 95),Z7819,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2412,Z3791,(R (R Z5746 u63 63) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5802 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1268 121),(R u112 Z2491 112),Z3877⟩,⟨⟨(R Z328 u79 79),Z6150,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 (R u31 Z1614 31) 32),(R u117 Z2783 117),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R u68 Z583 68),Z6510,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1937,(R u121 (R u91 Z3038 91) 121),(R (R Z5063 u23 23) u106 106)⟩,⟨⟨(R u4 Z980 4),Z7170,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2224,Z3493,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5859 u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1336,Z2581,(R (R Z4199 u23 23) u29 29)⟩,⟨⟨(R u68 Z365 68),Z6238,(R u68 Z365 68),(R u68 Z365 68)⟩,(R Z1763 u106 106),(R Z2857 u115 115),(R (R (R Z4844 u14 14) u78 78) u115 115)⟩,⟨⟨(R u15 Z709 15),Z6630,(R u15 Z709 15),(R u15 Z709 15)⟩,Z1995,(R u121 (R u117 Z3136 117) 121),(R Z5164 u63 63)⟩,⟨⟨(R u68 Z1016 68),Z7436,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 Z2274 112),Z3651,(R (R Z5554 u29 29) u115 115)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5998,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1394,Z2677,Z4608⟩,⟨⟨(R u65 Z424 65),Z6318,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1828 4),(R u121 Z2934 121),(R (R (R (R Z4863 u14 14) u78 78) u106 106) u115 115)⟩,⟨⟨Z758,Z6821,Z758,Z758⟩,(R Z2056 u48 48),(R u128 (R u112 Z3293 112) 128),(R (R Z5258 u23 23) u106 106)⟩,⟨⟨Z1117,Z7661,Z1117,Z1117⟩,Z2346,Z3737,(R Z5699 u115 115)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6074,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 Z1511 32),(R u117 Z2744 117),(R (R (R Z4772 u14 14) u23 23) u78 78)⟩,⟨⟨(R u91 Z535 91),Z6410,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u68 Z1864 68),(R u57 Z2953 57),(R (R (R Z4889 u14 14) u78 78) u115 115)⟩,⟨⟨Z905,Z6944,Z905,Z905⟩,(R Z2131 u106 106),Z3359,(R Z5299 u23 23)⟩,⟨⟨(R Z1180 u95 95),Z7846,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u112 Z2429 112),Z3828,(R Z5753 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5807 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1279 121),(R u128 (R u112 Z2496 112) 128),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z334,Z6174,Z334,Z334⟩,(R u65 Z1689 65),(R u117 Z2787 117),(R (R (R Z4817 u14 14) u29 29) u78 78)⟩,⟨⟨(R u68 Z592 68),Z6526,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1961,(R Z3073 u64 64),(R Z5071 u23 23)⟩,⟨⟨(R u4 Z987 4),Z7191,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2235,Z3505,(R Z5392 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5866 u115 115),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1340,Z2608,Z4472⟩,⟨⟨(R u68 Z372 68),Z6262,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1788,(R Z2881 u64 64),(R (R (R Z4849 u14 14) u78 78) u106 106)⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z6646,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,Z2010,Z3158,(R (R Z5194 u23 23) u29 29)⟩,⟨⟨(R u117 Z1058 117),Z7440,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2316,Z3691,(R Z5658 u115 115)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6014,(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1418 u27 27),(R Z2713 u115 115),Z4684⟩,⟨⟨(R u65 Z431 65),Z6334,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1836 4),(R u121 Z2939 121),(R (R (R (R Z4867 u14 14) u63 63) u78 78) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6901,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u112 Z2065 112),(R u128 (R u112 Z3302 112) 128),(R (R Z5263 u23 23) u115 115)⟩,⟨⟨Z1125,Z7678,Z1125,Z1125⟩,Z2354,Z3763,Z5719⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6090,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1533,(R u117 Z2751 117),(R (R (R Z4776 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z551 4),Z6430,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u53 Z1885 53),(R u121 Z2974 121),(R (R (R Z4893 u14 14) u63 63) u78 78)⟩,⟨⟨Z914,Z7018,Z914,Z914⟩,Z2154,Z3380,(R (R Z5304 u23 23) u115 115)⟩,⟨(R u32 Z1200 32),(R u112 Z2435 112),Z3854,(R Z5758 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5812,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1302,(R u128 (R u112 Z2500 112) 128),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R u4 Z341 4),Z6202,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u65 Z1703 65),(R u53 Z2807 53),(R (R (R Z4823 u14 14) u29 29) u78 78)⟩,⟨⟨Z645,Z6554,Z645,Z645⟩,Z1971,(R u128 Z3091 128),(R Z5107 u29 29)⟩,⟨⟨(R u68 Z1002 68),Z7296,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2241,Z3559,(R (R Z5411 u63 63) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5962,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1377 91),Z2635,Z4504⟩,⟨⟨(R u68 Z379 68),Z6278,(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1814 u115 115),(R u128 Z2903 128),(R (R (R Z4854 u14 14) u78 78) u115 115)⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z6666,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,Z2024,Z3183,(R (R Z5207 u23 23) u63 63)⟩,⟨⟨Z1076,Z7479,Z1076,Z1076⟩,Z2321,Z3718,(R Z5669 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6034,(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1446 u96 96),(R Z2717 u115 115),(R Z4704 u115 115)⟩,⟨⟨(R Z462 u14 14),Z6354,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u68 Z1851 68),(R u121 Z2945 121),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨Z882,Z6915,Z882,Z882⟩,(R u57 Z2086 57),Z3331,(R (R Z5275 u23 23) u106 106)⟩,⟨⟨Z1158,Z7708,Z1158,Z1158⟩,(R u112 Z2377 112),Z3784,Z5739⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6110,(R Z254 u14 14),(R Z254 u14 14)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2757 53),(R (R (R Z4781 u14 14) u23 23) u78 78)⟩,⟨⟨(R u4 Z561 4),Z6462,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 Z1905 117),(R u121 Z2981 121),(R (R (R (R Z4897 u14 14) u63 63) u78 78) u115 115)⟩,⟨⟨(R Z941 u27 27),Z7034,(R Z941 u27 27),(R Z941 u27 27)⟩,Z2194,Z3417,(R (R Z5309 u23 23) u63 63)⟩,⟨Z1224,(R u128 (R u112 Z2483 112) 128),Z3861,(R (R Z5774 u106 106) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16378 ok16378)
