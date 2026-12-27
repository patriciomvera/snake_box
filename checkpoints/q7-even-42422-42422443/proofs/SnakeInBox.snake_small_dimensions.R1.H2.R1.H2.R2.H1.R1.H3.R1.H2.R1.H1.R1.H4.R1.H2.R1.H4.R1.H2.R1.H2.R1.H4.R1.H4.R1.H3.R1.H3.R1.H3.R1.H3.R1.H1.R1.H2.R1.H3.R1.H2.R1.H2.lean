import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s21513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135030260460388448) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 1135026961187029068) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 8191029985643268849676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443678910)) (node (node (lf 13624254603) (lf 119853479051292) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 9372081023002843512934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008928926708973774) (lf 8117243013746342936596) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195205)) (node (node (lf 5972893719) (lf 14362001492) (lf 5972893719) (lf 5972893719)) (node (lf 127007486189767) (lf 1022435872735952918) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958059) (lf 7969741122048971030554) (lf 1958059) (lf 1958059)) (lf 3408255)) (node (node (lf 6778331173) (lf 8043618185729653817398) (lf 6778331173) (lf 6778331173)) (node (lf 5839167571) (lf 138003473989680) (lf 5839167571) (lf 5839167571)) (lf 16980582645) (lf 963870384875814966))) (node (node (node (lf 1335435) (lf 12482723868) (lf 1335435) (lf 1335435)) (node (lf 12550824099) (lf 9298140911126400680014) (lf 12550824099) (lf 12550824099)) (node (lf 53332555817037) (lf 7969714092754625363980) (lf 53332555817037) (lf 53332555817037)) (lf 3260681)) (node (node (lf 7600842263877932630150) (lf 117659421818926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 1044959917515800588) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212065) (lf 7969714097152671875092) (lf 123710025212065) (lf 123710025212065)) (lf 3178841)) (node (node (lf 14564139161) (lf 126458467762266) (lf 14564139161) (lf 14564139161)) (node (lf 1646791) (lf 137999447097376) (lf 1646791) (lf 1646791)) (node (lf 7449731119) (lf 747685502295261216) (lf 7449731119) (lf 7449731119)) (lf 123154228576284)) (node (node (lf 8486322024707362447494) (lf 8265123229802647207990) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 102762974726248130400632852) (lf 1022424880303865918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975) (lf 1135009369739460666))) (node (node (node (lf 319495) (lf 1144009971319816220) (lf 319495) (lf 319495)) (node (lf 93696104730989123407855654) (lf 138546787418196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995575837) (lf 8117540246923703418892) (lf 51132995575837) (lf 51132995575837)) (lf 3277089)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 990869989991612430) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076771388835266596) (lf 8117414150532183326740) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 33537051025429) (lf 139654620758136) (lf 33537051025429) (lf 33537051025429)) (node (lf 14698504387) (lf 1022425978070679588) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 8117540257918819696672) (lf 974947) (lf 974947)) (lf 14630838362)) (node (node (lf 15637881001) (lf 8043708259921224646714) (lf 15637881001) (lf 15637881001)) (node (lf 135804653068439) (lf 1130524466037358662) (lf 135804653068439) (lf 135804653068439)) (lf 136905641238745) (lf 963883579015348302))) (node (node (node (lf 1253509) (lf 113256409186332) (lf 1253509) (lf 1253509)) (node (lf 9076653869361651826838) (lf 9298167939321234718810) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 6125039686479826386958) (lf 69825498701903) (lf 69825498701903)) (lf 3408183)) (node (node (lf 10000416900) (lf 688204) (lf 10000416900) (lf 10000416900)) (node (lf 13356277955) (lf 1022435872601735188) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 8117288050842128351254) (lf 136904835915977) (lf 136904835915977)) (lf 3539315)) (node (node (lf 1297054836503805968) (lf 95664223191086) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893197967) (lf 1130522264866586662) (lf 13893197967) (lf 13893197967)) (node (lf 2056371) (lf 8117414170323392626744) (lf 2056371) (lf 2056371)) (lf 837765197262700590)) (node (node (lf 12617859236) (lf 9298276008120105762874) (lf 12617859236) (lf 12617859236)) (node (lf 136904298930391) (lf 8117206980551277395980) (lf 136904298930391) (lf 136904298930391)) (lf 2056411) (lf 139646903238740)))) (node (node (node (node (lf 286731) (lf 136348368306276) (lf 286731) (lf 286731)) (node (lf 1071961176664260750) (lf 1135030259721961548) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610379350219) (lf 6789095450437302304780) (lf 122610379350219) (lf 122610379350219)) (lf 8523849849)) (node (node (lf 11476885643) (lf 1135030259721961500) (lf 11476885643) (lf 11476885643)) (node (lf 105016045559963) (lf 1022399588180606988) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088654) (lf 6789095454835348815892) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3457357)) (node (node (lf 3825475609) (lf 15435874388) (lf 3825475609) (lf 3825475609)) (node (lf 8486430125394151096454) (lf 1130525562327777302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 990876586591256602) (lf 2056363) (lf 2056363)) (lf 3539327)) (node (node (lf 56628540153895) (lf 9371783759039157452854) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134467) (lf 1022424879901212728) (lf 14430134467) (lf 14430134467)) (lf 8121147479) (lf 1035927978913873974))) (node (node (node (lf 1597603) (lf 14362001436) (lf 1597603) (lf 1597603)) (node (lf 4094107685) (lf 9372062995410194464846) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605909) (lf 8117315066942334484492) (lf 68725718605909) (lf 68725718605909)) (lf 3162383)) (node (node (lf 1140973581) (lf 126455514972206) (lf 1140973581) (lf 1140973581)) (node (lf 16980091067) (lf 1130491476929937422) (lf 16980091067) (lf 16980091067)) (node (lf 15101305049) (lf 7231862348601457147924) (lf 15101305049) (lf 15101305049)) (lf 3359067)) (node (node (lf 120409073868947) (lf 15033204832) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564270277) (lf 1130507970812559392) (lf 14564270277) (lf 14564270277)) (node (lf 1958063) (lf 855771894291759136) (lf 1958063) (lf 1958063)) (lf 136348502523932)) (node (node (lf 3288670247) (lf 8486511180285328752694) (lf 3288670247) (lf 3288670247)) (node (lf 52232775721031) (lf 990896378270679102) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943) (lf 119855693643852))) (node (node (node (lf 1368199) (lf 1144016568389681180) (lf 1368199) (lf 1368199)) (node (lf 105015777091735) (lf 1144050653250650196) (lf 105015777091735) (lf 105015777091735)) (node (lf 138553499295962) (lf 6936642382528994508814) (lf 138553499295962) (lf 138553499295962)) (lf 3260711)) (node (node (lf 10403094675) (lf 12482871354) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833775) (lf 1022399588717477908) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798886) (lf 8191210134026410508308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 51131384569883) (lf 9150404811357684154414) (lf 51131384569883) (lf 51131384569883)) (node (lf 12249124504285601153092) (lf 1044959919126413348) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 111830139851395718072385586) (lf 8560036937906308562980) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1106020)) (node (node (lf 1400995) (lf 1135009369000935482) (lf 1400995) (lf 1400995)) (node (lf 9076770979996205891734) (lf 990910671921840216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521933496) (lf 117653516222469))) (node (node (node (lf 1384593) (lf 117653516222492) (lf 1384593) (lf 1384593)) (node (lf 11511308765289750265880) (lf 9371981937213971415130) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364418639) (lf 8117288046444081840142) (lf 69825364418639) (lf 69825364418639)) (lf 3227961)) (node (node (lf 10256777027746147745798) (lf 819276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 1117020816129196200) (lf 8191246163922941165590) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539321)) (node (node (lf 1297089471455625232) (lf 9150566940944269787182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 113813078204559) (lf 1044959919260631078) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056518695862450) (lf 8191345261806441168952) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008901982968873006)) (node (node (lf 12617810060) (lf 117653516222540) (lf 12617810060) (lf 12617810060)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 139104664395965) (lf 1035945571099918422)))) (node (node (node (node (lf 1204357) (lf 139647037456484) (lf 1204357) (lf 1204357)) (node (lf 1369121227842846736) (lf 1144052852273938508) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610245001371) (lf 8117261023746805940236) (lf 122610245001371) (lf 122610245001371)) (lf 211114689265784)) (node (node (lf 9887580933094851559428) (lf 139646433263644) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029098) (lf 137998104920076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 8117261028144852451348) (lf 53332690018337) (lf 53332690018337)) (lf 3490127)) (node (node (lf 10805780631) (lf 119861129461846) (lf 10805780631) (lf 10805780631)) (node (lf 1646665) (lf 1022420479841370138) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 8117414153830718210074) (lf 7315693645) (lf 7315693645)) (lf 95666571690012)) (node (node (lf 100617059377319) (lf 1008906378532257846) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933972369477) (lf 1130524465097834552) (lf 48933972369477) (lf 48933972369477)) (lf 8523800631) (lf 102263507484730))) (node (node (node (lf 303109) (lf 15435874332) (lf 303109) (lf 303109)) (node (lf 11363716799950966112292) (lf 119853479051348) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718605853) (lf 7969822179145682452492) (lf 68725718605853) (lf 68725718605853)) (lf 3162391)) (node (node (lf 3288473613) (lf 102266795671606) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 1130504671069667342) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764448) (lf 8117315071340380995604) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490139)) (node (node (lf 119859250946194) (lf 139653010145376) (lf 119859250946194) (lf 119859250946194)) (node (lf 15638143177) (lf 1022438072430329888) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 8117396142730743578656) (lf 17114718415) (lf 17114718415)) (lf 12483338298)) (node (node (lf 3825606697) (lf 1144014369366769718) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215151174) (lf 1022435875822960708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147449) (lf 126452763508812))) (node (node (node (lf 598041) (lf 119852807847964) (lf 598041) (lf 598041)) (node (lf 105015642841255) (lf 1008923970986836054) (lf 105015642841255) (lf 105015642841255)) (node (lf 16913244378) (lf 5903633721598635327502) (lf 16913244378) (lf 16913244378)) (lf 3244337)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 1022408384810631188) (lf 12819308705) (lf 12819308705)) (node (lf 9076870068535266394310) (lf 8117540251321749930004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506539)) (node (node (lf 33537319477261) (lf 9150422825756193669166) (lf 33537319477261) (lf 33537319477261)) (node (lf 12249124504285601103884) (lf 1022420480646676518) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007251) (lf 990883183661023270) (lf 2007251) (lf 2007251)) (lf 16912523388)) (node (node (lf 12550791339) (lf 9150566947541339553850) (lf 12550791339) (lf 12550791339)) (node (lf 53332287348821) (lf 1022439175700070488) (lf 53332287348821) (lf 53332287348821)) (lf 1121530463204868280) (lf 123154362794068))) (node (node (node (lf 1646761) (lf 126450682986524) (lf 1646761) (lf 1646761)) (node (lf 136901614297257) (lf 1135030259721994336) (lf 136901614297257) (lf 136901614297257)) (node (lf 123710025162959) (lf 972855590743572494) (lf 123710025162959) (lf 123710025162959)) (lf 3391803)) (node (node (lf 819738705199775878) (lf 13825114190) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 109964384813188) (lf 1130494776001740822) (lf 109964384813188) (lf 109964384813188)) (node (lf 909387) (lf 6936696432321592819738) (lf 909387) (lf 909387)) (lf 3391869)) (node (node (lf 123156108083344) (lf 9371954891426951331886) (lf 123156108083344) (lf 123156108083344)) (node (lf 15101190345) (lf 138001460478000) (lf 15101190345) (lf 15101190345)) (node (lf 8121131093) (lf 8191345265104976052286) (lf 8121131093) (lf 8121131093)) (lf 1035923580733145134)) (node (node (lf 34637904994319) (lf 126450682986572) (lf 34637904994319) (lf 34637904994319)) (node (lf 1117015867454570648) (lf 7010429357724455305228) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2089087) (lf 119855827943514)))) (node (node (node (node (lf 1204359) (lf 1135043453861691397) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 963883576666538062) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 6789122472035066576908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3383707)) (node (node (lf 9961593089371192508422) (lf 102266258800686) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227823600260169882) (lf 1022435872064864268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321697) (lf 6789122476433113088020) (lf 6510321697) (lf 6510321697)) (lf 3490133)) (node (node (lf 12416393365) (lf 138552827412566) (lf 12416393365) (lf 12416393365)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 8117459189826991996954) (lf 7449927759) (lf 7449927759)) (lf 9060319260)) (node (node (lf 127005875364007) (lf 8043744286519220420662) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 1130511271226540092) (lf 48933972254741) (lf 48933972254741)) (lf 17114800375) (lf 102263507681338))) (node (node (node (lf 1351813) (lf 963865983540641820) (lf 1351813) (lf 1351813)) (node (lf 34638441930791) (lf 1035951066443415636) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725987057741) (lf 8117423153333391573004) (lf 68725987057741) (lf 68725987057741)) (lf 3293463)) (node (node (lf 1187983) (lf 117659958689846) (lf 1187983) (lf 1187983)) (node (lf 12819325111) (lf 1022424877082640398) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 6936804515414115024916) (lf 1859779) (lf 1859779)) (lf 3375461)) (node (node (lf 18143888236557) (lf 136354877866086) (lf 18143888236557) (lf 18143888236557)) (node (lf 6107553867) (lf 1022408385884373028) (lf 6107553867) (lf 6107553867)) (node (lf 1949928) (lf 8117423164328507850784) (lf 1949928) (lf 1949928)) (lf 13825531982)) (node (node (lf 12416524455) (lf 9372080996614564446262) (lf 12416524455) (lf 12416524455)) (node (lf 122610110881943) (lf 1130525565414785092) (lf 122610110881943) (lf 122610110881943)) (lf 8120901689) (lf 136348502523980))) (node (node (node (lf 1253511) (lf 139646433067036) (lf 1253511) (lf 1253511)) (node (lf 7010591510958326464662) (lf 1144031961552814166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 6125012664882062114830) (lf 53332690034767) (lf 53332690034767)) (lf 3424565)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 12752224416) (lf 1130506870495608852) (lf 12752224416) (lf 12752224416)) (node (lf 66527500755045) (lf 8117261029244364079126) (lf 66527500755045) (lf 66527500755045)) (lf 3391859)) (node (node (lf 51129237020685) (lf 1008901980485681198) (lf 51129237020685) (lf 51129237020685)) (node (lf 12322920488879339946054) (lf 1022424878693253158) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023635) (lf 990896377800671280) (lf 2023635) (lf 2023635)) (lf 17046757502)) (node (node (lf 12684976293) (lf 9298167921729048674362) (lf 12684976293) (lf 12684976293)) (node (lf 66526963769429) (lf 1044959922884509788) (lf 66526963769429) (lf 66526963769429)) (lf 1007707) (lf 136347495596037))) (node (node (node (lf 1812062219) (lf 1008923970718318620) (lf 1812062219) (lf 1812062219)) (node (lf 1116994424628641944) (lf 9372081019704308629600) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 140202699612375) (lf 7305793436785970806798) (lf 140202699612375) (lf 140202699612375)) (lf 3522875)) (node (node (lf 1253401) (lf 13825245262) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1022421579084578838) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 8117288053041151606810) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506557)) (node (node (lf 12013838499) (lf 9371981913024715604014) (lf 12013838499) (lf 12013838499)) (node (lf 1843401) (lf 138001997414448) (lf 1843401) (lf 1843401)) (node (lf 1024117) (lf 8560289170271767347292) (lf 1024117) (lf 1024117)) (lf 1144009971924451374)) (node (node (lf 105015105904807) (lf 1035945568885194828) (lf 105015105904807) (lf 105015105904807)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 115457101795695841518534718) (lf 123154228609120))))) (node (node (node (node (node (lf 286725) (lf 126452763508836) (lf 286725) (lf 286725)) (node (lf 855780147877691534) (lf 1144034160575987788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 5903651734897633214476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1148555360443547838)) (node (node (lf 10403045515) (lf 1135026961187029020) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124558541550600218) (lf 1022395190134030348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144037465621479638) (lf 5903651739295679725588) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211591)) (node (node (lf 2214797333) (lf 14630469716) (lf 2214797333) (lf 2214797333)) (node (lf 127008023060679) (lf 1022438071759241238) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 8117315074638915878938) (lf 1859787) (lf 1859787)) (lf 3441023)) (node (node (lf 10773348921001831055364) (lf 8264979114614571089974) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107603027) (lf 138003608223792) (lf 6107603027) (lf 6107603027)) (lf 16913465589) (lf 1008906381149601846))) (node (node (node (lf 1597579) (lf 622620) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 1008919572940324942) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057755) (lf 8117288045344570212364) (lf 68725987057755) (lf 68725987057755)) (lf 3293449)) (node (node (lf 927837190414786694) (lf 119858445107246) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8389107741) (lf 1130484879860072462) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 8117288049742616723476) (lf 15101321433) (lf 15101321433)) (lf 3227993)) (node (node (lf 7969822190145161576596) (lf 136354072559706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14564270279) (lf 1022420480244023328) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 7010510433512864399392) (lf 1958119) (lf 1958119)) (lf 123151744991239)) (node (node (lf 8486322024707295297670) (lf 8486484158687564480566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726246480931749908) (lf 1130512370872401982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783959) (lf 1144016568860000314))) (node (node (node (lf 581639) (lf 1008906378532012060) (lf 581639) (lf 581639)) (node (lf 93696104730989123407855638) (lf 139646433263700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 8191345237617185357836) (lf 68725718556701) (lf 68725718556701)) (lf 3309861)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1022438071222370318) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8191201126827155750932) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 51129237069845) (lf 139654889193596) (lf 51129237069845) (lf 51129237069845)) (node (lf 14698504331) (lf 1022435873675477028) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 8191327234213792120864) (lf 974899) (lf 974899)) (lf 15033491552)) (node (node (lf 1400875) (lf 8265069188806141919290) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571270) (lf 1022439174492110918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238713) (lf 113258623959118))) (node (node (node (lf 1384581) (lf 1035941170838618140) (lf 1384581) (lf 1384581)) (node (lf 9076653868811560468630) (lf 9371954915616207143002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 720654008926339086) (lf 52232909938767) (lf 52232909938767)) (lf 3424567)) (node (node (lf 10201768068) (lf 14362001484) (lf 10201768068) (lf 10201768068)) (node (lf 13624729795) (lf 1022438071625023508) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 8191075027137100775446) (lf 136904835915945) (lf 136904835915945)) (lf 3252619)) (node (node (lf 10625756950164750401552) (lf 1135002771931168814) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14966972615) (lf 1022438072832983078) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8117423177522647384120) (lf 1859795) (lf 1859795)) (lf 95666437718062)) (node (node (lf 11409850508) (lf 9372062984415078187066) (lf 11409850508) (lf 11409850508)) (node (lf 123709622509721) (lf 5682263784414951669772) (lf 123709622509721) (lf 123709622509721)) (lf 2056379) (lf 139647037456468)))) (node (node (node (node (lf 286739) (lf 138547391594596) (lf 286739) (lf 286739)) (node (lf 1071961176664227982) (lf 1144037459110920268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122610379350171) (lf 6936669403027247153164) (lf 122610379350171) (lf 122610379350171)) (lf 8523849825)) (node (node (lf 13624369291) (lf 1144037459110920220) (lf 13624369291) (lf 13624369291)) (node (lf 103916399648923) (lf 1022401787203895308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 6936669407425293664276) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 5972959257) (lf 16643981396) (lf 5972959257) (lf 5972959257)) (node (lf 8486466154191170060422) (lf 1044959918186889238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 6936804518712649908250) (lf 1663147) (lf 1663147)) (lf 3277185)) (node (node (lf 56628540203047) (lf 1008906378532192310) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (lf 8121147447) (lf 1135007170716205110))) (node (node (node (lf 7158066364012550996100) (lf 14630469660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094107669) (lf 9372081009808703979598) (lf 4094107669) (lf 4094107669)) (node (lf 51133398294557) (lf 846753699786522636) (lf 51133398294557) (lf 51133398294557)) (lf 3244303)) (node (node (lf 2214731791) (lf 136351119769646) (lf 2214731791) (lf 2214731791)) (node (lf 2072765) (lf 1130494775464869902) (lf 2072765) (lf 2072765)) (node (lf 123709890961569) (lf 8117306064141126238228) (lf 123709890961569) (lf 123709890961569)) (lf 3391835)) (node (node (lf 120409073868939) (lf 126458870415456) (lf 120409073868939) (lf 120409073868939)) (node (lf 15638012101) (lf 1022424878290599968) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 972865486348222496) (lf 17114718439) (lf 17114718439)) (lf 139646903238684)) (node (node (lf 3825541159) (lf 9298167919530025418806) (lf 3825541159) (lf 3825541159)) (node (lf 52232775720983) (lf 1022438074443595838) (lf 52232775720983) (lf 52232775720983)) (lf 16577650871) (lf 123154228576332))) (node (node (node (lf 1630343) (lf 113254932774940) (lf 1630343) (lf 1630343)) (node (lf 101717107859607) (lf 1144052852273938516) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034196186) (lf 7010429358823966933006) (lf 15034196186) (lf 15034196186)) (lf 3408175)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (node (lf 1144019321196298414) (lf 1022401787740766228) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563297027211302) (lf 8117450179329202356244) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083)) (node (node (lf 18143888187405) (lf 9297978763947629002798) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249052438445024641036) (lf 137999849750566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023669) (lf 8117414159328276348964) (lf 2023669) (lf 2023669)) (lf 15436144742)) (node (node (lf 1532075) (lf 1144016568389894202) (lf 1532075) (lf 1532075)) (node (lf 9076798002144061472918) (lf 1022438076188426328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521802424) (lf 117656804573268))) (node (node (node (lf 1646737) (lf 119852807913500) (lf 1646737) (lf 1646737)) (node (lf 12416639145) (lf 9372063002007264231514) (lf 12416639145) (lf 12416639145)) (node (lf 123710025195735) (lf 7305649321597894688782) (lf 123710025195735) (lf 123710025195735)) (lf 3277113)) (node (node (lf 84023517546404981246148614) (lf 16643981388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042054213) (lf 1044959918052671508) (lf 55531042054213) (lf 55531042054213)) (node (lf 893027) (lf 6125039693076896153626) (lf 893027) (lf 893027)) (lf 3187075)) (node (node (lf 10625756950164750401552) (lf 9298140893534214635566) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 122609439662223) (lf 138001057775664) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007157) (lf 8191345264005464424508) (lf 2007157) (lf 2007157)) (lf 1008901983103090734)) (node (node (lf 1433647) (lf 119852807913548) (lf 1433647) (lf 1433647)) (node (lf 136904298930329) (lf 666609713886167052) (lf 136904298930329) (lf 136904298930329)) (lf 139105000128732) (lf 1144031962157006934)))) (node (node (node (node (lf 1335429) (lf 1135033558995271782) (lf 1335429) (lf 1335429)) (node (lf 167129056083984) (lf 1008919572671791182) (lf 167129056083984) (lf 167129056083984)) (node (lf 9224371956933029675210) (lf 8191048000041778364428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 211114555015264)) (node (node (lf 79174300680324) (lf 1144040757645852700) (lf 79174300680324) (lf 79174300680324)) (node (lf 9224227824150620029082) (lf 1022420478901846028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 8191048004439824875540) (lf 6510338081) (lf 6510338081)) (lf 3375445)) (node (node (lf 12416393367) (lf 123159664394326) (lf 12416393367) (lf 12416393367)) (node (lf 4899528773) (lf 1022424877887946778) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 8191201130125690634266) (lf 8389501005) (lf 8389501005)) (lf 100064484048924)) (node (node (lf 127005875314855) (lf 100062269702198) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 1130525564609478712) (lf 51132995625029) (lf 51132995625029)) (lf 7986798679) (lf 927843786745823290))) (node (node (node (lf 565253) (lf 16643981340) (lf 565253) (lf 565253)) (node (lf 11363716799950966112276) (lf 1035947767908483156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555767885) (lf 8117396131735627300876) (lf 53332555767885) (lf 53332555767885)) (lf 3211543)) (node (node (lf 3288604689) (lf 12214435894) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705583) (lf 1022420479036063758) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 846758097833033748) (lf 827491) (lf 827491)) (lf 3539291)) (node (node (lf 119859250946186) (lf 16643981412) (lf 119859250946186) (lf 119859250946186)) (node (lf 1663051) (lf 1130524463487221792) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7969840204539308245024) (lf 17114718383) (lf 17114718383)) (lf 12483354682)) (node (node (lf 7046832169) (lf 9298194941127789690934) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038389123694614) (lf 1022438074846249028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66528440164409) (lf 126452897726540))) (node (node (node (lf 79791760605869320014184452) (lf 123151745384476) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015642841239) (lf 9298167937122211463254) (lf 105015642841239) (lf 105015642841239)) (node (lf 16913268957) (lf 6124994650483552600078) (lf 16913268957) (lf 16913268957)) (lf 3260721)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (node (lf 12685090977) (lf 124804502257684) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 8560262109091584475156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391)) (node (node (lf 51129505521677) (lf 9297996778346138517550) (lf 51129505521677) (lf 51129505521677)) (node (lf 1695823) (lf 1130506871703568422) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7969849215037097885734) (lf 2007219) (lf 2007219)) (lf 16912539772)) (node (node (lf 11745452171) (lf 9298140900131284402234) (lf 11745452171) (lf 11745452171)) (node (lf 66526426882133) (lf 1044959922616074328) (lf 66526426882133) (lf 66526426882133)) (lf 2056315) (lf 8926298196))) (node (node (node (lf 7379454317793767374980) (lf 138546787287068) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 136901614297241) (lf 1144037459110953056) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862871) (lf 990869989521489934) (lf 140202833862871) (lf 140202833862871)) (lf 3440955)) (node (node (lf 963853893275631750) (lf 117661569302606) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 109964384813188) (lf 124804636475414) (lf 109964384813188) (lf 109964384813188)) (node (lf 811083) (lf 7010483408616565243930) (lf 811083) (lf 811083)) (lf 3416479)) (node (node (lf 2617548835) (lf 1135002771931299886) (lf 2617548835) (lf 2617548835)) (node (lf 1843407) (lf 124807723647024) (lf 1843407) (lf 1843407)) (node (lf 991349) (lf 8117540277710028996676) (lf 991349) (lf 991349)) (lf 1035923580867362862)) (node (node (lf 61026184060943) (lf 136347495596108) (lf 61026184060943) (lf 61026184060943)) (node (lf 1117012018962432152) (lf 7305577262904345001996) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8523800671) (lf 1117012562409111557)))) (node (node (node (node (lf 1335431) (lf 1144052852877934716) (lf 1335431) (lf 1335431)) (node (lf 12550856883) (lf 9150548944137946316878) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 6936696424625011425292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 113811198713999) (lf 11677564974) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548349) (lf 1022438071088152588) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 6936696429023057936404) (lf 6510288929) (lf 6510288929)) (lf 3424599)) (node (node (lf 14563877013) (lf 139652339056726) (lf 14563877013) (lf 14563877013)) (node (lf 7047028805) (lf 1022408385615937568) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 8117540254620284813338) (lf 7449927727) (lf 7449927727)) (lf 113258757996572)) (node (node (lf 6715398561535624495238) (lf 8486466144289054965814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132995510293) (lf 1130522266342981692) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791) (lf 102263641899066))) (node (node (node (lf 1613957) (lf 981880382318559260) (lf 1613957) (lf 1613957)) (node (lf 34638441930775) (lf 1135030259721961556) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555702301) (lf 8117450174931155845132) (lf 53332555702301) (lf 53332555702301)) (lf 3326231)) (node (node (lf 10805715085) (lf 119858981978166) (lf 10805715085) (lf 10805715085)) (node (lf 12819325103) (lf 1130511268139532302) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 7969822183543728963604) (lf 1859747) (lf 1859747)) (lf 3391845)) (node (node (lf 33537319477275) (lf 138553901154406) (lf 33537319477275) (lf 33537319477275)) (node (lf 13893198019) (lf 1022418281489170468) (lf 13893198019) (lf 13893198019)) (node (lf 958563) (lf 8560145022098342395936) (lf 958563) (lf 958563)) (lf 688133)) (node (node (lf 15637749927) (lf 1008908577555447866) (lf 15637749927) (lf 15637749927)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (lf 66527500640313) (lf 138547525812300))) (node (node (node (lf 1384583) (lf 113255335444508) (lf 1384583) (lf 1384583)) (node (lf 9076653869361651925158) (lf 9372062999808240975958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 7010456380421731205134) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 5704491029) (lf 138550948364346) (lf 5704491029) (lf 5704491029)) (node (lf 12752191648) (lf 1022421578950361108) (lf 12752191648) (lf 12752191648)) (node (lf 16712016103) (lf 8191048005539336503318) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 51131384569877) (lf 1135002771931103278) (lf 51131384569877) (lf 51131384569877)) (node (lf 12322920488879339945998) (lf 1022425978204897318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023603) (lf 1044939574134423600) (lf 2023603) (lf 2023603)) (lf 819750798618968110)) (node (node (lf 11476967565) (lf 9371954898024021098554) (lf 11476967565) (lf 11476967565)) (node (lf 103971162662587912732344344) (lf 5460875833932270125068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1007675) (lf 136348368306260))) (node (node (node (lf 9597722763) (lf 117654455762972) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 1135033558256894052) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 5903633724897170210836) (lf 140202699612367) (lf 140202699612367)) (lf 3162431)) (node (node (lf 1677910037) (lf 136353267253326) (lf 1677910037) (lf 1677910037)) (node (lf 56630687899719) (lf 1022424877619511318) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 8191075029336124031002) (lf 1958115) (lf 1958115)) (lf 3539325)) (node (node (lf 11476983971) (lf 9298276001523035996206) (lf 11476983971) (lf 11476983971)) (node (lf 1843345) (lf 124809065988144) (lf 1843345) (lf 1843345)) (lf 7852564565) (lf 837769595174993974)) (node (node (lf 96218744414351) (lf 1135024762163740748) (lf 96218744414351) (lf 96218744414351)) (node (lf 52233044189211) (lf 5903633720499123699724) (lf 52233044189211) (lf 52233044189211)) (lf 140204310257855) (lf 123154362826848))))) (node (node (node (node (node (lf 548869) (lf 126452897726564) (lf 548869) (lf 548869)) (node (lf 1071961176664260774) (lf 123152013983820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584816600607743361050) (lf 6125012663782550487052) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1148555359906676926)) (node (node (lf 11476787339) (lf 123152013983772) (lf 11476787339) (lf 11476787339)) (node (lf 94905178115550791936065562) (lf 1130481581190922252) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479630) (lf 6125012668180596998164) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260743)) (node (node (lf 3825410069) (lf 15033172052) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 1130524462816133142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 846761396367917082) (lf 1859755) (lf 1859755)) (lf 3473791)) (node (node (lf 92370051022980) (lf 9150422830154240180278) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 1022420481854636088) (lf 6107619411) (lf 6107619411)) (lf 8523817079) (lf 100064484425782))) (node (node (node (lf 1335443) (lf 13825064988) (lf 1335443) (lf 1335443)) (node (lf 837769598262853778) (lf 9298167932724164952142) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 8191075021639542636556) (lf 53332555816989) (lf 53332555816989)) (lf 3326217)) (node (node (lf 927837190347636870) (lf 123156980039726) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1548475) (lf 1130485979371716622) (lf 1548475) (lf 1548475)) (node (lf 123710025179297) (lf 8191075026037589147668) (lf 123710025179297) (lf 123710025179297)) (lf 3277145)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 1130506871300915232) (lf 15638012103) (lf 15638012103)) (node (lf 2089199) (lf 7969741125347505913888) (lf 2089199) (lf 2089199)) (lf 9060515868)) (node (node (lf 1384489) (lf 9371927874227233570870) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400518164) (lf 1022435875420307518) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17114783927) (lf 8926167116))) (node (node (node (lf 1171591) (lf 1116992771199516700) (lf 1171591) (lf 1171591)) (node (lf 101717107957927) (lf 1144040757645852756) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 5903624714399380570126) (lf 68725718491165) (lf 68725718491165)) (lf 3211559)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866551) (lf 1130524462279262222) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 7969849205141493235732) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 33537051025421) (lf 8043600166933097791534) (lf 33537051025421) (lf 33537051025421)) (node (lf 51132458688581) (lf 1022438072698765348) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 8560262115688654241824) (lf 811091) (lf 811091)) (lf 819205)) (node (node (lf 3959808043) (lf 9298086856935755857978) (lf 3959808043) (lf 3959808043)) (node (lf 8191327264458147414166) (lf 1130525565549002822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136904835801273) (lf 1035941172919189582))) (node (node (node (lf 1646725) (lf 1135020364117164060) (lf 1646725) (lf 1646725)) (node (lf 1515577) (lf 1144034160576069722) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 7010483402019495477262) (lf 69825364451415) (lf 69825364451415)) (lf 3473719)) (node (node (lf 1237015) (lf 14630469708) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1130524462681915412) (lf 14161600707) (lf 14161600707)) (node (lf 16712016073) (lf 8191102048734865047574) (lf 16712016073) (lf 16712016073)) (lf 3424633)) (node (node (lf 1297089471455658008) (lf 1144009971320127534) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13893165199) (lf 1130524463889874982) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 7969885253729721565240) (lf 1859763) (lf 1859763)) (lf 927837189810274350)) (node (node (lf 12617859212) (lf 9372080998813587701818) (lf 12617859212) (lf 12617859212)) (node (lf 136903762043081) (lf 5903624713299868942348) (lf 136903762043081) (lf 136903762043081)) (lf 2072701) (lf 981902375571374166)))) (node (node (node (node (lf 548883) (lf 138547525812324) (lf 548883) (lf 548883)) (node (lf 8781505959233624260750) (lf 139646433263692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 7010456379322219577356) (lf 121510733373595) (lf 121510733373595)) (lf 8523817057)) (node (node (lf 1155085) (lf 126450683117596) (lf 1155085) (lf 1155085)) (node (lf 105015911276699) (lf 1022405085738827788) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338141) (lf 7010456383720266088468) (lf 6510338141) (lf 6510338141)) (lf 3440975)) (node (node (lf 5973155865) (lf 16912449620) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489772093574) (lf 1022405086678351898) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1126030763894587562) (lf 8117396139432208695322) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 1105948)) (node (node (lf 88858040197222780681601030) (lf 1144014369366573110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569923) (lf 1022435875017654328) (lf 14698569923) (lf 14698569923)) (lf 8523800679) (lf 1144014369836744758))) (node (node (node (lf 106501) (lf 15033171996) (lf 106501) (lf 106501)) (node (lf 3825508373) (lf 981902372551442516) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605901) (lf 972854491231944716) (lf 68725718605901) (lf 68725718605901)) (lf 3260687)) (node (node (lf 3288473615) (lf 138550143057966) (lf 3288473615) (lf 3288473615)) (node (lf 1564735) (lf 124804099604494) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 6936723450620822208532) (lf 15101304993) (lf 15101304993)) (lf 3440987)) (node (node (lf 102264984453258) (lf 136354475212896) (lf 102264984453258) (lf 102264984453258)) (node (lf 1777865) (lf 1022425977802244128) (lf 1777865) (lf 1777865)) (node (lf 16040911055) (lf 990879885126139936) (lf 16040911055) (lf 16040911055)) (lf 11678048302)) (node (node (lf 7046766631) (lf 9371954895824997842998) (lf 7046766631) (lf 7046766631)) (node (lf 48934106488855) (lf 1130524465500487742) (lf 48934106488855) (lf 48934106488855)) (lf 2039929) (lf 123154362794060))) (node (node (node (lf 204817) (lf 5637767196) (lf 204817) (lf 204817)) (node (lf 135802102669479) (lf 9150566962934502342742) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553499295962) (lf 7305577264003856629774) (lf 138553499295962) (lf 138553499295962)) (lf 3178801)) (node (node (lf 14161191059) (lf 12482936890) (lf 14161191059) (lf 14161191059)) (node (lf 12819341497) (lf 1022405086275698708) (lf 12819341497) (lf 12819341497)) (node (lf 128108608413863) (lf 8117459186528457113620) (lf 128108608413863) (lf 128108608413863)) (lf 3391851)) (node (node (lf 33537319477269) (lf 8043618181331607306286) (lf 33537319477269) (lf 33537319477269)) (node (lf 12249124504285601153036) (lf 1022418281623388198) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056437) (lf 8117423166527531106340) (lf 2056437) (lf 2056437)) (lf 16644104312)) (node (node (lf 1400971) (lf 8265105217603160948794) (lf 1400971) (lf 1400971)) (node (lf 9076798001593970114710) (lf 1130524467245318232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9187586568371679461560) (lf 119852807913477))) (node (node (node (lf 1384601) (lf 123151745450012) (lf 1384601) (lf 1384601)) (node (lf 12416639129) (lf 9372081016405773746266) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195727) (lf 7305658328797149446158) (lf 123710025195727) (lf 123710025195727)) (lf 3309881)) (node (node (lf 100615582834835) (lf 16912449612) (lf 100615582834835) (lf 100615582834835)) (node (lf 55531042086981) (lf 1022405086409916438) (lf 55531042086981) (lf 55531042086981)) (node (lf 893003) (lf 720660605996105754) (lf 893003) (lf 893003)) (lf 3219847)) (node (node (lf 15100813465) (lf 1008901980754280494) (lf 15100813465) (lf 15100813465)) (node (lf 131405532684431) (lf 124807186710576) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389599349) (lf 8117540274411494113342) (lf 8389599349) (lf 8389599349)) (lf 95666437914670)) (node (node (lf 34637904994343) (lf 123151745450060) (lf 34637904994343) (lf 34637904994343)) (node (lf 1117015867454570696) (lf 6789068428839538032652) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139105000128700) (lf 1008926172358901850)))) (node (node (node (node (lf 1597573) (lf 1144040758115811430) (lf 1597573) (lf 1597573)) (node (lf 450611) (lf 1135020364117213262) (lf 450611) (lf 450611)) (node (lf 9224371956933029675162) (lf 6125039685380314759180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479)) (node (node (lf 1171471) (lf 1144052852273938460) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 1022424876948422668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321753) (lf 6125039689778361270292) (lf 6510321753) (lf 6510321753)) (lf 3424597)) (node (node (lf 14563877015) (lf 14362116182) (lf 14563877015) (lf 14563877015)) (node (lf 5973286983) (lf 1022438072027676698) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 8117423161029972967450) (lf 1957999) (lf 1957999)) (lf 100064618266652)) (node (node (lf 100617059360931) (lf 1035927976699134006) (lf 100617059360931) (lf 100617059360931)) (node (lf 51133264076869) (lf 1044959920468590648) (lf 51133264076869) (lf 51133264076869)) (lf 7986798647) (lf 963872583899070522))) (node (node (node (lf 1155205) (lf 16912449564) (lf 1155205) (lf 1155205)) (node (lf 11363716799950563344404) (lf 1135026961187029076) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 68725987057749) (lf 7969840193544191967244) (lf 68725987057749) (lf 68725987057749)) (lf 3227927)) (node (node (lf 9731956877) (lf 113261912113206) (lf 9731956877) (lf 9731956877)) (node (lf 69823216672815) (lf 1022421578547707918) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 972858889278455828) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 981886983751221386) (lf 16912449636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5302231115) (lf 1130525562998865952) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 8117414157129253093408) (lf 16040714415) (lf 16040714415)) (lf 622597)) (node (node (lf 7046897705) (lf 9371981917422762115126) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748119) (lf 1130524465903140932) (lf 119311441748119) (lf 119311441748119)) (lf 8121032793) (lf 136347495530501))) (node (node (node (lf 1106053) (lf 6711509020) (lf 1106053) (lf 1106053)) (node (lf 105015642742935) (lf 9371954913417183887446) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8191029986742780477454) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 12013756563) (lf 12483067962) (lf 12013756563) (lf 12013756563)) (node (lf 12752224440) (lf 1022418280415428628) (lf 12752224440) (lf 12752224440)) (node (lf 9076870067985174806694) (lf 8191345242015231868948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)) (node (node (lf 51131384602653) (lf 9371783754641110941742) (lf 51131384602653) (lf 51131384602653)) (node (lf 52232104534087) (lf 1022421580158320678) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056439) (lf 8117423167627042734118) (lf 2056439) (lf 2056439)) (lf 17046741118)) (node (node (lf 12550758563) (lf 1008908577824047162) (lf 12550758563) (lf 12550758563)) (node (lf 53332287348809) (lf 1022439175968505948) (lf 53332287348809) (lf 53332287348809)) (lf 1024123) (lf 9060515924))) (node (node (node (lf 1006739467) (lf 139646433132572) (lf 1006739467) (lf 1006739467)) (node (lf 16711622825) (lf 9298194964217533874272) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 7305739393590442262542) (lf 140202833862863) (lf 140202833862863)) (lf 3473723)) (node (node (lf 963870386017198214) (lf 119860592590926) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13222035588) (lf 137998776008726) (lf 13222035588) (lf 13222035588)) (node (lf 811051) (lf 7231844337501482516506) (lf 811051) (lf 811051)) (lf 3441021)) (node (node (lf 11208532131) (lf 1144009971320258606) (lf 11208532131) (lf 11208532131)) (node (lf 15101190289) (lf 138001863180336) (lf 15101190289) (lf 15101190289)) (node (lf 8389566565) (lf 8191345268403510935620) (lf 8389566565) (lf 8389566565)) (lf 1135002772669693998)) (node (node (lf 34637770711055) (lf 138546787287116) (lf 34637770711055) (lf 34637770711055)) (node (lf 9150593986187843141784) (lf 7969660049559096819724) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523800639) (lf 1135026961925505114)))) (node (node (node (node (lf 1597575) (lf 11677319196) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 9298122896727891165262) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 7010483400919983849484) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 783705509597364358) (lf 113261375242286) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094124061) (lf 1130524462145044492) (lf 4094124061) (lf 4094124061)) (node (lf 123710025212121) (lf 7010483405318030360596) (lf 123710025212121) (lf 123710025212121)) (lf 3473751)) (node (node (lf 12416458905) (lf 123159932829786) (lf 12416458905) (lf 12416458905)) (node (lf 7047159881) (lf 1130494776672829472) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 8191345245313766752282) (lf 8523735119) (lf 8523735119)) (lf 117656804573212)) (node (node (lf 8486285992611741450374) (lf 9150548930943806783542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102762974726248130400632900) (lf 1022438074309378108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130775) (lf 1035930177802911802))) (node (node (node (lf 122887) (lf 1008901980485435420) (lf 122887) (lf 122887)) (node (lf 31339772698647) (lf 1144037459110920276) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057693) (lf 8117459182130410602508) (lf 68725987057693) (lf 68725987057693)) (lf 3178785)) (node (node (lf 1187981) (lf 123157516910646) (lf 1187981) (lf 1187981)) (node (lf 17114325179) (lf 1130512367651176462) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 8117396136133673811988) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 51129505521691) (lf 139653412798566) (lf 51129505521691) (lf 51129505521691)) (node (lf 14698537163) (lf 1022420480512458788) (lf 14698537163) (lf 14698537163)) (node (lf 958547) (lf 8117459193125526880288) (lf 958547) (lf 958547)) (lf 1106004)) (node (node (lf 12416524453) (lf 1135009369000869946) (lf 12416524453) (lf 12416524453)) (node (lf 135804250415255) (lf 1022435875957178438) (lf 135804250415255) (lf 135804250415255)) (lf 113643491687329514818043960) (lf 139646903238732))) (node (node (node (lf 1646727) (lf 981897974504865820) (lf 1646727) (lf 1646727)) (node (lf 9076653869361651925142) (lf 9372081014206750490710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 7969687072256372719630) (lf 53332690001999) (lf 53332690001999)) (lf 3506485)) (node (node (lf 83572884127876) (lf 139650460008506) (lf 83572884127876) (lf 83572884127876)) (node (lf 12617973920) (lf 1022424877485293588) (lf 12617973920) (lf 12617973920)) (node (lf 15638257865) (lf 6789122477532624715798) (lf 15638257865) (lf 15638257865)) (lf 3473779)) (node (node (lf 51131384569869) (lf 1144009971320061998) (lf 51131384569869) (lf 51131384569869)) (node (lf 13893198023) (lf 1130512369261789222) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 999917870841004080) (lf 2056419) (lf 2056419)) (lf 819750798753185838)) (node (node (lf 12684976269) (lf 1135009369001066554) (lf 12684976269) (lf 12684976269)) (node (lf 103972048137830297584074776) (lf 5903597691702104670220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072827) (lf 136348502523988))) (node (node (node (lf 10403029131) (lf 1035945568885194780) (lf 10403029131) (lf 10403029131)) (node (lf 33539064422427) (lf 1144040757645852772) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579599) (lf 6789077440436839301140) (lf 140202699579599) (lf 140202699579599)) (lf 3350935)) (node (node (lf 2214797335) (lf 138552290541646) (lf 2214797335) (lf 2214797335)) (node (lf 56630687948871) (lf 1022425977131155478) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 8117306067439661121562) (lf 2056431) (lf 2056431)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 9372062977818008420398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123159128375440) (lf 120952923586608) (lf 123159128375440) (lf 123159128375440)) (lf 958565) (lf 837769595309211702)) (node (node (lf 105015105904783) (lf 1144031961552699468) (lf 105015105904783) (lf 105015105904783)) (node (lf 51133398278219) (lf 7969669056758351577100) (lf 51133398278219) (lf 51133398278219)) (lf 140203773386943) (lf 1035951068523839584))))) (node (node (node (node (node (lf 155659) (lf 136347495727109) (lf 155659) (lf 155659)) (node (lf 1071952929991475342) (lf 1035951066443415628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610379350227) (lf 693631311650439180) (lf 122610379350227) (lf 122610379350227)) (lf 9408965512754617893054)) (node (node (lf 13624270987) (lf 1035951066443415580) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124557991190806554) (lf 1022398488668962828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621446862) (lf 693635709696950292) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3342663)) (node (node (lf 5972893717) (lf 819284) (lf 5972893717) (lf 5972893717)) (node (lf 7896134315035445444742) (lf 1022439171270885398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 972862187813339162) (lf 2056395) (lf 2056395)) (lf 3506559)) (node (node (lf 1368103) (lf 9297996782744185028662) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 1022421581366280248) (lf 14698602707) (lf 14698602707)) (lf 8121147495) (lf 100064618643510))) (node (node (node (lf 1597587) (lf 688156) (lf 1597587) (lf 1597587)) (node (lf 4094058517) (lf 1135020364117344334) (lf 4094058517) (lf 4094058517)) (node (lf 51133398294605) (lf 7969741114352389636108) (lf 51133398294605) (lf 51133398294605)) (lf 3195149)) (node (node (lf 1187857) (lf 11677761582) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 1022405085873045518) (lf 16980091067) (lf 16980091067)) (node (lf 15101321377) (lf 8560009907512451268628) (lf 15101321377) (lf 15101321377)) (lf 3342681)) (node (node (lf 50031738724379) (lf 139652607492186) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646789) (lf 1022421579755667488) (lf 1646789) (lf 1646789)) (node (lf 1958095) (lf 8117315077937450762272) (lf 1958095) (lf 1958095)) (lf 126452897726492)) (node (node (lf 2751782949) (lf 1008906378800791606) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 1130522266477199422) (lf 1761367) (lf 1761367)) (lf 16577781975) (lf 117656804573260))) (node (node (node (lf 1237127) (lf 1008908577555300380) (lf 1237127) (lf 1237127)) (node (lf 101717107957911) (lf 1135043453861691476) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 6124985643284297842702) (lf 139103322218715) (lf 139103322218715)) (lf 3227943)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866543) (lf 1130525561790906382) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 8117423157731438084116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 51129237069837) (lf 8264961095818015064110) (lf 51129237069837) (lf 51129237069837)) (node (lf 51132458639373) (lf 1130524463755657252) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 8191345248612301635616) (lf 811059) (lf 811059)) (lf 1089636)) (node (node (lf 1433771) (lf 102261292957754) (lf 1433771) (lf 1433771)) (node (lf 9076798002144061571222) (lf 1044959921408114758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1121531563521933528) (lf 1135020364855738446))) (node (node (node (lf 1253521) (lf 1144027563506122780) (lf 1253521) (lf 1253521)) (node (lf 8120639543) (lf 9298194960918998990938) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451407) (lf 7969714093854136991758) (lf 69825364451407) (lf 69825364451407)) (lf 3178809)) (node (node (lf 10256632912558071889926) (lf 15033172044) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8338874188302428700867) (lf 1022439171136667668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016041) (lf 7969822184643240591382) (lf 16712016041) (lf 16712016041)) (lf 3449251)) (node (node (lf 1297089471455658000) (lf 9150548926545760272430) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14966972559) (lf 1130525563401519142) (lf 14966972559) (lf 14966972559)) (node (lf 1728691) (lf 8191327247407931654200) (lf 1728691) (lf 1728691)) (lf 963865986829303854)) (node (node (lf 103365502861452) (lf 1135020364117164108) (lf 103365502861452) (lf 103365502861452)) (node (lf 136903762043033) (lf 6051198665889813790732) (lf 136903762043033) (lf 136903762043033)) (lf 114852565098911132447113276) (lf 117656804687958)))) (node (node (node (node (lf 1138821) (lf 139646903238756) (lf 1138821) (lf 1138821)) (node (lf 1369121227842846736) (lf 1135033558256894028) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610245066907) (lf 7969687071156861091852) (lf 122610245066907) (lf 122610245066907)) (lf 8389599329)) (node (node (lf 42333143965709) (lf 138546787418140) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015911211163) (lf 124803965386764) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338137) (lf 7969687075554907602964) (lf 6510338137) (lf 6510338137)) (lf 3457359)) (node (node (lf 10268893333) (lf 17046683732) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489704943750) (lf 124804904910874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 7969840201240773361690) (lf 8389501029) (lf 8389501029)) (lf 95666437472284)) (node (node (lf 88859811120685952419553286) (lf 8043708257722201391158) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569875) (lf 1022438074040942648) (lf 14698569875) (lf 14698569875)) (lf 8523800663) (lf 1144014369970962486))) (node (node (node (lf 172037) (lf 819228) (lf 172037) (lf 172037)) (node (lf 4093943829) (lf 1008926169741606996) (lf 4093943829) (lf 4093943829)) (node (lf 51133398229021) (lf 990868890009862156) (lf 51133398229021) (lf 51133398229021)) (lf 3293455)) (node (node (lf 2214731789) (lf 139649654702126) (lf 2214731789) (lf 2214731789)) (node (lf 34638576148527) (lf 137998239137806) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 7010510426915794632724) (lf 15101272225) (lf 15101272225)) (lf 3473755)) (node (node (lf 119857170497674) (lf 138553498501216) (lf 119857170497674) (lf 119857170497674)) (node (lf 1908937) (lf 1022435873407041568) (lf 1908937) (lf 1908937)) (node (lf 16040911023) (lf 7969822190140798730272) (lf 16040911023) (lf 16040911023)) (lf 12214919222)) (node (node (lf 3288670245) (lf 1035927976699265078) (lf 3288670245) (lf 3288670245)) (node (lf 52232641372183) (lf 1022425980218163268) (lf 52232641372183) (lf 52232641372183)) (lf 8121147481) (lf 8926298188))) (node (node (node (lf 598033) (lf 117653516156956) (lf 598033) (lf 598033)) (node (lf 135802102669463) (lf 9298140915524447191126) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295962) (lf 8117234003248553295886) (lf 138553499295962) (lf 138553499295962)) (lf 3211569)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (node (lf 12819341473) (lf 1022407285298987028) (lf 12819341473) (lf 12819341473)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 51129505521685) (lf 8264979110216524578862) (lf 51129505521685) (lf 51129505521685)) (node (lf 100344827939107644646129676) (lf 1130504672680280102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 972868784883105830) (lf 2007267) (lf 2007267)) (lf 16912449541)) (node (node (lf 11745452195) (lf 981886980059775034) (lf 11745452195) (lf 11745452195)) (node (lf 1777753) (lf 999917871176597592) (lf 1777753) (lf 1777753)) (lf 1121531562716496056) (lf 119855693643860))) (node (node (node (lf 1646745) (lf 6711574556) (lf 1646745) (lf 1646745)) (node (lf 16711622839) (lf 1035951066443448416) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 8117315068041846112270) (lf 140202833862875) (lf 140202833862875)) (lf 3359035)) (node (node (lf 118209782161559) (lf 17046683724) (lf 118209782161559) (lf 118209782161559)) (node (lf 97926090784102505085681668) (lf 1022408384944848918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 6789122479731647971354) (lf 892971) (lf 892971)) (lf 3375485)) (node (node (lf 15100813457) (lf 9298167915131978907694) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 124807320944688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131109) (lf 8191327250706466537534) (lf 8121131109) (lf 8121131109)) (lf 95666572132398)) (node (node (lf 26941189316623) (lf 6711574604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008925627905540248) (lf 6936642381429482881036) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104999932092) (lf 119855693725786)))) (node (node (node (node (lf 1138823) (lf 1144040758250029158) (lf 1138823) (lf 1138823)) (node (lf 483379) (lf 1144027563506171982) (lf 483379) (lf 483379)) (node (lf 9224371956933029609626) (lf 720652909414711308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 9961448974183116652550) (lf 100067235512366) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9224218816401005428890) (lf 1022425976460066828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800609) (lf 720657307461222420) (lf 53332555800609) (lf 53332555800609)) (lf 3473749)) (node (node (lf 10805780629) (lf 136353804124246) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 1130524463084568602) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 8117450182627737239578) (lf 8523735143) (lf 8523735143)) (lf 8926101532)) (node (node (lf 127005875298467) (lf 1144014369366638646) (lf 127005875298467) (lf 127005875298467)) (node (lf 51133264076821) (lf 1022424880169648188) (lf 51133264076821) (lf 51133264076821)) (lf 7986667575) (lf 1008908580038639674))) (node (node (node (lf 1220741) (lf 17046683676) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 123152013983828) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 8117414146134136815628) (lf 53332555767837) (lf 53332555767837)) (lf 3277079)) (node (node (lf 10805715087) (lf 12214501430) (lf 10805715087) (lf 10805715087)) (node (lf 1432213954964701238) (lf 1130507969604599822) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1892579) (lf 990873288056373268) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 18143888236565) (lf 17046683748) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107537483) (lf 1044959918857977888) (lf 6107537483) (lf 6107537483)) (node (lf 1958121) (lf 7969849211738563002400) (lf 1958121) (lf 1958121)) (lf 1105996)) (node (node (lf 11342766245) (lf 9372062982216054931510) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881991) (lf 1022439174357893188) (lf 122610110881991) (lf 122610110881991)) (lf 8121032761) (lf 136348368306252))) (node (node (node (lf 1187975) (lf 138546787221532) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 1117010363385938006) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 5903651735997144842254) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 104466222612640) (lf 1022420479438716948) (lf 104466222612640) (lf 104466222612640)) (node (lf 1908841) (lf 5903651740395191353366) (lf 1908841) (lf 1908841)) (lf 3359091)) (node (node (lf 33537050976269) (lf 963865983540887598) (lf 33537050976269) (lf 33537050976269)) (node (lf 52232104501263) (lf 1130507971215212582) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 972881979022753840) (lf 2023651) (lf 2023651)) (lf 17046683655)) (node (node (lf 12550758539) (lf 8486511182484352008250) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769431) (lf 1130525567025397852) (lf 66526963769431) (lf 66526963769431)) (lf 1040507) (lf 126452897726548))) (node (node (node (lf 1812045835) (lf 981902372551442460) (lf 1812045835) (lf 1812045835)) (node (lf 16711622809) (lf 9371981940512506298464) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099727) (lf 8117423154432903200782) (lf 122610245099727) (lf 122610245099727)) (lf 3506491)) (node (node (lf 963870385950048390) (lf 123159127523406) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13423386756) (lf 1022418280549646358) (lf 13423386756) (lf 13423386756)) (node (lf 614443) (lf 7969714100451206758426) (lf 614443) (lf 614443)) (lf 3473789)) (node (node (lf 11476967587) (lf 9298194936729743179822) (lf 11476967587) (lf 11476967587)) (node (lf 1695889) (lf 124807857881136) (lf 1695889) (lf 1695889)) (node (lf 8389566549) (lf 8191345279398627213400) (lf 8389566549) (lf 8389566549)) (lf 1144009971790233646)) (node (node (lf 91277957943849737030778894) (lf 139646433132620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117015867454455960) (lf 8117234002149041668108) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 8523604031) (lf 1144034161180262490)))) (node (node (node (node (lf 1204363) (lf 12214255644) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 9150566958536455831630) (lf 12282388627) (lf 12282388627)) (node (lf 53332555817045) (lf 7305631306099873546252) (lf 53332555817045) (lf 53332555817045)) (lf 3227913)) (node (node (lf 927820697673220230) (lf 11677630510) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389107771) (lf 1022439170599796748) (lf 8389107771) (lf 8389107771)) (node (lf 15101321437) (lf 7305631310497920057364) (lf 15101321437) (lf 15101321437)) (lf 3490135)) (node (node (lf 14563942553) (lf 14630551642) (lf 14563942553) (lf 14563942553)) (node (lf 13490512069) (lf 124805307564064) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 8560280126788628873242) (lf 8523735087) (lf 8523735087)) (lf 119855693643804)) (node (node (lf 8486322021408760414342) (lf 9298122883533751631926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762089264516544363790356) (lf 1130524465366270012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130743) (lf 1035930177937129530))) (node (node (node (lf 188423) (lf 1135002771930857500) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 126450683117652) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718556749) (lf 8191246158425383026700) (lf 68725718556749) (lf 68725718556749)) (lf 3244321)) (node (node (lf 1319057) (lf 12214632502) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 1130522263255973902) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076773038304280644) (lf 7969840197942238478356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 15944730714125) (lf 138555109113976) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893197963) (lf 1022424878559035428) (lf 13893197963) (lf 13893197963)) (node (lf 958515) (lf 8191246169420499304480) (lf 958515) (lf 958515)) (lf 14362402902)) (node (node (lf 15637749925) (lf 1144016568389828666) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 1022438074980466758) (lf 122609976631447) (lf 122609976631447)) (lf 136905775456441) (lf 139647037456460))) (node (node (node (lf 1187973) (lf 1008919572671741980) (lf 1187973) (lf 1187973)) (node (lf 9076626847213796245654) (lf 1008926170010091610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 8117261024846317568014) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 83572884127876) (lf 13825065036) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 1022425976996937748) (lf 4765294659) (lf 4765294659)) (node (lf 15638257833) (lf 7969714098252183502870) (lf 15638257833) (lf 15638257833)) (lf 3506547)) (node (node (lf 1318945) (lf 9371873826633658515502) (lf 1318945) (lf 1318945)) (node (lf 14966972619) (lf 1022435873809694758) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 999920069864292400) (lf 2056403) (lf 2056403)) (lf 837765197128482862)) (node (node (lf 12684927117) (lf 1144016568390025274) (lf 12684927117) (lf 12684927117)) (node (lf 123709622509769) (lf 639588116121894924) (lf 123709622509769) (lf 123709622509769)) (lf 2089211) (lf 138547525812308))) (node (node (node (lf 11476770955) (lf 1008926169741606940) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665770) (lf 9372063008604333998182) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194702) (lf 7969669061156398088212) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3547567)) (node (node (lf 3825410071) (lf 139651802185806) (lf 3825410071) (lf 3825410071)) (node (lf 98530627489893313900199942) (lf 1130512368188047382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 7010510430214329516058) (lf 1958091) (lf 1958091)) (lf 3383707)) (node (node (lf 1351717) (lf 9372080992216517935150) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 124809334456368) (lf 1728595) (lf 1728595)) (lf 958549) (lf 100064484229174)) (node (node (lf 105015105872015) (lf 1008926169741606988) (lf 105015105872015) (lf 105015105872015)) (node (lf 104576584825608357357961290) (lf 8117243009348296425484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1148555360443678942) (lf 1035951068658057312))))))
set_option maxRecDepth 524288 in
private def p21513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198e3738662902315f4405c6e70db61522351c6e30d4518a63758628900b1a8c3fdc6e30c7d1fc62f085df0fe229b4515846314b91fc63f88a1d149d1fc6232846914411f4e6f085f88f370acc3cd47c79c1619d23d7c2af13711a762c983b10d3a131a313c6ed0c4d0bc6159894a803b0074251837309521eec17887c70fbe0bb423384271ae91e6e0c58b5682bf1e1c27e815f09ce14e23c3c5550a9a1dbe272832d0b8d057e0af87f10f5e142427e85e30a72136c2e2880b0ede1fec3c38da3053e1e623c3c29f0f351dbe28484fd173609bc4088da916a61f4c02288050f0e081c0c5876e8fa72e6c6d18dc100762b645cc83990fa520462ef80bf06f62c94408849b14e5202e284880b101a01cc3fdc0bd03c91fbe05f807282bf1ebc3f8854d0aaa172427384e50ff61fbc0af82dc8ff7202c4068073017e0b723f8c7af04ee15542a685cb023e0b723d7c5e10aaa153449a87af0b92172c26d87f114320fac08f87fb0c16297c51b8429134d1fee2aa854d0b96047c1f585e10bbe299453e8a7308461fec518c2ad05b528663f887af126a1fbe2a685550b92139427385cb0bc2177c3f780bf06f620445328a730846269e2248b329023182c49447ef8bc2177c70a87ef0c161f0c1f084af09462cd41b989a68fe31ebc49a85df0fe224da3fdc5e30bbe277c14d85d307ce296452183810b2615dc3fd47f182be15342aa85c909b6139427385cb0536178430582db055a204449483e109460dcc254837b0fde269c5eb842914611fbe3f887ef00e5269e2328467143120462f085d30bc60fac1f389d514de297c5288a370b1a0e042bb84290ff7085c6d047f98d260e823e1c7f90ff601ca3d7c9351c32070427284db0b8a09dc3d785e10ba6142427e85e3059a09bc408860b134e36ac70e82050fde1e6440187f90f0a1db415881c503161f0a4d3c50909fa178c02b837b0172269c1048b71156e06844b681ef16ad20462ef850909fa204470a837b017229cc104849b034225d455f8ba703ea2d823d7c2771c3213940e089350bbe142427e85e3059a0b4c1378b290f5e277c70a89b101720abc10489748f5f2ca413785e10bc6182c2fb8b35134e0dec24f8e1716661fbc21687ae934f275415889a69c3f2aac5a581f116ad1f0e2c6851706e61ebc3e18513066e07da70ec4fd0a1208140398e17008a1dbc70dcb7116ae07bc55b4e178bbe09dc70a85e31b46385c3cd82b30edd188602986210d4928c6518842d13dd386627e85389c2f142427e8dbb00e601141064e15901e204403941338bc2178c098c133003e04c250ec4671439384e2948208871f381420c850d071e0e340e681c90055384633c867f0d65383e2ef85a10a5618026facdf50c011a6e373869a9c1b19fc33c46658cca382e36a86c89bbb13e46ee86749bb7176c1588dda9c1336643774e07870a115c1ff4e018bc638026efc4b51bbd381628185630831380e17e84c69c030a442a985ec9bff178c10d82b9053137f63208dfb8c42014a6fcc6e30cd119b635a866c9bef178c16386048797178c29283ca9beb156c1484df38d9e13e26f8c5250bfd379619e833e9adf14a410246f18bc6159c11082231bca106a1cbc3971add185630a86f09bdf074428646a98dfe1aa26f6c5e303ae04ac14b4deb80d601bc0b84de98a4a18121f8c5271b7903de06780f687db0fb403783f087970af430243c5879615641e2433f8a4e143219dc33f067600aa265c4b50995379e2d185fe85930b2430046cb896e12ec0ce46198c321b2c27c46b18bce13e437786ff0d95185e30b86b08d571bcc3554de5868200aa6cacd950d55378e013812e9b270ab46c94de19bc21c0a366c4b9097600aa344c6d50d11192e1c1842707fd07de25a84f90d9a185432586c50e0207dc26583570bf1378637386c69b03360427c4ddf85fa132a34ec6c90daa1a726eec6d50d9d376e10c827e9bb3071410c82869baf04540784dd58172028a6e9c6a91ba31bfc3774dcf814a028c00f806701e5373605b82da9b9701240cd852f1b59372613480530cd6188636986209b8f00e40db8175030937161c3841481970334065856881bb00dc10f80dc81c700dc0714dc38ab6159c1e14dc1806e046403944cf896e133c2864dbf8092071c0e4819c9b7b178c0e5850c9b67071c6d94dbb809206e40394db981920372147c12d025e0a3c6dbc4110a1936d6064811901b936ce29782069b63012c19280729b5f0a240964da9809236a26d6c1b7009205d40cf4dab809206e46d4c19f002601ca6d3c5df0b32369229fc5d50802100c14086a90a7e186437785e68803175433786770c32185c37786b10802100c29e84ed0bcd369629982c30c01368e13a827700e536866d085e70dde186433786d704fe13d42a44da189d613bc2a4827f1b3f1b6c37386729b3b031c0704d8b8bc211b46c54d9b80ce0fba368c68b09f2185c3684d83870e17846c1841b06820c226ccc6ff0cdd365e1d683589b2b18543804d7b9af6106a6c9c5e303960a9414a4d91855607926c7c33509f136362f0838708ee362e19e84129b1317841c38477067a106a6c3c7010ce31bcc3384d85842e09fa6c1c33d070e106a6c0c6f30d990c7e2ec838308520ffa170c2e1063e0bca6bfc6ff0df935f630b87069af70e341c7802a88bb117419a82fd06b1) (ReplayFast.packedGroup 6 0x18c2178c3eb00e5057e70586ae803b1bcc36c85488037057c00e8e1909b6139c3c385550a12153423f85cb0ba618bc00d826f030a0bc416681e085e313f40248509008a081c2f182f10f3e1dcc3c482af1c350bc62af80470aaa012c1e484fd0092142402282070bbe178c334870b0ef21d84178875d0562184a385c4fd0092142402282070abe011c2aa804b079219a42ef85e31c3e062c3c7877d0ed60acc309c373174e184c5d146698092177c2f187eb0f2a1e043cd87668c5f15542a68da30b95058e0b187fb0c69184e27e80450a12081c02383ad05fa2bd45528af103de1d92308c5490bce374436b45d38aaa15343c3815f1c32007423f85cb0aea136c2f085df0ba6178c05f837b06ee0bdc2248613179a2ed4599849b0c220e441768a07141626ec2c6826f1316085c14f82b11b4118462f085df145e284c51e8467090a18ba283c63f02d511fe26d84e70bc216b42e2847f00ae029c05e80bf06f602e41bb84490e1618bc3098b8117222b145998a9d036200f4084849300ea141c0b481eb0c2218fc0d086e3046e19a4134470b8bc2177c242462f97ae184e38585618846184a283c211012e195435a862e88ff171426d84e70a1213f428383eb09460dcc1f0878b1b62011c0228049040e1e0c23f8af516122a9457f81ef06ae1d9223fc04508fe2af43d08ac688ff1e0c02385550ac2012412f84fd0a12011410387c10f422e4c23f8b828f430ebc3d047c1808e15542b0804904be13f42848045040e2de423f8b8a8f4317842ef87c10fd6119c3f24783809201140238aab15e22d745b383af06ae1f023b5c7830c161e3a308cb81158a07bc5b245078bc2112417b85ad0a0e01cc07c83e7023e045408d87a10e162ed45828b8117222ccc5728611007e02cc3b5470b8bc21c2c3e9ca2f087e27fa385c5e10bbe10e43058a028c2315542b0825f0bc2177c5da86110e16182c4d247a18bbe15842aa87a10846182c5da8b0517022e445998ae5006600fc0d880b30ed6097c308899705d637223d0c613176a2c145c08b9116662b94059870b007e1dae0d8876b03d6084432886e30cd209a411b822d1b5a2d1a3b5c0330342067411b80291b920c2c1898bc08e1715842aa825f0c22262c17689908c2710b421489ec8c232d94582823d1721141e2ef85610aaa142427e85e3008e0114024825f040e0b2c2838743008e15542b0804904be177c211860b175a2d945c882390f1d141e2f085df0fda182c3fb447f847a07bc3ae42f18ef2182c3b541f3818603a200ece1909b6139c26b815f0f0e0bc400e41ab835607cc5048427147507ce20f842113e906ae5308a01086628d200ec5550a9a172c27e85090ac2174c2ef85e10f4200743c5894b0abe141c0d582bf03e6081c0cf8029004a184c18484851bae18420f9c1eb0aaa15342e5878b0bc2177c2d680b903fe01cc07c83e7023e045424181f317262e0c5848b3516ce06c4059823d05f708441348df90ca107ce2f0847e835715542a685cb09fa14242b085d30bbe17843d0801d0f1607cc0d580b900e60f9c08f811b05f611fe224847f09261234599447f8bc2177c53c8a6108ca294a17dc5e11baa0d9c17b8449166a2ba45dc8bd709320e6c51d41f38f160f3c4bf896b12de25dc22d85170b1a17e437e86ff0d26258c20f857b07060e74176895a835715542a685cb129613f428485610ba6177c2f087a1003a1c2c3c581f30fe206ac039837705f607bc2428b8285f717842ef8485158d06ae02085e10bbe15842aa85ad01f20f9c08f81150236097c3e98aa915622abc5528ac7154602cc0d5823d08fe0d8c01789b3133e2af417d8dc88fa717842ef81ef16d62c845c18af5015611fc1b1823d05ee1f4a3f8c5550a9a172c38585df0ac2178c40087f106ee01cc08a825f059520063c585e107ce01cc05e80bf05ee112440d81ef16422e045ba88011521206e5548a85158a2aec400c493068e28223e9c04116d62c845ba8b790356042401983131b911c2e3c585e10bbe157c2aa850709fa068412a819d0052184c24283090c2318441e687f08c271e2c1bb807307ce120c185836e8c2317842ef855f0aaa121418483cd178a246449d82fd11f907ce2aa854d0b9613f428485610ba6177c2f087a1003a16b45a78b4b155606c40f980ad0c261c2c30846138f1612cc2f085d30c262984533858d09921b1c37387030bf212343e946138f1617842e985ad0c2629d440d8073017e200240dc5e1023e200658e84990fa711245b2478b87d61dd61bd80728c2702b4259858d09921b1c37387030bf2116c309870b8e161b4c3298212803b12cc023804500921fd440d8813040e097c00e85170b1a1dd43c588010316116c3e984c8929715542a685cb0f42142427e8b7105b6047c05f8073008a01241048ab716ae07bc3ba47a1855a1e844a58073023e0b6a4a5c2ad017e0b6a178c787129609bc3d082ad0a1213f417882090172368a178c5df0bc60bc44c389e5056a254a4c3c2b1055e25fa178c5df0bc6261c17889b88f430ab42ef85610aaa178c023804910361e8413182b10f15252e70c85c509fa136c27387870a1209dc137894b1b4636ec022801b10261e2c10381850eea07840c582cd16ad252e27e8509017a02fc1bd80b903ca078c1668dc716e208145d38b5716522adc24d81ef12dd)) (q (ReplayFast.packedGroup 6 0x177c30341a18092068220bc5e1082d10562f084148533178c14c441b8bc2106a209c5e1082510662f08418812700d4049417d897605f2173c4b905cd038601b80e08143011405040a5808a029226ac4b709a9134601b8d9c81e7011c07940f5808e03d2051c04501450276022809c813f011404f40df806e037a078c04701e10bd625b84d0830b00e40c2403b80760bd2179c03b05e50bde01d82f68523178c14842938bc60a4a14ac5e305290a5e2f182968bdf17742f745ed8bba17b22f5c5dd0bd50d8602283608e271754389476b8bc23812365c0490d950b8601d82e08ed302740428763810e14323afc40b02610b9618584b905ca15a23adcbfb18f604fc66b43898a0a075c0ea856907120e2c01547478bae14741ad85f90d2335f4348436181720d8438f4731838e02e405e82071b5a078a1aec35d05c70b8c18447218a9e155c2e3471f810e027a38bc0450092081a389c5d90bb6274a387c8fd08d2246237ec92f08b62492364c6c90db7012c1e246cf897614140c281e284e712cc25a8a7a84e309cc138467984e603bc12f45d18cf21742364c59d078a0f1c17283088cf3118422d8a208ba328942338a608b9f173c2a585d08cdf30e4663814b1a710bc61f482f086ab0d5442b89f5085628022e0c13702963042138c27100e513e627c814f02a62fe227cccd50296310a217cc1d193a056469c4263808e012413143fd98ae2f7409f8c448727005c00c812e86ab0d541bfc441085e28d21aac873084e220a1a2cccb1a2e04fc61d40558ec201520fbc4b50a3616543904055803617043a887130fca1fb42ea80550eda1e6440786bf0566147c3c484d70f3e200c33a84b50b1a1b5436484c903160d543c240558af21f943f685d5006a0154009803900c612cc28786fd046e08540cd879503ee1d7c3bb87710d7e078c158851709ae070c13f866f0cea1bfc36a86b90dde1b3c25f85e709f20d143b141f78fda07dc15782b50f4507de02a8063002608dc0cd8795042a143c25985790fda175401a80390ed6164428f86bf03c6135c0e1850b0e3e0dcc0fb879f0cde19d433986790dfe1b54373867f0d721bbc36786db0e1212fc2f384f90a9217e420e837f07fa0e4c22a84130f9d1bf63f280350072018c37e875b0eee078c2cf826f0f1236fc16d825b0aa6172c257860b0ed11bf63f287ed0dfa1cc415987548dfb143c25985790fca1fb42ea803500721dac28f86bf03c6135c0e186fd0f3e19bc33a86ff0daa1ae437786cf097e179c27c834506aa1dfa37ec7ed06aa1dea2e0c01b0ea21c4c37e805500c6004c11b819b0f2a0ab43f685d50b821db43cc88030f3e12d40c585950a3619d435f86d509ae1b2426445c1842a15e415687ed0baa00d401c850f0e2e1d7c0f181c30b821c3a38bc50f096608542bc805500c6004c11b819b0f2a0ab43f685d5006a00e438b876b0b22147c35f81e309ae070c38f837303ee1e7c33786750ce61bfc36a86e70d721bbc36786db097e179c27c8549068a0e4c3d241f78a3e16443ce87910f26062c19a81f68e3f147c2c884b30baa1c7c3cf86750c161b543fe86c90e43062c264471f8c161e5a38bc50f0af20ab43f685d50b3237c438b846f0e621e7c33786ff0dde1c7c2f347178a1e15e415685d50e621e7c33786ff0dde179c02f806506fa11ec38b843d088a1eaa389c03500720a6c0f446fd8fda1c4c15687ed0baa00d401c85790d7e078c26b81c30dfa1dec3c2875b0f3e12cc287851f0cde19d437f86d50d721bbc36784bf0bce13e41a2877e8dfb0ab41aac26f0af21fb42ea80350072018c35f81e30f12070c282850b1b7e0d543b6870f0ebe143c10b85c184fe19bc37f87630dde11142f343558e8e147c2ea84b30a1e0d543ce879f0c1619d43fe86d506e61b3c3d88d8f0f890d56287851f0022003c09684d70b3e15e42ea806100aa0054032858d06aa097c07983b50ad21c842e0837306120f0c22a846b0bf21c7c38086150bcd0ed62a883b50b950d562c6850f0966147c2bc85d50aa6159c2e5872106e6128c25484130e3e179c37b86ef0daa1bfc36486cf0cde1bf426384f90f3e17e41aa87928e3f1c5c22184450f491c5e38b842d0e3d1c862bc85d50e421bbc37f866f0c161e02390c5d50bce182c20e8721083210c422287a88e270ab42ea85790ed60b043bd87850eb61e7c287866f0dfe1bbc38985e7088a1dfa3b5c80f0d7e1e2426b876b10291fb601c80350fd91e5625b87948fdb072c0f147e58b321b1a3e0c339063d1ef609f8b0c8f4333b464b813f182d1e7e0e28d848f3733ac60a813f19291e5626d859b09a51e2626d87878a4614e23c1c2c50d8d1a3e36a868e8f031e0410b87968f031e5c3b481c504fd1df63b98c1b027e33c23b9c1370296302a3b5c50f096615e42ea87a30ed61ddc0e2821704fe19bc37f86b90dde12fc2f383450f791dae3d18777038a085c13f851b1bb91d9e2ed81c5055e09fa3b2c4af02e11d8601a80390ebb071c0f1470b9b3e152236cc26f0572096a363c5250c011afe01a80390d7b14e428081e289a7148c26946a18b3a0f842e3468d8a5214e2334c26f0b3e1722318c6c70dce1a3200dc01b006a00e428481e28c5f1b5435f461f8a2e131a309c6e30c3e014a2e9c6bd0dce1bd22aac11300e513f60b4880507b911fe35083eb8dd6) (q (ReplayFast.packedGroup 6 0x155c2a7876e978706f40c24b1997862f441d68b0695432c645ec814f02a62bac5508dd3819201f43664dd18a9e17aa310c62107b518fe31f81689b9f06e40cf4a1d89aa287417a4da98b3236a26e5c0bf05b1372605b8a068de3159c37841d78a1607540eb86ec9b8b368c03984e70b9d36ee17684be9b730f842ce837b06f2368c2e585cf0aa2136c1ae83c29b6b00940c24daf8a4a36a254ec7fd085a2a726d5c37b09460de46d185ce8dd712d43754da9857a18026d2c5a30c05368608980f48de3106c1a186f09b3f0e1c1e14305860a169c1e145078c26141a6cec46b0efd36560ce825a9b1f14943c24d858b6a0e726c1c6b50dad360623a8a2e8f1711d43c54d7d8c5e1aba6bdcd17069d12fe25f83491a2f1a2c3604ceb88de17fa674c32b05ed335e10a8624995316a42b44c9582ea066a62bc46b078530ee273805500e5305605f876497f7032c5e04bd781a603442b44bcd80f602d4049452f8a5e08120cac025004202dc088809d032a03c25e2c22103aa0a5a5e0c11701bd2ee629b850c976b010c01f8ce8975b01b41fa400b81ce002c0c64ba78b4a180a130c50b03c10966130855b04b12e8e08380c3075a03aa5cdce0b0dad2e6606a8568972705e40c2424f89520fba123c24f048e15a25c5c07d01252e0e03d80b5013d2e062b2855704bd1a1e03f8053817a024a006cdfb00a618dc34380eb001a0bfa5bcc387078d2dd610c876896e301e404c4b6b805e00cc0188ca896cf2ef45af84c517a528862bc8a208b0f161c3b44805824e20125b2c11b01c52d861538b1d0396154c14b4b5d84460a5a5abc11101e92d4e03e812e969f147c2fc4aa58aee2a92149c293052a156c28086009697144455f4b35866e0d3a594c0db07452c9606780f29643140414c4b1d855617b2582c52d0b4e0c1417a4aff8a8617e257ac29f0dbd29461528a5085af09bc16b4a5f857a0a9c52f85ec8593169429982c895e308740ce4ae989de179a56cc1c703c92b1e0e38208958b071c2864abf85da130255ec28b0ad12aee6ca840286770cec2864ab78542049c537438987120a5a558c5a70ad12abe27983fe955701ec0154aa985760b6250cc57914312a9628985e695470f4c1ce4a9d8a2625da548c595031607dc332c66504812a1625a8595101505866fe816094eb01c403683f6942713d4509428184320a02537c401050129b608a80f494cf06e40d04a6580d201b40b84a5f8a96154c300850105212976144813094b304440784a5183960a42527c0850149290e08e8072945f168429585fe933f0aec4cf4a2b8afe202a512c62f097d288606d82a30746179c37cc6990df128760dd819a94330a8c2f34a138c2e1b723f2c2ed0fc9281e041809c94070cd435849b3819e044c07849a7804e0c220e7c2090416073c0cf469b870a0f4c18f83b187621a6c35649a58232037a4cfc1d1052126464bb8402844b0894010812c9317020c05246558196037a311c6230caa08424c3c4d90f5314443d447e5884e1f9432549779ba6179a4b5c0eb0c370fac30d49538106027a36ac5990bfd108621083370da9252e161881b8a661812407c5a30ed920160e282a10bce382414148038172028a400c5310f091ff61c2842d066e0ffa3fdc53108ea17fa358c5d5038a0a8435847f7836237223f8c3830fdb0ce41ff47e5873a1f3e34a86ac8f8b188c32a821287170f141e1838b01e11ec623587ab870e104a3d4c2ed097d1e7e28785e68f1716643c1c5310bfd1dce6c086c48c970cdc325438f8bc20e3a3b4c5d51b411bfe02287688d3b12d434e46f386f21e2a376c5e11af51bae2c98e028dcf177c6fa46e58096360a22ec51908b919e62ce8678876b15641da46e38bbe1e0a164c5df059117060a785c08dc305343b946df8bb61e7a0f9c03f03e5187e25a861e8db3086c36c46d58bb2381a369c0471b9d1aee1578dd88c97176432546b780fa36ba141c5db050512fe25984be898f12d426341838062060a177c03305dd0246016809081d700fc07540e9807e03a2073c03f01cd025e01e8096813300f404c418d808206320c7c041031d0bfe02182fe899312d426446858de61aea312c6ff0c49192636986488ca71b4c329462d8da618b233fc6d30d09191e37186468c6b1b8c31a465f8cfe197a34fc6b70d3d1a6635b86988d171adc34546b58daa37ca353c6e70dc9196637386588d2b1b9c34a467d8cfa1a9a343c67d0d0d195635a86548c871ad432146818dda1a0233dc6eb0cf5152637085488dbb1b7c2a446d78dba1522312c6d70a91014e31280528c47188c029461d8c3a014a30dc61b00a51e9617685110af60d3c04681e702fe130213fc5db04fd0a1e2ed82868503176c14042858bb60a122f3c5d50bcd17e62eb85f88807176420143ff8bb20ffa202c5d90809130625984c085c7012c171435d80960d7238fc0450e3d1e8e0238dd68f3b177c3f246c78bbe1b1a269c4b709a5006e2ee801a8f33071c70947978bbe37a23c9c5df1be11e462998df68f0b177c6f34781836e372a07bc04701ed1dfe2f08dc48ef700dc6da4771806e36e23b6c5df1b49066e024819a833b01240ce419f8092067a0d1c04903450c2e025830a861f012c187430980960c22183c04b060d0c36025830c8c07177c30146018bbe1802302c5df0c0917fe2ef85fe8c0f) (ReplayFast.packedGroup 6 0x3b1e09f8c229d8b0bb473449f393e62e92761c3190d490bd62cd82f49407144c2908a029d83165c3b44ebf8092012c26a46438a16078a0c1c64303053af60c686498c9218da5bac58b16e93aee038819c9d7305d40ce4ea7896a3a9a065c0cb01c111b619e846d082d3ade34c865c9d6b345c59a439d873a3ace34c86dc9d630e1c2b44eaf88d6367a59ac4271669087e10f802a95470e045514ead8a6a0cf42864eab824e3a52708ce111d293aa6339840509e6202a743c127124d29ae7518e948f03071c5358e870f020782753c59310153a961e983a09d47176c35686b31016383427a82869d2b109c74a4ea1807200d40f440278046009c0964e9f998230dc0a58d349d3b055c0ac8d348de3075c37882969d37156420d4e99996e342409f8c2e9d2b0e0c74a4e979a1a34c409c8c329d2b0cdc2024e938d02024a6f1c6250d7135960118de28cdf009c070442f8cde10bc0a7815317e114be65e8d0d027e30ca0dcc1b9033906660cc852e99cf359c67383af1ac929ae0f28bcd0405296e5e68ac6945329ac514846314b53a46011809e9d07088474182988d3f17641c1801c8997075c37882988767165c25a82fd09961b7411f869f07653a3e1a1802a871b0e341a084128faf12dc3eb86cc9d1b072c0f04bc59d062f12745c54b0bd919960c586651d1313640fb4e87840a3a166e381e087e30cf41f84e83804200940974991866e10b44c84e01839638023bac3790ee93a0613282d4899712d42654c3b89ca30ea194c32905ed0e262f1838880030c54000469b8b121a6a172c04b05c9058e062816299531b2c6544ab788622ada3f2c57b0fc9001608080048fdf011c3f744cd820213325ccc34117312aa61528aa8821f0d9c40140c7821e031a400c4af10011bae28c86ea83e703ec0f9461f8b1a187a36cc59f0db11aee2ed86ba9c3702b41088e1b0c991b8e2d286e2992b06dc64a435d86420d723c0c1750f0139fe2cc87929cfb119c20146e783960a9415e86e69c2338441424e7b8b521352006c01d0cc20902002c3ad018a03aa000c043075a003400280010c6e03aa100c1d304021d8a73cc0b906ce254a73bc0bf02e139d605e8b8a9ce7047c0b84c15823e3052716c5c505b9220e0f78e2c8ca714040f046418ca6190243fc42310fe21ac21a88828117022c044850c9ce30d9c737c0b906f9385e70b82329cdb04a401547ef82221fba735c5a30d8d39a619a8348878715442ac85ca876b0f142ce83b50785399e25c84b70ac6155c1e18e6586420c22105c91b11fe118c4934203841614041014e559caa396e72d89049cc70afc12e4e61882e10641c384869cb7395472d8443125d397e26d85ce9cbb086c15c8a509cb739544164cc984360ae46644e559caa396621a84371069395e05b89529cab243421e88269ca7045c06f8771019a10625ccc023004e0e34096841888472e6420f8425084621ca728c44314c13326137825c93db27b4436843f10a527b6222844313d90e5e1cb8cc89c9f148c17a4e4d8ab215442e3469d85fa136434e4b9997322224214886c973310c42158a3a8d4b37ec35283dc90ef0fec43b40d781ae2e620edc1db0a19392e25681709c93129c0b84e4786420d941834e4586ce02e404f4e4386ca027a720c40b089932a6012819b033a087c6544e3f864a0c2a71ec0bb012538ee16485331c1e373c1024e39926224bc304892c82c703f40b180e89c6f0704039475981fe06d407382690cda18e212bc0a90131094e12982570ad1031e06380f28eab1d643aa80729c6b14c43024e33819238ca008c011003201ca007c00f002e01ca4f5c06700d60fda400c32d017e0df23e9c4a706be3752265c01d0d8a132a341c1c109d10bc61ba82f08d0301fc040850c8ac30ee408a8b2485df0c4c16f82ff05de1a04341447d88fa20020d5c56103561f4c21a843913d515862b081aa86ab0d5471a8e37088610fc4284e379c6a21ac22289ea9c6b10c4214842d10990da61b4836d0a1913361d680e8877f019c037837c85c70c9426682e281a70efc06980f28f47033c3d14e338236037a718c36b060d366e0358d9a800b19fc6fd800505fd184e05986129c5f00cc18c8dfa9c5b01e404b46e18dc22f8c09d8bee970b153c58e4b0b875a2c2a59dc6850d892b5e023804917012b5656b8b3b170a08bc56a4e2b959a041c5974e2981f6030c0734e278216040c57040b5816a01ec04e4e25830a078203bc07701212cf608d83f695af2cf456b8229159d2cf6115822d16792d465a8822b15a1388603680e295273884549814b15ad38860a68e209c47005c02b80929c43054454343b786460eda56fcb2b026e2c4a564cadf075a2b22573c39915cd2b6e25685ea93e72b6c1cc8ba093e3045c07149ef93e627c426c89ee87b703a423f83da9c3f03240704e1d8ee201645a44e1b8c52025a70cc4bb1785385e6cc86569c0f007c0494e0581fa03a2701c0b30f8937f60498df7803e037a6fac5570ac612dc25c83c9078e0d8c1844df389ee10126f8c4bb1bd306fc0c24de796560e645974ddd89720bca6e9c05f00d202f436743b7896e12e41db830a972b070429c4b49806e374a575cb4915d608b45ca4dd98232038a550caa11536052c5714aa1829e054c543463f97b204f455046138c2618fa6ebcdc70409375605e837c8edf)))) (q (q (ReplayFast.packedGroup 6 0x3a6c13c81c1095a1ec4751c4ff0a713a6e0b685f1046e2e6c6de4e3d8b5e298c16c82dd0be208dc1658b9b022611ac1c3806f07c60f141e383730b4e1b9401383089c2f01a403382789737071c75085290d1a078438b8b9a9b7b0b2c16a4b9b837e1dd2531c6091249294e25a8b9b03ed0e7625982ed073919962d383c68b5f16bc0b388bc86670ccc76d416782ce3a6c52981670ae20ab42c58e9b0cca298c161882d11a608640b382ad0ae2229413380db053a385c36f4a6393b6222c53185db04320e0c0938a7388563a8c7548e3c93b3071476c46659d36162c0b382ad13b23bd415e82bb12e229cc13382150cca29dc25b82a70a4636f42f74ef5905a3bd42d781670596149476d8ef7096624a277bc167055a229446985db0d76244a77ace9b02ce0b0c4984ae98a1e3b624ecce9b02ce2764529c2bd126127660b38ae90586149476d882d13b217540b382ad11a62294494891309661aea4ecc167055a29c44ec896f14a612cc2ed86ba95d33a6c5748a789de7112c2f74ab1896e2ac274dcb951d3636460e58b611cea36426decb61081a36f2773cd990dbd3b76093891c9d3717c42eb858b02ce0ab42d7857105961a3426b882d11a60864133829d01b608cc32d86570cbe1a246cc86e91d92376c2de88e70a9213bc27b844107220d22557caaf0bd53a2613387cf81b60a7411946bb838a08642c585710702202c33986bb04fe05240a087ce96773a2459d86c29b0b15c46c2478388f60cf474d87829db309fc704ce090bcd360e2598d829bd307246f44ea58cb208c2700c5711d49059e0b38e0114a2156c3634e0182ce2ea41538e009d0304740b84b958c1224ba341c32f0d052ac61c38ab0955f154420941678b5a16bc0b38a8585560b6416a811d04f229560de8653172926ae0c586730cc609022d9c42b0b65261e26b868c8e270aac2f7469b804a04b22c3c2b10432119c4c3416782ce16bc45e43b386721a6a0b3c58711a608640b383b30bb615c43cb891d1c1e39ac1c1892f0e26244a3fec6f50dde202c3548aae8e2711544958a850d5a1ff447341678b5e3a044d5416582ca01340b343b38b5e22f452a87130ae2176c10c87971c1e115423d892b122623dc1c08519076529562d789ab0e260ac453c8a5507020ac410c858b0ae2176c76c86f5101612cc5394ed99116110c15085e70a26282a389c92f1dba16bc3898e81856224c26f9c73110fd1a7676c89d88b0f16bc2c3869d175222f44978edd105a110c1508ec1122526ae38989aa9adb2f340f149d78b16275a5d4c92f15d3182449849d7831607dc2db8240939b19c430a8ae904fd270e35d87c703ed26a622182a11d811a762c389a913ae2ea44ed8edd139a0e041e9879708aa11ec4e185190d3a27525d4c60913b126a64ec8e0f1db1268610181bb039d21fe197837c90f3071430c47138c1226b22c3c7131d02234c43f844d175216bc2b8858713562984444858b0706049c4058ea30ce637ca2c3c87f0b5e15c43048587111626b453182a107062dd22c3c87f0ae216b47078587123a0e0c5ba82a11cd60fb46b688788b0f16bc2b889a1108626a41c182a10b0d3b6630489da9d0316bc2d68e810432276430489db1cd60fb44e68d6d87a635b2740c217130538f60938df39be60a1a4c3c3830a3a17e438086ab1db21fc414d841d0bdd1b0e2b889868b5f397446986c3105a10ac2ec829d0b5d3626279840490bf045c0b8470b80fa38f2361c9291d0224743618e5d11a51b0e38582ab0b0a15c4773885f053a15c42c2870b055617bc773885f083a036c47382170ae20bb455f86c10d861a6432f8ef290bf175c2598853107a085c2888abf0566071435c8d990c4a1864143838110be04946c488789d0324a4740821f1cba276a740c70b0ae2087c155821711160a7406d85ef083a282c1308abf12e21ae436181c51b32197c13f8233055a3a02779c3a50b7208ca3fcc08b02591f3e2b8838107a618943fc43a187421f3c1ff4abf8a222afc3d4817f09ae194c29c4d8585da36143d44ef18c321ae2777cd990d711c2e49786091dde1c2a30cc521066a1862385c609126216943854eef858224c22d7c3830ae2085c2d980db0b5e16c41d08eb704651c2e36389308b670e0c06d8571042e049c14e85b3080a13dc279870b050935b6226887f1ad93bb628081e49dd7159c10e834108353a3e1c68e8f08251b7623289128b67085c2b886ad0d66185c34a86591c1a0e8411982850b6613d436e469b85fa1a6a0ccc1c703313ba605b809e843f169416086c6843b087410f4ee7970a17840e38ead1dab14a40f081e51b8e2e0c103433389fe0cca6bdc4791b1d0cce1c384790835098628882ed0bba14a476a81c7066609840f2817f011a35ec55f4ee58c2e192a3f8c4670fe13b662ed86711db139462d484d29bdf14a46f74ac58a522b1243fc4231ca221fa771c32507893b862a883cc9dbf177c2998dee8d9b04ac09486cc9dbb168c23c86028f0711ec3c14edb88f21e1276ccec900390bde19382f69daf055c6014cd78b16335a76acb8515891b463688e6894d70e0c53547e587061f92752c3811d4905d60ba81e29da704dc6834ed1887e110c42c4ecf8a0615a2760c2190aee3b02352c31d0d493b362bb85d51d970e047534ec989ea151c13f4ec187023b025bcc59d16f1) (q (ReplayFast.packedGroup 6 0x1aee2318a9c8ce7178c6f7461182963a722a4c1d51d0513be2f08eac89d702b444143f38b1e13ba182c5e11561066615f8198830715ec5a541798af61ea20b3c179178500ee2b881830076183c2d7816708de0c141f984430542152427585130bce1bbc6cc83910f2e0ab476088a089d715c40c1803b0c1e16bc0b3830507e6110c150854908de28bc10c8797055a273476086610d8a27e44eb895687e700ec411843f07e6059c0c1860f0b5e11bc1828a2f0b1608642ed86e910fa20e459d887a87e7059c0c1803b0c1e15242d7430582ce00ec307833b0b5d070e704828082cf059c01d80951da215c42c582190bb6070c49b84eb1235070e76885db10b228344fe82a10966143c1c0861082cf00ec33982a1012a3b4430785af030615c40b381c30a26179c37b86ef0c5e1a246cc839112ea0bb43618979060a39a44af41c3843228344ae850f055e27620b3c03b0ce60a8404a8ed10ae223bc28985e70dee18bc49b89870f5100ee0e181830a4a3b6c1f985ad04f61d9c3a3846f02ce114c1f683d9086e2e645e4803b1ae61b4436b8e0f055a1aec17689348daf060c0e183f30e8e1b5c368c46f046e1b423b3c3f310691aee1f985db12b61aec4fd474787e6070c517894b0daf23b432dc93512762cec45643f38306070c2d981670e8e10dc2928edb0ae20fcc36b865b122a238c31782ab157d1d1e0c181c30b66149476d81670b1608642ed8823086620a4374c3810ecd13ae1c084ea838702544a181830b5a09ec11b81c28daf036c1f98eb71c011a1e223871289f313e46a38ca502b2309233bc21913560e422d9c46f088e17ac557854b09fe33aa0c1c5710432060c2f2860f06aa16bc2d9867706761e0415088e50a26179c37a86e90dae16843b646778d0e16ce0c185e506aa162c10c85db070616cc33b82a10ece208a2d9c58b0ae2060c04a82190ce60a843a388ee8307060c2d989248307060c32ec44b0e25060e0c18781067616cc3d2844101b60fcc32e89110d3238023d2c5b311c91e0641585b38f02162c2ed85b28f03162c1c18823084e176c10c876789d620ba0c1c1830d0d1d1e1c185db024e3aac5098e10830702542c585db0e8e060c15585b311291d1e2ed85b310b1060e04a858b0432176c11b8383084e13ac4488183055a0abc3c089748dd3228c15787468cef15c42c582190bb60c7c33b86e88e8f2394488843f1d811ba62b8838308522dd236bc9111d9a2482368c5250eda0b0c34685a113420cbc73846b383d237a40f244eb8ae213aa32bc32d06f913ae259839d05da144432b431f870610a43fe85e709d613b440586ad063d1a1e04a89268cef0ab422a87968ce7025441b4587855e22ba27ac2af1d810a1635686b31016383427a82848a9311bc4a541c38556070a182c46b070e3634254830489a70cd436844038bbe168c2b483cd1b8604541edcbd701e10e4610c8766867711cc6c74287838a09fa13ec1c903350986289850f10a90906293833a846704041ed42319d4a19ca0c1c1270305070e2f6854f0bba2a140e18ac50595060e2ed8571070629ca04ac1830c12183404a81671475070e285834300a6079204ac24106e6070c04a8127012a060c30482b10b1608641aa8231050e13dc11985bd08ce2aea119c9e7142a15c45354231812a19dc1188617046509060c18609106908ce2a28d88812b060c304860d072209ec04a8a348463060c30482b10b1619cc7068709046228d42de8a148463060c30683910b1608642ed827b0ae202541c1880a838718240c1860d072209ec1fc80951219060e0c1860d0386059c14e886c83870e440c182b10b16176c2f7841d088e070c14e886b10de21342598511066e0dcc42d851d0b7a119c38287010d6a1aac13e840283870e442f78447083a17b42b581830b16176c14e81c3096608c41c1858719ae1ae43498d8506e6212a118c4b30bde111c20e85ed0ad6176c374885104c21ae42888373107621e442e41c386e615220c1c6d707220ac410c82670ae6060c0e18281104e049c48141c38ce61964118817f034f1a1c0f4418387221b5c15881831bb61b7c0e181a7103a17742f685290a9e14341b08e85040d069e1c883f30cb618bc34482b10502049c6ed84f7038617bc20e891f0f4a23920c1c57304ce1b5c10c86750ce618bc32c823304620fcc15882190b16198c1208173030e069c12183910bb617b42a584d30dd20e0c40581f30966060c31c46e991022afc42846d78c1a1b5c0b389048daf0e4435346878d0e0782353c4470bdd197e0e38d6e872318241c882ab1219195e36b85b514490e461c8860d02cd16f628e84670bf1152643085871101134e353857107020f4c753880b0b7a12cc26b84d311190e4630482ab072113be28e84690bf10e4641a829b05620dcc1c883f30cae3b9c45643918ae20ac42c582190bb623b4220868d09ae099c1f9865b0cae197c3448d990dd2376c76485bd11fa13bc2a483911cd10fce2b882191d1102563048094872f11a441240958b5e298c15882370b5a02540b689f10e8e0b4413c807107e60dcc25684a70e1e0e5c6b847479d3602561b982dd04ca0b6415882190be2175c2c582370ae20b2c387891911fa23b41c0851d066a1d1c2fc80950e06198c75382411276061c6d94e3d838e081a531ca63046e16bc2d68e3d02da) (ReplayFast.packedGroup 6 0xc8c5d7424b849608dc41dce2915f51e3e020803f16b2092c57d43bb86220c7418b83bb175d1cae156860684af01d425b84b904ae0d4c1ab8e65175d1b461728bae8c0f181c2fb80828cd302ac0598aac8b0f06ec57f456184de2912148c4b700ca015427440838cd2020c1568561052223742c386d109f6141452d81e28523159404182ad0a0a0a9414846d189f6141425b8dad040915be11f8af68ac319a44634083970a15842b786d1053619a44c686690aae153c39585c9136226e42ba850f09ae020a368c5570a9e1cac2e485cb0cd21e3c2f682dd023e02fc61d456f89f614142b7853915fe06fc0f0456f853619a42b089b1136e15bc25b89b509b22e144dc850f131a020e41d8996806f00dc25d84b90106032401545618a0a13ec2b0866916ea37c44aa86d094d33a1c41b45618ac222ba4aac4b7097606ec0cf47778eee0a8c14e89e48eef225414f88488ac312dc25d866903d6068c2b08955054a159428282970e562d343bb81e492ab15840c582a5096e07ac39585050aca153c2f682dd052e2a046e4889305462db40f78ab28ac3158425b84bb0cd207ac0d1895516aa07ac33482ca8eef38745a84561972a086413d84b7097619a40f581a314fe2bbc14d82870cea382c0fb8b8515022b5c25b8a7d0e56155c2a785cb038a086413d81eb0cd2140c2b185750a1e3b6420e877708261dac2b082cb15f208f45c347778cd212dc53484290eed2bbe395827b0cd207ac6de4ad18aea2b4253fc4b70cd22bbc0f58a7f00761dda577c4b7097619a40f581a304f62b5e1658b5495a3143c4904ab589ae14e24aac8d703162552395c72b16e929fe53f89b7031625f253bcb2d1636131459b431d86360c745d84a45896e12ec6e74a3d947a21d444a8435111528f65228a3d088629e2522c43d086e292a437c309175d205e5d784bd168120565a18399159d1fae54a8a9907322a1a3f0cde715991e362bd8ad68ef32d745bd4777948a062c4cb472b9a96139453b85c5096e19a425d81c1033e0dcc4378ab50e5619a425b80470f1e205c3bc8df503161fac5af8aef075a2d6a395cd4b156a139453b837b096e19a425d81c1033e37046d1878d102a1ddc3f0818b0e562b4253bca77156b352c25b8669097607040cf84fb0a0a153c13b8ab5059a1c5c10385ed017230ea55ac4b70cd212ec0e0819f09f614141024a779a96171425b8669097607040cf854f1b1209dc53b832f1ae235b46c78ba516de126c0f78b271b662ad26b6c7771ad9363e13b85c50a9e07d40f68d8f155a36ce16980bf008a17b461d4d71896e352c6f885c50cd212ec0e0819f0a0a35c416981e094ef19a42b284b714ee25c44d6818b16aa0abc52889da9b1f2c7c24d8b7a9b1314141668d859be207826b8cb5f09362c6a6b6c7791ba63712334cb850cd11ef63de8acb829604e45654d4b83822bfa334c66916ea07041378afe9a2f38640f0406b80d6024a56bc50f10752b560dd819c8f7b1ef45664a318662275a4fec06b00d2275a334c9fd0cd213ec51882cf0a722b545a54a3193fa2b5c2ab856504ba096c08884fb096e14e419780bf037630ec27449fd9cba250c51889fd199622ba4fec8dd0a0a19a40f18af5038a383437d89fd112225e450649fd85ba0a6c27d850f13fa107429c82db16960d5435b876a99970afc16d46698cd22dd40df8afe98af155c2a785ca8cd3153c6f88668979306c4059821297031b2c5c043bb896e12e41dd830a97872ce425e8b58974f10d421c89f6972b135c5bac4fb0a712b562688ad48993164c26446b7819e1ada5a5c5570aca09745c082bf16952d76569839916e52d2e0dd86ca90df12dc25c886e841302dc1044b25845608b46a5472b81b61caa57fc32f13ad2afe2808538957718345ca4ab18b5e24b20cbc029032e0c22557c4e509ce01ca298c33d0a612a1602e805907dd14ae29585a11d7d29ce26d82f494d704841f746a7854e1a9a531c2ed088228aa17dc1b105f5057e0af89cc946b044c5924a2b81b6332a512c4730c0514c6298836e9433118447d4a1386420c2a501c2c305b527f610b85791db127362c989cc93f71784767841a93f316342fc46778b2a19da276c38314550d462a2853b0a82151c3b4434b86a213b41a549d7896e13a2118c21715ea0a7c2bc8230846b04fc11a49cd8a32377a4d5c3391cf9261e0708e1f16b925e622285131431257e2f08eb092af0b045d344d38966134a45cc8cf007622e24a8c03b1189253601d894c9293234401d88ba92430a8421e8ed890df0c9418444338a2205e4219886e923f176c43c48838536135c41d48819206119448043d987b216ba43ec5510a96315a437cd171d8921ae0988b8b10bb072c0f2485592920ac44a8485188ce23ea26ac4d509d11f063e0842912ed14fe21882a10a7d134e17685110866134a213c38305da109c1d146b58bae147419a86b50cea1c1457f827e83070bb475a818283870a8415881c2909b1114501483b887e05e42e985e690731494675480b91aa00ec45f47e593ba1f944de43498c961abc344833705da14441a4432386460c2a3fec33d08f6104a3d4c32f1c6d1e9621886e88c8f08542bf801c801718d4323800a8f0303d4078859d17ad1dce2c085ea8ecf30640ac8c988e8f1dcc0fb46e9870a118c3f646d78a52071c368cd6d040d))) (q (ReplayFast.packedGroup 6 0x2c4319804f095e2c7a027c5570ac6013c1e483c708e219fa027c04d016218cc01b81f316f6013c57684a7095a058416f8b02809f02c40548633009e2c7c24580370aae13ec2818563094e12b40b085ff0826020c16f8bd5158600dc4408233073208245714233806e08cc440839516290b7e1a3839513d101363198a8d009a2a5c16f82ff895e0bfa119c3ab006e0314119891505da238a17fc1f305cb0c846fa42df809a2a5c0f9804d152e0b7c54f83b70c662a346f58df485bf013454b8633151a029c2ab856308aa0b7c73983c685bf155c2b2855d096e153c6f582e4809b2a2401b85570ac60be416f82ff150e030c1fd8455075e0f3425284590bda2a0c1ab804c8bdb0ebc01b82df014e254c1a9804c88b30ebc22a803705be155c2b185650a9e27ec026891308b22442252c455150e18cc54680370aae13ec2818563094a12ac2ff84131536020c1cd8880894b0ebc01b82e90fd624021fdca9f0c662a341fd8a83094e37ac73842ff951218cc546811705fe0e9c1d783ad153e2a6425285ec85ff0bfc54183fb815a2a3a17fc633151a045c01b82df05f22a2405385570ac615942a7820915160314026835305fe2a7c1e689fb1c9600dc54d880107f62a641ca8a2c85ff045c724404d809a013c17f46a3806e0ba440b84c5178519fe25b84b91cc90bfe17f80e88cd33af407342ff8c6e19fc17f46338cd22f343194683829e04f45698b49161d05ae059816a8cfb315c4eb464f90d221c417e885a8c8b2c5409b8ae28c7b2f2c0a78ae08c7718ec09e813b173918ee58a8155162118ce05980af151d18b6021804116b506360c68bbe8adf00bc0188ace87d728e426c8a3687532f4c5858bc687472d342b78b86862f12ec532818485230a944cf4257822205c2102c0751c3506365e583ad160505ce1c083a282c706ec1034161963204d609a83a907562bf209acbbd075e2c0201bc037064e3772087cacd166205645464077817e39ca01bc135006e2c4c03b8e3315b900de09a82910946043c01b8ab9026a2ecc148848b096e12e45db8317165604f4196816106a60d5c437416181562dc43148160806f043c2b18503008a01dc56e803708322c4c09a8bb30522155c27d854f094617fc2f58bb701060fec0b18afb018e24941f081658c12248a0b1c291026a12bc595804500ee2b7401b8b1309462edc0878bb3027a122c062898d1c0a0fac0b0c63d02c904d60878bb300ee2b7409a80c91626058409e818c82c32ec4087856300ee2b742688afb02c6140c09a80c908322c4c00f8bb30522155c0b08b2b094e2edc1e3887682c70e9c1d6820482c30a442458163014e02bc0498a94826b01dc0708adc821f0a44087807715ba05845898e3304122ae409a8291093e39d45db8a9504ae18ac35184d102e50586148849f00ee2b742688bb70c5a04d457d81610c7619f40b9cbb715f626345d88291091612dc0b983dd0b5a16e42da8b890d062eea316c4a9052104d603b813515b9189e2ab85630c3b011c02583c88c0f011455545ed865a0fba266c0bb02e10eee0f88e1a85230eec03b8add099a2cac6ec829109362d945d842918aae153c14844cd822e39da1ddc5ad00ee2b741dd8bbb0b6a2ec41968b3c877716b425b83bb176216e43418b88877701dc56e833116790c762d78904862f01dc4f88adc852324b45b285ca849710ec21e8a0084930f1c1e6832d061108260228036840b2ebc0f9c4b70972284a0c6c9f116550586062898d01d104d607e84d115f5024653284fb0a0a12dc25d819f0d96024415f8208821f12b459540918aae15940b881111cc501de03b8b89045a2cfc6f88b7480ef043c3138b73031a2cac0b080b3012201dc2a78b7503822bfc19781f304ee17b415385eb001e00441668135081609220f9c4fb0a0a12dc0e08aff065e0a441378da30ac21c5c393871516b2062c3884091817a02e454a8ab900ea02420c6c0bf05a22e84740855709f6129c3958bb682c301dc0a58e75152901de08786271626058454a813f16e602c403b4161962608140c68e19167e07cc0b081af16e507ce25b84b90622013c125821117760eec18b81f3175e18dc184862d06a60d945b88ab8849702f401a8bb1063a05cc18a8bbb02262ebc0e08db0840b01043c78a4516b10636102822f031905865b9802f1656040c0598adf02c108161698b96821f18cc087824b1489043e0878afb01860814319832d06422ec42668bae840b2d640878afb01f6265c01780410c6607cc30e85570aca157425b854f0c0e2ec46fa82e5175e08145d1460796b2043c57d80fb132e00bc020863303e618740908607074e26345db84a307dd181e06180fb01d6081611f8ba1040a2dca0f9cafb096e12e4188817304222eec18b8baf06160e9c0f942118382171457f41738622155c2b2855d096e153c5d883151bea1b42087cb73021e2e840b98205816608120b9cb59035205cc3278210840b0b445954173822605cc5ac81eb16e607bc55c80f1003e02e404e410f96b226c45ac8b73035213ec28282ad040a193c2ab8601010617dc5db810f157202b4108417396b205cc41d4249976e2e842ab84fb0c0d05ce4cb8172831b386459f417384922e8411b86451c322cfc0b9818d136307b45b9499783522dca41dc2370c6620ea4c6c3a7096e12e41d583af1762) (q (ReplayFast.packedGroup 6 0x266a323c215131107f60fe83610a1918ae1c3846b0f0e106a30dc4af02de05b41bc878e8c2f0dec1bc867d05b513ce0d88506898307141598282854f0a9c77941bd855e005204dc09b1c7906560e3827c814706f40f440a18222065403980a1014511fe05e8e9287bb00b40588dfa82ef00fc00283150c35025e08083dd08fe05da005c4c108b63b92004c1a9001618ac04b8007001219a2278c5b70eb1107e1598b4e87ff1644260861708b6175c20f838307fe13c427985f90c8e1c02260c60b09811c1e1b28e6e89831cd43c484c108b61c1c117893a8e6b1834260860b127d130626087128d17182c52345ed80a6018a260c48b0bd908be28b89f8844f12cc11782271bc6130226fc1b71d71064e0c984df1ca11a1e2cc8dae8ba701f4096453f8b3220e2216c50f0ba615ea1a7c2151521060e0c1874486970ad429f41838e6a0d3c288818310321f3c360868b005a00cc3ec843f06950d762ce8eae869f1cd4343842d0a221f3c360868b069e00b4019834b083a10fc3e487cd07c216743d8846b06ba367a216c5750a221f3c36086990f6a1cea1a7c02d00660cdc216834e8f6b00cc017843f02e51a1e3a78183897a1ed425e81830d0e1fca0c1c807005a00c40c187d88ba7174c3e7c031006615d426044238846092c53047c78202041c640401380262aba265c0130995090600982408de3004c378421d802608723e0c0131d1d1ede0098eea8f53004c3eb477580261dd23cfc0130fdd0bc600982f083af004c0eb478f802637123c3c0131b7118fe009863e8ef3004c6d5438980260e22367c0130d9d09c600982708de7004c379438f80260e3a376c0130dd91d860098db08057004c0154073802601ca3a8c55b0b9514fe0c5853e8e5707940e681cb02591c5642a82b5056626122bdc5750f3d14fe4e68de107e50076259857d042a0072276c0ff01cd1096093853e863f175418f43d18bb213b21a4c3d11929005610b801483ab107c1a4408981120752125c425049515c62b88aa2884f15ec21341838a22060a33bc2af0ced1b2e2bf86ca8e2302e472146d18b462892298c47b0a61021601f80848d9b046408d85ce84070afc0c88202873b0a94746428f8af60e72045c08b051d1b2e10b87ce8d7f15cc66b40018202000235ec4431441184e0d88612863b0c74496464b80261b343b544398a9615441e443d98096011c1c3859d07910f5e3258d7d02f1075600981d51cd90f466d684db0d190ee61dc8a6c848f091c1ec892d07a2245a123c90512020f5c485411391a6232421c88da81a7044c069824701e203d41e08bd68d47137c3c3467d8026368a318c0130f51181e263863106b1097600985590b8e0f0c0e08a4284b30964578825c8aab11a4488453d805e00b45f244cf83e207bc6aa43a598e631bc0f68c76873f0e7c53c843b11290e7e21c8445111505de08080e880cb0e9429e839e80c707a40f2806182ee061202fc013008e155202ac1f70f8e0e4201acc6303ea348200ac579053e2762009c4cf00aa00d410f85250ec2017c009801500c6019435f84e90b4228745178363060e0cec1be4035806a01822ffc14b026e301a2f6c3f9089517362928538806b00d426787508b0310ac3f8455d85da28aa267c2ab1d4112f62c08b1c894b036c70040358c1200d42f280550fb510a62918a72806b10a401a40398aee119c3e040358c121edc25280350072018c03284e90d7912962898577006a00e4291880903d2220c29c445985662bd2214c5e500a90fee21485770a2625dc32542ef857e0bba1dbc2191db10ebe01f896a874712cc408436d9942308409f8cf686d3144c4c8435799463b1c67c406180ca018c030805f0ea90d1e5f78c9b0272322a18bc10919750bbe13782da841b0124022850b09fe0832100c73f08d21ce2042c03d18aa02e401e8c55008233945da8b09160e0804042836d0dfd028603883010339021605080230042021404384cf1d760c22100c03d18aa01046728bb516122c1c0fd820106d2027a0f9cab110d9029e2ca8a52809f14446dd404d809e0bfc0268b03009e02462a78090809f18cc0268aed009e153c56d408f88260d52027c633009a2bb42818563094e12b420983551605013602685030ac6153c027808f094e2b6c2568413179a0d5416f40918bd63952047c04f014e39cc027808f0a0a0c5c0f0408f85fe2e14177804f009a077c04781ab16fe02b45e68ac2811f0b940f9854f0aae140c2b28e53012237ac532825f0cfa0b3c2e5808e85ff2e1422942ef9bb2155c027804d05de129c2b184af05fe05841e48035094e12bc08e850505a60b440f08233037a1f2c3ba42ef814e3a0216fcb7f015a2b0a119c55709f617fc041803705d227cc2fb8ae717a1023e11982df068e0e8a027c04d0c66023c0278aa7015a2c7a104c3630cfd023e026801f00a5013e01a84bb0972181a026c04d0162013c10482e503e62ddc57980b116f60eb43198b1f014e217c05880a9155a029c01b82e915a61de4434813f011e2c3c177835312a50d1e01b82e9047a2d6c5b48bc3075a16ec52b42e58aae158c17283c885bf2e3411e8b5e846700dc2a785570b9a12dc1a3881505be2d9c1198bd2868f12dc4c989950d462baa16fc03707320f64564899c846712f44d74209809e029c739804d016218cc58f404f809a) (ReplayFast.packedGroup 6 0x1e2403283e707ca0a6c26b855d0016182c4f685d10ce21eac1bb87ad12b21e344b647ad8aee0acc1a887ad140a213451147ad8a1e00523d5c4e709ae004c3e1878d0f5919c6429878d110917464dd878d13a9002e19484bd08a62d9400584f68abb1e2429481c70e2e219c00944f7911228245318a70801712f400544d393ce15745134433838a0acc2eb8433045e1c0433886de8867283c2698a7a84ff11543d585d080170f3c22984d7086639641948b6504fe002c4ad855d12e5002e1f383cf08a6135c21982b309ee0ddc6c680130fea002c3dd427f90ae223c41f82b304fd10ce4de87e513ba363421989c4883f361c20f474384322ba2384c60b0e8513de46d86df1c1a23f449d870909ed019615289d3097a28f45b283e707ca0a6c3c4884108a621244a3806513961f8c4fb80130a2625e41bb88670dde285c48f896480cb0f3c3df806490932afc29c8e770a4e195c6ea806906ae078c0c2869b80421a6a3dfc78909ae17143df886710b2036c4248cb690cf14a473b82ef0e6121664ae878d12e9212642482ad03e2373462747bf89ce135c0098e150f1a1efa032c9bf12f2036c37a869500ca0bb44ef4849802a143c49b4841897a28f443a884910b21e2444984b50aee175428985e70dde224429c868d0a4e210443c88669123135c3c6889093a712f44a147e593a6116c3f289d2935b0acc00a47b786861eda323c833106e208404a881e862f040c18b4555842e191a233c4670aa921de05d89ac80fb035403e44cd822e1332303c10310ed0d761f0835c8a33146430349d985120b6a4c6cae5131a2cca4e6c82b106e116c41649b9827a04e454d49b7837e05f24cbcccd1a3204fc61e49838a963b8238fc5e3157911b65ee81591889105e236871f082d11064cb88ed0882243238ac7151306278c15789b693071c544be45c1930617024cfca29133e119c2328a1a933f287c2348a4c82d319040b4498d829e04dc58b4155937226340aa8ca3027632420aac1550292320a4c6c9b9131a05344cf49b99372326c0aa8cc09373263469a81371a211fbe4dc87ef19f6050c65247ef8fde053c64949b99a3a335409b8d46936b040c65e463f8c7e2cda2e0cbf302a633321abc3570b8226d46018159190526d60a3814317c926c66278be1027e317a4d7c021012526b67038bc0933b03245a948838636184a302c1fd0dfd180e30186050ab62c82054c8830151265e222844311c10a2e4cb8139026e2fb2112c2a504490886110802a80fb01f4145812c931b056c0aa814319e124564198827103e00ec41047a19c1e0b2448a45ff8bfe1e8218fc577063d1a0e58f868316fd17062e08357027a054c5f148838166220a4a7c13f0286050461b4195832a32540f1437f929e11141bf894e912b26444c68d348efb0b2444a44cf9056209c41183fb10690e966f881e286af1df41ab41bd903a208440f81bd106907d626783a503ea35620aac14f02aa04f4645499b871a35924c9c0ff133926464c88993186e04e4688415d829205746014991827605544c8494f91da10c44724423929e108c0a9814f17d517fe4cd85ff02722faa4b5c96b189d108e617814b196d07d60fa8d508497092c2118445086227fa4cfc14119f1267611e80088efb1704648813917ed1b860908278868f1b841a3877d1dae320a4cdc5ff190d265e604814b191126560388bac8f7b1ef45468acb150e04dc545499382a604f4605499182a230424c6cc23028a33e24c4cbff029632024c2cb311646052458644cf899e0e924c1c14b029e30f24a7cd2d129e325a308c06912a503f64c180fd0c222f940ae8ca29307260c0a8814d02aa2fda4c1ce9f029e054c5f7461182b6184461140fd9836184464d40fb81fa03ea4bbc1d90a1925ae0a5814f17c1253e0ac8c16928f12cc25a8a7c922b14cc0e749118086010401e8c6c81f703ec63d80ff193100c60178031005a2f9a44ac5a504b1222e01f888a81fb040c07e488b808200f462943f5807e00f4628431790220c5a07dc105020603ec66e40a987ea318c0548c1681fb042407e8c7c87eb02bc0558bde86630cc41fa47eb8fd617e2440c10311011d8e0e98763040d220e05680b117b9220608380fb19bd21de07e810b18fd21c60f681f1188d21be2ef85e109052156610814519ed1b861a381510dc11df60a0814517c90d1e3be8346801307bc004483b94ca0b721d8c38507621ba240cc4751c69007600e8700902f15fc5944815823a02fc3184811820e042c0868c9886d702dc718836b1d21202608f83ee900f35346b1822d198d1fce6468cf3029630323f8ca6911b91fbe09e813719a91fae2c8858d0b1e266a3edc13f0272327236ec82d1dba234a22bc4570dba24c23ecc7d918862fe40a18c128fb31f6468e815919251f6609f814719a91f5e02481bb00e5029e10a80a68c270424309417387023acc0b946dd8dba24723e7c55511e9109e17686af0d5a1a2434a8b3502ae109a22bc7cf124e115c48d47cf88be116c48847cd8b3a3b8c2e347c98f92276c4d682af12e11f263e4894f056a260a3e4c2b30562251a3dac2b3055e231a3c3c12713551ad623086b48eb306bc3e244f788c208ba25fc4a90cad09fe2be82170a2205e417686b9097e366427b827e8e77354c24d8d228e6b0cb403946698a3a17e41f9822f0b22))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0d38df112ba11fa4d2c9a5090a04c415581dd136a263671189ad089e092c010801f131a191412049b5890a26b44d7c01f01c1269632e8131134a11262248154934b0b7424289a5003e26b61bb809281eb06ac32240f381e603d401280d11b2925ce72a844d03ea1efa4aecae5162e05045cf485991de23ac464809511651f363df87c3056a0acc458425d8b3a0f1444083c700961f3412e410b90b2040c0858cd290b335140838ca68297052c69547c9859a03f2004c0a9085e002421147af865a0fda38ac97b10b224b2345c7150f9100263d58009047e1a2a38ac7150c1a183c3d746bf935e06720adc4d11c3e2d94071806f0dc9052635f895d0292056c64449718b6a25c23b0c3b50ec2173a1b6c97306d9157e2a8855f0ab2158c06549a38a72149c1be49a18b3a0f0c1e4497f80d20df203ac075028525f64d0819a92f725fc4be897a92ff1834307897e92fb182c4be419582ea06544d0c6a3034505ee09c8c4082eb05ec0ba48078f92201a032c1b100c9264e5728b91045a2d1a1ddc3bb021226d21ddcd31020a328a0a7c153029e2f6a1c4c3c71102159c1c44079815a343203ac6711d3226c40d88079077601d4608499199c22ffc09c8cd88dcb0e1c1e283c70b4e1b924c7c5e303b63a32352cd07027230b20edcdf103b5181e30386a4829732d40a58c2c9023140c43c479b90221e6a4acc1dd0a1922566608b251ac122062a58551078d1f1e61b89591a211afe6b08cbd02823432297c09300460c22056ccd918be34240568d02828714bc35f814702862fb235fcc0902b232221cfc313062a35ca004c6bf0f8e1eac35a80090d15057644a899102ba0e7a43acc691a4e338469880ad1a591a964408875020231ea2ddc5bb0d4925ce4b98bf50272323a4b9c14b026e303a408c81117d204e46424811829604dc6024317862e20444b949899a0204e4613496b9a6625ac687497580520094184806f01bd25ce6978105021232820d9c22d18d506b60d681b31a9d25c60d986a492cb2594699496d87ce0f94039496b827230d227ec10b09f9059e0b3829692cb32fc0a58c3492c7010c01e8c7492bb358468581431971256e745879292b304fc6604947996630ac09f8d04923f04fc66847ed946600ec4d14767892a1264610815919411afe6688d4102963102349c2a5073a2f140c2413d8d261afc0a9813d180d1afe6848139185d1a4e6768d2d028e305a2a3ce970a8e054c09e8c088a8f151c677465f8cbe32f4698814b1865197e3b3814f02a62fb22a3c1471831138627087da8a8b0d5c144842e8a770a9416c434381b60d0a296c6bf0d2513de50f803b131d0a1614e82170afe0a12202c53b080913862fb84f6860312a4719842e85eb14b418084e105e9150629481c70cbe2b1c5e68dc703c510162a285410a8e0a1420244c18566130237cc6a300e51ba615084450dbd057e21886e90316057a2c4c29d083d0ec637c8e00870b0e142c4846305fa1fb41d886af1c1616d437548938a4e2e141558539034e37a43fa42858bb60a1226ec5a909ba0c84727441588a61052145c28b112524062e08d3c911f182444746df86a22132322c6451661107e159841f0dbd1fce08d8df6898313041f947db8fe61f6c60e813717e122e669f8ccf029630fa449cc99183204fc67744c19b0e1302056c0ad132522462a885590b91223e159896e9113106443cc5e109fe3a4a43ac607110232823dfc7bf115521ce0e38dd680f301e41dd487189b62b52433cdc703d121962cf85cb0aa6097a195c32b0fad1c4638880231c8d13b611d84ec90b325c4304896e90af33a42e7439f9836051c67841e5873e282a059c59f1991028e0598d2b18ce34bc66f89931a4901860f481e501460182429c60b106d212640e8837056a207a12cc59f04b1211e6188bfd047a309a059c847016602ac63848479a5602b46334841920222e448b483f84de173a41ec1d10576384a2b4c5830ad11f96136826b00e5124e3dd893e891f126c5e5448d919a235417688c8839312343f2848f09263502015c1c900551f8e06487f8891b12343f147f58bc237923f2cd770936351a3f1c4950932350a3efc60d10651f0e4a088dd118e00ec48747bf913e225c01d88988f77236c04a88c48f5f25fc3d789e48f5b14e41bb87d68f57262467046b592d631a2345cc291962052c6934169979202cc0b44671998e345409f8c388ba30b0416d44f789ee3294612813f19f506be0d981af035235222aec55d03da07c462c455d98b607bc67f451590e232bc0f78c4a89ef13dc649813917f113de0a581371825134e269860d0c1e292a269c68b1491133e29489a10a7102be0578d2d0162308a057c0b3015e30ba219c2670ced0e8623c8e7e86870e0c1d0427f8c161d52139c34300a6190a005c59d07ca0a6c25e800b08fa14943c986c71db611541678b6514ba11246ea8357099d081646688e1113e0056289801480170a94005406583e20812005c06516ca0a6c00589050c161e2425e845307ce28ec4fa89c910e61f7c52082730866004c288855d06ee258c50a82b3038a1ad2005c4bd08a601945b2829b00161a3413f860b13da10cc130883d135a211a219c3e707ca212213fc5390a4e145475183290f12114c13f85d109ee396419488db0866134a2e8c68d1159134e26988648017) (ReplayFast.packedGroup 6 0x384c188832d06420c9c26e81b912220b640ef82ab16d61c5407380e901f600d424d80dc81f7157428a81ed03e204dc63040e98e7603a46ab849b1a5103a62ae851503de04dc63240e7925a039c07485b51aae34dc0d68cc50206380a074cd5b1a76042c0d78e0281331dac0aa81dd085a026203cc031059a002413581e480eb39d400440519c2e2e2a004c0311bb200c403c821f1c2e3a04003847900ea03a4740821f08f611e4205869b146a254c0288e0f1b9e0c743b3800880f300c40ca80311bb201e401880070bc20d5c3de85ff068e10242038ac5059a0aac38a87db03da1a2c3cd8245049a15a203cc031032a01e2073c92d0d3a223c4984079800e102c01885e10ef6108c028842f0e260d9c38a868b03e209ac13686cf00f2262c35a8113056628f203cc52706ee14e43fc80190c61014616887c88063001c02880790061022e18c831518f101e623d80e6809b05ec6a0403180a2149429c805105b617ec1618525043e00c4003847b08f20cbc02684091baa01e2026c32f1baa013203cc5e110060fb403c866f1c420cbc18389d70a1a09f426a407981521ef42ff828b0a1a06c418b836d0b7224b424d853d07fa00f403c81ef0f3606ec13e40798c460f544b3404d86ae0efc0714031800e014423d80e705ba1a6c003840b0822009c028847b08f2178410f852505b603dc161898b055614e4018897d065e01e42e9895903b6222c18380fb003200dc341804d15fe15bc1f681a50f8a019e1898319177900c602882db000e11ec161898b0a4a14e470f847908f602a4292840b08221784211865f0362009c197830702b20efc1be83311ba60bcc018839f0ece396a028c051000e022c0338deb14ca1f4c0ec81e580a6008403f8e2483b30aac0d9c1dd08a602663b587f51cc1019e04c806681af16e408682fa80cf014453280d71dda2b64367808b00ce001c2f080bf0dfe2b6443387151c72134c06d81b30eee0a74151860d13c106ce4a38cad03de312206bc08b00a2299400386cf08a6035c0ec87f501cf0efc73b40d78c86078c280838f0183016473b408b80a21c2c0288a65011607a46da872a8117014405f8deb000e1044207840b00ce0df415582cf1bd629942f086cf158a372429389770ff214e472a858309d2035c65485a903ea25ec403405184a6001c0fe840b03f2149c03380fd08460cf42f082ab1cf20d8c05482db0a72095c32f81b10426194431a8df901fa11540458ac50062030406782cb00a208dc13485b101ce06cc21d860f0c1a28420d9c69d03ca18242c4896e81cf039c3d540318ff225dc067803101f606ca0acc9010b82327c0ac8c1e84af14141d242539cea07f603381fd000e07e423b83ed01d107f600381f90bc2149c1bb8e931126158c12b41f980ce001c0fc840b03fa104473c80a90846197c0d882db0bc2026410986511bf2094c3468529057e2b1443f84b70e61094e32f82cb046e094c496826909a610dc1dd425397522aec128c60f128507f673a81f985b60b740038067089e0d5c24085e9077e1ebc1df85ff051606c41ab84090f7a121c1c385e1062e0db42dc892d093607e411b82bf0b56094c224880312be0f241fa86670cd602a41fe825105c218a4717879b09d633d20fcc5ff0f7a0b2c0f5852903fa143405481f905f61e6c11e875b07820f6a240c45306ad113e16e8007090e0e1c155825688930a2c18b836d0b7209a2216c0bd10f10d9e29488730eb9095e05e84530ed622220d9c7c5008600f44b181b3189903767698cb480cf387c03340c9927e182c4a0406780ce026406440cd8d4a028a064c00701c2038c22980cd08320cf41df406b8e8a10b43a74067800e133416e81dd03be0b6c03580c9059613440338b8109ba0372035c5e1057e1a3429486d712aa1a0403580dd8fea3752033c4d10bc20b2c0338b811bc90326034806d1bf901e606485d280cf121c2af84d1059616ac0338b650791019e16584d112ea01e406e806f00ce14ba05ac0b511b1091e4b5813b90aa054409d8c0e81d3091c1b64075932a1b82003c0e9000e01d40cac0bf1d0103a66ec8006815b1494293848480f30b2c0ce85ab04bd01d6098807908960d5a003c07902620264227800700ea02fc1ab407581d2001e03c80990496113c0038131015a0d5c6f585250a7239c403a40ad80f20264125844f000e04c4268885f0a8e04f40d882db058617f405785d10a720654109887f0c9a0d4c1b3862910ea02b409c8b7117c103a603380e2800f01e404c8131090a001c227824b06ae37ac1bb89a306ce01d635982cf00e90266155883b00c5001e242837700f21214241819b055613441d383530262217c227824b0a8e04f40578991036203fc10986510c9a0d9c31a862901d2001c062809918bd066e4f882dc816b049c49140798cba264c4ae813100f2077405a82d3059a39ac4c68480816b01e44ae80b514ca02ec1678257179a383c3d0877d034225ca05ac99312ba177c09882db0bfa113c07a847e80f301e405a814981763a0205ac9930262112203cc99312ba0b7416a8a6501760b041618257016a113c12580930042066c0c28131029222540988079028208a46554993817a26bc049495d8cba269405d8e81099a37ac532848512ba077c2938539089e092c4eb89931d2525764d284cd090a04c42938539089e)) (q (ReplayFast.packedGroup 6 0x4425b80750302054a03ac0970182017c008863f166e01d40f940978182017c0088d4b1ba206044968e5b011f03045e585b9171d019e00881370096011c06080370a9e189c0418067026a0ea4047843f05da17ac406408f8032005c00887a90fba13643ea40838c4e004409b804b0092011c06084b717b22d8c5df818d029d019e0258047002204dc31381350752012425b87b90f66019c1e98b6680bf03046e8805f0106128c28185630182023a041c4fb00be0dcc29c8037018219fc5df831300862cc4008803304222bfc5bf8b8f034a04247014067802212dc4f7405f818212c410480370aae13ec25b806706e6017c2398ceb06aa2efc5e5808309a2063404b864f10f60bb4427409781822e74598814702a2267454d4083818200dc25b811302a9019e06084b10412019c245855709f6017c2398ceb0ff6180452e80831bb213441aa8bcb162a2e3c581818d018a16e404b4083818212c41048037096e0d545df8bcb15c61914041415595c6020e1cc864e80bf0304258805f09a20b941b984891c3e1daa02fc0c10962122c1bd83730106082403380c1002200dc01984fb0a722bfc2c381a5037e18b40aa848906aa0e9c5988bcb15c618cc02f415581821dac5c5815482f7189c00881370096011c25b871d0e521c9439384d90751058600889fc82ab14140f140c181820bfa064c5b5133d030624f801109f614141bc853913ae06fc0f185570ac615942a78e7513f6055202fc3990c410046008805f095e030406440118192189c025804700be004438e8161094e032402c805702e2017a064c05f182a315c02f80bf01920cb433e40c980be047405f86310e4102660bd803680bf13ec29c80991c5a017a04cc05f065a026400585570a9e032453585c88193017c0058099065a06241f78115150a366c2e28773035a158c43f81ab05b62d2c3b587fd0c9639d406482ca835b06245bf805f00162cc427d8539006e12dc25c8323177e0c4c02186330b5a00cc2e28b8f02121fdc11b895516c629b411e8b028133155c2a781ad0132017c0c48773035a38cc3b5848b096e12e400583230b8a0d5401b803316622e3c5df8b7f00860c4c30941ad80be122c0c484b70972002c1918011006e00cc28185630ee6128c2098b750b8a0d545988b8f177e2dfc1dd863300860c4c279400b87c2002a0c4c4bd00be12a4229405f98ae376402f407597b2125c5e9405f80ea017c0c0c181165e125459841818932123a02fc4bd00be114a03ac08300be004401b8033096e21b44428723110e01d417586330ac209bc2838e19108606240c08b3882f70e541cd8ae0829b37440d5405f8aae153c02f85ca826b00dc3d387cb05da1f9a02fc2770022155c25b854f0b8e1dbc26b81c106e60dec3ba867f00be1c9c313871d0e361c642c9813505fa0cd428c406780ce00da041ce271c5501d601b82e90fc10046008808300ee020c5b28074828f18ec4c24113973a2cc40a68ae28193155c2a7867d0eba37c42e440999bb21722041c5570a9e172c6ec8075017e00442ab854f1d02172a03ac083013239d400884bd00e9020e17f8011802212bc04180111c6605ec25481128023020c2ab854f0b8e172c3b781c102320dec00880de810705ec0648099095e05ec06480990a06158c0a384130aae13ec2a78adb0daa172c1aa808317aa0b442fb8baa819312a4256817b0192051c2ab854f0b8e172c3b781c106e60dec733867f00be05842a785570b960b3433e82330f9505ee0bd8b65035a05ec0dc81b30a06158c0a3841307d2155c2a780bd072606bc33e85c8835f04c427d8503035d06e6257817a836719142818563028e104c3b98354835f0a944c741ad895205ea0cac63d165d05ee73a85570a0a153c2e385cb02f60b4c6c2417b8a9e155c2b28563028e27ec0ca8155970a11420a3c4a702f6051c24e81550225051e2ab854f0b9606b408c8771028d06b60bd84a7093e02620bdc4a31cea051e28281470aca0a5c2a785570b960b3414c4147893e05ec0a384a7094606563b9876b0aae153c2e385cb065e070405e8e2306aa3704322417b9cea051e253817b022612743de854f0aae37642e5411382262a345988147161905ee253875f02ab02642ab854f1c661dec2e54153925a16bc1f5410f8032043a04ac8fb012a22d20a7c4c50fd104de02e805b13ad044e4dc8b1502a62a2a087c05901bd042e249894281d321bc07440959196025447f40cd8146211c0668989027207bc62e41038a0214243f140f5827230a203fcc41123e346a03dc5e11b6d01d63b580f4800f001c03d8b6100ea01ec003810300f101ee03d870b000e14ec144807f057a17bc03c4103857a0a4a07dcdaf057a156c52840e98906379424340e781ce162c2c8894081cf230c2c288c681bb149c1af850c81932a4c5468b2302ae2b3204ccaa1021d01fe20582a71c8101ee03a885d000d01e671c80c90c1a094203ac2a5000d00c60f886b5029e11b2007c021002e007c0e682408013149423f4007801200c40a48dd90062003c0038075001211ec03c8dd480eb00c40078075000e178403d82d902aa0b2c20481c71a2e2b1203dc009055601d40038099081206ca03cc06f00e209e2007c21f001d00d645688af0c1222aa007c031001201d403c826d04d602f40298021002e01fc03d800f0c62) (q (ReplayFast.packedGroup 6 0x14fc045c0990112127c03a8a2f083a022c19d81528133022424f8075145e177c20e894b01160dec19d85250f2e0f2c10f81fd055a04c406b856d018e048408480990672238c46788a10542049c202884c824323d447288d111460a8436f409981ae15b408483390f4a118c3578151029e2a7404c868f0a42365c09d410991be232c44e85131009035e46188d911f6248c48b82a1024e08642318a6e818f031c6d081348117127c73f80748113127c03a837106ea11443c18e3508fa28bc4a582bd140e009c185853080eb01d441a80d70112022c03a849f08a224fc1bd837902120dec1c3849f118a124c0ad826702420592076c1b90595035e06b8089011601d424f848b06e60dec1bc87e5121a246447e893f07a611a407641838a6e082206bc0890116175c03a849f083a0dcc48688c5123223f449f838108d20f4c5e7852d0949022604480d700ea06b449241098212063401341658836132c3788811059a0a2a045c0751285009e013802880eb01d4304808b02ca114406b883282cb022c1b9837906f6127c228838701ae01d40b280290dca106c08484d10a1613fc1b0881109c23a8c02f82cb040e0b8c0dd887d1b860c14274416580ea022c22880d70bc21034090860906e606e40c141219cea017a03ac08b08a2035c1c3837b093e01d4014841b0212204402f87c280eb022c228837306f2127c73a840d00be009c03a8109870e0dcc1bc85ab1b3e0f1c18480ef032501d62f081b905960b6c16c89b300ea0f1444083050611035e1b9837906f619f472f862b06ba0c2412880268117022c0c480d708a2022c1b9837906f6127c3f28109199605940908609030723ac47d890b11b222ac2bb82b30dd105961bc837b0fca332c1b9812504a2182447d891711b222ac15084c08243075c6ff4109883a250472e88dd05420482076cd671a8604240b48d5c81af035c228808b093e03b430489171216230c0b288d9012226a20b2c2a50de103b620e8e750c120494475890b1186144c2bb81c300be236206bc08b083a2504151812081530594493408b86f20dec045867d0b9d022e044841d106e136c26b837306f20dec33e806705ba0ab414d827904f90226228837306f20dec04482710b9e136c18685ad06f20dec13885cf09b6060c00980f9003614dc0fe83c30106167c42b8237093e019c15c8213015203b420d82731b8e219448884d1051617fc1b6879b01ae1fdc0f7808a81db387c11380ed04ad0a261a48e3c8113114400d837306f20dec24f867d0f1e019c72f85cf07860c3429b82f7042607f4044850b00be0b2c71e834903c509f642d884b0f1a218213cc27910f6213c3c6886884f30fcc38287011c161854375857b1119022620d824505ce03dc04481030245095e12f81230fad094e05c895284a3276416e424d896a07143a3407b824e236a008c01100f5003e008800e848b00445dc400980220022074c01101d1040e008810281bb004406e424180221952119c011067d089e00887f8844b004438f421380221812108c0110ec50826008847e81a7004406941fd80223a4a0fcc01112bd07ce008878083cb004420140cb8022032a0eec0110ce5076e0088ede83b3004427741b980222b120dac01107e106ce0088bfa835f0044286419383261dd20d6c3f908a1069630488d8832b1824475418d85721f9416d418982aa20da0c0c949124505ee133834e82ef232c15088f3119622d427a889c82cf085445a4161854a1a4c13a82dc82ab1824419414d829a20da0a9c9251276246447e8385127d053e0a7889c8053008c01483410dd9054646488e51166226c10c82af156d053e45588a911460e14450401d870200720a6c82908ca20aa0a3c669045e218a0a0c3d31c0203641b641378aee1ba209ac36d0b720a2a090c90f1236250c47780db07622a9208dc91908ca2492089c7eb045e147c45440c9873a0a940e5816705b903061508368814305d40ce409999b6300409c8ce2812f250413388c68123236415888c2811f1edc20d40838aa61d4203ac0d50449019e30d8616807b02dc01e405f854a2172020c57d044d00f602480a0806f04040bb40338a22109a008c0110066017402c803d07ee00da01ec075006f019c019c0c1006600f4048403396ea00f404b8b75018200f402f81610066217c5714033818200cc54d8011006e2f2c18c810715fe161c5bf81a50162010201ec0c11ba2030401e805f0a06158c1aa84a7082500f6060803d17b201d40608bcb00be00442ab85030ac6129c1b9879308262f5473380c8807b00f403ac4af00bd00f6008805f0182155c2818563094e0dcc40a879308262f54733808f133d00ce01b80c11796017c43b870b15c62c541cc80330282209a019c0c1179a2b0c01e8bcb00be21dc5718107006e0c640198b9d03be2dfc16f87591689017e0608011096e017c03a8049009604dc0418b3114ee1ffc5c28813087a1c9a041c075021e01d402c805d00be030400883f7010605ec04c8195092e1f4204bc01114ea025a03ac11300ea017c060801107da27ac32b8d8d029901060608b6300822dfc01b80330f89044e0608b310c6601d402f801107da27ac53a83a70e6a00dc060809717b20c6c01984b7097603e408d8121022a2b8c5c78b03018606d41d78237047a067c5b14097802228c203ac0c100be) (ReplayFast.packedGroup 6 0xe44138381018e20d42bb821f103e165c0de8833122a36bc15e83cb0b42206422a846f106220941d9882a837b087c40f8525018e20d42ea878b1b52369c4128821103a20bc1308823066a148410c81c51b0503562928827018e20d421a821f01aa36a46d3882f0a1e06f206ac0c7106a183c4194017802e03520a5c0170295063600b818c835f005c0d74189802e0622015c0170055009e00b802680eb005c03a4089802e022209dc017027500a600b8028811f005c04741a7802e20520afc01712d9056600b8388825f005c37c412d802e1f92033c01700cd049e00b861a821f005c3184013802e004a06fc0170de101ce00b821c80bb005c3e0405b802e1dd202cc01705e1015e00b878e8097005c3bc4049802e1bca022c01700e5006633e8017802e073c257812f034e073c245812700b2015c02d805d02be1d5200bc0490726005c00c804b008a011e293833d06dd006600b870d00ae012c0238e230032037c1e2810f097e13e206fc0191c4604b410687390e7e081c00b870d009610a43a582fd021e22e200cc12d0402073c025835d025d005e024840b039e0dcc235812f002e1c3402b8093009610a400c80590e721cfc3a582fd01be05620e7c12d0e120832096c12700b2015c02d805d0ea90126093805900ae016c02e8755009204b40afc20d00961cbc01c86090e9a10a40b0874b06e61cfc39c834b03ee1cb2096c20d024e016402b805b00ba09fa024c12f0092011c05940498092049c106805900ae016c02e812d05361d543a58733025e163417781a70e5a002c20f860b04020dcc01c412f824e083402c805700b601741038754825b1c3402c801901be388c1a34127825a049c10880070e1904b610f8127041a1c343ce82ad025a1a1c39680390e5e1ccc0e2821915a21d22093c2110a560834386804b0032005c237847308ea04bc0af874b0e7e1ce4399874105fa10c4093849f1a31057e108846f08ea11cc295820d039e076c386872f0e961cfc39c872d02be1d02108c3cb0e1a08441b98797055a39fc10687390e9a1ccc096856d0e5a1ba439b42119cfe083401c860f0e9908361068752840b1834102420d802e016c15585ec840f18243a641f7838e14a438b41db858e076a0e7c5a5058a073a0edc20d03b5073e10d82628093012c02485231cf504b610f85250a56011402d82c3039d035606a8221025907be49b89330c1224d20b4c57f1d95052e250814a810f134421c4055810e084404f404f9b4e001c4a54039807224c4292882d043e14e445e86e711a6013c10c86c70eda0ab445280550cea0a74143405589ae382c0fb892b09b60c72027c0391262152c58e892f0b4224ac292853909ae087c45e882d11a60a84027816900aa2292027c82d007224c42a58b1d125e234c1508599125a15b42d0892b0a4a14e426b821f117a07bc36e89c3114900e618e8207123a20b425e824b125e013c47b89290a1e0a8c01c8904809f149c29c88e71252135c19b8579009e2412103c4bd125e20b41518207039620b41528e5d073a1e2445e8349125605a4452818b120a082e4c380db1959081e25e892f105a234c3c48169114a116470686fb12f2239a102c4bd063907be48e894b101e11544898a9d11cd07860678a5883bb27ac0058d9a83af002c40441c380160fda0ddc32f0fad003e029800f1ba906be0b7816d00e506b621f8aa482c30f842ce81610d42154430e85cf06f20dec33e41779b8e38f20b0c1af035a05dc30d8160835b0f841b9817709ca139c26d833b0036186c1bd85370eea019c33e81ad01de0b2c0fe82131c7a0d243ae41af89ca05dc26d83e106ba11ac1b98309071a186c04441ad9342048c337830882ef135c1f0817707b2115439b873d0e820f5c3a441a784de011c0248864834323ec01d88f0832724e401d8908831b02242584189894212740144177808e1b6a0b4c5290bc214e40dc8121067a0afc6f940ab81560d6a0b2c83d06c20772052c4bd000e255a043ca4f010e02920adc5d9018e12f4410870d122a209c4198823106e15cc10b83830b0a056c41884b50c4a1ae4361882e82b705b40c940c794be031a0a9c00b05a905460f4865303f900ae0e6802a8297127404441418aa6096a09bc20b026e1f3a09dc4a9011104de105846708ca23ca090c1b906c21e62084c1c5076d040e27b89c081ef25144a68968819b0ae416b4087810e06ba063c4bd043e2452051c8c9116600ec475408981120aac16e81a700c229540c2802100a502661548bc503962d840f0818500d221aa045c4bd11b102260148075093e022473f87930b4a2452044c49f079601d2014c08b0112127c03a8a2f0bbe10744a588030132255c051833300520c3c07b837b0a4a1e5c0fe82ad0f7e210406b81090ada031c090806d0342040c0bb814107a61a5c1238e0b059a339c2db86eb019a2302081c8f102062382090c08b093e01d405185250f26156420d87750a7206fc13941038dd2233207bc2bd0c05028e24f807512ae0264044894b011628bc2ef841d1cea10341e58379067614943cb830d01ee210406b87bf055a1a6c0d188030212028c0d781030242048a09acb3b11a9028e15687710146048616682a3040a0f4c4b240a38c0e122c10283d30146339c0b4814a821323ec48588d9026e23aa06bc8db127e2544486409980ea)))) (q (q (ReplayFast.packedGroup 6 0x262ef8008812f151407e408f8aa6079a046c14b1c8101fe2b3808e80f712a40aa406f82be1d82032c5270f5901361ab8040804b038c0708b650d9a00944388864808712f4456403f91b212f446d403d800e010201bc6a7013100b62a58140800b00141518040803f0b2c03340058aee17543c488d7000a149473f821f1b4e14e422a88b11132135c10a8595014e0c7c1c088d10742233a002c8dd000a233c0b0801e800b01041c08004803f182c46940059192123428986bc800715342f185df0bc22c5c00d803c80032f340018c11005a007c2688cd9007e001405b811710be00dc6818d09016206a400082d1059e343468880ff047a08a467e804d03d6010a026c623041e0c4432881af1bf206fc13485b71a3d000600f8005022e37dc0018d09003e001401b8d031a2a134466c823f0352304405880b710be3ba41a984af06ca000468d40439bee027201bc0b7022e217c2688cd9182200b468480b1091600fc25384af0376347468d8d1f02020eac4b84005803e26bc002400180023462002ce45003e000c5b28d1d19f2346c24884b10071000e03d804302ba0b340018005003e39c403780e2800b010c00280030047072401c400596ca007a001c0430a8e0dcc021807b027a06c4057801f09a2019407f80c50172200c04f81eb03fe008c03f823d012e0134001808d0e2239941d384c301d619240c74003806e00140018ebc812f007c05c87f3013d023669e8139187901ee00f807b187204e44f88d3880ff03d4693407b8086007c03d8dd90a8d01ee021801f09a20194062823b01fe13b431c866d00f609a40d8813c80f7010c00f85b916ca0132032cbff0272338201ec03d0fe101162ce800b0b95010e4f8801e807b02d4304803d0bd601ea01ec5eb124900be03d8924803f0d5c05b802f008a0b4c1678e99028619c4032803d022205c403f8237047203c45ab8043003e03446ce86d1013a3ba40fd847105321f642fb87f080ff0d5c01780b7008a3a641698143059e19c4032803d022205c40d8809700fe16e408682690cce19ec25387d9082e02342fb8a690bee0ada04bc357005e02dc0228e9905a6050c167867100ca00f40888764811b20644a586d10da501960d88357018a03fc11d84ed0c7219b413485b900fe12bc73940458f8e253c0a28bf6808730a409f8cb0807b320409f8bfe805f01946488c1102ae1f1c0178357016e0b4c1678e99028619c4022803d065e347a01ec357016e3044648802f00ca055c3e38e9905a6050c1678671008a0c44038808d19b20414058802d0b6e0bec3fb81eb03da010c681803d132d011608280b1008a025c1168cfc812f06dc0df8d031a3e07b42db82fa811b32441ab8c1102ae1f1c1698143020a3a640d88065005e02dc01f80c3045a33f42788e291a3e18dc0df83dd06220112032cc91182200bc1ab80f90222047466c8143007e030c03280eb0c6e02340ed8e98811b02341ab811f00fe01bc18a8707132d02360b6835680cb0d5c08f807f0222336403783a707560eb468e836b132d00be06c808d02ae1f1c1ab813f040219c40178cd904760b4c0a1402f81b2023409f81570f8e019404b807f040219c41ab80b7046e0444078817116ae007c1d386d11dd23a6423880b10fb200bc2fb8756812f08043388357046e041c66c83b916ae1f641698da5001617dc04b8142820f080433881070476050a100c2cf06ad041e169835680cb023406c89b101b202340ab87c7011a0d5c16982cf1d32050c0328670805f041c24580d9011a055c3e38357027e00bc16982cf02de05b474c81430ce206c42dc85bb04723b0c68f8d0306560d120e1c201095e047c0e14201865a0802106c4ad1ced081e05e8044840312bc40441f7865a093a0f3c55b0481076e0d883dc83373764155819a82d72f24320816a81a70e1c6cf80d3079107661c1842b102d075e4ad814b0bdd02265b289f10111075622d8038839f0ddc009415382a6002c1f28dcb003106f609881370fdd05ce0988c8a813714d404d415b9b7e137c0f34147865e14e2097c0b9042504b60968cca82270de4097806900b5033623584a90efd02ce05986d904de0ae406682db017e04440dd883f065a12bc0eb40cd84de0ae416a4041819a20d406a8837022605cc020881d038e056c3048833057e019a020c0d5106e033441a80410dde051c4108d9908b105ce0a38821019a20d402086ef1b32035441b81bd01aa20dc0a386470226071c0ad816110520dcc1cb4147819a20d406a88370c12182c4198039024e017c73a80c88227033441a80d5106e05cc01c8147022620743048833024e2aa2089c1eb028e05cc01c80cd106a01043778d7f01aa20dc30488331cba058442487890225051e066883500821bbc6cc80d5106e20840a381bd88b220720a3c1730072033441a80410dde35fc06a88370c1220cc00d812702c20bbc090878906e60ab40a34173819a20d406a8852819b035441b80cd007212f43ef415b8072035441b8461139a07644124155895a0222066c713088e20ac04c815b0275010641780d5106e055406a8837104e182c01c81bd02c2049c4148823087e0bb406a88370b1e0e0414d850f0aea12cc2eb829f008220840b980cd042a207a0dec1ad1045035641380d510520cec01c85251db620ac3c28455105e075441140d581aa) (q (ReplayFast.packedGroup 6 0x922031c50b1d4606ec4db405388d60e346c683870cca39941e2404783c21e8c0c6403b88e60792007c03f040a1c4c00784bd00f60c72007c48b00761774029800f017a0aac0a8802100e2061201dc2ab091600ec6c8806314ca0b6416e826b03821a34165403b80e601dc063803b097a01f201dc03b00fe1c4c20e8089011614442598d91007e12f42d9814b1302240c517894b0bb61fb417680f70d86071435c86c10c321a64081857108fa266201dc08b008e01fc3898d91007e112c481814b007628bc4a588991676235a023cd91097a1c4c2238007004e28bc25e85dd0a4a35ec3cb85cd1c7e0cbc09784e9008e25fa045c713018e022445f808d012612f4003894b145e364401f89c7147e022c4b0409381123644405803e811b00fc2d9808d120600ec389814b12ae22fa046c5b31b22273a045c29d08650226052814b12ad01fe03f88ee8103028c470407f818e12f4039807d800e0aac4ad40738556075a01fc03f006e01cc045403f807e01de1fc865c807f01cc2f2803f163a154c155807300ee37b4029805e80ef12f404c89d080e712f403980410e2601f403b892c80fb09ec25e844712060aac14e80db011202d40b94077808201dc25e848b000e0aac4ad894080ef122c389844b0916010425e8007053a0aac0cd88931432330c06d890a80e70fe4155871300f63bca032c3e103190046008871300ca0fe40398131016a23640a58089121623ac1c180db1d2a324c2f9828480230044032407387f20264008c93f0be20fe41b9801100e6150c07385f51cba2adc46c4073927e0a8c218837311f601cc37780758af624ca039c6a91afe1e1c4d585bd11b204946c940658be20754003807907f2179404c8131016a00fc14e82ab1a25013608e804c80c300942e740578ebe102c04c808c809b01340a482d314aa016a026c2d31dda069c29c4049982a397442e80bb0396178c0268295052e037c15e82d10aa6156c1118099036629640ac8093010211441aa8233026e01246b5404d8e162172024ccd5045635a2022c19311ad010e08d8942806310743b9802a804b09d4012402b88820102012c27700b5008e2158342802325044288922801709bc008812700160b72008c02b005a00e2005c02b0016207413780310b9e139c1e18e5f00360014059859f097a049c03a84b100460dec29b8b9903fa00940f180111b8e0d5c2688864806300c402b802b005a012401c402d8016010c3058005115d00ae00d82bf0241002e030826f03d61e2402b800b024e0b3c12c81110b3e03cc0b8804501760284016400b80c2015c00580490016018402b802304de1e24059859f0036001425e85cf078601d4258853706f62e640fe80250022078c6e3886509a20132012c50b00ee01ca005c06100ae07ac011826f05b61e2405984bd00160f0c0128027082a1a6c0c2819d10ca1adc067802b03c50096137800b0786018402b81eb004602cc00284bd004a01942858453173201de20c80cf00550196137800b00c207ac0028057004a134416d82550b9e020c05984bd01d203bc0098065030a02f40f1406582fa1a6c0ef8453009900962e784e50f1221940128123033a36fc032807701d1002e030805700461e24059826f0b3e001425e832d00160fbc08a807d01d2114c5cc807280fb006c137806100ae07ac01184bd01661e24005832d07de04542cf802700e601f412f819d0d36105444881dd02ea2044122407d972601fc03e81e280e736fc0e6807304bd008e13780570166001425e80a7004605841b9845109120124258402382621e2400d81ab089a02b404180af004612141bb80dd002636fc33c40af8262120c22b8d1d03921b72056cb650016120c22b87ef0081029e05980570036001425e8abf107e3a8c29c823316ca002c02480ad089a06f40204057816609bc00d8005097a01c4034806d09ce015c0718abf1d462244005823303860fbc0fb848b0096104c0de814d06aa351c1dd8d6902d6357a030c03100c101de0cb89a080c307ac1378e5f05ba049c5328deb017e1e7c43286bf02b500c613782dd024e01da017c0970062108a002c0a7018a136c26b821f0b321e4c3438da7097a035400285db00c224d446288ad1276144428d89c3049a00bc19a847b11f9018600280c501aa135c10f84bd054202bc0028061018a035415081270072029c21d8da709ae1e741568687097a02c2053c687097a030c05388da818b0184093879d05a2173c196880108fa2022061c0c3038a0184093879d055a087c25e8039018a231445f85750a1e035410b8920818b01840938039018607143ce82ad097a086447688e90aea143c49080408187369c44d406180c216643c984550f3a0ab410f86871b4e12f405b80c3118a225c45988b1116e17541a881c50a2606b41fd86ef1176186423d88b48187149425e8da70d0e1e7415680610b321e4c05b8ab501610186061852505360b7429c8061017a043a061c79d055a087c2cc87930d0e369c25e827705ba0a6c05b80c3016202ba061c525156902de1aa846f1ca902c6058889f120e233448681c50aea1d0a058c0b1126a23b446d88ad02f23bbc1c840b18aee02c447488a711aa144c08440b18aee1e34287889b02122322057c8c5116622dc3c688be800b1a1c25e800511b5029e3438005800a233204ec5e101a5) (ReplayFast.packedGroup 6 0x15341328237001a011c008829b059a19dc090806c802301940208dd901b60a740268011193632fc24d8038801b00a403184db0b9e20fc132806900ca164400e8051056200341c0838300e201745828017000200e428e84610bf21c0c32c86cb008100762cd84db0b8e00fc032883f00d2154c2e78e4d054a072c5288291052e0ab4168806d13661dec00e8019001a0e040388b051102262c02b8041017a00ba006c59b09b6171c01f84b3107e01a410a802900c616442e782650ad6175c00681870f29007601480630b22166c2eb82f5000201bc038801d07e501be18183c8809712cc7788178805303ec10f800500f1008601484b080030084037800111fe182c01c860911f6049c46f88f1004a012c16e84d705361e3447c402180de175400088ff0c1600e430488fb0062058446f88f3024e002c0b388b50b2e063447883cf07020a3c47c4001811600e401082c10001022e037860f000a23ea000c001116a0af400281a111950006292800081130b0c2998000807b0dcc0e38ed480030084300803d0b32168c01c884100f2183c485800111b1008604482c91036383c40c84cf0172027c253802103a638ec501408980ea1694363407581121e5c237814b0da2383c40c879d05b6299c40180748113129c3cb4075811201d40204089914222a403688a3113a22ac1c2843101a901d603a81f4807b0af43cb85990079021e29482090eb9020632981e914aa14e419782068087231c03486091185003e00780428057003c015407f801e1c3a01ac00f006901f600781ee8053003c0144079801e035a035c00f00d501de007841480eb003c1bf4073801e1bf2038c00f123101be00788fc80db003c4564069801e2312032c00f1219018e007894280a3003c46d4047801e24ea022c00f11d900fe00789348003000401f892c800300cc000403f802a00042ef803f02421efa01fc2c30f7d00060008219118500ee0078078800300042bb83811282163c048803b108a0a8422187688077250404889a90081000601d860f00020c7201dc6090f8500ce000800f067624fc4868919007600cc47e82bd0796383c23780b712760e14492403b801e087c06b4033801e1b8c46288ed08ea36043c8865a8003003c19d821f008200ac01982bd0796383c40c846f031215240008027034607d40a74033801e00ac020821f06762104040851306e6011c019890b116e23342b682a10d76179c48186ef08de36644a583910f7d00ce2bb821f0102144c19d884100820cd401d85a1145e383c41c8455055a060421287a5153a00cc46a403b801e0d4c10f8081067621040158041007600fc17e804508de062409881811a320e1405a40458aee010410f894b0f2e1efc15686e911b204d4458403f808a2302011c00f0215004600883e10b3a01940b6816f009a0e2c12e806f0b9e0c9407884e3134d000615d81d11ade20f40cf8dcf00da0b6c1068000800704cc001401188e611c42358023007e0584031800f0312115401a80a9002210c401381f50c1201a409887f100a234240f88c5e80d3152472e897c80c7003c011846b08e60584054803f006a0ab422a80110c12014415c80e7118e0a8c10a831f121d014621887f111ba0a840e28401050500460088940807f129c01f40019cae000201fc02308e611c4235845502c200fc0b2809510b20cd428980a900a225043f888dd0ada0302028c6090122109446c4023801e11c40c4816100c6008c02884a7007e01c42f1883d03a20aec034825305b60a6408c808e80e3003c2494069907a2e0c04b4051801e11cc4a14023855a008a01fc03f1995008e007806302c211cc238818908d6129c011805112860dfc16d87bb1c2e20f44a9800080c7003c0b0847300c601444628035056a250a031c00f08d62494007847308e2115447e8023128614742c285f90e021aac2c0890c80bb003c4924053832a23ba011c00f004624fa028c00f094e11cc4a1802308aa003c49f8585007e003c16d8ccb057222b42c488da807f09b4135805a8047003c23888fd08e6250c2358925121a160435686950d5e1a3c1aa859d07c216b419c851d031211541d3848b094e15fc06d802303b20c641ac82f9007e02ac27e403f9666328c04380ca802714a40098538805b11dc5bc4015802a00b430788c3008210f401f80150c1e0e4470686fb00e900fe1508040802b0014305827b0bca1ddc13d860b005a15543da82871c1a1bec01f857b002a283201fc60b174d00b610f848b03d617940168078801f00fc00740479196068445a403f80f61c4a01dc379061900de01f893e804f262c00040178076005c235804700f6014a00bc03b002e0ef42358027070e04a403d806300b9005e013846b070e00ec0958037044a07e400b828d133612ac16c403b88d601ec3bf403787c2009c01b8582804f0f7c2358387004e01442d187fb145e0ccc18487a3130600ea028c46b004e0f7c1c38051019a011c1e6806906e60c22034c3e30225014602883e300d201ec3d840699d46016c60a81c105b901461f1805100e20b2c1b980cd0a52016c034895300f61ec428581631d4501c625782da80a3169c1f183e1059a01443e68373019a133c308805a80a3376416982cd008201c41f08051019901c618087da80c70dec3d8846b071a36341c3805307c6016c031855b0d46))) (q (ReplayFast.packedGroup 5 0xb3c0df81e88033004401a805300fa14842bc8513088a0cd425986b0802705b45cd82cf0a81000e1b98001001e004c14d8041003214a41bd814700f604b42a0808910b2010c15680110a26111419a8979043215e400186f70dea1bbc04386890cb236640bf834d046a0a0200cc04106e600040078033002200d409d857900a61114374884d004e2df40f88ac08027003c16c82dd007a00cc13282ad002200d4165826d010205fc118400f80260144014800d00460dcc26b807d001e005c01a400f8a5206641bd8147001e13a200bc0450a22000401480630bae07140258064802700a4031800d006e135c2f18e5d02ca017c0218035056a05ec0238523041100460d288dc801f14a415f8191040635bc2848054801b00340058789002e0f9c00785290e62004a007c011001a00e400782ad001601a4014806300ca0ffc02e832d059606d46ea805e802f1e24023801b0016004401c800f00e201140148063055a117c11787010d561c14347842108ba0174000833d036a03b2008c00f00220afc03482bb00a2086400683e100e20f3c03283810052018c2c785d7008a00ac147803e8023002c0068029001e0b2c1528c1505ba09d4031806d0a3e0f84008805900fd00460348215001a0f840388065070200a4031858f001e0ab42eb85f90e060e8c01f400f801e019c006832d14d6202416d400f82a600360148063001a003c02882b10021003e007800d055a020c528400f801a0ab4014806304de01a415882b500a201b42f18120801b0034023802900c6175c00c85cf107e01a410a804d001e01c400e804108aa117c0108038801f006441f80690b9e08541328e4d0052018c00680470a2e163425a859d001e171c03280e5136615ac12186610cc61a7c381805d0bf2005c22a8076801f00642ce85c7001e0c8421c401989ca003e0078011801601a2007c011003201c401480630bae085400680470786003c00ec01d045d003e038802900c6117c007807f007201ec6c540198b9e135c0148063001a011c28b858d00ca00fc01685f908aa0ed417c861f0d8a1a1400c402d8e0a18bc00cc1790089004611b802900c6003402385170b1a12d413282770032085400884d70b7e170c548806d005e00b438287031c16131c17c8065013a0f4402e402d84ee00a4031800d008e145c2c685f908aa006c01281f300e600b4364402f89ae00a4031800d008e145c038802f0fd6073c03f402f8052018c28b87051c161bac2648001030e026a00ec70302d20192008c01100e2006400680470052018c030803906ee117c0228001045e1a4422e4011803216742e380bd06ee004402f80508023) (q (ReplayFast.packedGroup 3 0x54455804f0081000e0018001001317c401c803b0c160032001c02900c5000600780010006004c00882a500be39d400480c88023004402840138916002c0b080610062049c09d8a6d06523a8c01283730946224416e8413053604dc03580851a8e35a46af8d75110635e2000c00f000609ec34680010016007a000c00f00061a341b985390a46004c000807d00a600d42598575109a0102009c00d006e00fc036804709b2005a007c0050065000e00180050016006c093802505b60b7415282cb0a52021c09782888007000c2f1818300bd002625380488007000c009816d00820dcc000800f0032087c03a800900b6) (ReplayFast.packedGroup 2 0x100060034005803a8007000c01c80050082001c07d894b001d00160028003801200ec4638789127a004446e839d039605941528349115e062c00180410546082c4874011801200e4001803b002a006c45785290372021c1b08176801f000c30788d9002a22aa006c00501f600e4001860f11b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21513 : (runProg 6 (evenMask 217) (s21513,get4 s21513 0) p21513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h64 h78 h79 h86 h90 h96 h102 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1174,(R Z5685 u102 102),Z1174,Z1174⟩,⟨Z2318,Z6761,Z2318,Z2318⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z208 65),(R (R Z4877 u78 78) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1470,Z5868,Z1470,Z1470⟩,⟨(R Z2449 u79 79),Z7049,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3633⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1797,Z6214,Z1797,Z1797⟩,⟨(R u117 Z2745 117),Z7327,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3882⟩,⟨⟨(R u26 Z879 26),Z5423,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2086 57),(R Z6480 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2973 121),Z4336⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1279 121),Z5730,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2350,Z6788,Z2350,Z2350⟩,Z3355⟩,⟨⟨Z330,(R (R Z4928 u15 15) u79 79),Z330,Z330⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨Z2484,Z7077,Z2484,Z2484⟩,Z3725⟩,⟨⟨(R u68 Z592 68),(R (R Z5031 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6304 u88 88),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2822 53),(R Z7411 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4022 u78 78)⟩,⟨⟨Z968,Z5481,Z968,Z968⟩,⟨Z2159,Z6570,Z2159,Z2159⟩,(R u121 Z3036 121),Z4416⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4783 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1363,(R (R Z5777 u106 106) u114 114),Z1363,Z1363⟩,⟨Z2366,Z6874,Z2366,Z2366⟩,Z3472⟩,⟨⟨Z387,(R (R Z4961 u15 15) u79 79),Z387,Z387⟩,⟨(R u96 Z1586 96),Z6085,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2585,Z7133,Z2585,Z2585⟩,Z3782⟩,⟨⟨Z658,(R (R Z5055 u15 15) u79 79),Z658,Z658⟩,⟨(R u117 Z1914 117),Z6374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),Z7479,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),Z5534,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2234,Z6640,Z2234,Z2234⟩,Z3092,Z4520⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4853 u78 78) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1392,Z5821,Z1392,Z1392⟩,⟨Z2409,Z6933,Z2409,Z2409⟩,Z3574⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1689 65),Z6150,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,Z7198,Z2700,Z2700⟩,Z3841⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5271 u106 106) u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u104 Z2007 104),Z6432,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2941 121),Z7693,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4200⟩,⟨⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5584,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2274,Z6727,Z2274,Z2274⟩,(R u121 (R u117 Z3148 117) 121),(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4682 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1179 u88 88),(R Z5691 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2323,Z6768,Z2323,Z2323⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z218 65),(R Z4887 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1476,Z5962,Z1476,Z1476⟩,⟨(R Z2453 u79 79),Z7057,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3675⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1814,Z6224,Z1814,Z1814⟩,⟨(R u117 Z2750 117),(R Z7339 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3886⟩,⟨⟨Z926,Z5430,Z926,Z926⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57),Z4352⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z1299 26),Z5751,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2354,Z6814,Z2354,Z2354⟩,Z3382⟩,⟨⟨(R u4 Z335 4),(R (R Z4932 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1535 86),Z6044,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u104 Z2491 104),Z7087,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3733⟩,⟨⟨Z644,(R (R (R Z5036 u15 15) u79 79) u114 114),Z644,Z644⟩,⟨(R u68 Z1859 68),Z6316,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7425 u88 88),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5489,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2194,Z6585,Z2194,Z2194⟩,(R u121 Z3040 121),(R Z4482 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4825 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1373,(R Z5787 u106 106),Z1373,Z1373⟩,⟨(R (R Z2395 u102 102) u106 106),Z6891,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3503⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1597,Z6102,Z1597,Z1597⟩,⟨Z2635,Z7142,Z2635,Z2635⟩,Z3789⟩,⟨⟨Z662,Z5219,Z662,Z662⟩,⟨(R Z1945 u40 40),Z6394,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2929 57),Z7499,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5549 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2239,Z6673,Z2239,Z2239⟩,(R Z3100 u128 128),(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4859 u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1419 u32 32),Z5831,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2418,Z6942,Z2418,Z2418⟩,Z3583⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4996 u15 15) u79 79) u102 102) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R Z2716 u114 114),Z7275,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3864⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5289,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,⟨(R u121 Z2945 121),Z7727,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4226⟩,⟨⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z5663 u102 102) u106 106),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2285,Z6735,Z2285,Z2285⟩,Z3203,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4692 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5707 u102 102),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2336,Z6775,Z2336,Z2336⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R Z249 u22 22),(R (R Z4893 u78 78) u114 114),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1495,(R Z5984 u88 88),Z1495,Z1495⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3686⟩,⟨⟨(R u68 Z577 68),(R (R Z5021 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z7358,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3984 u78 78)⟩,⟨⟨Z948,(R Z5466 u106 106),Z948,Z948⟩,⟨Z2138,Z6520,Z2138,Z2138⟩,(R u57 Z3012 57),(R Z4374 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u26 Z1310 26),(R (R Z5762 u106 106) u114 114),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2358,Z6834,Z2358,Z2358⟩,Z3422⟩,⟨⟨(R u4 Z346 4),(R (R Z4952 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1566,Z6060,Z1566,Z1566⟩,⟨(R Z2503 u128 128),Z7103,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3739⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5041 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u68 Z1864 68),Z6334,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),Z7440,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R Z5498 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,(R u64 Z3059 64),(R Z4494 u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4841 u78 78) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1378,(R Z5796 u114 114),Z1378,Z1378⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6902,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,Z3547⟩,⟨⟨(R u65 Z427 65),(R (R Z4971 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),Z6118,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2660,Z7163,Z2660,Z2660⟩,Z3808⟩,⟨⟨Z666,Z5232,Z666,Z666⟩,⟨(R Z1950 u40 40),Z6410,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2933 121),(R Z7574 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z5563,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2243,Z6678,Z2243,Z2243⟩,(R Z3104 u128 128),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4863 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1429,(R Z5841 u114 114),Z1429,Z1429⟩,⟨Z2432,(R Z6977 u88 88),Z2432,Z2432⟩,Z3591⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6184,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2728 53),Z7297,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3874⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5297,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u104 Z2061 104),(R Z6460 u88 88),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2949 57),Z7791,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4234⟩,⟨⟨Z1137,(R (R Z5667 u102 102) u106 106),Z1137,Z1137⟩,⟨(R Z2291 u106 106),Z6739,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3211,(R Z4628 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1248 57),(R Z5719 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z6782,Z2346,Z2346⟩,Z3341⟩,⟨⟨(R Z303 u15 15),(R (R Z4923 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1499,Z6010,Z1499,Z1499⟩,⟨(R u64 Z2470 64),Z7071,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3713⟩,⟨⟨(R u68 Z586 68),(R (R Z5027 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),Z7379,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨Z961,Z5473,Z961,Z961⟩,⟨Z2151,Z6540,Z2151,Z2151⟩,(R u121 Z3026 121),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4775 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1346,(R Z5769 u106 106),Z1346,Z1346⟩,⟨Z2362,Z6852,Z2362,Z2362⟩,Z3428⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4957 u15 15) u79 79),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u96 Z1580 96),Z6070,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7118,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3775⟩,⟨⟨Z654,(R (R Z5048 u15 15) u79 79),Z654,Z654⟩,⟨(R u53 Z1885 53),Z6350,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z7457,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),Z5508,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2222,Z6620,Z2222,Z2222⟩,(R u64 Z3071 64),(R Z4504 u102 102)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4848 u78 78) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1388,(R Z5806 u114 114),Z1388,Z1388⟩,⟨Z2403,Z6919,Z2403,Z2403⟩,Z3566⟩,⟨⟨Z440,(R (R Z4976 u15 15) u79 79),Z440,Z440⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z6132,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2668,Z7184,Z2668,Z2668⟩,Z3835⟩,⟨⟨Z670,(R Z5251 u102 102),Z670,Z670⟩,⟨(R Z1998 u40 40),Z6418,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2937 121),(R Z7656 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u86 Z1107 86),Z5570,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2254,Z6694,Z2254,Z2254⟩,(R u57 (R u53 Z3122 53) 57),(R Z4577 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4869 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1444 u90 90),Z5852,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2439,Z7009,Z2439,Z2439⟩,Z3596⟩,⟨⟨Z546,(R (R (R Z5006 u15 15) u79 79) u114 114),Z546,Z546⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z7303,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3878⟩,⟨⟨(R u65 Z845 65),Z5306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6468 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z7849,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,Z4252⟩,⟨⟨Z1166,(R Z5675 u102 102),Z1166,Z1166⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,Z3237,(R Z4650 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4674 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1176 u88 88),(R Z5686 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z6764,Z2319,Z2319⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z212 65),(R Z4881 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R Z2450 u79 79),Z7053,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3644⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1799,Z6218,Z1799,Z1799⟩,⟨(R u117 Z2747 117),Z7328,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3883⟩,⟨⟨(R Z887 u22 22),Z5424,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u57 Z2089 57),(R Z6484 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2998 u90 90) u106 106) u114 114),Z4344⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),(R Z5732 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2351,Z6789,Z2351,Z2351⟩,Z3357⟩,⟨⟨(R Z332 u79 79),(R (R Z4929 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u26 Z1519 26),Z6032,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u104 Z2485 104),Z7078,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3727⟩,⟨⟨Z595,(R (R Z5033 u15 15) u79 79),Z595,Z595⟩,⟨(R u68 Z1853 68),Z6310,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7414,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4023 u78 78)⟩,⟨⟨Z969,Z5483,Z969,Z969⟩,⟨Z2161,Z6576,Z2161,Z2161⟩,(R u121 Z3037 121),Z4418⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4806 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1364,(R (R Z5778 u106 106) u114 114),Z1364,Z1364⟩,⟨Z2367,Z6878,Z2367,Z2367⟩,Z3495⟩,⟨⟨(R u1 Z389 1),(R (R Z4963 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1588 96),Z6086,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2613,Z7134,Z2613,Z2613⟩,Z3783⟩,⟨⟨Z659,(R (R Z5056 u15 15) u79 79),Z659,Z659⟩,⟨(R u117 Z1917 117),Z6382,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z7480,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨Z1023,Z5535,Z1023,Z1023⟩,⟨Z2236,Z6642,Z2236,Z2236⟩,Z3093,(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4854 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1393,Z5822,Z1393,Z1393⟩,⟨Z2412,(R Z6934 u88 88),Z2412,Z2412⟩,Z3575⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4993 u15 15) u79 79) u102 102),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1698 65),Z6154,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,Z7199,Z2701,Z2701⟩,Z3854⟩,⟨⟨(R Z780 u15 15),(R Z5275 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u104 Z2008 104),Z6434,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u121 Z2942 121),Z7701,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4206 u102 102)⟩,⟨⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5585,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2275,Z6732,Z2275,Z2275⟩,(R u121 (R u117 Z3149 117) 121),(R Z4588 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4686 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1180 u88 88),(R Z5692 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2325,Z6769,Z2325,Z2325⟩,(R u64 Z3267 64)⟩,⟨⟨(R u65 Z219 65),(R Z4888 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1479,Z5966,Z1479,Z1479⟩,⟨Z2454,Z7058,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1815,Z6226,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7343,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3890⟩,⟨⟨Z935,(R Z5447 u102 102),Z935,Z935⟩,⟨(R u121 Z2125 121),Z6508,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3003 57),Z4364⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1300 26),Z5752,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2355,(R Z6819 u88 88),Z2355,Z2355⟩,Z3385⟩,⟨⟨(R u4 Z339 4),(R (R Z4934 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6052,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2493,Z7091,Z2493,Z2493⟩,Z3735⟩,⟨⟨Z645,(R (R Z5037 u15 15) u79 79),Z645,Z645⟩,⟨(R u68 Z1860 68),Z6318,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z7429 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5492,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2196,Z6586,Z2196,Z2196⟩,(R u121 Z3041 121),(R Z4486 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4838 u78 78) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1375,(R Z5788 u106 106),Z1375,Z1375⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6892,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3538⟩,⟨⟨(R u65 Z421 65),(R (R Z4968 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1605 u79 79),Z6106,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2639,Z7148,Z2639,Z2639⟩,Z3801⟩,⟨⟨Z663,Z5220,Z663,Z663⟩,⟨(R Z1946 u40 40),(R Z6404 u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z2930 121),Z7527,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z5550 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2240,Z6674,Z2240,Z2240⟩,(R Z3101 u128 128),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4860 u78 78) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1425 96),Z5836,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2428,Z6952,Z2428,Z2428⟩,Z3585⟩,⟨⟨Z517,(R (R (R Z4999 u15 15) u79 79) u102 102),Z517,Z517⟩,⟨Z1726,Z6162,Z1726,Z1726⟩,⟨(R u53 Z2722 53),Z7294,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3866⟩,⟨⟨(R Z784 u32 32),Z5290,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2021,(R Z6452 u88 88),Z2021,Z2021⟩,⟨Z2946,Z7763,Z2946,Z2946⟩,Z4228⟩,⟨⟨Z1129,(R (R Z5664 u102 102) u106 106),Z1129,Z1129⟩,⟨Z2287,(R Z6736 u88 88),Z2287,Z2287⟩,(R (R Z3205 u118 118) u128 128),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5710 u106 106),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2342,Z6776,Z2342,Z2342⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4897 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1496,Z5990,Z1496,Z1496⟩,⟨(R u64 Z2464 64),Z7065,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3707⟩,⟨⟨(R u68 Z580 68),(R (R Z5022 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1822 4),Z6262,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7359,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3990 u78 78)⟩,⟨⟨Z952,(R (R Z5467 u106 106) u114 114),Z952,Z952⟩,⟨Z2141,Z6524,Z2141,Z2141⟩,(R u57 Z3013 57),Z4378⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u26 Z1311 26),(R Z5763 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2359,Z6835,Z2359,Z2359⟩,Z3424⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1568,Z6062,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7108 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3741⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z5044 u15 15) u79 79) u114 114),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1871,Z6336,Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z7448,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z5501,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2215,Z6614,Z2215,Z2215⟩,Z3062,(R Z4496 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4842 u78 78) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1379,Z5800,Z1379,Z1379⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6904,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,Z3548⟩,⟨⟨(R u65 Z428 65),(R (R Z4972 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1644 96),(R Z6122 u88 88),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,Z7165,Z2661,Z2661⟩,Z3823⟩,⟨⟨Z667,Z5233,Z667,Z667⟩,⟨Z1977,Z6412,Z1977,Z1977⟩,⟨(R u121 Z2934 121),Z7600,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z5564,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2245,Z6682,Z2245,Z2245⟩,Z3105,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4866 u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1430,(R Z5842 u114 114),Z1430,Z1430⟩,⟨Z2433,(R Z6978 u88 88),Z2433,Z2433⟩,Z3593⟩,⟨⟨(R Z541 u79 79),(R (R Z5003 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6186 u88 88),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2731 53),Z7298,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5301 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6462 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7808,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩,Z4236⟩,⟨⟨Z1139,(R (R Z5669 u102 102) u106 106),Z1139,Z1139⟩,⟨(R Z2292 u106 106),Z6741,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u64 Z3217 64),Z4637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1274 121),Z5722,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2347,Z6783,Z2347,Z2347⟩,Z3351⟩,⟨⟨Z317,(R (R (R Z4925 u15 15) u79 79) u102 102),Z317,Z317⟩,⟨Z1500,Z6014,Z1500,Z1500⟩,⟨(R u64 Z2473 64),Z7072,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3719⟩,⟨⟨(R u68 Z587 68),(R (R Z5028 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1834 4),Z6298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),Z7388,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4008 u78 78)⟩,⟨⟨Z964,Z5476,Z964,Z964⟩,⟨Z2154,Z6552,Z2154,Z2154⟩,(R u121 Z3027 121),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4776 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1347,(R Z5772 u106 106),Z1347,Z1347⟩,⟨Z2363,Z6859,Z2363,Z2363⟩,Z3430⟩,⟨⟨(R u68 Z371 68),(R (R Z4958 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1581 96),Z6072,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7123,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3776⟩,⟨⟨Z655,(R (R Z5049 u15 15) u79 79),Z655,Z655⟩,⟨(R u117 Z1909 117),Z6358,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2916 57),Z7459,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z5525 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,Z3072,(R Z4508 u102 102)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4849 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1389,Z5815,Z1389,Z1389⟩,⟨Z2404,Z6923,Z2404,Z2404⟩,Z3568⟩,⟨⟨(R u26 Z459 26),(R (R Z4977 u15 15) u79 79),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z6134,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R u120 Z2697 120),Z7185,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3837⟩,⟨⟨Z671,(R Z5256 u102 102),Z671,Z671⟩,⟨(R Z2001 u40 40),Z6422,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2938 121),(R Z7658 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4194⟩,⟨⟨(R u86 Z1108 86),Z5571,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2264,Z6713,Z2264,Z2264⟩,(R u57 (R u53 Z3123 53) 57),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4870 u78 78) u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1447,(R Z5855 u114 114),Z1447,Z1447⟩,⟨Z2441,Z7038,Z2441,Z2441⟩,Z3606⟩,⟨⟨(R u4 Z548 4),(R (R Z5009 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1773,Z6202,Z1773,Z1773⟩,⟨(R u117 Z2742 117),Z7304,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3879⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6474 u88 88),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u57 Z2954 57),Z4314⟩,⟨⟨Z1167,(R Z5678 u102 102),Z1167,Z1167⟩,⟨Z2299,Z6749,Z2299,Z2299⟩,Z3256,(R Z4652 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4676 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1177 u88 88),(R (R Z5687 u102 102) u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2320,Z6766,Z2320,Z2320⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z213 65),(R (R Z4883 u78 78) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1472,Z5956,Z1472,Z1472⟩,⟨(R Z2451 u79 79),Z7055,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3647⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1808,Z6220,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z7333 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3884⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5428,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3000 57),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1282 u90 90),Z5736,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,Z6790,Z2352,Z2352⟩,Z3359⟩,⟨⟨(R Z333 u79 79),(R (R Z4930 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6036,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2487,Z7079,Z2487,Z2487⟩,Z3729⟩,⟨⟨Z599,(R (R Z5034 u15 15) u79 79),Z599,Z599⟩,⟨(R u68 Z1854 68),Z6312,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7418,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨Z970,Z5487,Z970,Z970⟩,⟨Z2162,Z6582,Z2162,Z2162⟩,(R u121 Z3038 121),(R (R Z4474 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4810 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1369,(R Z5782 u106 106),Z1369,Z1369⟩,⟨Z2368,Z6886,Z2368,Z2368⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R (R Z4964 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1592,Z6088,Z1592,Z1592⟩,⟨Z2623,Z7140,Z2623,Z2623⟩,Z3786⟩,⟨⟨Z660,Z5214,Z660,Z660⟩,⟨Z1929,Z6386,Z1929,Z1929⟩,⟨(R u57 Z2926 57),Z7481,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z4097 u15 15) u79 79) u114 114)⟩,⟨⟨(R u53 Z1038 53),Z5540,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2237,Z6644,Z2237,Z2237⟩,Z3098,Z4534⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4857 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1394,(R Z5827 u114 114),Z1394,Z1394⟩,⟨Z2413,Z6937,Z2413,Z2413⟩,Z3577⟩,⟨⟨Z493,(R (R (R Z4994 u15 15) u79 79) u102 102),Z493,Z493⟩,⟨(R u65 Z1700 65),Z6156,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2709 120),Z7224,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3860⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5276 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u104 Z2010 104),Z6436,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2943 121),Z7713,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4212⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5586,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2276,Z6733,Z2276,Z2276⟩,Z3158,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4688 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R (R Z5697 u102 102) u114 114),Z1181,Z1181⟩,⟨Z2330,Z6770,Z2330,Z2330⟩,(R u64 Z3270 64)⟩,⟨⟨Z228,(R (R Z4889 u78 78) u114 114),Z228,Z228⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨(R u64 Z2457 64),Z7059,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3683⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1816,Z6234,Z1816,Z1816⟩,⟨(R (R u117 Z2752 117) u118 118),Z7349,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨Z938,(R Z5453 u102 102),Z938,Z938⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57),Z4366⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u26 Z1302 26),(R Z5753 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2356,(R Z6824 u88 88),Z2356,Z2356⟩,Z3386⟩,⟨⟨(R u4 Z340 4),(R (R Z4935 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1553,(R Z6054 u88 88),Z1553,Z1553⟩,⟨(R u104 Z2495 104),Z7097,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3737⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5039 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6322,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2844 117),(R Z7430 u88 88),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),Z5493,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,Z3052,(R Z4488 u102 102)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4839 u78 78) u102 102) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1376,Z5793,Z1376,Z1376⟩,⟨(R (R Z2397 u78 78) u106 106),Z6894,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3545⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1633 96),Z6110,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2649,Z7154,Z2649,Z2649⟩,Z3803⟩,⟨⟨Z664,Z5227,Z664,Z664⟩,⟨(R Z1948 u40 40),Z6406,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2931 121),Z7535,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4112 u15 15) u79 79)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z5552,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2241,Z6676,Z2241,Z2241⟩,Z3102,(R Z4557 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4861 u78 78) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1426 96),Z5837,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2429,Z6964,Z2429,Z2429⟩,Z3586⟩,⟨⟨Z522,(R (R (R Z5000 u15 15) u79 79) u102 102),Z522,Z522⟩,⟨Z1729,Z6174,Z1729,Z1729⟩,⟨(R u53 Z2724 53),(R Z7295 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3868⟩,⟨⟨(R u96 Z803 96),(R Z5292 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2022,(R Z6454 u88 88),Z2022,Z2022⟩,⟨(R u57 Z2947 57),Z7787,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4230 u114 114)⟩,⟨⟨Z1134,(R (R Z5665 u102 102) u106 106),Z1134,Z1134⟩,⟨(R Z2289 u106 106),Z6737,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3206 u118 118) u128 128),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5715 u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2344,Z6780,Z2344,Z2344⟩,Z3331⟩,⟨⟨Z281,(R Z4903 u78 78),Z281,Z281⟩,⟨Z1497,Z5998,Z1497,Z1497⟩,⟨(R u64 Z2466 64),Z7069,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3710⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),Z6278,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z7366,Z2806,Z2806⟩,(R Z3992 u78 78)⟩,⟨⟨Z954,(R Z5468 u106 106),Z954,Z954⟩,⟨Z2147,Z6526,Z2147,Z2147⟩,(R u57 Z3014 57),Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u26 Z1313 26),(R Z5766 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2360,Z6843,Z2360,Z2360⟩,Z3425⟩,⟨⟨(R u68 Z361 68),(R (R Z4955 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1571,Z6066,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7113 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5045 u15 15) u79 79) u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u53 Z1874 53),Z6340,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2848 117),Z7449,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z4073 u15 15) u79 79) u102 102)⟩,⟨⟨(R u4 Z990 4),Z5502,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2219,Z6616,Z2219,Z2219⟩,(R u64 Z3069 64),(R Z4501 u102 102)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4843 u78 78) u102 102) u114 114),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1384,Z5801,Z1384,Z1384⟩,⟨Z2401,Z6914,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6126,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2665,Z7167,Z2665,Z2665⟩,Z3830⟩,⟨⟨Z668,Z5234,Z668,Z668⟩,⟨Z1988,Z6414,Z1988,Z1988⟩,⟨(R u121 Z2935 121),Z7601,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z5566 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2247,Z6690,Z2247,Z2247⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4867 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1438 96),Z5845,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2435,Z6985,Z2435,Z2435⟩,Z3594⟩,⟨⟨(R Z544 u79 79),(R (R Z5004 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z6188 u88 88),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u53 Z2732 53),Z7299,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),(R Z5302 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z2065 104),(R Z6464 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2951 57),Z7812,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4248⟩,⟨⟨Z1146,(R (R Z5670 u102 102) u106 106),Z1146,Z1146⟩,⟨Z2293,Z6743,Z2293,Z2293⟩,(R u64 Z3218 64),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),Z5723,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z6784,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R Z328 u79 79),(R (R Z4926 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1506 26),Z6016,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2481,Z7073,Z2481,Z2481⟩,Z3721⟩,⟨⟨(R u68 Z589 68),(R (R Z5029 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1838 4),Z6300,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z7392,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4016 u78 78)⟩,⟨⟨Z966,Z5478,Z966,Z966⟩,⟨Z2157,Z6554,Z2157,Z2157⟩,(R u121 Z3028 121),Z4402⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4777 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1349,(R Z5773 u106 106),Z1349,Z1349⟩,⟨Z2364,Z6865,Z2364,Z2364⟩,Z3469⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4959 u15 15) u79 79),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u96 Z1583 96),Z6076,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2576,Z7124,Z2576,Z2576⟩,Z3778⟩,⟨⟨Z656,(R (R Z5050 u15 15) u79 79),Z656,Z656⟩,⟨(R u117 Z1911 117),Z6362,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2917 57),Z7470,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z5530 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,Z3076,(R Z4510 u102 102)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4851 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1390,Z5816,Z1390,Z1390⟩,⟨Z2406,Z6927,Z2406,Z2406⟩,Z3569⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4978 u15 15) u79 79),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6138,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u120 Z2698 120),Z7191,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3839⟩,⟨⟨Z672,(R Z5257 u102 102),Z672,Z672⟩,⟨(R u104 Z2004 104),Z6424,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z2939 121),(R Z7679 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4196⟩,⟨⟨(R u86 Z1110 86),(R Z5575 u114 114),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2267,Z6716,Z2267,Z2267⟩,(R u121 (R u117 Z3136 117) 121),(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4871 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1455,(R Z5856 u114 114),Z1455,Z1455⟩,⟨Z2444,Z7042,Z2444,Z2444⟩,Z3613⟩,⟨⟨(R u4 Z551 4),(R (R Z5010 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z7316,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3880⟩,⟨⟨Z859,Z5311,Z859,Z859⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6477 u88 88),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u57 (R u26 Z2955 26) 57),Z4316⟩,⟨⟨Z1169,(R Z5679 u102 102),Z1169,Z1169⟩,⟨Z2300,Z6759,Z2300,Z2300⟩,Z3257,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4681 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1178 u88 88),(R Z5688 u102 102),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2322,(R Z6767 u88 88),Z2322,Z2322⟩,Z3263⟩,⟨⟨(R u65 Z214 65),(R Z4884 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1473,Z5958,Z1473,Z1473⟩,⟨(R Z2452 u79 79),(R Z7056 u88 88),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3651⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1813,Z6222,Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R Z7338 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3885⟩,⟨⟨Z917,Z5429,Z917,Z917⟩,⟨(R u121 Z2121 121),Z6498,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3001 57),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1294 26),(R Z5741 u114 114),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2353,Z6813,Z2353,Z2353⟩,Z3373⟩,⟨⟨Z334,(R (R (R Z4931 u15 15) u79 79) u114 114),Z334,Z334⟩,⟨(R u96 Z1530 96),Z6042,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u104 Z2489 104),Z7080,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3732⟩,⟨⟨Z609,(R (R Z5035 u15 15) u79 79),Z609,Z609⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6314,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7419,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5488 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,(R u121 Z3039 121),(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4819 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1370,(R Z5786 u106 106),Z1370,Z1370⟩,⟨Z2377,Z6888,Z2377,Z2377⟩,Z3501⟩,⟨⟨(R u65 Z415 65),(R (R Z4965 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1594,Z6092,Z1594,Z1594⟩,⟨Z2634,Z7141,Z2634,Z2634⟩,Z3787⟩,⟨⟨Z661,Z5215,Z661,Z661⟩,⟨Z1942,Z6388,Z1942,Z1942⟩,⟨(R u57 Z2927 57),Z7483,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5545 u106 106) u114 114),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2238,Z6646,Z2238,Z2238⟩,(R Z3099 u128 128),Z4548⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4858 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u26 Z1398 26),Z5830,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2415,Z6941,Z2415,Z2415⟩,Z3581⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4995 u15 15) u79 79) u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨(R u120 Z2710 120),Z7243,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3861⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5282,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u104 Z2012 104),Z6440,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u121 Z2944 121),Z7724,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4220⟩,⟨⟨(R (R u86 Z1127 86) u118 118),(R Z5661 u102 102),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2278,Z6734,Z2278,Z2278⟩,Z3183,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4690 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5700 u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2334,Z6774,Z2334,Z2334⟩,(R u64 Z3276 64)⟩,⟨⟨Z243,(R (R Z4892 u78 78) u114 114),Z243,Z243⟩,⟨Z1487,(R Z5982 u88 88),Z1487,Z1487⟩,⟨(R u64 Z2460 64),Z7063,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3684⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1817,(R Z6246 u88 88),Z1817,Z1817⟩,⟨(R u53 Z2758 53),Z7357,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z942,Z5456,Z942,Z942⟩,⟨(R u121 Z2128 121),Z6518,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57),Z4368⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u26 Z1305 26),(R Z5761 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2357,(R Z6825 u88 88),Z2357,Z2357⟩,Z3388⟩,⟨⟨(R u4 Z345 4),(R (R Z4936 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1564,(R Z6056 u88 88),Z1564,Z1564⟩,⟨(R u104 Z2498 104),Z7098,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3738⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5040 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6330,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2845 117),Z7439,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4064 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),(R Z5494 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,(R u64 Z3058 64),(R (R Z4490 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4840 u78 78) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1377,Z5794,Z1377,Z1377⟩,⟨(R (R Z2398 u78 78) u102 102),Z6897,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R (R Z4970 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1635 96),Z6114,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2658,Z7155,Z2658,Z2658⟩,Z3806⟩,⟨⟨Z665,Z5228,Z665,Z665⟩,⟨Z1949,Z6408,Z1949,Z1949⟩,⟨(R u121 Z2932 121),(R Z7573 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),(R Z5560 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2242,Z6677,Z2242,Z2242⟩,(R Z3103 u128 128),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1427 96),(R Z5838 u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2430,Z6967,Z2430,Z2430⟩,Z3589⟩,⟨⟨Z529,(R (R (R Z5001 u15 15) u79 79) u102 102),Z529,Z529⟩,⟨Z1734,Z6182,Z1734,Z1734⟩,⟨(R u53 Z2725 53),Z7296,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3873⟩,⟨⟨(R u96 Z804 96),Z5296,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2029,(R Z6458 u88 88),Z2029,Z2029⟩,⟨(R u57 Z2948 57),Z7788,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4232 u114 114)⟩,⟨⟨Z1135,(R (R (R Z5666 u102 102) u106 106) u114 114),Z1135,Z1135⟩,⟨(R Z2290 u106 106),Z6738,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3208 u118 118) u128 128),(R Z4626 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5716 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2345,(R Z6781 u88 88),Z2345,Z2345⟩,Z3337⟩,⟨⟨(R Z302 u15 15),(R (R Z4922 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1498,Z6002,Z1498,Z1498⟩,⟨Z2467,(R Z7070 u88 88),Z2467,Z2467⟩,Z3712⟩,⟨⟨(R u68 Z583 68),(R (R Z5026 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),Z6280,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),Z7373,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨Z958,(R Z5472 u106 106),Z958,Z958⟩,⟨Z2149,Z6538,Z2149,Z2149⟩,(R u57 Z3015 57),Z4394⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1341,(R (R Z5768 u106 106) u114 114),Z1341,Z1341⟩,⟨Z2361,Z6844,Z2361,Z2361⟩,Z3427⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z6068,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7114 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3763⟩,⟨⟨Z653,(R (R (R Z5046 u15 15) u79 79) u114 114),Z653,Z653⟩,⟨(R u53 Z1879 53),Z6342,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7456,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,(R (R (R Z4076 u15 15) u79 79) u102 102)⟩,⟨⟨(R u68 Z999 68),Z5507,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2220,Z6618,Z2220,Z2220⟩,(R u64 Z3070 64),(R Z4502 u102 102)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4847 u78 78) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1386,(R Z5804 u114 114),Z1386,Z1386⟩,⟨Z2402,Z6917,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u65 Z431 65),(R (R Z4974 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6130,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2666,Z7173,Z2666,Z2666⟩,Z3833⟩,⟨⟨Z669,(R Z5249 u102 102),Z669,Z669⟩,⟨Z1995,Z6416,Z1995,Z1995⟩,⟨(R u121 Z2936 121),(R Z7655 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4119 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),Z5567,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2248,Z6692,Z2248,Z2248⟩,(R u57 (R u53 Z3116 53) 57),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4868 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1439 96),Z5846,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2438,Z7005,Z2438,Z2438⟩,Z3595⟩,⟨⟨(R Z545 u79 79),(R (R Z5005 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z6190,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,⟨(R u53 Z2735 53),Z7302,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z6466 u88 88),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u57 Z2952 57),Z7843,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4250⟩,⟨⟨Z1155,(R (R Z5671 u102 102) u106 106),Z1155,Z1155⟩,⟨(R Z2294 u106 106),Z6744,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u64 Z3221 64),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),Z5729,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2349,Z6786,Z2349,Z2349⟩,Z3353⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u26 Z1507 26),Z6018,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u104 Z2482 104),Z7075,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3722⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1848 68),(R Z6302 u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),Z7393,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4018 u78 78)⟩,⟨⟨Z967,Z5479,Z967,Z967⟩,⟨Z2158,Z6556,Z2158,Z2158⟩,(R u121 Z3029 121),Z4404⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4782 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1358,(R (R Z5774 u106 106) u114 114),Z1358,Z1358⟩,⟨Z2365,Z6866,Z2365,Z2365⟩,Z3471⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u96 Z1584 96),Z6084,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2581,Z7132,Z2581,Z2581⟩,Z3780⟩,⟨⟨Z657,(R (R Z5054 u15 15) u79 79),Z657,Z657⟩,⟨(R u117 Z1913 117),Z6370,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2918 57),Z7471,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z5531 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,Z6638,Z2228,Z2228⟩,Z3087,(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4852 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1391,(R Z5817 u114 114),Z1391,Z1391⟩,⟨Z2407,Z6928,Z2407,Z2407⟩,Z3570⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4991 u15 15) u79 79) u102 102),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z6142,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2699 120),Z7197,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3840⟩,⟨⟨Z758,Z5267,Z758,Z758⟩,⟨(R u104 Z2005 104),Z6430,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u121 Z2940 121),(R Z7682 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4198⟩,⟨⟨(R u86 Z1119 86),(R Z5576 u114 114),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2273,(R Z6719 u88 88),Z2273,Z2273⟩,(R u121 (R u117 Z3142 117) 121),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4876 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1469,Z5867,Z1469,Z1469⟩,⟨Z2448,Z7048,Z2448,Z2448⟩,Z3620⟩,⟨⟨(R u4 Z554 4),(R (R Z5011 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1787,Z6208,Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z7323,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3881⟩,⟨⟨Z864,Z5312,Z864,Z864⟩,⟨Z2083,(R Z6478 u88 88),Z2083,Z2083⟩,(R u57 (R u26 Z2956 26) 57),(R Z4322 u102 102)⟩,⟨⟨Z1172,(R Z5680 u102 102),Z1172,Z1172⟩,⟨Z2316,Z6760,Z2316,Z2316⟩,(R Z3258 u128 128),Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21513 ok21513)
