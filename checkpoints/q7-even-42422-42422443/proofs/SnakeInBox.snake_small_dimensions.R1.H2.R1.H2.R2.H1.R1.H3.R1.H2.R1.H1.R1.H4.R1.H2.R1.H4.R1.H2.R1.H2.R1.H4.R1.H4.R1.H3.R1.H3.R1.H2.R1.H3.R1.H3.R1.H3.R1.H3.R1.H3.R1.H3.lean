import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s24240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95662746484741) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 1035930175722389562) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972369477) (lf 1153022669072302092) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 122058139205688) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 125351037140997) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 8855419057754612645974) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587355) (lf 1153040261392826382) (lf 17114587355) (lf 17114587355)) (lf 3162371)) (node (node (lf 5838659603) (lf 837768490630152236) (lf 5838659603) (lf 5838659603)) (node (lf 4228341807) (lf 1022407285298987028) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803301) (lf 1153012774138593302) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 125905424130211) (lf 1116988373153202222) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399367) (lf 140752723509296) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 140750239547424) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 1204363) (lf 1116988374160179246) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 8855464078357723643962) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110882003) (lf 7305586271203111387150) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 107758314094652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 1080981567373705302) (lf 1187981) (lf 1187981)) (node (lf 16577454231) (lf 9372026973210245202010) (lf 16577454231) (lf 16577454231)) (node (lf 1876195) (lf 972858889278324756) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 12416393367) (lf 1080966172666970156) (lf 12416393367) (lf 12416393367)) (node (lf 17248493745) (lf 1022435872735952918) (lf 17248493745) (lf 17248493745)) (node (lf 909387) (lf 999913476552523798) (lf 909387) (lf 909387)) (lf 3211601)) (node (node (lf 15503532199) (lf 8486529190285791756334) (lf 15503532199) (lf 15503532199)) (node (lf 1663115) (lf 127550328954940) (lf 1663115) (lf 1663115)) (node (lf 9445818464106941382832) (lf 1044953867785797664) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3391869))) (node (node (node (lf 122887) (lf 963872583899070522) (lf 122887) (lf 122887)) (node (lf 11215841098488869093392) (lf 1080981565829988430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1044913185855111182) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1153035866567475262) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288604689) (lf 1117012563415990362) (lf 3288604689) (lf 3288604689)) (node (lf 1515701) (lf 1022407284762116108) (lf 1515701) (lf 1515701)) (node (lf 8707908163813707907236) (lf 7969822183543728963604) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709)) (node (node (lf 1261708) (lf 1117010363385823276) (lf 1261708) (lf 1261708)) (node (lf 55531042054213) (lf 124806381305888) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056395) (lf 140747823611930) (lf 2056395) (lf 2056395)) (lf 3277145)) (node (node (lf 7046897705) (lf 9150422829054728552500) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 140754334302278) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 8560081975002093977638) (lf 2007219) (lf 2007219)) (lf 9060335621))) (node (node (node (lf 335897) (lf 125351037091845) (lf 335897) (lf 335897)) (node (lf 1466531) (lf 1035947767908483156) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 122055320633358) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 1153049061915164752) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1117024658043895920) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 1022408384407977998) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1908841) (lf 693636808134836246) (lf 1908841) (lf 1908841)) (lf 3391797)) (node (node (lf 158331889188880) (lf 810743596075876398) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035937878814244998) (lf 90166597746724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523751535) (lf 936845484885409824) (lf 8523751535) (lf 8523751535)) (lf 3539301)) (node (node (lf 11745452195) (lf 8855464075059188760628) (lf 11745452195) (lf 11745452195)) (node (lf 1712273) (lf 999877191997177868) (lf 1712273) (lf 1712273)) (node (lf 8121131061) (lf 828759094633889840) (lf 8121131061) (lf 8121131061)) (lf 9060384812)))) (node (node (node (node (lf 286727) (lf 95666572001326) (lf 286727) (lf 286727)) (node (lf 25841409253391) (lf 8043744288718243676218) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 8560172032700990390284) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 882806688208945208) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 131950455947348) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 9371981935014948159574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967054545) (lf 140752387686414) (lf 14967054545) (lf 14967054545)) (lf 3383707)) (node (node (lf 963853893275631750) (lf 981883680853491756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564859) (lf 1022424877485293588) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 999900282412793878) (lf 136905372803241) (lf 136905372803241)) (lf 3260741)) (node (node (lf 1026913085091496068) (lf 1080959575597416494) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 1022424879901212728) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510795824) (lf 1044942872669356064) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3391859))) (node (node (node (lf 1597587) (lf 98965106884660) (lf 1597587) (lf 1597587)) (node (lf 105015105872015) (lf 9150620990736868098106) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 693632410088325134) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956300009) (lf 972891874627551292) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 783705509597364358) (lf 1144031961552699399) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1107989974287270038) (lf 9150666049822886068324) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1876069) (lf 6125057704176870785044) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 14564139161) (lf 119852807864364) (lf 14564139161) (lf 14564139161)) (node (lf 17181425840) (lf 124804904779802) (lf 17181425840) (lf 17181425840)) (node (lf 13355938164704931299370) (lf 122055857766422) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3342673)) (node (node (lf 15503581351) (lf 8855473078959908634670) (lf 15503581351) (lf 15503581351)) (node (lf 14027415693) (lf 1022424880303865918) (lf 14027415693) (lf 14027415693)) (node (lf 958547) (lf 127558247841824) (lf 958547) (lf 958547)) (lf 3506557))) (node (node (node (lf 1171591) (lf 1080966172666970117) (lf 1171591) (lf 1171591)) (node (lf 16174686383) (lf 1080983764853276750) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 6789149494732342476814) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 11879456911) (lf 1035953267547095140) (lf 11879456911) (lf 11879456911)) (node (lf 1515689) (lf 76972458213388) (lf 1515689) (lf 1515689)) (node (lf 57731273252903) (lf 972858889278554132) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 4228128795) (lf 1117012562409111596) (lf 4228128795) (lf 4228128795)) (node (lf 15369543875) (lf 15234203680) (lf 15369543875) (lf 15369543875)) (node (lf 1941613) (lf 140752387784730) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 15637749927) (lf 981883680853753908) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 140754334384208) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023603) (lf 1153022670817132582) (lf 2023603) (lf 2023603)) (lf 126452897726469))) (node (node (node (lf 1187975) (lf 131948912164869) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 1035953265466703956) (lf 1482805) (lf 1482805)) (node (lf 12765561280206010400794) (lf 1153025967741452302) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 9445881521099733975230)) (node (node (lf 14161207443) (lf 1144050653250650117) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1022421578547707918) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755017) (lf 747680004065984534) (lf 66527500755017) (lf 66527500755017)) (lf 3211577)) (node (node (lf 11208532131) (lf 837765193840148526) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1022413883576811558) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 140749299908640) (lf 7449927759) (lf 7449927759)) (lf 3457383)) (node (node (lf 12550758539) (lf 9372026952319524274228) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1153003977374351372) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 96763197751344) (lf 7852564565) (lf 7852564565)) (lf 125353386082348)))) (node (node (node (node (lf 286739) (lf 981880385338818606) (lf 286739) (lf 286739)) (node (lf 91277957943850287122169870) (lf 9150548933142830039098) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974708232082422267924) (lf 666610816350584846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089207) (lf 8560262128882793775160) (lf 2089207) (lf 2089207))) (node (node (lf 13624270987) (lf 139646433132549) (lf 13624270987) (lf 13624270987)) (node (lf 12819308711) (lf 8486529214475047567450) (lf 12819308711) (lf 12819308711)) (node (lf 14899937488) (lf 999881590580625428) (lf 14899937488) (lf 14899937488)) (lf 3260681)) (node (node (lf 5972893719) (lf 1116991671687872556) (lf 5972893719) (lf 5972893719)) (node (lf 2089151) (lf 124804502618132) (lf 2089151) (lf 2089151)) (node (lf 9150634525732254580904) (lf 140747555176470) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743)) (node (node (lf 1368103) (lf 8412679163596036030510) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 104460248924220) (lf 15638143177) (lf 15638143177)) (node (lf 132507057660081) (lf 140750776483872) (lf 132507057660081) (lf 132507057660081)) (lf 3375481))) (node (node (node (lf 172037) (lf 1035926877187244037) (lf 172037) (lf 172037)) (node (lf 8781505959783715651726) (lf 9372062984415078187066) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 738668406630514702) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238745) (lf 118753430536252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1187857) (lf 1026940570868416602) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9372026979807314968678) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 1153011674492731412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359007)) (node (node (lf 14698111123) (lf 139646433083436) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 124804905009178) (lf 5033730115) (lf 5033730115)) (node (lf 1941707) (lf 855768595756744730) (lf 1941707) (lf 1941707)) (lf 3473749)) (node (node (lf 3288670247) (lf 9372026949020989390894) (lf 3288670247) (lf 3288670247)) (node (lf 129756332376260) (lf 1022431477776384068) (lf 129756332376260) (lf 129756332376260)) (node (lf 974899) (lf 1153018272636338212) (lf 974899) (lf 974899)) (lf 3408255))) (node (node (node (lf 335879) (lf 1116994971229945914) (lf 335879) (lf 335879)) (node (lf 1466419) (lf 1117018059967332430) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 999895883829346318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 208914994790460) (lf 1153035867104346182) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14027202705) (lf 1117018059967332359) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 1022431474018287628) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 1153025968144105492) (lf 131407277777063) (lf 131407277777063)) (lf 3408175)) (node (node (lf 1812127759) (lf 1117018059967332396) (lf 1812127759) (lf 1812127759)) (node (lf 47834058006599) (lf 124809065988128) (lf 47834058006599) (lf 47834058006599)) (node (lf 893029) (lf 122056796831776) (lf 893029) (lf 893029)) (lf 3195229)) (node (node (lf 12416589993) (lf 1144013269855010868) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434569) (lf 140754334449752) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 999907980068044838) (lf 1859795) (lf 1859795)) (lf 95666571690028))) (node (node (node (lf 1253521) (lf 136348368306254) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 1080990361923141716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868874) (lf 7969885230639977381902) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249067257)) (node (node (lf 10182836929063844724740) (lf 810743593928343596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 1022435872199081998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642313) (lf 855766396733489174) (lf 66528037642313) (lf 66528037642313)) (lf 3326265)) (node (node (lf 8338730055520019054755) (lf 8486340039101441851438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022435873809694758) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 122058139172896) (lf 7449731119) (lf 7449731119)) (lf 3342697)) (node (node (lf 33538124898341) (lf 1026922976333381690) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 122055186186252) (lf 6107586579) (lf 6107586579)) (node (lf 16712114357) (lf 1153025970023153712) (lf 16712114357) (lf 16712114357)) (lf 131948911886343)))) (node (node (node (node (lf 1138823) (lf 1080959577141149742) (lf 1138823) (lf 1138823)) (node (lf 105015240155307) (lf 8855419042361449857082) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 675618011578810382) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 140752388030520) (lf 2039929) (lf 2039929))) (node (node (lf 9887652990688889487364) (lf 981902375571374166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819259543) (lf 8855473103149164445786) (lf 12819259543) (lf 12819259543)) (node (lf 827491) (lf 828743699054985236) (lf 827491) (lf 827491)) (lf 3244301)) (node (node (lf 3825475609) (lf 963872580610506796) (lf 3825475609) (lf 3825475609)) (node (lf 140200551866543) (lf 124804636344342) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 7969885235038023893014) (lf 893027) (lf 893027)) (lf 3440975)) (node (node (lf 10847144904496058220550) (lf 8412697177994545545262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 114355853721660) (lf 6107521091) (lf 6107521091)) (node (lf 9445818464107210014928) (lf 1044949469739221024) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473785))) (node (node (node (lf 1220741) (lf 102263641718842) (lf 1220741) (lf 1220741)) (node (lf 62125695688749) (lf 139646433132622) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191327264458147414166) (lf 855761998686978062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 127558247841852) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957263) (lf 1080983766396960858) (lf 5435957263) (lf 5435957263)) (node (lf 1405189058262892584) (lf 1022395190134030348) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 128108474179749) (lf 792714904452071444) (lf 128108474179749) (lf 128108474179749)) (lf 3277089)) (node (node (lf 981886983751221386) (lf 136347495596076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 1044959918455324698) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 1153012774407028762) (lf 1958091) (lf 1958091)) (lf 3424599)) (node (node (lf 3825541157) (lf 7896044232040197341236) (lf 3825541157) (lf 3825541157)) (node (lf 129755929673868) (lf 140752723673156) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023669) (lf 1153025969217847332) (lf 2023669) (lf 2023669)) (lf 3539327))) (node (node (node (lf 598021) (lf 9060384846) (lf 598021) (lf 598021)) (node (lf 12550840499) (lf 1144046255204073550) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 999900281875922958) (lf 14564384921) (lf 14564384921)) (node (lf 210015244697710) (lf 140752388145222) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1812111379) (lf 1117019160351539302) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1022399588314824718) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 1153040261795479572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569)) (node (node (lf 1288063580436119574) (lf 1117024657037197356) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 98530627489893313900199942) (lf 17181925408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 1044926379994693664) (lf 1974509) (lf 1974509)) (lf 3391845)) (node (node (lf 3154485291) (lf 8855419039062914973748) (lf 3154485291) (lf 3154485291)) (node (lf 12396716465226540187664) (lf 17181925598) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007157) (lf 1153040263003439142) (lf 2007157) (lf 2007157)) (lf 102258474057735))) (node (node (node (lf 1646745) (lf 139647037456462) (lf 1646745) (lf 1646745)) (node (lf 101716973740181) (lf 1144046255204073556) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 7969930266636251168782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018097)) (node (node (lf 12147957909) (lf 1026916379263352876) (lf 12147957909) (lf 12147957909)) (node (lf 4094124085) (lf 140752723230734) (lf 4094124085) (lf 4094124085)) (node (lf 108807751488355205487591464) (lf 140747554947094) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473723)) (node (node (lf 88253503491431971867082756) (lf 95663149400110) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 96763667513392) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 14898659360) (lf 17114718439) (lf 17114718439)) (lf 3539307)) (node (node (lf 33538124849165) (lf 1144016568389845050) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 1153012773467504652) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 1153040263674527792) (lf 8523817079) (lf 8523817079)) (lf 139646432804869))))) (node (node (node (node (node (lf 548869) (lf 95666571952174) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1080966172667183162) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 140746884087820) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 140749836877880) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812045835) (lf 126450682986501) (lf 1812045835) (lf 1812045835)) (node (lf 828761849185206420) (lf 9371927891819419615318) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114587351) (lf 122055320895502) (lf 17114587351) (lf 17114587351)) (lf 3416479)) (node (node (lf 10256777027746147745798) (lf 98961281417260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705583) (lf 1022418280415428628) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789388489) (lf 999895884366217238) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 125906229436579) (lf 1144009971320078382) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 140754334122032) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 936856480001851424) (lf 62129454063665) (lf 62129454063665)) (lf 3457393))) (node (node (node (lf 1335435) (lf 1144009971924451374) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 9150611983537613340730) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 7969669057857863204878) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 140750642249788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1171471) (lf 1117010363385823237) (lf 1171471) (lf 1171471)) (node (lf 16577257623) (lf 9372063002007264231514) (lf 16577257623) (lf 16577257623)) (node (lf 1892579) (lf 81370034733076) (lf 1892579) (lf 1892579)) (lf 3227925)) (node (node (lf 14563877015) (lf 1116994970222805036) (lf 14563877015) (lf 14563877015)) (node (lf 12752191664) (lf 124804636835862) (lf 12752191664) (lf 12752191664)) (node (lf 909355) (lf 1153035863883120662) (lf 909355) (lf 909355)) (lf 3244369)) (node (node (lf 11745419427) (lf 8855464071760653877294) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 127558583386172) (lf 14698504387) (lf 14698504387)) (node (lf 9445818463007429755056) (lf 140751984590880) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3416479))) (node (node (node (lf 188423) (lf 981886982274367546) (lf 188423) (lf 188423)) (node (lf 11216124826914660876304) (lf 1117010363385823310) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106603593) (lf 140747018076174) (lf 48934106603593) (lf 48934106603593)) (node (lf 9187586568371679461560) (lf 140750239793214) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5436088337) (lf 1144034161046044762) (lf 5436088337) (lf 5436088337)) (node (lf 12416622761) (lf 1022408384273760268) (lf 12416622761) (lf 12416622761)) (node (lf 9003056068993060733092) (lf 828743701471100948) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861)) (node (node (lf 1212556) (lf 1144031961552699436) (lf 1212556) (lf 1212556)) (node (lf 11953868501719538221060) (lf 138000520839200) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056363) (lf 999903581216161818) (lf 2056363) (lf 2056363)) (lf 3342681)) (node (node (lf 11342766245) (lf 9371783757939645825076) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806735) (lf 1022435876628267088) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056439) (lf 1153018272770555942) (lf 2056439) (lf 2056439)) (lf 9060384773))) (node (node (node (lf 598041) (lf 125353386082382) (lf 598041) (lf 598041)) (node (lf 1466515) (lf 1080983764853276756) (lf 1466515) (lf 1466515)) (node (lf 1558296054712647754) (lf 140747018305550) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 140203773386943) (lf 140751984623704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 1144046255204073477) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 1022413881966198798) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 62129454243941) (lf 7010456384819777716246) (lf 62129454243941) (lf 62129454243941)) (lf 3424565)) (node (node (lf 2617548835) (lf 9150395804158429397038) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 124805576097828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 972874282441244704) (lf 7584211023) (lf 7584211023)) (lf 3359079)) (node (node (lf 12550791339) (lf 9371972909123995729972) (lf 12550791339) (lf 12550791339)) (node (lf 16174948497) (lf 1152999579327774732) (lf 16174948497) (lf 16174948497)) (node (lf 958565) (lf 8560118009296671146032) (lf 958565) (lf 958565)) (lf 117656804573228)))) (node (node (node (node (lf 548871) (lf 963865983540641797) (lf 548871) (lf 548871)) (node (lf 34637770711055) (lf 8412679170193105797178) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132995510293) (lf 999907978323214348) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040055) (lf 1153030368606601272) (lf 2040055) (lf 2040055))) (node (node (lf 10403029131) (lf 136347495596037) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 9150666042126304673878) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248805081) (lf 1153049057485979662) (lf 17248805081) (lf 17248805081)) (lf 3178761)) (node (node (lf 1677910037) (lf 1026919677798285356) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 1022425976996937748) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 1153022669743390742) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509)) (node (node (lf 8412526037914533249156) (lf 1116988373153251374) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1022435875017654328) (lf 15638012101) (lf 15638012101)) (node (lf 132507192074417) (lf 140750642249760) (lf 132507192074417) (lf 132507192074417)) (lf 3424627))) (node (node (node (lf 1597603) (lf 963869285364187188) (lf 1597603) (lf 1597603)) (node (lf 7010555477762724118670) (lf 9371981919621785370682) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 7010456380421731205134) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299993) (lf 122059749982268) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 79174434898054) (lf 1144031962157006934) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107986675349635222) (lf 9372026978707803340900) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731139018789) (lf 6493992585651732906004) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 1269787) (lf 125351037091884) (lf 1269787) (lf 1269787)) (node (lf 140750240546992) (lf 1022407285701640218) (lf 140750240546992) (lf 140750240546992)) (node (lf 1958125) (lf 1044957169407819798) (lf 1958125) (lf 1958125)) (lf 3375445)) (node (node (lf 8486285992611741450374) (lf 9150620984139798331438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513093) (lf 1044959920871243838) (lf 15906513093) (lf 15906513093)) (node (lf 958515) (lf 17181687840) (lf 958515) (lf 958515)) (lf 3539325))) (node (node (node (lf 1237127) (lf 1080966172666970119) (lf 1237127) (lf 1237127)) (node (lf 16174686377) (lf 1117012562409111630) (lf 16174686377) (lf 16174686377)) (node (lf 66526426865737) (lf 999890386271125518) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 1153040265016705092) (lf 2056411) (lf 2056411))) (node (node (lf 14026940559) (lf 1035953267681312868) (lf 14026940559) (lf 14026940559)) (node (lf 1515673) (lf 1022421578413490188) (lf 1515673) (lf 1515673)) (node (lf 108203214782563847118798918) (lf 81370034962452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247)) (node (node (lf 2214780943) (lf 1144034160575987756) (lf 2214780943) (lf 2214780943)) (node (lf 15369576645) (lf 124807723647008) (lf 15369576645) (lf 15369576645)) (node (lf 7584194661) (lf 1153049058291286042) (lf 7584194661) (lf 7584194661)) (lf 3473755)) (node (node (lf 11879653541) (lf 1026919677798547508) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758518798) (lf 124809066020952) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056419) (lf 91265639612454) (lf 2056419) (lf 2056419)) (lf 131950455947269))) (node (node (node (lf 1253511) (lf 131950321729614) (lf 1253511) (lf 1253511)) (node (lf 33538930286643) (lf 1080989262411497556) (lf 33538930286643) (lf 33538930286643)) (node (lf 1558295504352788506) (lf 7305793436785970806798) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 9445881521099197104318)) (node (node (lf 12013756563) (lf 1144050653720461432) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1022424877082640398) (lf 105015911211163) (lf 105015911211163)) (node (lf 66528037642341) (lf 792716001010778134) (lf 66528037642341) (lf 66528037642341)) (lf 3227961)) (node (node (lf 11476967587) (lf 7896044228741662457902) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 91266109374502) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 101159096746016) (lf 7449927727) (lf 7449927727)) (lf 3506535)) (node (node (lf 837765199679471754) (lf 9372062981116543303732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839167571) (lf 747674506507845644) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 122057602334768) (lf 7852564533) (lf 7852564533)) (lf 126450682658821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035923578652311557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 9371909862027747311674) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726246480931749908) (lf 999880490666328078) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 1153040264211398712) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 139646433132551) (lf 11476885643) (lf 11476885643)) (node (lf 12819308695) (lf 8855464095949909688410) (lf 12819308695) (lf 12819308695)) (node (lf 17181688024) (lf 1153003977911222292) (lf 17181688024) (lf 17181688024)) (lf 3293449)) (node (node (lf 2214797333) (lf 1144013269854748716) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 140752723279892) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579047833768) (lf 999903580947726358) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511)) (node (node (lf 56628003282983) (lf 8855401021365870575662) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 107758783856700) (lf 1663051) (lf 1663051)) (node (lf 141303419314385) (lf 972891874627551264) (lf 141303419314385) (lf 141303419314385)) (lf 3408249))) (node (node (node (lf 303109) (lf 1116991671687872517) (lf 303109) (lf 303109)) (node (lf 8781505959783715618958) (lf 119852807913550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068439) (lf 792711602964267022) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641107641) (lf 122060286918716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973581) (lf 1035947767908483077) (lf 1140973581) (lf 1140973581)) (node (lf 66524279119913) (lf 9372063008604333998182) (lf 66524279119913) (lf 66524279119913)) (node (lf 130307766132901) (lf 747678908178284564) (lf 130307766132901) (lf 130307766132901)) (lf 3490079)) (node (node (lf 12550627467) (lf 119852807913516) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 1022424877887946778) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 122056125710362) (lf 1941675) (lf 1941675)) (lf 3490133)) (node (node (lf 3825541159) (lf 9372062977818008420398) (lf 3825541159) (lf 3825541159)) (node (lf 114362766885004) (lf 1022435875822960708) (lf 114362766885004) (lf 114362766885004)) (node (lf 811091) (lf 90166127984676) (lf 811091) (lf 811091)) (lf 3441023))) (node (node (node (lf 139269) (lf 1144016568389681157) (lf 139269) (lf 139269)) (node (lf 3959857203) (lf 1144039658134208590) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601361141784) (lf 1153018271159943182) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 208914994659388) (lf 8560262136579375169606) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 936845489248256140) (lf 1117018060974129252) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16711622837) (lf 1044959917515800588) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 999906879348441108) (lf 128108608413863) (lf 128108608413863)) (lf 3440943)) (node (node (lf 4228079639) (lf 1144039658134208556) (lf 4228079639) (lf 4228079639)) (node (lf 56630151028807) (lf 15234465824) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693613) (lf 1044925280483049504) (lf 7315693613) (lf 7315693613)) (lf 3318163)) (node (node (lf 15637815465) (lf 8855401024664405458996) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434513) (lf 127558583386204) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859763) (lf 1153030367398641702) (lf 1859763) (lf 1859763)) (lf 98959536521221))) (node (node (node (lf 1384593) (lf 136348502523982) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 1117019159478976596) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331868826) (lf 999907978457432078) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249067249)) (node (node (lf 10182981044251920580612) (lf 837765192095219756) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 124804099964942) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642281) (lf 936831191234117654) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 1351717) (lf 8855274920576303972398) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 124805710577702) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 1044936275599491104) (lf 16175194343) (lf 16175194343)) (lf 3359083)) (node (node (lf 33538393350181) (lf 1035930175722340410) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1044912086343483404) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 1153029268558086192) (lf 16443547829) (lf 16443547829)) (lf 131950455947308)))) (node (node (node (node (lf 1204359) (lf 1116988373152940037) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 9150566947541339553850) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 6124994650483552600078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440295481) (lf 891817184522125372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1206973497100812292) (lf 1026938369496236037) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12013854871) (lf 9150621008329054142554) (lf 12013854871) (lf 12013854871)) (node (lf 843875) (lf 81367887249428) (lf 843875) (lf 843875)) (lf 3260685)) (node (node (lf 5972959257) (lf 981886979388424236) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 82470016352278) (lf 12819308721) (lf 12819308721)) (node (lf 893003) (lf 999907978994302998) (lf 893003) (lf 893003)) (lf 3457359)) (node (node (lf 10847144907794660253702) (lf 8855419035764380090414) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12175256455500754599946) (lf 118753900298300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464107210014896) (lf 140751447654432) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3187075))) (node (node (node (lf 1351813) (lf 102263507550266) (lf 1351813) (lf 1351813)) (node (lf 62125695688745) (lf 981902372551442510) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 936826793187606542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 17181687868) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731789) (lf 1117012562409111557) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 1022399588180606988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134705543946405) (lf 8560081965106489327636) (lf 134705543946405) (lf 134705543946405)) (lf 3178789)) (node (node (lf 10403094669) (lf 139646433132588) (lf 10403094669) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 140754333941786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 999895884634652698) (lf 1958059) (lf 1958059)) (lf 3473751)) (node (node (lf 7046766629) (lf 8043618184630142189620) (lf 7046766629) (lf 7046766629)) (node (lf 129756332327052) (lf 1022435875957178438) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056437) (lf 1153030367264423972) (lf 2056437) (lf 2056437)) (lf 9060057093))) (node (node (node (lf 204817) (lf 117656804573262) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 1144050653250650190) (lf 12148170915) (lf 12148170915)) (node (lf 16711885001) (lf 1153022669206519822) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884563640382) (lf 1153049061244076102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422740499) (lf 1117019160485757030) (lf 3422740499) (lf 3422740499)) (node (lf 33539064487979) (lf 1022401787338113038) (lf 33539064487979) (lf 33539064487979)) (node (lf 8781695141208057757862) (lf 140747421220884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244337)) (node (node (lf 1288063580436119566) (lf 1144046255204073516) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 98531217821732469624815622) (lf 1022408385884373028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 140748628738080) (lf 1941733) (lf 1941733)) (lf 3424613)) (node (node (lf 3959791659) (lf 9150566944242804670516) (lf 3959791659) (lf 3959791659)) (node (lf 1513271052884049936) (lf 140753059471464) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 991349) (lf 140752387883046) (lf 991349) (lf 991349)) (lf 5234851845))) (node (node (node (lf 1646761) (lf 117656804573268) (lf 1646761) (lf 1646761)) (node (lf 99517816152213) (lf 1144050653250650196) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241869909) (lf 999913476015652878) (lf 6241869909) (lf 6241869909)) (lf 17249018097)) (node (node (lf 810731505810817156) (lf 1035923578652311596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124077) (lf 140754333843470) (lf 4094124077) (lf 4094124077)) (node (lf 132506789404901) (lf 1153011674626949142) (lf 132506789404901) (lf 132506789404901)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 963865983540903982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1022424879364341808) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 17180360736) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 90673421238059478307651620) (lf 963872580610719802) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 1153018271025725452) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 140749300269104) (lf 8121147495) (lf 8121147495)) (lf 139646432804871))))) (node (node (node (node (node (lf 90119) (lf 95663149137925) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 1116994970223018042) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076869) (lf 1153025967607234572) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114800375) (lf 8560145035292481929272) (lf 17114800375) (lf 17114800375))) (node (node (lf 2885787659) (lf 126452897726548) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296319140) (lf 9371972927815693402198) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699612375) (lf 140747018567694) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 14429659287) (lf 98961684070444) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 81370504724500) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899593) (lf 1153018271696814102) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 125906229469349) (lf 981880382318870574) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 101161714024504) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992464) (lf 972885277557686304) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3482023))) (node (node (node (lf 1597579) (lf 98965106835508) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 9371972912422530613306) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 999881590177972238) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 122059078811708) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3154255887) (lf 1117010364392734806) (lf 3154255887) (lf 3154255887)) (node (lf 855785096216887446) (lf 9150621013826612281444) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859779) (lf 122055723057172) (lf 1859779) (lf 1859779)) (lf 3277077)) (node (node (lf 12416393365) (lf 1144016568389681196) (lf 12416393365) (lf 12416393365)) (node (lf 140750240546992) (lf 1044959918186889238) (lf 140750240546992) (lf 140750240546992)) (node (lf 811083) (lf 999917874599100438) (lf 811083) (lf 811083)) (lf 3260753)) (node (node (lf 127005338427555) (lf 9150611976940543574062) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504331) (lf 17180680252) (lf 14698504331) (lf 14698504331)) (node (lf 974965) (lf 14898921504) (lf 974965) (lf 974965)) (lf 3441021))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 11879702697) (lf 1144031961552699470) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882133) (lf 7305649321597894688782) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302006923448) (lf 140752388079678) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5436219409) (lf 1144034160575987719) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 1022413881831981068) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 1153022669609173012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 2214813719) (lf 1026940568519524396) (lf 2214813719) (lf 2214813719)) (node (lf 11953940559313576148996) (lf 124806918242336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1663147) (lf 1153025968546758682) (lf 1663147) (lf 1663147)) (lf 3359067)) (node (node (lf 11879653543) (lf 1116991671688085556) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 1044959922079203408) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023651) (lf 828753597075750950) (lf 2023651) (lf 2023651)) (lf 117656804573189))) (node (node (node (lf 598057) (lf 126450682937349) (lf 598057) (lf 598057)) (node (lf 12550824099) (lf 1117012562409111636) (lf 12550824099) (lf 12550824099)) (node (lf 1558296054712647706) (lf 999903580410855438) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 9445881521099734106334) (lf 140752388292696) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10403111059) (lf 1144046255204073479) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 1022418280012775438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66527500755045) (lf 999883789738131478) (lf 66527500755045) (lf 66527500755045)) (lf 3473717)) (node (node (lf 2885984291) (lf 9371756733043346669614) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789254) (lf 1022424878559035428) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 122057602236448) (lf 7584210991) (lf 7584210991)) (lf 3408231)) (node (node (lf 11745452171) (lf 9150620987438333214772) (lf 11745452171) (lf 11745452171)) (node (lf 16174948553) (lf 6051198665889813790732) (lf 16174948553) (lf 16174948553)) (node (lf 958549) (lf 1153022671488221232) (lf 958549) (lf 958549)) (lf 119855693643820)))) (node (node (node (node (lf 286731) (lf 963865986829303854) (lf 286731) (lf 286731)) (node (lf 91276186993368266130636814) (lf 8486466146488078221370) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632900) (lf 8560262104693537964044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1153035866164822072) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403045515) (lf 136347495596039) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296204436) (lf 9372026971011221946454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17248805073) (lf 675621310113693716) (lf 17248805073) (lf 17248805073)) (lf 3211529)) (node (node (lf 2214797335) (lf 1035926877187244076) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 1022431474555158548) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579048063144) (lf 855766396733718550) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 1026919682161262724) (lf 1144009971320127534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335817) (lf 1044959920468590648) (lf 14564335817) (lf 14564335817)) (node (lf 132507191877809) (lf 936857579513495584) (lf 132507191877809) (lf 132507191877809)) (lf 3473779))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285317) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 9150666026733141884986) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631447) (lf 999883789201260558) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 1044949469739221052) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95667176464518) (lf 1026940568519524357) (lf 95667176464518) (lf 95667176464518)) (node (lf 1107989974287171734) (lf 9372063007504822370404) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678076773038304280644) (lf 7231862348601457147924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 6107389979) (lf 131948912164908) (lf 6107389979) (lf 6107389979)) (node (lf 17181376688) (lf 1022418280818081818) (lf 17181376688) (lf 17181376688)) (node (lf 1941731) (lf 140752387751958) (lf 1941731) (lf 1941731)) (lf 3391829)) (node (node (lf 1384489) (lf 9371981913024715604014) (lf 1384489) (lf 1384489)) (node (lf 14027366541) (lf 140750239850558) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 140753058463776) (lf 974947) (lf 974947)) (lf 3359103))) (node (node (node (lf 1368199) (lf 1080966174210916410) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 1144034160575987790) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1153012773601722382) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056379) (lf 140750642446404) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 1080989262411497477) (lf 11879456909) (lf 11879456909)) (node (lf 2039993) (lf 1022424876948422668) (lf 2039993) (lf 2039993)) (node (lf 108203214782563847118798886) (lf 140747420958740) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325)) (node (node (lf 4228128791) (lf 1035953265466703916) (lf 4228128791) (lf 4228128791)) (node (lf 1026930679425286276) (lf 124807857881120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 925805) (lf 828752495148040224) (lf 925805) (lf 925805)) (lf 3490139)) (node (node (lf 12416524453) (lf 1080962874132299828) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 1044959922616074328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 140748628918310) (lf 2056403) (lf 2056403)) (lf 136348502523909))) (node (node (node (lf 1384583) (lf 131950455947342) (lf 1384583) (lf 1384583)) (node (lf 33538930286629) (lf 1117018059967332436) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245066907) (lf 8560172033800502018062) (lf 122610245066907) (lf 122610245066907)) (lf 9408965512754617893054)) (node (node (lf 14161240211) (lf 1144050653250650119) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1022425976594284558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500738633) (lf 828744798566613014) (lf 66527500738633) (lf 66527500738633)) (lf 3277113)) (node (node (lf 12013838499) (lf 8043618181331607306286) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 1022424878693253158) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 936849882931986464) (lf 8523735119) (lf 8523735119)) (lf 3211625)) (node (node (lf 26941055131685) (lf 102260219166778) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 792710503452639244) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 140749300006960) (lf 7852433461) (lf 7852433461)) (lf 126452897726508)))) (node (node (node (node (lf 1138821) (lf 1035923580867362862) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 8412697184591615311930) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1153002877996924942) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 140749837140024) (lf 2023655) (lf 2023655))) (node (node (lf 13624369291) (lf 139647037456468) (lf 13624369291) (lf 13624369291)) (node (lf 12416508055) (lf 9150612001129799385178) (lf 12416508055) (lf 12416508055)) (node (lf 17181688016) (lf 738671705165398036) (lf 17181688016) (lf 17181688016)) (lf 3326217)) (node (node (lf 3825410069) (lf 102259816349740) (lf 3825410069) (lf 3825410069)) (node (lf 12819325103) (lf 140754333892628) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052578913616040) (lf 1153025968278323222) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663)) (node (node (lf 10846892702916925472774) (lf 9150548926545760272430) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107553867) (lf 124807723647036) (lf 6107553867) (lf 6107553867)) (node (lf 141303419314353) (lf 114355383959584) (lf 141303419314353) (lf 141303419314353)) (lf 3424633))) (node (node (node (lf 565253) (lf 1116991671687872519) (lf 565253) (lf 565253)) (node (lf 8781505959233624260750) (lf 131948912214094) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 828740400520101902) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 140751984590908) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731791) (lf 1035947770123173978) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119897) (lf 9372063014101892137072) (lf 66524279119897) (lf 66524279119897)) (node (lf 134705812644037) (lf 1153012774004375572) (lf 134705812644037) (lf 134705812644037)) (lf 3211553)) (node (node (lf 14698111115) (lf 125351037141036) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 1022435873004388378) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 140747823382554) (lf 1958115) (lf 1958115)) (lf 3359063)) (node (node (lf 7046766631) (lf 837768491972378676) (lf 7046766631) (lf 7046766631)) (node (lf 1062963874826322060) (lf 124809469526084) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 679987) (lf 140748494700580) (lf 679987) (lf 679987)) (lf 3473791))) (node (node (node (lf 204805) (lf 1144016568994218042) (lf 204805) (lf 204805)) (node (lf 3959840803) (lf 1144040757645852750) (lf 3959840803) (lf 3959840803)) (node (lf 14564384969) (lf 7305739393590442262542) (lf 14564384969) (lf 14564384969)) (node (lf 1711431637323710524) (lf 1153040265150922822) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1204243) (lf 1144039658134208517) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 140754333827084) (lf 16711622825) (lf 16711622825)) (node (lf 135805189808295) (lf 1153029266679037972) (lf 135805189808295) (lf 135805189808295)) (lf 3457327)) (node (node (lf 4228079631) (lf 1117019159478976556) (lf 4228079631) (lf 4228079631)) (node (lf 56630687899719) (lf 127558583386144) (lf 56630687899719) (lf 56630687899719)) (node (lf 892973) (lf 140748494503968) (lf 892973) (lf 892973)) (lf 3514795)) (node (node (lf 15637881001) (lf 9150548929844295155764) (lf 15637881001) (lf 15637881001)) (node (lf 1513254010252492816) (lf 17181728860) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1728691) (lf 999913477626265638) (lf 1728691) (lf 1728691)) (lf 98959536521223))) (node (node (node (lf 1646737) (lf 139646433083397) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337380) (lf 1144040757645852756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126021967331803290) (lf 8560181040999756775438) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249067249)) (node (node (lf 10182981059645284720644) (lf 95663149137964) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227823600260169882) (lf 138003608616974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807456308923179341512744) (lf 972859988789952534) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803)) (node (node (lf 29140078370853) (lf 9150422825756193669166) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 1044959919260631078) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 140749836845088) (lf 17114734831) (lf 17114734831)) (lf 3391851)) (node (node (lf 26941055082509) (lf 1080966172667134010) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 140746883858444) (lf 14430134467) (lf 14430134467)) (node (lf 136355885383860) (lf 1153030368069730352) (lf 136355885383860) (lf 136355885383860)) (lf 136347495268357)))) (node (node (node (node (lf 1335431) (lf 1116988374025961518) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 9371927876426256826426) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788950) (lf 675618013457858574) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 140750239547452) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1206988890464952324) (lf 1035945571099918422) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12819161239) (lf 9371981937213971415130) (lf 12819161239) (lf 12819161239)) (node (lf 811075) (lf 882786895388737556) (lf 811075) (lf 811075)) (lf 3326221)) (node (node (lf 5973155865) (lf 1026922976333217836) (lf 5973155865) (lf 5973155865)) (node (lf 17248542905) (lf 1022424877619511318) (lf 17248542905) (lf 17248542905)) (node (lf 892971) (lf 1153030366324899862) (lf 892971) (lf 892971)) (lf 3490127)) (node (node (lf 10847144907794593103878) (lf 9150566940944269787182) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 6644531260) (lf 1663171) (lf 1663171)) (node (lf 8892402629997261095088) (lf 118753430536224) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3219847))) (node (node (node (lf 1613957) (lf 102263641767994) (lf 1613957) (lf 1613957)) (node (lf 62125695688721) (lf 1026938369496236110) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 972855590743441422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 140753058463804) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288473613) (lf 1117012563281772634) (lf 3288473613) (lf 3288473613)) (node (lf 1405189058262794264) (lf 1022401787203895308) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9003074085041039229124) (lf 1153018271562596372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 10335977612) (lf 1026938369496236076) (lf 10335977612) (lf 10335977612)) (node (lf 1613893) (lf 124805575901216) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 1153018271965249562) (lf 1859787) (lf 1859787)) (lf 3490135)) (node (node (lf 3825606697) (lf 8486340042399976734772) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139655) (lf 124807858061382) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007267) (lf 1153049058962374692) (lf 2007267) (lf 2007267)) (lf 95666571689989))) (node (node (node (lf 335889) (lf 119852807864325) (lf 335889) (lf 335889)) (node (lf 12148170899) (lf 981902372551442516) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 855761998687207438) (lf 16711884953) (lf 16711884953)) (node (lf 210015244697662) (lf 122059750080592) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10134659219) (lf 1144040758250029158) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487963) (lf 124804099473422) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076843046387410583718) (lf 140752387735572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309873)) (node (node (lf 1288063580436086798) (lf 1144050653250650156) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 127008023044291) (lf 1022413883442593828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 828759092217905184) (lf 1957999) (lf 1957999)) (lf 3457381)) (node (node (lf 3959808043) (lf 9371927873127721943092) (lf 3959808043) (lf 3959808043)) (node (lf 1712329) (lf 639588115048153100) (lf 1712329) (lf 1712329)) (node (lf 8121131109) (lf 1153049059096592422) (lf 8121131109) (lf 8121131109)) (lf 9060335660))) (node (node (node (lf 7379454317793767374980) (lf 119852807913477) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 8412697199984778100822) (lf 101716973625493) (lf 101716973625493)) (node (lf 191321265094740) (lf 1153035863346249742) (lf 191321265094740) (lf 191321265094740)) (lf 2105593)) (node (node (lf 1237015) (lf 1080959575597105196) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1022401787740766228) (lf 4094074925) (lf 4094074925)) (node (lf 136904835916005) (lf 6789149499130388987926) (lf 136904835916005) (lf 136904835916005)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 1026916379263615022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 1044959919931719728) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 936853181466918944) (lf 17114718383) (lf 17114718383)) (lf 3375473)) (node (node (lf 90673421184014633310388236) (lf 981886979388637242) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 981902380672499858) (lf 7231952416195958210572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 140752387964976) (lf 8121147479) (lf 8121147479)) (lf 139647037456428))))) (node (node (node (node (node (lf 155655) (lf 95666437783598) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 1144016568389894202) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076821) (lf 7969876222341210996748) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 7969876246530466807864) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 131948912214021) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 9150621006130030886998) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139652943790294) (lf 1044957168870948878) (lf 139652943790294) (lf 139652943790294)) (lf 3547567)) (node (node (lf 14429642899) (lf 963869282075574316) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 124804502355988) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803273) (lf 7969822184643240591382) (lf 136905372803273) (lf 136905372803273)) (lf 3227973)) (node (node (lf 810740302977712260) (lf 1026916379263664174) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 124806918275128) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992432) (lf 107758314094624) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359091))) (node (node (node (lf 1335443) (lf 98961684070407) (lf 1335443) (lf 1335443)) (node (lf 105015105904807) (lf 8855473085556978401338) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804653084887) (lf 1153003977508569102) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496542763149099064) (lf 140750776483900) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5301985295) (lf 1144031961552699397) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974287270054) (lf 9371981942711529554020) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1859747) (lf 140747420729364) (lf 1859747) (lf 1859747)) (lf 3293461)) (node (node (lf 14563877013) (lf 5637783596) (lf 14563877013) (lf 14563877013)) (node (lf 17181425848) (lf 140754333909014) (lf 17181425848) (lf 17181425848)) (node (lf 614443) (lf 1153040261929697302) (lf 614443) (lf 614443)) (lf 3293521)) (node (node (lf 15503515811) (lf 9371972905825460846638) (lf 15503515811) (lf 15503515811)) (node (lf 14027415749) (lf 17181925436) (lf 14027415749) (lf 14027415749)) (node (lf 958563) (lf 17180622880) (lf 958563) (lf 958563)) (lf 3473789))) (node (node (node (lf 581639) (lf 1026922976333217797) (lf 581639) (lf 581639)) (node (lf 11879702673) (lf 1026940568519524430) (lf 11879702673) (lf 11879702673)) (node (lf 48934106603545) (lf 1153011674090078222) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854496202495295672) (lf 1153049060707205182) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956877) (lf 1144034161180262490) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 1022418279878557708) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 882786895388966932) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 2214813711) (lf 1080983764853276716) (lf 2214813711) (lf 2214813711)) (node (lf 97926681115941660810297348) (lf 6644269088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023323630321834) (lf 1153035864151556122) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835)) (node (node (lf 12416524455) (lf 1144013269854961716) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 140752723771472) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 8560118003799113007142) (lf 2023635) (lf 2023635)) (lf 119855827861509))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726542) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 1144034160575987796) (lf 12550824083) (lf 12550824083)) (node (lf 1558296054712582170) (lf 8560145012202737745934) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 9445881521099734106302)) (node (node (lf 12013723795) (lf 1144046255808168048) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 78071969841166) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642343) (lf 1153006177068728342) (lf 66528037642343) (lf 66528037642343)) (lf 3178809)) (node (node (lf 3422855203) (lf 837765193437495342) (lf 3422855203) (lf 3422855203)) (node (lf 1035945575395639430) (lf 1044959919126413348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735143) (lf 1044931877552914464) (lf 8523735143) (lf 8523735143)) (lf 3424615)) (node (node (lf 12550758563) (lf 9371981916323250487348) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 999881590043754508) (lf 16174948497) (lf 16174948497)) (node (lf 958517) (lf 972874282441343024) (lf 958517) (lf 958517)) (lf 119855827861548)))) (node (node (node (node (lf 548875) (lf 981880382318559237) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 8855401027962940342330) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632852) (lf 6051198666989325418510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 972878680756518968) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476787339) (lf 136348502523988) (lf 11476787339) (lf 11476787339)) (node (lf 12416606359) (lf 9372062999808240975958) (lf 12416606359) (lf 12416606359)) (node (lf 17248755921) (lf 6789077440436839301140) (lf 17248755921) (lf 17248755921)) (lf 3227913)) (node (node (lf 3825410071) (lf 1080962874132037676) (lf 3825410071) (lf 3825410071)) (node (lf 1564847) (lf 1022435872601735188) (lf 1564847) (lf 1564847)) (node (lf 8855486620552901755048) (lf 122055857504278) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 1026919682362613892) (lf 8043744282121173909550) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638077641) (lf 140754334187576) (lf 15638077641) (lf 15638077641)) (node (lf 132507057856689) (lf 122059078811680) (lf 132507057856689) (lf 132507057856689)) (lf 3252619))) (node (node (node (lf 106501) (lf 1026919677798285319) (lf 106501) (lf 106501)) (node (lf 8781442908838841073806) (lf 9372026955618059157562) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 1153006176531857422) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 140751447654460) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95667109314694) (lf 1026940570734198874) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989973884518550) (lf 9150666050922397696102) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 107598678076773038304280612) (lf 7969732111551181389844) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227927)) (node (node (lf 12550627475) (lf 136347495546924) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 84669039607834) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 1153049058022850582) (lf 2056429) (lf 2056429)) (lf 3424597)) (node (node (lf 2751782949) (lf 9150666020136072118318) (lf 2751782949) (lf 2751782949)) (node (lf 15906513037) (lf 1022425980218163268) (lf 15906513037) (lf 15906513037)) (node (lf 974931) (lf 1153012775078117412) (lf 974931) (lf 974931)) (lf 3383707))) (node (node (node (lf 1630343) (lf 1116994970222804997) (lf 1630343) (lf 1630343)) (node (lf 1080961229026295952) (lf 1035953265466703950) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691760790363645214744) (lf 7674638246268285353998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208914994790492) (lf 8560226107782356140102) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14026940557) (lf 1080989263955099748) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 1022425976460066828) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563297027211302) (lf 8560145015501272629268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522861)) (node (node (lf 4228128783) (lf 1080989262411497516) (lf 4228128783) (lf 4228128783)) (node (lf 1630279) (lf 124808529051680) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 90163980304416) (lf 7584194605) (lf 7584194605)) (lf 3539291)) (node (node (lf 15637749925) (lf 1116991671688134708) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 140752723837016) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1153025969352065062) (lf 2056371) (lf 2056371)) (lf 139647037456389))) (node (node (node (lf 1646727) (lf 136347495546885) (lf 1646727) (lf 1646727)) (node (lf 33538930286613) (lf 1144039658134208596) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245001371) (lf 1153029266276384782) (lf 122610245001371) (lf 122610245001371)) (lf 17249067257)) (node (node (lf 1220629) (lf 1144050653854679160) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 1022431474152505358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500738601) (lf 82467398877206) (lf 66527500738601) (lf 66527500738601)) (lf 3309881)) (node (node (lf 11476983971) (lf 8412553062806469427246) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1022425978204897318) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 972878680487821344) (lf 8523735087) (lf 8523735087)) (lf 3309929)) (node (node (lf 33538393350187) (lf 981886979388588090) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 891789696731185164) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 999903582692556848) (lf 16712114405) (lf 16712114405)) (lf 131948911886341)))) (node (node (node (node (lf 1204357) (lf 1080959575597105157) (lf 1204357) (lf 1204357)) (node (lf 97318524510375) (lf 8486484160886587736122) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587207) (lf 5682272792713718054926) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 1044957171689521208) (lf 2023639) (lf 2023639))) (node (node (lf 1155085) (lf 981902372551442437) (lf 1155085) (lf 1155085)) (node (lf 16577405079) (lf 9371972930014716657754) (lf 16577405079) (lf 16577405079)) (node (lf 17181638864) (lf 792714901499150356) (lf 17181638864) (lf 17181638864)) (lf 3195149)) (node (node (lf 5972893717) (lf 102260219002924) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 1022401787874983958) (lf 17114325179) (lf 17114325179)) (node (lf 909421) (lf 1153029266813255702) (lf 909421) (lf 909421)) (lf 3162443)) (node (node (lf 88859811084653856798556166) (lf 9371909855430677545006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214667) (lf 108858295500860) (lf 5302214667) (lf 5302214667)) (node (lf 132506789224625) (lf 122059749982240) (lf 132506789224625) (lf 132506789224625)) (lf 3449251))) (node (node (node (lf 1155205) (lf 1116991672695062580) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 136347495596110) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 78069352366094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956185273) (lf 17180622908) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473615) (lf 1080983764853276677) (lf 3288473615) (lf 3288473615)) (node (lf 1405154423310975000) (lf 16845135932) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 134705812644005) (lf 7969786154746709934100) (lf 134705812644005) (lf 134705812644005)) (lf 3244321)) (node (node (lf 14698373275) (lf 131948912214060) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 124804905271322) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 1153011674895384602) (lf 2056431) (lf 2056431)) (lf 3408215)) (node (node (lf 3288670245) (lf 837768492375031860) (lf 3288670245) (lf 3288670245)) (node (lf 129756332376204) (lf 1044959921273897028) (lf 129756332376204) (lf 129756332376204)) (node (lf 13651122103079349665842) (lf 8560145024297365651492) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3506559))) (node (node (node (lf 335877) (lf 5637783557) (lf 335877) (lf 335877)) (node (lf 1482931) (lf 1117024657037197390) (lf 1482931) (lf 1482931)) (node (lf 16711885015) (lf 828740402936217614) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 122059078991942) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 1080990363466727526) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 1022398488803180558) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394310) (lf 1153035863748902932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522863)) (node (node (lf 4228046863) (lf 1144040757645852716) (lf 4228046863) (lf 4228046863)) (node (lf 56630687948871) (lf 17181728800) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 828753594659684384) (lf 16175177957) (lf 16175177957)) (lf 3375461)) (node (node (lf 1400875) (lf 9371909858729212428340) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 127558584352872) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 1153035864956862502) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102258474057733))) (node (node (node (lf 1384601) (lf 139646433083399) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 1117024657037197396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126020317460381850) (lf 1153030365788028942) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105599)) (node (node (lf 12147925139) (lf 981880382318559276) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 1044959917650018318) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807751456828358694338600) (lf 122055857274902) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955)) (node (node (lf 55528894341157) (lf 9371783754641110941742) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 140754334040102) (lf 7047028805) (lf 7047028805)) (node (lf 16175194287) (lf 104457765879840) (lf 16175194287) (lf 16175194287)) (lf 3457387)) (node (node (lf 33538393350157) (lf 1116994970222968890) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1153011673955860492) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1153035865627951152) (lf 2023543) (lf 2023543)) (lf 136348502523948)))) (node (node (node (node (lf 1597575) (lf 1116988373152940039) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 8486529196882861523002) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 7010438366023221690382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66527500640313) (lf 972885277557686332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155211) (lf 1080981565829988357) (lf 1155211) (lf 1155211)) (node (lf 16577454247) (lf 9150666044325327929434) (lf 16577454247) (lf 16577454247)) (node (lf 811043) (lf 936830091722489876) (lf 811043) (lf 811043)) (lf 3178773)) (node (node (lf 10268893333) (lf 1035930175722176556) (lf 10268893333) (lf 10268893333)) (node (lf 17248542897) (lf 1022425977131155478) (lf 17248542897) (lf 17248542897)) (node (lf 909411) (lf 7969930271034297679894) (lf 909411) (lf 909411)) (lf 3178833)) (node (node (lf 127004935774371) (lf 9371927869829187059758) (lf 127004935774371) (lf 127004935774371)) (node (lf 1794251) (lf 14898978876) (lf 1794251) (lf 1794251)) (node (lf 9445818464107209818288) (lf 122060286918688) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3375485))) (node (node (node (lf 1105927) (lf 963872580610506757) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 1035945568885194830) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 122055320403982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1153030369009254462) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5435957261) (lf 1117012562409111559) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 124803965255692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 7231952420594004721684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941)) (node (node (lf 1261716) (lf 1080981565829988396) (lf 1261716) (lf 1261716)) (node (lf 55531042021443) (lf 124805710135328) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859755) (lf 1153022670011826202) (lf 1859755) (lf 1859755)) (lf 3227993)) (node (node (lf 7046832169) (lf 8855274923874838855732) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 1044959921408114758) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007251) (lf 6789194543922755797030) (lf 2007251) (lf 2007251)) (lf 98965106622469))) (node (node (node (lf 598033) (lf 119855827861582) (lf 598033) (lf 598033)) (node (lf 1532083) (lf 1026940568519524436) (lf 1532083) (lf 1532083)) (node (lf 1117012018962432152) (lf 78071500079118) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 210015244632126) (lf 140752388227152) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10403094675) (lf 1117024657909678192) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 1022407284896333838) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076870067985174806694) (lf 1153049057888632852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 1288063580033433614) (lf 6862999539014284247086) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 963880284776317062) (lf 1022418281489170468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211047) (lf 855780690384781344) (lf 7584211047) (lf 7584211047)) (lf 3506533)) (node (node (lf 3959775267) (lf 8486529193584326639668) (lf 3959775267) (lf 3959775267)) (node (lf 1974481) (lf 6493893502061884063756) (lf 1974481) (lf 1974481)) (node (lf 8121131093) (lf 828759092486406192) (lf 8121131093) (lf 8121131093)) (lf 5637505029))) (node (node (node (lf 1138699) (lf 119855827861588) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 8486484176279750525014) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070935) (lf 999917874062229518) (lf 14967070935) (lf 14967070935)) (lf 2105585)) (node (node (lf 5838675991) (lf 1116988373152940076) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 124804502126612) (lf 1564735) (lf 1564735)) (node (lf 128108608659625) (lf 7305658333195195957270) (lf 128108608659625) (lf 128108608659625)) (lf 3350935)) (node (node (lf 99517145063587) (lf 1080959575597367342) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512069) (lf 140749300326448) (lf 13490512069) (lf 13490512069)) (node (lf 1144046262788341934) (lf 122058541875232) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408241)) (node (node (lf 90673421238059478307651596) (lf 1026922976333430842) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076883) (lf 8560117989505461846028) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523800679) (lf 936849882932019256) (lf 8523800679) (lf 8523800679)) (lf 837765197262700590))))))
set_option maxRecDepth 524288 in
private def p24240 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c2a886508d9b1e143664f819b6a33341388e029dbf00dc01e83df07753a1e1ca8e748f5b0774743420f846e083a38dc6511dbe1eb2379c7850e351a2634486f28ebb09d4372c75d0f0a1b927bec1af16e93de67be80669eef019c7be809c9ee315d43334f6b87be16622a0c2cd0c1618fa117c22f006e00f42a083b89ed31e143ae4f678ace132a347c78f0d1e019a1ecc3d91ec73d8c0334bc980ce3d9c0bc45cd8eb61e5c3d24537824201f2117cf6b045e173429b859f1ed2170c2dd824d04963a8422e8640843b08740d546ab8f361aaa357c45d00f91736024804f1ef218ec3578bc90b991e263d187890b6d2f265e48bc107822bea2e6c5cd0096013c2e1843b10b62f4420c8bc08d5f012c59343e38782106442d422f9ed63da41f185c30b763ddc3208597045e3a82348c69100cd150e7b886ae845f2f445c185cd0b86150c29b804b009201340278b2715f62ddc1178bc10876081c20c880c8d431e743504f7f92260be44924f7d8d2e1a3239fc73f0f1e3dee35b81609eef18ec2848f771ef3013402585c30b9e0aaa7bbc45d1eeb0f9c03e478b8f2e1e2c2db46e18f461b827b9c78f0e7d3dc63c786b69edf0b34320473b8c06106c39d84ca9edb1c8434bc79d0d2d3dae2dd85c3059a18fa7b4c5c30a6e16ec2838599071a18f27b3c6bd0d191a4634880f30ef61a92768c0671da21d027b1cf630d1d3d9639f8f638f1e1c8a35fc78f0d7d3d86065807c9ebf04a403e424b849a092c03e4f5d83b60bec1714f5b9cea17947acc51b0c9d3d5e17186fd08d53d561f9833906bd1bf637e87010e9d3d4e324860d0af2199a7a8c1db03be05e2176c2ed0ccd1ce63cb87389e9f1d5438e4f4d81a201f27a5c7010df91da63c287688f5b1eb4379865b1e9316c416f4f479d3a1e7a7a2c587046e08b27a1c2fb12213d0609b82f0899f126c2674f3f8bfe159c32c4f3d86ae132a79dc0c901553c3e183856f0f62197a735c38b00f90bce3268e6905e639ac13282671e1d3ce676880669cd319342a281e703d239a279bc6b70dd71e3c3754f359de6276a377c7530ddd3cce269851085db17241764f318ac21962797c5770b3d1dde3bb85288f43183c33246838d061e82344c6890f3e1942178c64d03c60c2c1784f2d83c6151a3a2cf0d0a8d16a633b89ea88cf16a423387450cb21a242d2879f0c9d3c1e3d7874488cf119c23285211e0d3cae2b6865e9e530c247924f278bca273a792c64d04be0bba791c0a718c916a63d687b10d121a0c3cf87470b513b4e0338ed3057d16a623384650a3616a43274f218bca193a78fc64d05e13c76158843d846e0c8a21cc43d0b8e10e278dc64f1dea3c662ff85670cb53c5e0e481c3097d3c5625184a703551dce34487730a511d36294879f0f5e1dca342c6850e993c4e2aa86509d3719341794e959d36193c3cf86890e8a1eb474a4e9b872a15b42d285a90cb23a6c2314f118f461d1a787c3a5074600b2786c3a1073a00b274dce9b0e8d3c2e27184cc9e131d9c3d94f078b5e1962782c4a5094e00b2781c64d06120bc2780c6010cb13bfe2c38efd8f421e8c3bf4efb9cde1df277cc5610cb53bde0f182309deb3b7c3d64ef388f6273a36bc0a704291a1e34386d69dcf097c77347678f2e1d9a778c1dd041d3bbe0ec8239041d3bb629d853705d91dd63ba8528899f0d5c267473b8ed21e1439d4eeb8cc23b6c1074ee98a521d2c3c287769dcf14ec29b830905d93b961f5841a9dc70fcc21f4ee18e8a3b7e3d7879e8dab1e1436a4edd83ba0c0c10a86611db71b543c287b49db302bc056802100e2042276bc0dd01f53b5615e80671da71bb4768c77b0d213b3e13185d701d20aa2268c33306c1088602684d1044206aa146c03b038605a40c542838506170414640e387e611ca070c0e301c2175a766c25905d93b2e30b81089d93095c1544e678c2a399a763c421084e175a762c0ed08da0ff2761cec31b420dec6c94ec386fa0de46cc4ec18072049403e4ebf82d206240c38ebd8be60a1a75dc16903110bae02782ea8deb0bec37a4d899d7636241b98d9885d70cdc1af4227844e0bac0b781ea9d770dec1bb8d828a1b14341b28eb986fe0e041d84eb7809a071c03e4eb5837a0ada759c13b193500360068001037205e2758c46f0a8d3abe1cf85468db31b641204ead9b5a160c6cd4eab863a0c6c6b446d98db21af63ce86bc8e1f1e6c3874ea98c9218147514ea787ba01f2752c6f30df61a24342879f0e9a119423385a90a361952751c57d0626199a750c2d505ae01f274fc38f00f93a763d786f29d371a0c3d84e85893217ac2a98e84897b128425e4e998c2e175a74bc32302e608dc0fd4e838c963a0a74ac56d072a19642d784629d2704b41734e89869200b2740c5e70aaa0bf432846f59d121a243cf8e810dea1a0c748c7b11d1f197432f85a50a2e1942740c2e10b563a02746c7b11d171e8c37a4e898de61eb417085b10cb93a1e12982de9d0b05dc2584e83873e11da740c2e30a3a194273fc25f1cfb19341764e7b8716144a73cc7450e8e1a24341879f0f62193c28b86589cef14a43d887758f461dd273ac3ed08f6118a739c33306fe17bc1a64e71825a0b8a737c7af0f5939b634287b69cd711dc2ea82f29cd311dc1fc83fb0059399e251857b0352137a286c33706cd142e285807b0a19) (q (ReplayFast.packedGroup 6 0xc2473e502782ee17ac257502586124062811c3070cb94086182865f0cba148c2d882e6a03f0c1c80f4fcb87da17e47e54ebd8582095c75e47ad85f21eb280fc56f0cbd4076184901b85820c9a80cc2cd064d405e3088ea2a02b17ec3c5501384c206aa749c30103ba3a4a808c257058e0a12807c0bb0139403609682e4a0170be417d890e9fc70c5c12f86111fc540262a88555129d401e1f684648d0f12a41a245298d0e14a2802c64f1dea19727fbc4571fed400e2f984bc9fdf179c2aa8fee8e5b1cb439b4eed861a19a433585c91dd9400630286689fff0224016466d8afa19b27fec5550c9d3fee0ee8fe69ff30c2c7f44ff78c123fc27fac6051fe13fce222841c9fe317c4169864084b3096474d4fef85fa19527f6c25905dd1e562b887949fd7138426c4fe983c63b327f3c0a70ae208427f2c6950f3d3f8e776866685db15f40f182ec9fc3147c32c4fdf83ce39f2692c48f1fba31fe692814b18fd3f762478d9e8cdb0c4c3364fbf87d63efa7edc55b06993f6609b8e829faf076c12982e49fab09642eb44638bf2176c2314fd38d06193a7e8c5510bc6193a047c08f015d3f3e1f68fca9f3718342bc86649cf30c2c7cd44639cf2118c28d85210c9e3bd432c4fcb8bca11ec7ad8e7908c61ec47e54fcd85a618fa7e5c5210cb13f26270834f09ad3ede77a865082db05b40c342f3826e0bca118c0cb04613ea6199835e9ceb176c2fe8fa9088a39d41a787491f6e135a7e3c1451a293f166cd8d910782310a7e1c0e51d953f061a186ff00cd3efe222841a9f7b17742564fbb87ba125a7dcc7830c421cd43c84fb78eb613843104fb59b46364420c8cf89f67156c1a584bc9f630ac41424faf811a02a27d6c6830f253eae0538c729e9f177427286228ed70754289473d872a0fbc3b2876b1e223d3c39e846b079a054420f4fa987de111473a841b0e721d227d3c08d015d3e966d68da30c3e35d27d1c53908e13e8638283429f3f3b8432a4f9d8aaa19527cdc1e31cf93e660e081b30cc13d6e78886831eb53e5e08186ab0d153e561cf84709f2702340554f918afa1e827bbc3130afa19aa7b3cee10c9d3d4606580ac9e7b1bcc3a54f0b988605346134eef8396063a76ec1d30a1d3b661f68ec5872a118a75fc72f0e913a9606282438d261b7412147af88fe0fcc23847a383ba0b9a3cec1cb030d1e6e0e985128f2f0324056479583b21dc23c7c4450c411e360178f768f0f076c75240918092024239dc49b0e751e1601d8ebe8f07180c79e42ed8c920bb23bdc56f1db91436027850c8cc3126c330477989363d9a10ec04d04391dde0198f508ec71594777475980963b62210c4211d8912b624c84ac81e300c407844cb8936132a0bdc03302f505f6019817c82f300cc0bc4345806a0d121a1c03506850d1e01a8346813300bc04c409b805e026a04ec02f0139040e0218102832f01140cb4199808a06620cac04503290676022819c81eb00c407a419b808a066a079c03101e50d6e023835a86b3011c1ac44cd89361332396c7a30e591d563d187588d2b1ebc34a47358f5e1d8a392c7af0e691ac63d786b08e131dec38446c18ef61b0234dc77b0d351c463bd87248e0f1dec38847018f1e1c1a351c78f0d451b3e38086ce8e7b1d5439e47338eaa1cca359c7550d651dc63c287768edf1e143c1475b8f2e1e52371c7970dc51cbe3cb872e8e1b1e5c3ad46ff8dfe1c323a9c6ff0ee11d0e37f87428e531bfc39447158dfe1c523a8c7530edd1b763a986dc8d931d4c36446c38ea61b0a38bc79d0ea11c163ce870487371e6c1cd40138f36004a362c79b0d8916de3c685b68d2b1e1c2db45298ef214a21cdc7170735019e34a80668d271a4c033468d8d1a019a345c68b00cd1d1e2af849b1e150b8e182812d05c216d417185270b62148c32d87b10f461d1c23544af893212ba258c4990961086602782189ee319247b84f3b80923cea76fc5591dbd3d560278f548f4319243d04ecb80963b2a110c1c504413c5e2508f169daf00e476b44d1809e13427c7c56d1e01038e32580e29d9b19347664ebb83863aea113c093044d3a8e3248ea2835701340d54363809e0d8a1b3c04f06cd0d86027836086bf013c1af4365809e0d92334c6490cd1199e32486668cd7192433546658c921992336c6490cd9062601d818888eb192c23a44738c9611ca17ac64d05e911e6325847888e3192c23844778c9611da0b8c4a702e10cee252833a815f012405744df8946137a084c04b021102b602480ac8153012405440ab809202aa07dc03901f512fe25084be8987128426144dd8946137226dc4a309b5136625184d889af128c26b41878076061a0c7c03b031d062e01d818a831b00ec0c6434d807a0d32177c64d05dd130625084c0898b12842624f15809a3c52754c6711d5139ce01e8e729d4b0bec0968ea51ce13e360fb81f317ed1a06183864680271a0400940918152023c04885469a7334e46ad8147189939b61b184a50672175a38ec53f03d2079c2eb83f787ea0fdc01646618ace133219bc56d07921984736871c84330cdc1b042178432085c1534f8b8aa605dc0fd4f89809e10e2323c56b0bfe1982322c6450b72191a357c45b0d5d35466a88ca504e235c27c3c2cd061e0c927c2c1151da91b7e2f1855109321d5c36f879f096209dc20586549f07) (ReplayFast.packedGroup 6 0x3ce26efc61f1bbd3de67bc911aa24f032c05551258c2a1442855c0270356098c855512387160d32890c38106bd447e094863b0722117a88ec38506bd446e05f809aa233020c04d435986da0d62848d0910211445e14c82a10bad44561c1835ea2271ad40b0511181ba0422887c6110cd141fe023907e802f005c00d807c802b005400c807ca21b424487e510b83aa1442884c0fb04f209fc2eb510788524412835c38b20d543960e190e48d2300c43485105824640ba112c5db0ca1086e10d82250a8d440e2059080a203036413880f0a1ff12dc14650fd824610a408450fb808a43e634986ef056d43de022837109921a4c87ac6c9033143ce21680e9021143c60d7816302f943be0ea81cd097d1c1e3838f3900060d627d4c37f1f513a7e0688e9ea1db00d41ba8f38a1d710645924b87811a3c125b1c2c7105d2c0e5b18b5f170e09cc5814aef816a2bba874c583169d439e2738a689efb02fc04e4b5b96b63df45b3509784e640fa2cac5950a1541b608d8113161d2dd60638b74857f3ce430f86ed057d416604180989e671284253905896c72d8c583826d16012d8e137827116c52d6e0dd81b516b52f260b18bc895a302ec0618ad096fb09f44174b75811202a25b4cb6916fa06c45ba4b69837e06d45b44ed18a96425a539ca6d09c629ca417c4a1094e20ba739c4ab16952c7e0238043163d090e060824291db128425381cf031523461f78464911b1284252834c8ea31d4434948358d8a1a2a417c1cd0315209e5a28b3d04e22bfa25dc1c5035504c609a8131005912d62b085f90cb50a060218281184d10d6768844e86731a4c3778eb485030114626804718ee0ce414a8c5b086a17c42f984b5190212ec1c2837f19160a0463744bb8be617c40228c4d008e31dc31e8c6f105e322c140c61f103e223462384090502305225ac12308560e0c22f4435808a313414a8c5b0672011c63b8ed7182a12d4640812308560e0c22f8e730bde18c4637828d086a322a25aced7182a0114626829518b60ce40238c7709761024637837f096912ee0228c4d104e09c4623828d096e17bc645861f111912d676b8c150672011c63b8e73066618f425a84bb191520be0e48f32903f187c25588d08c7b0ccc1a644bb86720114626829518b6187c4468835081209c46378c4709760d3221acc4704e212ac4174339808a31340238c7715f60ce4091842b0706117c02582a305360a5431f84d31cd90ce60228c4d008e31dc57d8af9067210bc21a906c89ab1a84078433999020114626804718ee0ce426984d519160a7414a81a918d23d4c62d861f103e0c1c4764339808a31340238c7715f62be4151829b0bae0ce41b344d589a6135431e4ed7823e3b5a872c169030d438e0e281d309b93f7e12f8615055109961328fdea1c313140e784bca1bf156c1a484c4a14f177485350dd819a03441da50db8b2216342a350d9873e11d284ed09d0f21435e7db86588b47092c2d0c5a30a5616827b5c5591ed51e0e24d8782a1ab055c61b50d38c9e3b847624fad8c9e3eb431050d1899618841a78441086d3ee62b1849b09ce3ee2867cfad0c49433639a879ea1971e9c3b78584a1930fcc21b50c7834e0aaa7bdc68f1ef543162758620a18711ec74a50c18f661d6c31040e388fe038a852d0a5095d42fe23f8f94a17b429431050bb8cb6148c16f50b98c461d6c3c050b789f615cc2cc50b58aea1e82332c4810cc942ce0e7818ea163095c2eb50af83b60b7a856c4e1046e161a855c6150bad425e2b085f909d6425c32d4fb18f6a1ecc7b4875b095e188c0b98fb0a1531724142509fa13e1ed23aac7550efd415682a87b2a14f13ac25650a58eaa1e4a851ce6f0cb5428612e80f7050d427e3b78586a13b39bc32c509b8bce0be432850999df6196284bcefb0b094256318862d0bad424e1058194a12303a407385d6a0e3422c34543bb824641c21d9c3bb0a620eca847c26503ce3a6a846c0f10d4f0adc37786a6a1030dac19780f321020d0a0cbc4c9032d422e3628195040602a2844c02f017e1a2a843c06500c2017439f844ea10b09f407d50838a5614e41db50818dfe1aa277fc54d1dfd41fe1b8868ea0fb18542bd81a909b10ab61d483af0a8d0a9615685c9054941ee0ea83910c7614522dbc7690b6d41e607585d6a0ef035c0795075839e009c070828120e712dc0c5507188560422837c6bf0d320272836c29b0bad41ae25c834ca0d30364079506788620d7a832c17d0d77066436286baa0c71a5c04d50618112031c055505f8ba61714155505d8cb6416e74682dea0b3072c0c54eff9dfe193a82bc1cd031139ae01e8e6aa0ab1d6c31150538a2e196a828c6950f21358605b80b51ac1413e06180b9186541360188035006632b2825c1b103352f162b781dd0e352eee1bc8bc496e32eec5b884c9179941262aa85e50ca1411e4f585ed14f541162ff8f191e121de2821c1dd042141063ad87b2a07f058c0bc503d8aa2155449e503b89c2191281cc34f083d3a66326825f1d3140de07886a10d5940d60a88c389f3b17947ce502b84be0c5c814902a8d371a6c35243198bf21972176c31905d93fc63058ff0a067097c73c503183520aba817c0e5021140b60ec8fe6a057184418b8666a05314ec17a502183ba39c23a7c74f0d0a3d2c3db90209dd715bc7754e7d84be))) (q (ReplayFast.packedGroup 6 0x22c09c5213860245ba908c31122230a9c8e580f9222244ea907d0090c9d470e308913f862219d2810c3012041398e13091c28f4344fc29c87a09c9b3d1c7ae474f825a1d3c2324cdb99b6398c2048e4ca41b39bc25a520b838606aa904c4eb214e101431050a3a1461e7a796c5771e59481e71a8e23081233328e3c49b072a471a902c1371fd9480e1cf913ea403368c640814b1a4d3d9e23d8f671d0d1e8624287a0a3fb03f48fe51ff832247628fec2b11d9147ee22291fa858b095c07c82c5050d46d61f591b4a3f70d5c20d4ff387d63fca8fcc39f076d049609280fa84b304dc0f18258a37746ec3d351f78c42101425651f5893615a41ca8770a3e71854153501589364052206c4450f1e4794206471d8c2e1c72351c6a30e4547c67708fd0a35f0edc8d783b8a3df267c0d48a9ca3db09742eb51b987d646e2856c3cf092105c61308171034605ac29c822c834b069485643b58ab60ed28f5c4ab068947a623d90069e7711ec79d51e786f61a3a8f2c4e1067a12f2207c115081d478e0228041042547862b88770a3bf013402784dea353157c8d44f6d9eda0f528eec1690555476e0b481aaa3b3157c27385fb0999475e09b80e2a3ab00c401a84128e031c8c3808344a3a7139c2fd8622a3a304b48d651cf8ac6161a8dcc49b237140462f890109b3b10246ce51cd893615a43b851cb8f0a0a0a8e4c3f30bad432623f90c8a38f15a43b951c580560d2487051c384c600b23c7c5df0f1d47067d484dca30b0bfc8c251bf8c2a13728cdc5df233546f60d482a68a2b41f428a8e668f1f17f43c751bb8d9a07fa3aac7550b0946e6301878a9fd7161c0c88feaa36f064415882a6a36b11142074d0981be03ea661c0fd05551cf61ab873d0f0532fe6848cbf198546ce83081409cf739ec09c51b18272037c0a14ff38bfa3fca8d7c3dd0699451e01481389d5f41e409c4e0781420eca687c5591d5d342666184070816381a630cd0f02963182660cd091ae132fe65f8405198134268a38d08a35b0fb48d5c39508d546a627385869d1317cc74451a788be12428d2c54b09d6429c3aa8586a34714e41d851a187120d328cfc5650b0d3a262ad84bd1d1212fa8cec0670e520f528cdc5fd088a18928ccc143232f049c07d4e0989d638228cac04f06ba00b28c9c1c7035540c609181089c1f18548184e0989ce2a9a04ac09501160eda661ce0f198610247044f3b87da11a2116c22d1e7608d28c8c1a304553c5e78b81aaa31f153c0ff4e7b804a0ff2262cf17097e39ec2624fb98bbe3ee2744c1831d11438626290e1030d46363b9877c8a2b07541c28514a15316e4854518b9ed21dbc25781f30b0d46260d4911d055e0a9c0149187824204228c2c1a90c2a41f415384e10562188a856c57b045a42b426c518383b214a27c8c4831f2105c60f081a302e10bae83e8e67070a3d54175847688e715442f184ae87f745fc098847308ea0fec8c0c3a5005945fe1fc83a308e13a9e1f08ea6a2fb0e8c1d28131005a03dc09f4529872a14a47f3517b89d645e682a84b4a13f15842a584b509d6427a7a2c57b20fa06a42708f449eaf04b432f865d0a4614842d78f56a23b399c88e907c9deb3a0477a901ea27b15bc053913d0cb542fe1f990bea2ef15942b78a78a17342e42c3517585fa076411c8e811f1645ce36787aa9f6f3edc32d4f7587ca3dd28b8c54d0bce17e425a84eb0f6a1ecc3d88f690eb61a0c257862304da19428b7d09b1e8e1eb2857c25305ee42ba873c4eb21cd43de0da90f6a21304948844707808e1c1a846c115211934962468d248e3b193438e4e6d809e39b28acc11d22b142ae78a90aaa26b17e489a478583861e122c7c1d30b1d450e1609142a20304548805097835e425a0cbc1b5032d3f762468fdc9eb711ec7ad4f4f8bf63d3a839c1cf20e545b608f9110a07f06bc81f50a78a96429a842c12521091e0e2b48782a16f155c85b50678702419a8b5c1cb0311358605c8d60a09f03148274f998bfe3e62804c54d20113fd63388ff49fef19f47fb46618bfe19823bcc5ff0ef108760e2821c88430cd4210428180820a0231ec37f0c7914be1c4888c84330e0410c422f8a5e08ba268c37f09a13aee01d8eba9cef126c73b8f18a28f052c62c425d84ba451a82ec5031f65145e28b851d20b945a6280867b0bde15028b3c61509bd45960538571060e196c3da86d50de6085429383cc9ebf07447af51638af6136a8b0c38f0b2e074c28a515f86f20314345515d871a117a8adc38106c9456630f82bca2af184c26e5155808604443475003830e400c0c4417b82c605ea8a9c5ef097d163e2c7824ea2a3032c7c9434388ae10e2005c0350e021a3c0058342a29f03247d7514d8d2e44b28a5c0cb01513a7e0e98e9e812702540498546a29303440e98597049d451e12d802c9fab19347ea5145826604bc782421b843602460648090a287095c142423387020d82115c2330a7608aa657c565042132b6657840519593f6e7ed83b6a27b44f40ad5141a1e640bc23b513f87e61214238513d8d661eda89dc2c11d9144e62e082a89f73180c2228fb8a26f15640e985971cd60ec289ac5db21ad41de08590768ceb19d47b8513381863dea898c697223144be30f8271139d41e60769078a25b0204059809aa257156c25f512982c6065288dc03506e6) (q (ReplayFast.packedGroup 6 0x22fc7ca419f8b7e067c7ca819f117f11fc45ec5c10b72444226cc5f920aa492213fc5630aca260a0cfc54d08f616042f985b9117e138445e84e709d622bc4588a9109b209fc07b80f90646067c11b8945012e04ec7f68a1503b6486c17d91ba89b317042dc814301420b0419182832396072c26c48bd917e138423d85f10be62a5427189f315360b042c085f30b720c8c45e828302863aec0e580cd09b313642bd824e917b17c445e88c10be616e407b80f91292067c04b813b141a3fb43d38a1b0d9a076c17d918e833f26f431e83b3033e3a9c29581c509b126f626b90e31d4e420a0cfc3b9076614e47868ea7033e136245fc54d08f619dc2f885810be617644de88bf152a2a8c46088bd0ac227cc2c387810efe1c3434184ad08e6194419e84050682102c0b98a0106420a0c07c8a0d0766123c8b08ea71c2230346d081ad017607e408c878c941b04ec4a48fed2436286a500c5f3064609fc65d907b196d27ce11b82c1064526f633b88c30bf215844de909d0bb2230c2b085f90a9a188c1588323046e161c3be8e6f244d26f633b88c30ac217e423d85f30bb226f43118621056210141918237234a291a4dec5610a9a17cc2ec87990f261dbc34185870ca224a42a685d90b8208e417d9253142a39e44cc48c388f649ec2f9847b152e15342ec88c30f321e4c34186512316252a461c5f3152e17642dc878f1506230c31186210562101419182372349230e46388c30b0217ec54e87ab058244ec0d081a90646041411b8ea7234a0cf4703824e92e329ac53b84e514e11d468738a7289f31d4427c491f8bf248222a4c549123e0bf44b889bc8a934a6450685492562180450092970cb21ec43419049123d25c62aa9299141a15249588a010bca19f433f8a29144e158492487b50f66494c50f855b1d7a17cc92a45498a9228ac94c8a0d140227cc7c787b10d061ed436a891f20920bf44de82c120360cb417f830f046e40b44b845498a92285c94dc481254d15265009299141a0fac2f2847b1eb61e4c4f990d30a9215342a88a27143e0f7c2ba859909c214043c78a28a53328042f290bf2532285c1f6929b145642d44f98a270a9a434a94dd29b217e285c50092990bca4a847ad8a290f62115c80f8971059a49a41878645144e13842b08eff046e0caa94dd0bf142e280495892a125354ac633b8a2a9d5f0e0c1b1409381263aba957c08d02714ab61e08d22a55707047bd52a9a0c2318a953c311221d4a96644814b1a594a8e3008f30a5430fb494c8462a53f17e432c529d8cbe3d6c3d8529b8cfa28a294cc47b217e285a94bc56d13e53f4e2ef854d08f63f4c3c74bc9835e2f2294ac389007a01240648f5ea527250c85f894aa5233f644fc51959fde0bf40bb91950f494a3e1f78ec4a51b11cc2e68fd0a50f156494342e3860a0b8a923c4a1248d3cb63268f2ca3d70ddc8f551c58ab64712687c64b1a1d45660e09158a4e3180493850278aa6409a838c04520e13ec62ee8fb0a1f700cc87d475d8aa6409c0bb875ca517120429585310cca171c2384e8d865a167c1678e8ca5130f7c1db83b321060e748918f6aa50f0f7c2cf52858712117a941c1cb0659278627384e513c14a06220867f24ff0f7c24b527d880a335285ac673216949ee2b18a4ca0a3126482890c4a16b120c85a52798ac2161293bc12b028149a633f9268a4db1884125926ca4c719fc15882cf05a2498a93ac56f03ba1dc28d1c1db0a9e1dc2862c5dd21893d5e2ac83df07220e248d18f6a9d1b0b447ba42e385c63a347ab526987be49a2939c4e70f0549c62b6865aa4df124c8ae8494a4c7498c311526d89c21682935c5870b0a457c31052698ab23cba933c0df232d49961ef85a089b715cc26d526389c23dd42d0526187be125292fc23706591b6e36d8240a15b18842c28441215948c61fb8f0d246200b292ec2392059496e04f83a1076d0d262ad8f0d069200b292cc4e70ef10d261a483b0881b177c20642dd8d063d6416e86529fd708e47f587628a2f145c7db505387da414a0fec1d9047207f292bcfa71909493e0f98fe6a413177c90450a38036493a829c47b0a33414c28c851f2146193a92ac0ef23c9494e275918aa32b1b8c13a44dfa32a137a8dac5df236949462a6864ea49f01ac07d4fe580e2093a1acc4991fca3f420f0c70f06b106960f081a49fa73f4c3c9524d85fa3eda925c1db05f6486c7a382dea17b13ac85e90a6a0a71e243c587b10f4a414a924c5f91e61491e251850b17b5491675d82aa881b0fac206524384a609da920c0c11ef51b960bb90270dca09da797c2491e5d479622283eb0bbe1cbc3ad841123ca1e3a91fc2390b0d39c675d82a48f57095c16082a68df704b423d8e710df63d2c34287ab247d47861ca91e0a47f195428d8f3aa47b0924115523ba4460b9a91cc3ed0e9d05662ef844d0c4a046408781588203040484652378aae12f291ac1a3054d48ce2ea8e63074611e2829d0530c9d48c68ca922f86920cea916c5df089a0ad43125181a2fe4604238522b826a0e9423c5229834608b2913c56d0cb148962728660a44704ac7414f599e221a0c7ac8f3aa44340cc13281aaa43f04dc7944339837a0ce27e4c5fd088a0fac39c875b08363f243c7521d86023d72888c2c12221486e17d9048a4333f4c36852179d3a403290ac13f0286) (ReplayFast.packedGroup 6 0x64c2f885f314da10744d28f5b1e1d10762f885f3032629b423d83ed1ff21d3c51143178cee29ca0c9c5f30326112c4ff841d14de0c5c766853b0b72119220ec1930be610744c38307032617cc20e89870bf2112c4ff85c10b7224d40ec82c106120a9c1918191046e3baa225c44b032617cc383844b025616fc741444b8896064c2f9841d130e1764180893505f61a247ae444b832617cc2254707825a297a2b5c7a50eb61e9c3b485fb0bb217042dc84cd236e188a20ec1930be6107453785b905b910762f981930bb20c94534841d0897155449a441d9ff227fc2fc83050ace3fe44ff8fb705f624d216ec6771d45064e16e85f903261e7c737902303261e7c737841d05ba17e42f9856b05fe112c4b792051f9e26622b5c5f90cb615b44be444b860a0b720c9c7070ad6107416e85f9032617cc2dc90bf115e25bc4f88a0b123a489c22583070f6a15cc36a925d144122be16e85f90be617042dc921b11f224ac49e80a7203e1dec3d981910e720b046618ff28e0f15ac16e85f90be63f3c65b8a148ad717cc16e841d0bf2064c2df8fcf0ad63f6445788b1133215bc0ec83070cb61ed436a8a4724ba3f9c54982370ae6156433f8e8c8ad722fc4a24519a30a1972225cf8f1f921eca20ec193064b0b04187832485bb064c16e841d0cee3e6a20ec5b903260b742bc85f30902112c20e847b142a11961868a2a883b0b7424084830b72064c2bc85f30bb2107416e8483032615e42f985d907da119451e903d21a511962ec85b91cea3f2428d87a50c9d112e16e84810906064c2bc85f308960b742408483032615e42f985b908f629f47e487a5196d112e2ec85b9089604b480387490d0a3f243d48ffd1279112e2ec85b9083b29f47e487a51ffa251216ec2dd0be616fc1848a25083a04ac0968464883b17cc16e8309144a0bfc22543258b8216e48de42dd8be6064c2dc901b05ba0c9451282c10f5606440d489a70cfe1072232ce83152d10762f985d9155610742a6819f2431112e1cc8952883b2aac2b28a2906450e66726921a864b0b7480d85f3032617642dc8fe91d9a48147f689a712a614ec54b812b0aaa11ec33f8f5915561b443bf85651fd50b762f981930bb216e416e92051fda254c54b812b0aaa0fb423d864f0f3e3c1c23242dd944a0c043d581a9134d086623d8f588327264420e85f314a6064c5538a1f0bf215bc181865b0f621a0c90d894c83270c9433f83251322294c20e85f30bb216e410c82dd03262aac3d5819f0731064e2f985d90b72064c4c1830314421eac1ccc19114010b761928991083a15ac2fd8a530be617642dc87990f261e443b486831cde0b7432d89830606193c2a68a2085bb2aac8ff87aa8433264420e856b0bf6294c2f982ff04321e4c3c886831cde196c512921b12a5086617f89910bf60b74529841d0be617642df85b903262aac27386210f1e1104542847f086e11c410c8490832715ac2fd85f304d2176432d87b10d06064c510921b129d064e2b585fb0cb61ed43b787690a9a139c8ec91d30c4241142c385850f1e064c225844d040a08f475a8e770dda0ef438342dd94a6264420e85f305ba28545488a970bf615ac1818da10cb50b762ec85f3083a26441928a5305ba078433f851883c315ac2fd849b08f60fb42a684e7140228343278eff1fa601140c9844d0f4e1e9410287690ede47843b8872f0eb6132c2c2839923aa07849354519955614645104a538b720b0418487ab2442071419148bf8b7e3f62192c8bf061222fc2dc87ab058248840e28324917f22fc80d4519860632ea16ec47b07da2a9c50f85f90ade0c0c28c82dd0cb528a611b8ef0917f0bfc4c885f3153628a451285490bf23c643d98739117d28a617f8991083a17cc0ee8a29154e17e42b78e070cb528a620e81dd15360bfc4c885f30b7e384416085fb065a08dc5298fe70da61ce47ca847f14522a12708c41d03ba0bfc78c8e078f6a1ec436a868324360bfc2f98c0d85820cb411b8fe712552a6e17f8991083a17cc2ec8a9b181a2a5c5488f191b431ec43418cb7a4362512606c1dd05fe0fb423d8cb7181a32ee2fd90531e320b7616e87b0996f1d3c5534c0d85fe254c17d86fa953728947e58a14932316e433b899114e30c4433349919322198c33b901a932316e433b89bc8aeb15d4332447988f23e9c645441d8be6107453889a11322269a539c5bf0b7212047d18664932316e42f9867712fa0c448e186691346120c7dc899094e329c433b901694e30c3c20e85f30bb216e455387ab032229ac5558a01033e406a535c67f2035293e2ac8f2c945719dc333441d94560c3c20e48bfa17e282c1f5844508360d5c4f8441d945629ac45f8fcb0bf217cc7f48a1f142a3c643d990bf14160fac222841c917f17cc7e58a4f0f621a0c90d85f3117e2512527c5f91e32196c2b68a4e85bb11ec16e4a6b945617e42f98a6b14e23f3c5484a718be609641828a1e94d729ac4c1901a94d728ac7f485f30bb216e43d5819114020c149348a20945717cc4d085f30bf23f3c79f89990f661ce485f899112fa28a61f591fa944f1e7c7378a17860a1972506c5fb0a9a139c7d64a018a9a4764866864e93e7043c87c441d8bb216e439c875b083a47f431249bd862219a24c1c19f0be611ec45f867f1525247e3da87b31ed21d6c48f48bf8b7e)))) (q (q (ReplayFast.packedGroup 6 0x176440388090cfe0f7c930927f090e110422a845924d9191e04a85f9203e489c4bc45759ff202540c985510bf2191c32c91350aea1ed2323c5610ade26222bacff9012a064c2a884990bb2494c4c481d923c228d221ec0950bf216e418482c10f5639f40c881d7087a3baa223c5f9249241048624331a4ea0adc1988fa10dd1057e41a819a81b73a7473783050ae902562f88447012a25742f88095088e036c93489b314b615c447788eb14f6064c2a8849903b2057c51882f315460e547748e8682bf17c404a844701b649a44d981d905f617c404a844701b649a44d9867f14f6176418086fb0ce62a8a04ac65f0be2025449785f101b649a44c081d9146e19fc2ec815f2046180480e8a4313ee42fc17d86fb149502563bb927101b60f7c2ac85f30be216fc2de867f24d21dec1cf90bf1d060ec44ca80950c8e2a1c80e85730e9e343a3bdc0db0cfe111c93f92611dbe3d5c243842908b219fc2e085b905820aac196804d04951dde17f8a6b01b51d3e29d81eb0b3200ac89146d99bd2317c1038dca8cbf064c3d886831fa21ed406d865f0cfe1ec434181931f061ed436a8f690aa2036c24c85f10bb219cc2ac83df24d225244ce81d90ade0c1c3ba839307620cf4258924f149519ce06d841d8be617042df85b90ab23a0c7ca927f2512441c09d82c10839197e0c9855101b612642f8847b24d2262c49c81d923c228da2bac65f0cba148c7a4454383ba4782294ce8708f63e7a232c6730ae9111e8e180da888719fc2d0441b8f6a407a201c0d7021640da12ac6c10dd9038e160830f064d036e29485f101b62994071921f1409038e12a84650be2036c0c985510bb2038c187898b05ce2f12071c5f101b609542948a6508ca22f4071812b0dea24e2173c2fb1271095623285f101b60c1418388af1315057e182830713ee3fe44c040db8a5217c406d84650e9e15840af865f0f6a1ec436a86831292292c90d925d14363fe44ce415f8a5217c406d846505fe0c1c182899d1fd2286a06dc4650e9e15840c9854b0bb2095406d8f8321ae1e7c2ff8e6f0cbe0bfc2f885c10b7242fc543901f2312057a06dc5bf0be209540c988711d0604ac2b0854b0932036c0af825908860c1417d8f2b0f6a1ecc3d88f690ede3a2c34182e705b61dc41c987af12810b9e0c98fd1088e100c17d85610a96126413485d905ce1e2c2ff841b20fa138423985850b0e06dc3bb83d30db1111e0c9854b0bb212b427084e320fa106a0afd0bf1329036e2b0901f060e029c3da87b10f6e1b5474586b31d0604ac09b815f02b6043422190430f4608f406d81610a86040a221d0bf14210f2e183925c84ab16fc0c988711f1e1ec43418e83025617642a585610c02435c1e58357083616e42f8834f0f6a1b543d9849907d61e2c7ec82552436462c27084d709ba15ec0c88975060e1d8a12acf8f0f6e1acc3da876f0c0215840c9854b093217c449187f504aa0c1416d8771064a0ef41e288ff0b0a16240af877b047a03fc87b441b8be2236c46c82f313fd0f2e2f888711f1e1ec434181931fa21ecc39c87b50de61b547b485d90a96158430090d707d609a420f841b0086111c2218405095a12c427183cb103a26ac81989ff8a920bec4aa481d8326152c4388f8f0f6a3da42ec87b10d063f443d987390c020fac20d8405095a13842588443088e107c02186f30daa17c42df907d244609a41e58821103a0bcc4ba88ff060a1bd21e5c0330ac2459418380a724ba2f241e983ca93e30c7415548718ac227c43d886830be221cc43882f313ee486c49749f18be2196430090bf14851d3e4f8879f1cde1d3a4f8c5f10a522a7c47088df05e628b44d3d21b12b11d3e23285f11e7e407c3a78aae933318047e7474f864a26ba294c465032612642f8874f14ee28dc2a88563072a14a449c899189320bec8d189878f4e3e0a294c563140a22bc73e898b1272075c18385288e9f0fb423d89870e9e11924c3c47b0326154423285f10b8216e48618a5710e621c44fb85611fa21e7c7378f0114860c245298e7d058244ec3d58f29034214cc2a291cb020a3a9c4c1c13b076d14a611c852892fb158432f48b183b208e465748af9ff228123a3c75918cd1196232870785820c4433b83268daf17042dc82c1242119b627187828b63180c39e44658be2119451885c10b723fe416083090f563ca473e8323038a472c2998545049e04ec1f083b688cb17c423282fb12b911962f8895d0be2176455a846513660c0453d81dd0df62a8c2df83011d0604ac1cc44658be229ec232847b154642fc18788bc88cb17c42ec81930a960c9455985bf0b7219543d3879f0ed23a7418787ab03221d1c2d8846503b62572232c2e5201a04ac7418aa28897126423d91e10f4e3f4220ed1cb0555064e2e081930be217cc20e8aad062216e416082a70322470c554844b152a487c2328a230f4e294436a8563090219b44d2830103ba1b5a225c1930be617c420e8aad23862aa42a68a6d0bb211ec327879f1e0e3b64528441d8be2064c2f9841d152a11943cf8e6f243e288c1828f19154a0c944d2844b0e0d11962f881930be6487c511846514d91c1e2f881930be6107454a921f144629b42b7865b0f621a0c232d21b12a1112e2f881930be6107454a921f14460c142df85b10bfe2a9419289a503ba3c3c745923a883b) (q (ReplayFast.packedGroup 6 0x46721acc44d081e189a19fc0e308f6291407190bf1499059e0c9855105b617643d38f69095a0cfc1a08473006602543d2875b0ede1e7c071849904d247dc3108623089a1004277835902ce15ac2908eff0b0a03143c986b10c4211343c78777072e42fc45447938aa21614277800722361bb432347778c42113478383971d0e23121cbc585018a00cc935869300261b0c1cb817903da1dca358c3d510ee3d8a2b5c0950f4a1d6c16d878f0f3e3c1c0ac83928a4305643d38f690326154416d85d9095a086404a87a50eb618848fb84010f1e1e7c783839308b315940718459151211a6192899688b342fc2b1852101c609fc526903308d204b44fc439381c60e4a10cc15901c608642af856914b108662ec8193012a1e943ad82db0f4e3da42a885fb23ee12b4310844d06821e3c3cf8f070ede056407182190b0a0e4e54690bf0f462a8210cc0950bf60b6c3d3876909960d3c26687a50eb61764310844103263da47a784ef08e61e7c35880e304d216fc2dc90fb017203140618eff151a10ec2b580fd05fe05720acc15904320cf43bc421982b242fc23082db01c602540c985d90b7e1544256870d1ed21e943cc8f830f1e3f6450982fb2525056610c85450a76156416d80e3012a064c2ec8393118e15443bb84ad1ed21e643c7867f15060f7c0ac83b7250e028489b845924fd1dde10c85450ab20cf43bb44478aa23d9a1c9c2190a8a156416d81930bb2154432c83df0f4e3da422384ac8433038c0c985c10fde086452686590f3e3c1c1c991e8878717ec8684393825604b474d89f88433064c2a885d901c61fbc24c85f30b82086474d8f6707be156450e867f2512252c830921b03b60bec63187a71c5e0efc1e18770843304ac0c985510bb2038c16d87ef07be156424c88070f321e4c7b48683043211cc2568fd11f060cf4205894b0cfe0ec41d981f10726418409d877119ae0f0c60a48078bb2064c04a80e305b61fbc40387570e1a3c1c3d28e870cfe252c90d901d1439201e2a883df08e612b40b9833d076604ec14182b12502189a3f7c5bd1a1e15cc16d80e3012a064c2ec90bf0ef20cf42a884ad1ed21e643c78a890bf64a04310477b94aa3b6454e444b873e0ec220ec65914390b6e270877b05b602540c984eb01c6256c0718095032613ac270877b20fa26c40ec80e3012a064c27584e114f241f44d8841d154215442258a588f473a1c52c477b883a064c04a84e501c62a7453a847b23e23b6452a441d812a064c27284eb01c61dec20e8ab08ef716fc741812b01c602540c984eb0b7213843bd84d70ae615ec4d88a590aba13740c885bf014e3f6451781dd060208543688e8b1eba256a3bdc095032613ac07185bf0ef61e8c53c47e58bfa3efa3d1c4e11fb23a0c517812b12b641f44d8830107311dee2f9863d0ef30e7c2ac877787be0ec2392c19301c602543cc87930f223da434187250cb2486c3bb84e109d60b6c4ad4777832615442ec84ad08e60cf40b982c10506105407180950b8216fc2dc916d055601340d3894b007217f41cf8e831f7e0d3c19d81308e9f19dc1888f528df713ac2b282391dfd1b6e27287788cbf0c1417d8fb68cb311ec7e8464789de0ada28cc201017a07ea277c4ef09db06e423944559b2e123c6d54447867a0ec221ec5530f290cc618d85a085b715cc0acc67f1ed5038e0ac8331012a17e40c9855101c6176416d90050cba1ed43d98f690eb647dc272843c85b7056407182ff087a3cfc16d87b2887b294c2a4419fa17e283a0acc0950326038c19885f90b7e0c940cf921f088e10f432c87b50f661edc48f86d50e721d6c3598455083a212442589f5217e3a0c18380a7141e04ac490815b1f7e1e3c0ac81d906a213bc920821088ab10744b94447864a067c90f80950326038c2fc8fd10f3e39bc32c843d8ada15bc4b3419f866202542fc8fcf01c6064c0cf8fd10f3e39bc9248659087a15bc33f901d12d9067e19880950bf23f3c223901b0cfe067c21ec0e3133610f450c4447866202542fc8fcf01c6064c2ec82ff06121974421884512da1ed43d9891f0daa1d6c50c891b0df6076411b8fe713dd0b6e3ad8767012a064c2e085b9244a46dc7a740e381c602542fc86470325090e08c81611e6e0ada071c305012a17e432e87b70d661ecc3ad87b50daa0cc42ec81930aa2401448f82fb1f9e12642df80e30fde1fc44a38e83217e04ac49f88bd125a05641f5878f061e1e2c27684ef11fa0b6c7f382432279038e04a85f90bb219fc20e87e70fca038c37d88f7046e3fec494441d8cfe1072198c095032609a42ec851908aa197c49b83050bf219743da8f690aa21264223909f22f63b44853811d037a03141bc800b06621b6a339c2c1061e0c8a32fc65f0cfe15d232fc455012a17e432f87b5142d197e11b84550a321b54182824911ea07747f3892688ab146422a89168a33115432f883d107602540c985510bf2176433985190ada489c3da87b30daa494c3ad8a030df608dc124896903b20c1c7f346fb8cfe498c196467388aa27b228cc095032615442fc85d90b823e0c86b87a50f3e159c2b7875b1cde152428c89688cbf02540c985f905f6191e5138f828aeb0b0419644559ff2115421e88f488ab16fc7ec8ff908aa10f44c244559ff215d432387b30eb6115421ec3070879115604a85f90cae) (ReplayFast.packedGroup 6 0x1d3606082428e8f157c2b18a5484eb094c17c82748e7b160c5c047258b8a174c111821f054d1c6e5aa90e916811bee29e852d070e0eda25dc4bb054d1be60728b868daf05dc4ad46c3871e111a358c4830cd11a261c68f608ceb153474a46739cba320c1e08e568cc3176c506465b9cbe39641e08c888cb3183c1f985d88c8f3cfc2a446278ada4a7a306c06b00de117a2f9c5790c1a477a2f8c67b0a811766025804f087d16ce436886b0059148e183913c88cf048481742db9c42332c2048e3084270b6c54f821314ee119c516830508f61e1c4ac446792b2148c53b82db153e084c81989af0ade11ec2aa84668a470b6c54f812b025a3ca451645159ee6114a109cab506221452106c2130a4608322d5c2fb03b60c0c2b7843c8a873c1c2d98ec48a43074412744758aaa493216dc475156a148423f8a5705b628b447088df05e50b6e545856d0c020b6c2a187b08a43436423a8ab5026e28b418290bf1516150c3d8927114ad11d633b84750a7218443324475890245fc23887af08ea171c54586770cca3e6c52b857d155e0d9c1ab89af14ae3e9c7d545158cee195c30885150e961bcc2908a8b14ae405c33486671ea626bc240855d155e2a7c1ab80a7072a0f32290c4830a4116961ca928f1e7a0f322b5c14718c9150e53b8683134d148633b910e8a2b2ad42908a2d0a2a150c240812d153d145628a8ab48a432ad4290812b0a2b14542a1c6770cd1148633b902a8a2b120c2408a8b153e295c1f791aa89df3c647848660899f180432d44ad8b561942192c60306490e9604a864b0a7a0e948f6447984a6492a234c09f0771116624c85510e9a3e0a226c68905c9111e25184a10a2110f638d843d0b56416a21ec65b0b4a1c6a20ec54d0ca1103e12990ba880316ac1724397839e06221c9c39d149d0d6662e8d770296343219fcd110296318a192c569099d0c5e045802c85bb192c8e442db860a196a071c3112275025604a84150dae038a0f0ccc90816387a0c9cc5b1a16052c6ba415982c61aec81f409581c60c4407186770b72038c04a8675032617cc2f890170cd23d4c24184810a16056451d898f14fe029c2728c8b1c8e3e9c180902b141105660c980e3012a05642dc866909063d4c80b86750bb2111c4bd8a4103c228fa10cc2fb126507b61f7812d08d5056607191c30b72038c16e819302b207b44b4898912f2158c10c8985072a264447a41ed81c605640f689ed06020b6c18b8a3285b705644f68193025a249c17d8f5d1e8e3e0a0f6c57101c619dc0ac8095032616e40f682ff060219a47a98a03090612042a484eb13f627f42fd873c83db029c2dc80e30cee0b740ac8095032617cc2f885bf03da280c27582db13fa12043328f9b0a72142c23c42db82b207b450181930ae2154424c89170472460a0f6c0e30cee16e40f689bc84330c5c07141ed814e16e407181930aa2025424c85f30be2120c240819b14c613ac0f6419b825a0e542a186f90e96066c74941ed85ba1d3c188913b0a161d1a0cdc5b508d5056680e867701c7038c0ac893b01c6056451c833f131a066c50382fb04320b6c0f68a6685b7064c07181591f061e7c2a891c7064a29d20f6c15901c6064c16d819b140e0bec7c187a71ed215442ec84ad067a07b43bc8a78867f064c07181590aa2066c50382fb1f061e9c3cf8e9d043212642df8a3923c2299c741812b2439066e2ec809501c60b6c0ac821903da29e42df8fd914ce3fe419f87990cfe28e493f83950882066c310433f82b2038c4c685bf1fb2299c0c985510932478451c41ed81c605640f6821983b607645038ff9131907b60c980e305b6056419f85810aa212642df821905f6281c7ec8ff914ce26348bb81ed0efe1dd41ca8a38843315447c187a70ede086219fc237047219cc4c642198b0e158c51c41eda2ee48fa0cdc15901c602542fd8a75032619fc80e83251276281c4c682fb02cf261c24c843c82cb0bfc92e415982b2064c16d81650cb23e0c04a8fd102ce038c0cd81ed083a0c2446141ed81c60bec4a5419b917e02540c9855102ca42fc2df815905b619647c1816701c617640cd92911426158c3c78799231624920cdc19302ca3e0c17d809502b20b6c32c816701c624c49498fb90f1e1c944ab416781c616fc5508fd9145e0bec4ad416582b20b6c04a87a50f3e1d6c783878f072602540b385af04320b6c3d2875b0f1e1e7c78381650ac60cfc22c41658326154416d87a71ed202543d2875b0f1e11cc3b7879f01c612642c3816508f6066c3b981ed2525066e1cb81930aa21e9c3b782db0b0a0f3c2ec8f69095a0cf40b283b320c202543d2875b080a189c23d8587018a11cc0db878f01c609a41df929324a6090c61b4165812a1e9c3b782db032615441cb85870b0a03147b48473036e059c2d782190bb212b41a080330f4a1d6c3c7879f1e0e1cbc071849904d20d64200911b0d161a4c37686c50d8605943b98395081e191c16d833d02b2038c2f985f10335103e07190bf15124a4c07180950326176437d84688337066c3bd4165836e07b40b28178833716141e78587036e0ecc830840f033647bc4cf85151b89103e05382c118ad100645490bf1db223121cbc09502ce16bc16d87a50eb61e3c39787a70ede3da407181930bb20cfc1ac88770aa2161c2c280c508e606dc25683410066))) (q (ReplayFast.packedGroup 6 0x2cf44258b3f02c601145aa81bb00661a3434b859d22322ca22cec84b167e0324046907088a72d3c0cb8abf017e2bfc5aa837b0f462cf40dd8033009200f429a852d0e36167441a87f108a61be458c810b0f19114e3f88abf15fe2ca482c869908a61a3a0cbcaff032e114e08b886a832f012425284a7007a022401680d515fe2d3c5aa87a3167a128422980c51682212c59f816316ea080c3a080f10d3e1b140cb88ae8e830c8441340c7967a212c59f816301aa02240638aff21162d2434f88f488a72d543d18b3d037600cc5a7837b11be3ce43a0868f0e4614bc5a98aff06f612842518b51080e0f6c873845291bf128402388af8c7a2d32435c52f16a11fbe5a28b550b8a16f4220861f0c8621aa3d1cb550f462d1439e85c50b7a14bc5a886430c3e1fbc435c5350a5a1c6c2ce82128f47128425390568eef0754760418b800e062c25184d1169a0f043bb418b800e128c0c584d11699062e003818b0eed165e25084a30b2d1dde5a7873d870e22322cbc5971db9062e0c58b528d472f2c20c8b2283170d3c1b680070e7a062a34ec9b505f6240a31ac03d0942129c252806f00f60e2c1c4802d03122ce459a80d51656045c20381bb0d21062e594818b079e14f429683b6831700f418b8b1902762bfc1e780b9094e12945ab818b02621a7423d90770d460f520c5c4a1094601bc036804d0316219c43886350a211a765a4885f228a1a744f7473d8ba214f409584770a7e174c5a48e9b0e7a27bc23d89ec8e7b04b434ec2fb1251165625184d087c72f6c39e8bc6862f012c072831683172d3c5a8804b009e1c9458c83e31699001e5da87771666001c5758595220e2d2c0a58b1c800f062c58e8049000e2c24457869c8317001c584859503162ed234ecb33028a2d2a2cac595176a12345dc459597662d2c0038b09094612945d8849106f2030c3bb8b33020604ec5758acd225a1a7439483d5078216545d7886b16391dde5a588fd24ed1c962e285d10d5b012c027843a8b9701247ff4595800e2c240a2814b1666040c575436381ba3c120c5c0dd21f9040e02488ae800f001c2ca8b8901de06f40dc8b7b11be2d92003c18b0b2a2e2408a8007163a035c49380f111c2035c0218bb10b2a2e2408a80310946129434f86a50d563ce41b4836d175e0d8c20a8102800f062c5d8859517120454018804b0eee1e8c35286ad000e2bac020868d0d7a172c5b28271220203c459980d5002205e418b891f15990c5e25384a5006e0c5a003c7a30d4a012c2ca8b89022a001c5b2803b0df22ccc06c88ed01e1001e3d186a50e4a2dec0c58bb10d5a1ddc0258595171204540188271220203c4599800700221be434680370d7a2b340fa81788e4b16545c480ef11be2d948808b330e4a453a3d1c18b11c21e8a425c1c5043e3c523d1c18b17621ddc2ca8b89022a00c42e285350a5a16f479c8047008a01045d78b6d15d61e8c03d8383070a3c545d98bb70c86087c30f8b7b0b3a160c10947a38062062c5d887770b2a2e2408a8f39008e212c5d7477786d20de41b687a31765062e2ca818b166603645c489270eee4232493c59511da2e220c5cb4b031602d449348ed84de2e523bbc4a1094606b40e081bd176e2dec2cb838f0a1d062e2ca8b89022a062c0b045cb8942129c0c6859501de1dda0c5c59517121adc4ac8b65031609a44bc418b8b2a2e2407788df16f606f408a80310942128c25384a511da062c5db807b20fe172a4bcc595171203bc4ac8b6511be2dec0de86b70dd6045415b49598d6e1bac496c115037209c415b459591ee16545a58bb9063a2ea40a78927a2a22baa48fc1f9172920be1118fae8b2b2d2c5998113172a03642ca86a101e209a4139882f16c923f6830814715d523de29e852d076123d613980f091d71284253818891c32ec4356c0c3169516562ca829505222c745d4814d169518de06b810b0205172e1b08bae8b2b2db42e5859502262d2a2cac29317521b1c01884a1094e18dc2ca86ad02c6415c5b2486b88620d9a356d093032a2bac10180ac8b2b06c40da8b7b0b2a2eda31bc637035e06c45b287ef16f518de058807505262ea402286c70942128c346886b176e442c5b1863b16ca2ecc0b1837921262ec40658aea8b972db402286c70d5a00c42e285d30b96128c2de8b1d055e042c06b8103082a0c6c5bd81b10c6e01d405888e11cda1a345758baf040e0d5482546378c6e2bac0a58b4a91c317142e985cb094616f403a80b1019639b4470868c8c6f2d2c0a28f931665165625084a3177218dc2ca48e197620db45d7486b86d221ac1b887a38f462eba46fc5d30b7a0a1c79948d983f240fa3bcc7791719231605a80c115c5150633e8540918713942718212917b22f40a2814715b122fe2c38efd083922f658c815115b922be01c84a7094a023406f802c90e321c45a648a991520df41bd8bc291532eec5e6487783ea1e32438cb3f09922d52435c37706fa2eca425c4a3094a0d823bdc77b16a91b5e55586d713d11b0e0ea86c2908b2d040f98b4890873dfc17e82fb138520ee0778142906b2afc5a081f51679207658b8adb02962ca2403c59706591fbe25084a722d51e8e25184a508560d8a3ccce81213624923c9c5c50ba6128c25382a9043a417a3bdce7316791de65b3826d17451dde2e985bd050d11a629e852d08d1) (q (ReplayFast.packedGroup 6 0x1e66347875d8d3244b2372c2a520260aa234dc5db0bca299213ac5db0bce3c9a06cca6f02ee17ac2a9825303b60bdc06c90270dca1d743ab8761022a3a7436782e50a32080434d906881b329bc2a982d911261e6417b81db04a605dc2f585530f4e1e943cf8f690d9a1b8c74e8e8503f6146413a827705ca0ddc0de811501b10a1604a828491c319e493248df986a355c1038d5c919300dc03e8f5f03a618fa462c5570a02454a10ec2a9043a0aaa29bc037009614da457c5e508f63e7c79d48a9806a0dcc7e0488d9882081c6ac40c78c1e031a438c54d242521ae30280c69097184453848459b622fec0fc8dec906b17e4312443d85f610f233dc5f920450c0e18187ac8493092433d8f86905f02547e648278ac2161a3f8cfef0b9a3a123f7c30b06511e8e0218f968f2705dc946477b82a233da3bccd4d04e635aa3a6cd31206a33c23a0c5e50a9a3d9a01ccd871b3a328a01bc039006e050a37cc3571dc90b7630b809504ae0b7232fc54d1e35145e182825305f2145a2e5c04d009617542e382ae8a7f185c77144aba25a0f047b643b983920e14269850e862f087c0e280c9049d08ce2aa865e831706f43a640c786221ac202dc007067a14f429683b10076062c02d80c702760ee425384a122d6001c19e85970ef6174c09d853f1d362d24251884b062e08cc43880f70a920be44ef40c78316016c09d803b0ba614fc74d8b53000e2d0405b80c515ba2d3c18b80f7018e10145a8848f16ad031e5a480c7167a2114146c90505f2245a063c5c50ba612845be828d0555016e0c5803b000e2bfc5a9840b00b62d0405b906115b9016e01d8b4915fe001c19e85d30942129c2de916b00b62cf414580c715b90ee645e8b28818f09cc05c89cb169e165c3bd405b894e062c250916b0076016c02e80c7062f00dc25384a50b95062e003833d020714f429683b8807702ec05a831715a22ae401d8abb22a2040a01dc0bb062e062c568859715a602d455c884b158608cc56784c90076012437c87408077001c25084a3007623242558ac08e8302ec18b8abd062e02ec0c580b515722b443a0814915951d061118f50862f0c5c321c007067a23da18bc4a7031602d425190610c8608745748741062e052456d474195d2053456c4643816a41843a0823315da001c0c5859715ee129c250916b15be12ac57084c90c860c8457c464395e22bdc2e284a1094616f43218ae50c3e2a923a0c0b520c208cc57680070316165c57b84a7094245ac56f84ab006e02c4251838d0f261de457084c911961d023c9c38d000e02d4830823315da0cbc0c5859715ee129c250916b15be00dc058804b024601f40e28ae109921e4c38591ea8f27058c02e90f48ef301343a0cf5f0f2508ce25184a504651cf611180a88b2f0e3c2cb418b8316418446247238182058234dc69b22311c6e1b68f388df70dc479c46bf84462dd201ec0f50d42444a003c0070a5e00f2348c4a1094e2da48b58b5a8c7b03244174635a2621a322cec6fb052a2c7a06cc0d90d2116560ea8e6a846314d429f84a3094e071c0d58eb70522034411844d58942128c27584e711950d8e025836288a70de41ea8f65089d00f600384a1094a448c01e41bb86de3dea01ec0070e7a00f20c5c0c101762b12081c1451579020e20c8434807b020c00388a90b2a23ac0c586bf0e3600f45788adf09aa18f201ec083000e00f429684a7094a040c08d906d021a2c8406e804b24b600b2081c71b0106125c003859511d6062c35f81031152167422981bb037e0c845ae4453800e1654475845300823dec04144538066114c31a813b16551c6e041818b02062bdc0a5814f164a0a4c5d5463d823600cc31e46fb808e01145b746a38d462ef20c5c53d0a5a41841db4103800e1654475818b0205165603d888c8207020c35f86fb1152001c0818af715ca2b7c0e080331ef61356023859515d9040e26a80830d7e1bec454859d02061c6c3918b2b04da2cc2391c8a901061bec35f84d50b3a1c6c081804102761de431a92aa8e3701045c68b2d16be06ec09d80330d1a453456346fb823604645c5410389aa020c35f88a90a7a14b42ce8983020518f60dd8f7a8c6b00cc0178ac08b3b051c041410380822ce45968103165607040198ed289ab020c35f88a9000e128429684a720da496c446863d00de01ec0c486fb0082051c58184d5166e18d457e44d58ba616f4144852d000e496c01e8f0501aa020c35f9145222613542ce46fb8ba616f414485c50c862bdc5788af315ca2b5c56f8407225d1afe0618aee8b3b2b5c5858b07161a0f0434e4453806200cc580418b800e223483086fa822f2f348758bbe82072cd459c861f1659020e5ab818b000e12842528add22461cf45aa87a3167a06ec0198049007a2d3c1bd81170a5e2d440418b410e361fbc06281030d7e455458c80dd1e0a022441a8295167e40fc0cbc2691dad040e062872307b5020e08b8b4f009200f425384a5010602fc55f8089005a0374190879281071e8c59e884b167e058c06481170a5e2d440818b55169e0dec0dd8033009200f425384a501062afc044802d01ba2c64088907081072cfc0228b2916aa2d3c1bd8b3d037600cc041819720c61a320cbc52f16a204741908b44822f2d545a7837b15fe065c55f80bf08a6167408a8117168a4a545a8459d8f46) (ReplayFast.packedGroup 6 0x8e48cf439b805e00d46048bfd0c3e301a0fec54f03f908166de8dbb099236ba001c0cd049d000628783e90002000c1028a4b11a9081612c8a4b0cfa081443088811136179430183570b6a1f7a001c00304b213841cd88d5040a226c44085e510c219f430183570f0616c42da8765115a3fd43708481105a40043e4830d108d0e6e27082590abe19f42f7839b10ea2244166860b0c82110422b88a706ae0fac39d439b8a9a09642af8ea9040a0e6c24084651002217442b85e508261cc436681fd0fb5119630285ef0cfa3dbc2408ea909c219f4220863b08ca0c3419344658936119426683570b621cec1f5887c899b20fc0cd889688cb202c2d8880e873719f4526424181c2465a102c67d018d000e33e825900063aa4302820509c20904282850110d2205c05380c710d209640178365113e0d5c2d888b70902302c8308c728483218446690b508ca226c2d888ac840b292c8e188cc800723543e785e311c5000612c83e90a1e150443085670bfe126c02980590f82178c434854d1e621ed43b4876f14961384266882724f20f5438f87270dba00047e788568003000c000805300ae0e6c3b88857040a179412081ef21ad178e2f7867d0a02238482e824b08ba291a2a0c50f07d209642a088810bca18241a783571136115c25885e311591826166867d110217942b385ff0b6a19147f884e1105a132c3b28f110dc23a1c3e488ad243e211a2dac0350062110422b889b07d63b9439684108a8309642b385ff0a1e17bc2a083571f1e1ed43b485cd099515062da854122d2227a2a0c5ef0ace19f4166854109c23cfc2a687b50ede497c2c345cd89c215022dac4570c1219f42f78f6e8a1f096428788a30b6a173447445e388263afc74345b5893619dc7c890b50d6221bc40d8213061a1534427819b0b69173644585ff0b9a1cac737922710dd17362f288a3082616d685f88ba8a1f1f3412c8603111621bc1ab850f11d23f3c7c788bb0f621a0c179884f24361fd2287c86f0cee143c3958f071d0e22ec24088ed1cb1143e1f585e5006a00c420984111176110424084928963182486443e98b6a096401a80310aa2178c25887570ebe39bc39985cd0d9e104c287844108ae10441f483eb112e3e54240866c8a1f15442f184b10ebe1ccc20987570e6a19f47dd850e8cdb202c34088a68a1f19f425482590f021fac3b086451dba143c0e481cf0fde205c40790bf101619b440047ef8cfa00bc01980310c163fc432085c105563b5c5f28ca919562dd41038c0e8fd712a4036850f0fbf0b3432247818cfa49fa3b0c2d705aa19f451684968d9f154425887610d9e12a44028781110e07f43ef47818f8619f44d7850987be19f4050927f0d5e117422d85090b45104e23d84128b9b3aa42a884b10eae39bc12c92690b9a138c3f745cda4d23aa42a884b10e1a1e043ab8e6f0b9a1fac3f7cf3f11c51fae754867d0abe161c11b87eb0ff21fbc17d88528fd739bc79f45b584b2154425887571cde16d433b8f3f11d116d62a884b10e1a1e943b086cf0b6a1fd23e4c03300620be492145b5805e00cc74088330b6a080417d901d109d16d60ed81d9109e3fe440d441387da475212cc8830fd615543e485e504b20bec2a485b50c9e11ec20945b58fd6096417d854910ca1f243cf8f071d0e104e17988b284b3104c41887eb0aaa2194017803320921e9c366820103b607642a4881304b214a445944138bca1fac2aa802f006600d401882fd1d021e9c3d286cd0e5e1b8c100827703b607642da85491026104c23d82f1026e22ca2e6c5511f0617342584a4d86224002525c5ef0a81291e16b8644896300cc01a85e3096107f6017803303f9291684b82730d821a94005423184de423201bc03704610d8e01b83628d1300dc34443a5806e0e922d1c0370b45290601b923089bf00dc26f4349806e0d2251fc0371cc528f601b9180947700dc919471d806e1c7251bc0371d1128b601b8ea687f700dc1fd4a2b806e45f2514c0371ee9097601b825c944f00dc7af42f3806e0bca098c0370261288601b8e9e87ef00dc1fb46af806e1aba50fc0371cd1092e01b824a942f00dc786402d806e00b203ec03700f9020e0888082942b300c0fa8db487f30fe41f983668af315f42bc81aa942700dc1c68f4c941b3c2c0ab814f19f11c6e023871a8803155420045298bca14a2505c5e7232928262f28f6682b306bc0ac45b18ad216c2005c10b00151cf6064873c940306bc89446b18c1e1ac2071c61101c50e4e252839284ff158413f42c5812a0b124ffc0951fa927ee04a914293df0254850428b812a0a2a143c095050d17d604a85f48cb3121432c49ed812a41ca4e5c5bb0b7a16fc2dc9108937b02547d849b58a96462a4d7c5592511269e30a918893230c1c79148a98bba42f2007c5f922f1002e06b80f0800b002c34c809b000a003c454498f930e134e2698e6c930f025487f471b81861c6a4c1cdab1c8a053c644497b8d063a2c129909b0a3a0b7a074c2af054e03a48c349798c26477a4acc40b01ae042c84049298236046431249278bf24304913491f809e012c0a589179a360f0469048fd829e053461248f5809e01246cb8c3f0782363a476cf951eaa0e041c184908803076c17d84010ca123ae14c85d6851302541444745806e3b3c3a24893806e3a8231ac02f0c69))))) (q (q (q (ReplayFast.packedGroup 6 0x2d405d8be287c711b473d40cda0f203341f14817902e366a471c13f236619dc8b6882e917b45b439a481d917a20723e6c0c10f9921d608681191a151d363a688748dcb0b3418886e491ab0bec2a448c98626093a111c2230f2d033606688c88dcb405c37248bf917e35140a68ce6917f05247e348bb828e31a2417c82f117630bc0a58ce69177051c0a28c26916f3ab46b448b3829a053c60e48ad80623dea3c0c781190d14be29788f68da30ecc01283a11fb50a0e14386d105051f3e02187ce913f01ec44f48a780ea01c422f48a38722144c44fc07708bd226e8bf88808af305a42bc48339a06051469d41d383a6194a409c81310650e0e1c183648e8f152c2ee90a5218911662b08746802f076c17d8458802b005c00a4249849236da44bc58113c213ac4ef489185f2248a445c37706e239223bcc779192a32641368c9a910f0be417e89149107179c20e47cf808e1f3a419c833191a043c64c4881804a451a39bc13b0e691c7e6c68c9f1b0633cc38f8d948e6b1cdc39a46e58c221b92427c13b109d2186021886090cb030c1bd8f7a9017010c432474d8182202a39ac74d0e6a30a40ab8ce090fb01b451f48758fde202a427c779109d21be0a2814d1a85204e08988128fdf03143f748699aba160c6b94865808e011467f4861808a010460d485d8d7a05f242bcc3104da30da429c04d038a01f23bcc77904de09c46a7484f9d6632641368c94908f34f46b481451a0921165068c691b02052c68a42bf83820afa41fc023004e04e2407c0c3101d20ce08a8113021633b200ac0150271194e02486528e6f1cd439b814f029a305a418c8311cc20dc4728483186f60db472d4805900a30cc0598bec905f34d4621815119f120b6305882e9037052c628481798fa052c691481382320434647480f816a31f237dc6fb194d202e6b0904f189d201605d80b517bd20062a685db117d1fd66298d69029634123edcd470fb6366a3f7c0b718751fae1b68e528fd3013c1bf807c8fb7051469141b7836e1e3204ec1f501391f3e0208c208f9b02dc05e8bdc8107010c04147c99a5e052c645478986fa39523c0c14b1a551dee0a58c908ecf052c5f346fb9926052c60a46a7808e1bea01ec11300790afe1be82be81eb045435380f48ecb00c47c245cf859201f22e1c5cf0b860aa2399ced7012a1cca3b0c09504f6175a3afc75f0ec206fc0d88dc68ec31d7c6df81b51bc51d7e0d981c1037a37023abcdc903623792049c54708de024a39dc1c123cd1c7612f871c8877184c21d473799c634c40a58c2a8e6b1cd40aa814902a6306239ac74d028e051460f4733884623aa36ec7310dba051461247319a661b7461f400586e60012256c8451f1a285216fc2fb03b6155425682de8e5b0254251861521611cae23d91e91dc23e7221ec1db087911661ca856308b116ae2aa85aa8d130124344472782d6061a38fc10b22051c061b9870107a91b8625c8eba8dbb051c3bd46d380ee3f92367c6d524b91abe482823912c1199e1ab87890e6e3b92329c0c900f917c625c90b28bd3012c02682a48b9b01340e4807c8a0f17a42f689e2866f029c19b44858bd212ba207c07500f6093a181c3570b4903664e8893b01b2281a17acce5029630b2124cccf04e23812123c24704920c2448e4249848e0bfc124890b0bc61ec417a830f11f10bd6242901f12a5092617a895105a6092433f80950fd217c47f8850708ba092c19642f5849219fc12382ff090a254c2fc830f11f2077481187b50daa3032124c24705fe253c12487b30f621d6c17a893d060625442f1890b04ae0b0416289ef0a8224d40848ebb0f1e0aac273861512990c0e12382ff129e09243d885e312160254804848512a61ed43b785610cfa0b4c19682370b9a161a17ac2f5217e251217ac94f04921ec4788812d126a46b44954249848e0bfc242897d12a5091e24289530fd2091c48e825f049225147948e79025623e417a89510bf21b3c811893d0f620fbc78886dc85eb19f480c4249826e287c17a4247848e254449a85e50da6092448582570582406c33f8285050e483c75d80ef0f4a1eac3978617236a24f2124c48512a617e42f282f90ca61e7c7378e9d060a103a123c9350bca1b4c33e82cd20360cac333890b046e0b3433e848512a61fa4329879f1d3a0c0c47c8249048a091c4a786af0ac240ec77f46d38da6251423d89348da712144a990bf127a1804182865d0f62178c485825705820a1c142916d1ce11b4612d81888ccf0be448582d3064d121633b86110622199c29d84851cfa2472242c3111ea625348e1894f202e12144a8850b09ce23e41808e46890b184418886670a6a4a9c32482cd090a064415382a50b82443432044858c220c44333892b0aba3d4c4a6901711f207749538301014e085436986d10ece3c44192893d090a25148e88934874b06f47bd43a387460e9236ec46b072a24aa367c5f923ae25147e78934882f17f43b3875b202a132c20b86208d1715ec0f1831503520bc4116808d04691a060e781d5051119b648482fb137518268ef88da8c0f0e2c2f7c3350699178e17c897a8b6b01340b483fa8b6312842f785d689db0704276454184ae0a12287c03102260304345450583960a1227ec60709fa17bc31f40c78cee031a266c379023a43e2232c1831e2d104e0e191da87d3) (q (ReplayFast.packedGroup 6 0x40e01b84a30942142c16986390206165c321848d17ad0b4e24b83df05a518ee40e81408c7300dc25184a10a16001c5e58bd3162210242cb42d3800e2f54169859d806e167208bc725006e111c027804b0942128c45088cf11ae230c08b4593806e128425185930a1516f6068838d144d164e36185928b3b491c2cbc0370942128c3a880370942128c4b842d3880a2f3a041c4050105040e5288006806f19f401b85c50b7a040c31f85970c85040e29686410c7200dc0e88129000e0cf429e90dd11ee0e3434485370636211201dc489111500de01b8007067a190424788f6806f0cb41698641000e0cf447b838d0206033c01b90a3112500de320863b0252001c19e88f7071a00dc5b486390946129422b8eaf0b3a25345ab8b13000e00d401d81131ef52946202840b161d19062e285bd059a19f43204a3b839e0a1240ed061103926de7648541054a185490548fb89922272232ca510582155c04a8a510a8244ec152861508c9111e037806d088d0f661e083d8848b043c08c8cf8846b091411a42af82320aba3f5c64b1d611d5e53687568fd3295c0a78149185d0abe087811d19e90aa615782a883570a947ef81aa8c670dec1bc87ea870328ec4db83811add08d6319823486c33ae41b046a7836a1a9a268c8e901662fd21bfc949047226721a6c8fb12ed08462b782108303013c1bf83330fd213441a6834909fe0604895481f808e01045388c71188a31ac40f8c74950f0e6c0004a838b060f6a53fcd930c3e366253ecd630c3e359a51dc11b147529de6198583188129ce018803519a5268627384eb134129c6023804118a910d61bc843488a30de422847718ee23b6237cc6030df10f661b683d893c3278449d44af8a9612ba3cac5550f291dc634287b70c4d1d1e30a90c683ff153c11c81d903fd15e627587468997176c31043bd8bca176c50241df9cce29c47074195893615342ed84e70bf6107440087a70f4a1da43b7875b23b2132c2c291d30c4206c41a983d3077a047434987710d9207740ef8194851315e414445c98b921902538c0fd20710abe8c982ae94df13ac81346519f0619442aa824690df139c40045b787d616da2ccc0b9233914c629885390b31054e0a9886f1afd29b60d981bd1b8502ce47480b318850f8e07683e294d7073415241a3839a061a044c08916ea068c016415390de054a534c60b1429296e12b828694a7449c012912083d7006400e81eb055915ae52981490ad5294e6a1814f185921be529886f19c918be017862f04b1295e69a8c4302aa3602529c149028a344a3bdc77b18251d9e5f8876717c10b6e6328d13029635fa0f0c1e105b526f627589bc94a30b047388540949b09bc1368cac83c307842028407198d11362f382530899292e2058cd8948f484c2a44a3b8222047467649b78232043468341539a66054c67b462f97d626dc5f946298c5e18a42eb4a1f92420bf44df492b83520a9248ec92b1239285604a90b093c308e44c649b789922fba15fc11d057d0e060878cf486770e1c1c0833a82ff05fc142493585f60bf44db48078aaa24d21d1c285215217541d184768b27164c40345cf8596173a4efc36d21f126ee2fc909d0c450b1e12b82c72022182c922497b829631e24b0ce8b0d060b7a0b5c16b0396400a4a9cc3f02ae33da2cfc5310a72167a495c305125521f643e837706d631d24a8c55503b611324a7cc27040e34024a6c00706ee0dac5df494582561caa49ec01505e924d62a8824692570c1c4b9491d945e0c044d8490b9b4a34a40a58c828e6330641038ce885eb1b7417a8730920b48ac51d48fb84722492445d2a51b55001605f800481d3175407444ab86da12aa0b6cc611af102f612b816c813b02f404e46dd82561b721f4c54f07d11fbe1bd888a8e8b03043f7417b835e05ea1cec39d245d12c622b84b08af3070c2bc45e98bd21d122eec5dd20a118d605d8634895702fc25545178bce145a26fc61309bd23e66ad8d0102963132476cd5d022a325a471cb59164e052c57d487d98da0dc4635462d872218b422f475586f613da257c755095d05b643e816c91933be477d8826916f36a46b285831b2d21a64348d6c9147030c05a8c7a9103030405a8c50909f37ac71c85831c5520ce0e5818e850742642c4418f8506063a409c8131b55206e0658fae902735240a28d2c900b04ec41740cd8cee033495347818f0236a23e7c6690cd6172481447cd837206cc6d746d18da2359238fc7cd10091b4640d8d028a5f044c08c8cc481f720cc6b240cd91c6033409d80cd024e03ec22f915d0e3d03ee47180cd01be049c07d86050902122422d83b30da214bc21089ff02711f262a4890d22de23ea19fc33f1af503360a190610b0219dc06687cf113e229c88f88a30f923d4a3e7c0cd0cee160444f88a70f9e405c12747cf91c612248838677116d1f26464832c8e3f0e241d94633a02e06aa2d8c7c91b5903c6682814d1be1033647191070cee192430284810912116c22e81430116418447688810272445401380d501da03ac3e785b12342033440989ef0a5e028484a8015031a06b482680f11062203c7bd40f1a09a204c3e78d89194e213c38f80f10d4a3ce41e980b90d3a30da066c01b0c7618cc06648ed8cee050c83088e3220e0c3442248b7916e1f243fa8583102d23ae1148fa691d3) (ReplayFast.packedGroup 6 0x13c63b804d189a007c3538c8b017a311c120906b18de0cbc343801d00da0622120c04f18ee007c1b58500817b09a40258c27006e305400586a50d8200c4086804f18ee01346268281035e236438d8f3917c631f41b583ad18dd00de134803718b60134626827d188e02f40598be303f241bc46c40bd91d202ce09d8240806f012c6138037017a02cc1ed8c148167012c61380b3027611bc62140b397c600bc01b804f18ee007c059850906e20dac6458c6f20d6448c62384a90805142605e804d009631340d98c27021e0a0487c40bd8a1202f460a450984d2428a237c145185d02f61378c62806f012c613804f18ee106464084150c1a11bc01b826900960ac4026801f0c32182c15590a30b82305431f8271017a311c280d06b18dd00de237804b184e013c63b84191902105463e860d009e31dc025804d0562309c62681b3021e1864305803705561bb412b87bf0a0102f663e804b009a309c0278c77189a06cc0878035017a00dc37685018e36310a05ec04b056201341558019003e318c13680bd188d11be0278c770096309c20c8c8109123222201c04d189a06bc0258c27021e100c60a90a304d243c435e84338dd20ada201c27107b7100c31b42b383661e8a139c27300150a5e1bc811d0d250a3e093916d01ba3b5c76584230b8903c635b82b30a29026e27982b3217102160428d68810f06142a04085852e211c3fa85091a0a37f48a88df708660234280804301e20a3c5bf846f1ef614c40b0863117f61ad435c86970e22403c04d83d507b6153c0438085239e158c8c64631836a0a446e14531852e41843fa446f852e211c2378509806200bc65e813b17f511be14b8d051bfa1fd4423808d0a020a3c8a88df70866010c0788f7b11d61d5a219c37906da0dcc6fc8df51be610962128fa8852f37f414b8df908de10b421984311bea142465e80310c620dbc023828f0a623dea318c0bb016a2fec8308c528a630a5c2378415085a10cc2848cbd1bf2421c2038dfa8a132e0c2e28ed688df45b42848df708de4544830813c88df0a5c6fc85091bee14c48b6846f021204846f28cbd00620a3c1408c53016a053c6f8829d0eae43e41378dec8a630dd41b78df31bea0ccc833450988de042403885091be205240a78d3d1f26314a284c2971bf20de42378109024245b4147829d1b861d5c02280c3115a32f2237c0e51a7a051c6298021052e02ac0658496852f0a3c14b846f1bfa37c488390fd085234f40148021053a051c6e1875718a6011483080ab222a2fec0658df51bee0db431a4501816202aa237c297052637c214bc1491a7a441c6fe428f9706046c08c810d022637e46f28d05197a03748b68297051e272c211852c88bb245c612445b92f6347a1d8c605227d0906025882e845f08bc22d85010cf226ba117c60b08b614041ef85590cf208bc284804b003e006c026927f24c2115c88f863123420aac1d8825f04ae0904237445b8cf20f7c29885590762125c22d806d003e00748d088c5105a061a22dc8e107be19e424b845d08b6092a227c407089d1df617c82fb11e11dee22b80cc8ee7029c48a446fa42a11bc09f476b89ce138c51147619aae31240a58cfc89d30d4c27490448cdb19b417e82f9123507ee2aa8f1322e607ea399c0950e3a39f2107c327065a0bfc107472580963e221e4c3c90de6106a372d16d07190a2607186110622212c3d58257058245b414446c38bf226f425a46a3860a1a4617c80db0bc61e7c74845b78936180c2db87828d130b044db467186422112321c5630ee514d63a2919c87570eac46189a909d626aa1d5c9a51342268a1d3c3ab074e14d2320c5db1f5910362ad840c8bb31764409463b8a5227e2146c935051918e609685e504a60be432a88af0f3e149c90b46298ac24a72304c30d0f9d17a6906877c8bb33ebc4454337860e0cda003c0070fd507ae00381ea8baf001c88b45d3800e1d822e8c00714d1172600386288b8b001c50a45bd800e1cca049c0070125090600382408b3b001c2f4459b800e293a16ec00705b9086e003821a8123001c0484597800e27fa2c9c007221115f600390da8ad7001c83a4547800e3a62156c0070559038600380e08a7b001c7634535800e151a296c0070bad13564948f7a894f176c2f28a7a846b0c347a9857d03c608d477b44a5800e3f0c848425584aa24b2251c77b1949128663f8d9e88d341f42a4444d84ea4942223c4eb251910fe3b5879b064510f62fc862282ab10f42b58d3302aa30fa21ec56b1afd0e361608a5a86c717042e4436185fe1fa2169c37b1505087617c844c8113012404441178baa2412059c097016500de087803681d3171c0744103870a263a041c6710dc9016e2aa843c806f06cc15d4007806e17142e881030c86001c24485d90c19001e1ef821d006e111c027804d0096001c2e28535022e1a4402d859709aa10145b8860880b7253402d8007006a2f345928083177d08763928037088e013c026804b09462f4c5b98bbd0d4623ea081c4a10c86040c1698361091e14b429a859b0b7a0e3412585c50ba6128c253812304390d8629e852d094612941b0848f0912171401b8007067a17442ce840b1626049c8ae843f08d20d8a250c5930c850b4e0818643091e2f52081c2d30cfe040c003833d0a7a128429684a5235e11a409d83630c75))) (q (ReplayFast.packedGroup 6 0x474c27391a90f820d541578f990a6a49e20f7c67d046621ca0b2c2b30202044433e801f091605940368101098e0acc088867d00de007c2c085130a9a3cfc3d9875b0f6a1dbc3b485ff091600fc024804b0686176c92c91d309ce46a4157862124f208dc3a281ef06de11fc42d87c507820e9453b41ef807e01243e3885f06a60e941e08c4082cb3cfc3d88f5b111e3cfc3d88f5b0a9a1ecc3ad87b50ede1da42b385ff007e012402585db23a6139c8d49135055e3e6431092790e8a114c21a91f503de1eea00fc1650036006400e801f0a61059615981010222059479f87b11eb619fc44441658cfa19fc0b24343918211fc45241659e7e1ecc39c8213117211fc45083570fca2222088c67d0cee0acc33f8111115611fc1e5887882230404477867f11ce22547dc8878820319fc33e811110ce17cc43c88730bf20acc0b2809504d2176c4368f310f6a1ecc3d888591ed21ce43ad86831f9e494442f920908fe218c42d855b0f1e466c7f991e509e604020b2c86d104a15842a6913505fa1f72088c165022222140b28111056619dc46e867d0cfe235c1e8889d11b6176c31387b10d0649443d9875b0e5e1ed47b4854d0bf20d0c504878f233648241f588b509e6232c2ad844b0fda0cf4740810108210f4646d85f908fe22d47e7888482230acc2f98111079219f4027804d1cce459c410853b1cfa21442d587f6879319f447741118be6122c027804d0cfe399c8df916709c214ec08888e7104639f442a85db07921dfc341841d05f61ff21e4c3e90ff9044633f804d009e459c2ae853b237e138430a804b1cfa044421d85d513e2172a088c6270f661d6c08883c91081044631387b30eb60444450878f1111044631387b10d061ecc3ad87b50ede17e4026803f0096176c2a684cb213626ec93c8111056209041e983d1055643e412b87be87970ff447343c98f1e20f20b2c67f02c90d0e2fc84451f9e227423f88b482cb19f4159834307e20f2c1e488ab114a21ec2a6862714121ed43d888990daa1a0c3f1921b1d0221044158ff9240a059440643c985660d0c1f883cb08fe0ff41e488db116a3f2c44243c98566122c027804d0096455c21d89790c2613842ea857b07910ff6463874111290f26159847f007e012402583fd0f86223c43f88090bf20e542a685db014e0c1c1e488c909b230641e8827287fb013402583fd0bbe136415882aa87fb230423d867487e317cc241889c87972284109848308fe239c45c85f91f9e22221a1c2b309160d0c1e58213088a22221e5c677079623bc119c88f0c02158c4cc85e511821fdc119921f10a10f2e2b182b30cee122c1a18445112a3e3c2a691350fc21ed417e82fb0daa20a441e8ff9079620221a1c04f0092012c68f8c2307823462159c67705650ba645084e711490ace1748509072a013c026804900960ff4200872506861104339847b112a1f0c44785db0bf2189c22e88f50f661ec4451810d028a1d6c78886250c4211ac27083f122ae053444284e90a020acc6e84401809e0124339847b10f50ff6174850907fa225433f8a090a9a239a1fec3950092012c7c783ef0f623c4436e846a85d3013c02582e907fa14fc43f43fd85d2142444a887f10f63e3c3d88e8b0d0643643f0812b026e100441e42e98a1214544638049009e012c22e87c70bca013401f801b003223d417a88a3021a247c0a6813915ea312c6398c7b18ca0db4174849108820ff41a188c1124e06d47bd43fd80d6013c026801b003e01bc44c83fd08be0d5c2e4862b09ba22d2284c5090a2a217a298c67f0b65145685f806b00de19f48d34509809e21e4026804b0cfe21b42a6850910b60d0c3928873088217e442c847b0c821984270915710cd14264cc88588a03013402484c918960f046ea44cf809e01342b9916688df05049338142889b17e486084b4880717b48dc43db8ade133a1e4c56d014e0f221b5c0af13210bce45e813e85db261c296419b8336276c1ed929b13d6271417689c1060a15b402d891083370bcc4f583db0336405c4b1419b85da270417989eb07b60c0418891c3138a2eb4109854d03350bce17689c1139e11ec91c42ed906e0bcc4ed82ed13d60dac3d88f5b139d0bb641b82ed05e6276a176c3db05da258c779830d138a029c10183db0d6227547a989e506ae15a42d289db0902495c30443db87b619fc10943db8cee0f6c4f5840313820dac3d8868308990f6e1ed8f3488073d0c1ed89db0cee0b8c4f543db87b6436409581370b52270418286f512210f6e41b848108fe27ac4ea89c51f1e1ec4341891105e6270490d89ce86d7407c79f89630d162792197c2a10b7a45b2139c11901820e92120c1bd0382161a0f2cd81117635120d2c6171e8a06a4733857b034a07941ae84df147e041c70740bd8972181c2e940b3892e125429e911e806f318c621801d00da00dc0598187188d02ce0258c27021a013c63b804d189a00cc0d780b318de02f41208c1504e61a941d6871b18f909060258c27027611ba05ec04d189a00dc0258c2717c607e452290a3182902ce0268c4d035e012c613810d009e31dc140836b01662f8c47481f90f1902ce05e80b3182902f60258c27009e090463b4037809e31dc0258c27006e305405e88e9101e0eb4637824192b2321205ec2690096309c01b8c1500161a943848031021a) (q (ReplayFast.packedGroup 6 0x20040fd886f14be13840b98a611cfa3ca477386150a6607a40f3812f09ae1304199801e846740cc115c0950c9a39f47948309040a0b140f384a50d110896499821914ca1a6c819864d044a0bf44e480951e520c2410282c5094a1192112cf130f3e39bc8198985238619ec53342198cfa409206dc3050432036c3cf8e8f0f623a2c16f8932841317842fc8474834b0de41be8e4e824b048c0b240e181c2049200ac0150349081600a873283df00542e741eb802a0e8a08bc015022d065600a859482cb0054509415f802a1dda0a8c0150b4504c600a8a40822300541a44101802a28fa05bc0151479020e00a871c80fb00541fd406f802a28da036c015145901ae00a8a2a80d30054514404f802a0972026c015144d012e00a813080930054510403f802a39aa01dc01507ed00de00a824a805b005450b401f802a00b200ec01500f9006e86582248033158c0ca4015803a007c00c80150092012c01b81110e6a213409583050fe63d747a587b9003500de18780188037005400d86010cb9007e00a801b0c02007c1e7854d006e08dc00c804d00920c3c11540378ac20a0a00ed0330033007c1ef80150036180400f80190092012c00e87cb103221b401b848d0cfa3e3c10987b30bb61d6c1b58d250dba029c18e831f0892314462c8523002a006c300803f009224a444083a4806f007443683431031007600a801b0c02007c1e78049009615842a68f310f6a1dbc2c48585037e007401b80b700d2200c3de803b0036013c01f804b1f6a01ac7bd83510f1101ae086811b1a4d01a602480370036007c027804d0096253c1038ddb1ba6122420c8dd8803b00542a68561003e0f3c00d86011e621ed43b785850b1219f400e88731006139c11c806910cd007600f848d002a15342b083cf0036180479887b50ede16243b4801d047201a43f6801b009e01241ab8325040e31ca034c67d003e123400a854d0ac20f3c00d86011e621ed43b7858509c2013c02684dd0b8e3e543fb80150a9a006c3008f310f621a0c2ed864f0fce11ec3f0401d8cfa007c24680150a9a15841e7801b0c023cc43da876f0b0a13843b4804f009a2084939881509ba171c4048f951332204200dc01b002a007c1e7804f009a0064024804b003a123433f867d1a4a228445285610a9a492442d87b50ede1614270861f05d2330444e831d22c60dac406401d8092012c445801b003a20341a1885a803b006c034801d108101a600d80150cae3d04243401d80360054182801d1142158402d87e2803b0f7c00f401b8096006c00f8049003a222a00dc06b003e006c00c848908fe04e400f83df020239e400e8015009a0124025803711f228344228069063602141038819102218a44044069803e00741ef81011cf201a4036824f065901ae00f8049009620bc00ec48f091a1c9200ac01d002a007c246804f0096123c21c88ab0092225425084450791007633b801582a2020c00f83df00d2006c00c801d0092012c03680150622093c11a8f77090204e439a4015803e01ac00a849300de19648ae406f80d201b4776806b0092012c037893c802b1204324801f00d601a4036806f0652198c1868313002a07ac0a041518092007c44a804b07be21e41e5882f141a04ac09b885507321ff200fc01f0092012c422830f003e012c0a88049009a23e40b2803700d201b44018207049e02120abc6cf0f69020e2f9804b00da020a0a8c01f02be055c0a881ef03e718447b841ef90f20c1c088880282a3055c0af8581003e013c024804b006e34547208e3f06da07bc0a88cd083df07bc134815f003e39040278e3f06da012401b80b9009634540ab858100161a9438883d683df057c00f8e41009e38fc0248037017201346e7804b1a2a160401f801d00da07bc668803102160f640d781871b7107be0af801f1c82013c71f836d009200dc0258d1502ae16040a8c0b907ae1c8434b8151225a351409d8c0482af057c00f804f0092012c01b81ef02ae4ab468e41ef9c820f0471f415f82be007c188887902cb01240278fc5006e012c40b814b078234720afc22f003e0bfc0f78f2b0f6a1ec415781f304661a0c7b4801f05fe01b4037820502be133c288415f8d0615b40248037009e013441884db04b2232c24c8f830aa213b40af8e511bae0f143ba8209102a0c540b2415f809200dc027804d007e012c05c83c1077e34746e98775021e08240af42058bb61da400f8049006e013c026806d00de131c288833105660d4c72883bf0ca2013c026801d00da201c0c48247239a07c41024353878213246eb42b385664112198c4e50db60ace1e08e60846715641a941f385fe3cac3d886830f6a3da42b68049006e013c02682330566234c7c1833111b6136c270831b08e61fdc0f98084866301b403784c70a220cc2159c5db056626ea1a9c22f003e0d4c7978820855f0abc1a9c01f0687012405380368567138419842af85fe155c2b6801f1e5e1f4402d83090ffd08ce70683c11c1507be17f887306321ed43d987b11ed21d6c34181ef10c642dc43387dd0ace0bfc02d8309107107be2fc804f009a3f440f784e109ca136c43341ef8aa2132c7de840510b1059646a87ec82230134024923c8203185c2ea86ac803f0acc0808111003e05942a68f3f0f661d6c3da876f0ed2122c01f8049009607bc2ed927324b2) (ReplayFast.packedGroup 6 0x22605f805d16d6022458280dd020606bc8428b608113044c5cd8375017e0a4c5c8805d16d6018424f849b0812022438586ff0d921aa40cc819d0362080c1058b7915ce03247d7827c817f01745b581131736127c24d8b85036606643638705020a2c1405f8b9306ea022205fcb8500ba2dac0d9849f0936066436386bd020a2c140cb8b6114b6044c5cd86cb0ea602fc2f88ba0832f127c24c827102f904160898b9b170a127c24d805d16d606cc0cc86cb0ea602fc5d08ab702062e4c76b80bd8716150405e81cf0972182c8924103893e126c02e8b6b03321b1c38281131736127424c8375068e10145ce40bf8936126430f81c106fa13da02ec295170a044c5cd80610936126402e8ba10c3e07041be84f70ea61bc415e4089893a1264204834680bb0a545c282a305362adc24f849900ba087c151829b156e16fc05f81d301122de402e8295170a044c5cd8061008e0dbc0828b99018a040c5c9833520d615045b08ed700662c141388338820b044c5cd836f008e01845a380c102062e4c19a906b075a2d8443b8ac8817f02245bc805d052a2e140898b9b00c2127424d8415085e2e5c023836f06b61c4c38786ef1d6a09a476b8b050a1e2d1a044c1c9020e04140248b99042e10bc1fa8b97032e02e405f8ae701122b2210bc1c900ba0a545c282a305362adc24f84990496085c29641c980ba0a545c282a305362adc24f84990392087e29685c5042f261c76b8b61160a09c412a817c83930a8c14d8ab70b7e07240cb81d3972e0e1426941c9968e02ec05a8ac915ce087c5ba419782262e6c1b7804700ba0a545c28061093e12640818b930dc215045b08ed700662c14346827110b9040e0898b9b06de011c030849d0936126401a90ed00ce1bb438a86ff06b60d1c22284090576065c582405d83920a545c282a3053a0a6c55b805d05b206e40de85bf16c22de40b486e104422e4c1768103172e1e140c4811f0966074c03a8503049e085c2ce42ed885a2e7a0e9c49d093201240e98b9915ce0f04380411385da044c882813e85db10a45cf42d9956e06cc0e081b916d62e845b0829b05460bb2147cb7906422e9213ed069165d044e55b828e80c3127c24d8061168e044c08c810d160a2e1458d82951dae2dac35d849f093209a413e817d16c109de0cc8b6a83af2fa45f1814b17e90636068849682ef0f7c221416785ee0b6417e827705e2075c189830d02ce05dc6d982fd09520632189c34d145d06360c68945211d075e18682d905ee154c178827702ce0bf47f787a70d9a3e2c0eb852703b222bc0f5812b1e050c3623d816685ef059c23d84a90a0e483c3cf8f071d0e24c2178c27702ce40cc517854b108618ea16cc9e90a9612a40b385071ece271a13bc16704ee27a448981db0a960b6425485070932210c23d86550f3e271c1ca864284ef059c1f684a90a0e126412982f112b61b5c472855305ee076c23d86550f261fc4505830d0f4e1e941a081c10d2a1b34371861b0a321d9413b42f18a960b7c0b3c167095203620b3c9d11276059c53c82f109c629d4345917513190bc649d82fd02ee17ac25482f082cf059c49d42f188e61c343d2865082cf0bf451c839505e2059c4c642f18b360e4c0f182f10aee0c541d0812f2452007a186c25305f21b7a16fc47b0c710a2e0f481331e3d07ae4b4831312e60b7c198896b088a0fac18680950bfa0c9423d896d06860a2c4b781eb058a0cf20f5c095059e06140f590df050a04d4027433d80da112c8fc834b01420072145c5dd0af222a41288173067a0a2c142844b01f20b3c0364343861a02541898973064a11ec4b682df066225ac22285fd0ab625bc86287911cde4a8c4bb867725150c962a682df066225ac22285db0bfa494432087a509d61cbc3ad840d12dd0c4e18682df0c3219fc198927f114e227c7ab82c500390c36186867712ee19fc4b985610a9a257c16f913505fa23ca186c95f064a0c34240897712ce0b7c31387b10d060c4a186c967066225b4243896b07de0b7c1a18ec50e921ce44b484450df20c321a1c47b12d10c96198896b05be1864192896d21b225a42228e65114e44142ec4325864a4a9c4bb433192d20cc416f85f91f9e42fc4b6433192d225dc24189670cee183c16f833112e6176c7cd85490686494423d87a112d90d0e16f833112e6139c2b1854d0bb61e9c3d287690eb60f0c50483f312d90cc685f896d216a25dc192c2df12d211ec3b8896685bf25d416f822f12e50b7e4b4867d0a9a259c504896d05be1ed43d8876f0d061534166832d046e473c270882d06490b7e16f89770b0219f47958f8f244e3cfc17f896b0bee15241668457096213f4322836307720a9a192c95f06273a0447942df92ce0ec44b489730ef6158c33782df12da0e5423d8ed90e961bcc435849712d60f3c1e38357061b1d3c2a442e988f63c8216fc481240625ac4b386050cde19947cd85390a920d5c23883f91cb10ace1f5849b0c06199a157c5b922710a2644b819a850746c40a0425d838629aa125c6170b8908d616087ab054a185c8b6405b860a016a112c2fb03b607ea06dc0db14ce19dc11289fd202e0c443a780c7109626145198a6114ba0a24295830106ae272417c850d1c35036e11280db13f9089681989851266076410c8a650d3608945318565047208cc4e482fd22ea)))) (q (q (ReplayFast.packedGroup 6 0x39bc7f0869483a3384c70a84071989039e0738cdb1496392a0e7c5610bd216120e3c4e109ce071a0e6c4e109ce41f448641c788d207aa01cc1c7007236142038c9c81f703ec7d386d082e311fc1f987af00fa48ac0b84157860e055c1ed41c9a2b6125a075c2c104ae185418791bc816f175413080eb016d071e01c8405081632820e1c48f111506fe53f8d6c836f46cc179401b8a9a006a0d7c391071e12420d5c1110be906966f78c51029e35920cec321092905ae0e583a9000615f42c883ad02d5037e06f8592832f029c4fa419589c21dac234417f84b605fa0bdc2fb0009057e03d80730d0200740af8a3a829b0b44167801c80cb01a433f80648293071c0e1828482470744282411386c20792086c12b05fe0e62085c2612469041665c8cb3040e3042081c2bf094103ce30e861f095d03c6714861f1c5900de09380370cfe3d5a073ccdb080e49f206eca4d03c102ce76180b30c66116a060c0d7046102f605e8a5a817f156c19e40b9863619c2059c36f03490276131802701ca0aa2044c133003d019e0cd82fd112101461329033035500f6182830703d500d60939284800b019c0448e35006a333401e8005080e38da002c0051a2200d466680d7021603cc34f86ab0c6d00f60448e35000a344401a8ccd01ae042c02184150832389c01e80f30d4a0144876809c80a301446bd403d811238d40028d110832389c20a8035007901460028d11067e05140a68d411c3a01447d340899af603040028d11006a3334085803100860cfc0a2814d1a82387431e808501663dec6bd80051a2205146a080891c5e38ec1b683731c4e109471140b3836206f46e682911c0502268a8808880a3088c1148051010902767d48e228113001419f4035800a34446bd8089006a38d40028d111af6043402180df0276300c01780bb029a0cfc70e91510c7a38bc042837904e6380c8428db5095a06da01acd7b000a344404480351c460e2471d8127174e04ec210846f013a174422f409d9c76037c002842708fe165c957833e806b35ec0028d11013a38ec2448e2f06e600d46bd80c1000a34440868043174e300c0a0846f01be02540a6833f1c3a18f404282731c0609e405990851c7a12b40df878c813b04ec044c1451a81019e0608d7a800b001471d40518362373201ecfa9240d00a605c916c800b35ec04480bf013a389c0448d7b0182380c08c80291c6a019c06e8fa914a641848b68e23240e38bc601803d00a2001206ec09d1c4e00a471a80671af60224060828122da00f2014c09d1c4e022409191150052042204ecd7b174e011c06e8123220e35040788ccd006202747018147029243f48798c631c3a009c01080e7054214b439e808504e6062c1b88f8113da38f204ec0dd220e350404e8d7a81e302248b640dd811245b471a836f1af6011c04480c1007a02fe2338d41013b05241498e1c807b33340188d7b1c6a046c01e92071ef6380c0dc809c807b35ec018811b1ef6380c6bd811b02c203c401e409d813a36d2044c0bf085210c47138d7b0182333471a836f1af6046c20a80891c6d030605d80b52552300a05fc42d174e02e61258ed680cf0de403390671c5d00b601683b4813b380c0d981c11b9a1b8471e407f89660e5a033c36f06ea389c1998e2280cb0b3c941828480c31a5c3b6405d808e0dbc139403f81ba0eea009c06500fe019c5a3803f163605345c8863d16f201745cd801317262e7c21080b91592018441d8b0501be465c391809500ba2e6c0938b99168e030c55b86b50d721a5c388809d05a62d845d0827b0ba614f431640b9a0c201fe5a3803f00fe2c6a033cb47007e02e458d405d968e2e641bc80bf160a00c403080670e8601742278b9c817f2e6401f8b1b028a2cbc09d8ac9017e01760098b93007e017458d40bf807e2c6c0a68b91028a2cbc0a58ae70c7a2de40618379008601842d6851f0a4a169c0178067074a1ca438a874307aa0b4c05f8451079a188c3ad8718817f127424d841906b5017620a841900b901960328b4680272d1c00980651731004e24e849900260dcc1a240b9828a2cba032c03f163605140a58b2f22a22b9a009c035007e2c6c38587030d922d1c05c836900ca0dd41b9837717362e645d08013160a02fc065807f82962b9a009c03f1636010c24f849d01ae004c0a5807f224e2b9a05fc49f0936049c2e6827681732d1c37f803500cf00fc58d804300c205140a5814d165e2b9c5c8863d16f2030403381bd03622e141488b6a81131cfc227405d9f522e5a01fc05d16d602fc0908293172202245c980b9035a06d40d88ba116f200fc064817b168d02e60818b05006202245c980bf00ba2dac02281131736018424f849b03321b143648105039a06545bc819717320de48448693159202e48308ae6832f0e1c0688536832b02fc08281cd093e126c02e8b6b03321b140818b05006202245c98293172201140898b9b00c2457c5cc83870a6e2d1c065817b829e2b9a082c49f093601745b581990d8e1af40448b93017e04840898b9b09322d840bd810506f20df45cc8ba100922de41d681f51591041624f849b00ba2dac0cc86c70d7a12645b0817b017e040c36587530d922c1401880891726048402280610d2602c40ca8ba109ea08fc1474103817e01745b5849f0936126406e8ed7210a09a45b081af20c9) (q (ReplayFast.packedGroup 6 0xc7c002826d0485003635e869704da07e4006809882f30c7c0bf831f000a27ec0bc8097053a1f340c48ed7196106261378242830309bc20380f482f302d40bc86bf188d05fe67d814b028a311c31e8d3682f3355405d8bf680130464019826d056e1ba435e8179207e002487c80b5017605ee62686bf17f1046e6aa8d5b194e1de412a903e812f0c6c18f8097180235d40bd8e190d7e316c0a38d3f220e0c7c18d8d75023605ec04b8c010c7a022c0728c5b016a38540b086b50e2e0c2409c813b08c2074423e417b9a1635d40c981450c7a34fa04bc31f063635d405d811b02c21ad434b831b063e025c0a0863d225a316a08dcb8f023614bc43a832f1c2505d60e5800282e33e9c02c4113908a441c08941058db204141378c571b8a081c6f0416792320be44834083810639fa0aac95d05f60014098c17514f6129c33f82130a9a059c518895d03b60bec78987a50f3e3a74098819b04a60874857812b05fe05545518171021e0bac2018ab282ab25740b38a310262066c33f82130a9a076c096821c8263059c518895d05f6129c78987a70d9a076c53d867f042615340aa812b0282025c098820082ab0bec0ed839905fe05520b3c67f243e2a8c794812f026605d41858ff91cf209942e0801f02ce471455641758cfe084c030895c82cb0bec4a8415f88aa122c2448d9a82af19dc953414984ae27ec3d580b302d205240c4415192461a440cd404b80963a0a093c92910c9048e0d98242800327ec16080b31d760e3412b864b217e1b9411a82ab0b8e0002071c54d0bf6139c2af85e1096a13bc46481cf001e113407187b30362031415a826b082e10d2071c4e70bc212d432f800f089a1ecc1ff826b2029021e030808706fe24e42a68a09125d021e2c080610a9a23fc90f8923060221c40cd893905ba0b0412b89fb021e1b940b980e312ba0f6c3da8f69010e091c75d84850556230c30a8954813b06cc0f24061813a048c0ec85650472153c03081270336411c17e91751106484c0fd8aad0f4e28c40b9876f1cfa3ca41f485890a6607a40f3812f09c20f3c0d584be824f08cc4fd8a31094e05cc112406180c2043c0ab85ab1dea066c11989f680c30c1c2d5812703360bf4030412785ba081450d8629140901860ec85650472153c74085e722ea1e9c7db81fb0d9a1b543b785ff02ea07fc10883e900c21622091c09d136605443cf8127013a048c4d9415585823a5c4fd41519d02066c115898b243607aa04ec3110139018689680610ea904c60b989fa824f39bc783898103d6489c2d78f29243e04ac8d5899c8247158402d410f9282048c547810f1422016c0918a8f0ada290a091c10f142219dc0bd8940821f08cc08780d3151d043e0cd903312823bd44ca410d8622040e33b9017013b19dc0f9810d013a19dc7a986b1021e040c540899b15320d5c053812307060722091cc771b221d647d388be821f043404e8103149104360698677013a04344bf89f50602390c23d8a34821b19dc3588f53013a0e5408681eb1352264c2b4860307de0d5c0f6874b0e921bcc39c83cd083e028c07e8844821b19dc3588f53013a15c4053810f021a11ec501410f860204b46348fa71a8904360f58549032e27d41818a0e813b19dc35880cd1ea6082c08186110226211404e916d01a64852081c677090219a433585c71f4503de0f48083026217d2069c6771fc502ce2ad838d058a27ec07b8183030a01b403dd25b022101d61198a1d058215040b980db0bca252c2aa921b044a0bec0ed87a7046e1b341008097064604340a0407386ba10ea035c12702c90106020859880cb0e44094801c80b346cc0aa4057871e10fa02ac26123b9014e249816509290006000830f20c23e9c0a040018b8a0a7c04a85d70e5a174412582c50e0e01940008053090e3a0c383848700d6218418782c1058a0e3412b8269027601cc1b4807b0aea1c7c33f848b0a160e043af821e80a71e04285867f24dd000604a85d7071a0b04134802f00ae014c00082f5198204ec1218bf0800301941258707090e0e7c383824b090e01ac396800100a6015402c80570b8a0a7c04a85d710c2174418782c113de0b141c6825704d211dc09d813500e601d403d85750cfe1234245850b0736060411440658e5a0c3c162838d04ae1384059823f0cfe01942ba807b02a102ce16080950bae171414f80b3038206d43b040b38e0e092c13482c1071a0b14119830f0ba21cb404a85d70b8a0a7c05984871d061c1c243806b10c20c3c16082c5071a095c134813b00e60da403d85750e3e19fc24583ab07020962059c86105ea05b4660813b1136070493783670cfe0c7c1d5823f0da21c7c0c580b317e21cc4247803503ee043c3f7878c8167040c660407b863e103c0328037092d01ce162801d08be01cc18f818c80e7034c246857480d70b74161817f14b645b412b814900f60aac30a8365101615040c282c7113e171c12e807d02460b140af81ad00e609a42ba830f070201ac246867f015a11dc3a680b3027608a41d5823f04b33dec87c88de847f000412c84e509ce2332114c21f005e18bc1218bfe843f3dec87c8d72810f0b1404a855b017e43bc04340df8282050c1f180de842f0e547f787a70f3e150c3ca420b9ea2125a0fac6770009079602189f2808f011c021841e83c30b5416b806c83a7) (ReplayFast.packedGroup 6 0x16dc220844509c2084c33e87de804b447473381a9134e15ec01240138062094c17c8a8d07d61794741812b05c21bdc01f80130f1500fe2fe80448063185c06380311fee42fc119803f00ea012650c89470b56016c4cd856701d62a6201fc21304663f2c517812d02920bfc1cc895a8063031c018847b07da00fc02489e8807f0fb423d80c7006e00fc024c463008b084c021c67d059a00b201fca2f2066256c4d8821714b100de09682df05f2094c28e851b05ca1bf479d4031818e00c485f8aa0806300c490f903313b2251c019cef5133500c60198037060a00c201bc415033e2862019d0bf13b100c685f8479128d00be22b849703c200b61968007064d00ae8058a1e804b3ea4012802b0b824384299822c803b039407685c3054a0abc85540118cfe0934003832707be125c7ab804c801b2a744ab872b14e9002e0b68cc104de128a004c47b088d001e1118007053a025c18f800506360a040058011003a0c2414c832f050e001c00481cb024a025c18f80050f3a003401390fd0cb61a741378cdc803b025c18f802d000e0a740028281001600446d58007012e0a7418f8d5b0366368c0028da703020074653402d863e001404b800700120a74140800b00220c6c05a802d006203bc137802f03120afc0d98d391bb637740728309242a11b42eb84b7106500be05a8097000e0a7418f8dd903660624002402d8016025c18f8005000e0a741408011005e00b466c801d1cc900be18f8097000e0a7400581c1036634e465a8ddb1bba45b408f8431009204ec6e98dd709562fe2016c00b016a0c7c140802d012e0464004831f0636296c0b086b70d721bac876915919aa17c466f402d8016025c18f8005000e002414e82810022072c08f8053000e007608f90f300510046326864b16b22ddc08c80b5028e06cc59d8bd901ca04e4883808b17a22b540c4802f162a45b421881bb1781002e187831f0012310c57d802d012e001c14e8c4d0366046414081cb000a002c1978125001a305463e8c77006209bc4ef400b98862bec01681b302320a040e58c810312305408f801117c600bc01b80d12292093c00e800b191616041b48c77099200ca01bcc8118860a0463e83791ef5004657d8011092d00b62688011101d003621583bb0dca009c3ce400b95f645b42178028800f0c3c3cb8097063e001c0068d010366011467c800b17d202ec0178245184e00b43cc40338c3e13e2016c007061e002418f831b0066348c8a48d2f005a0df4693402d8066348c0e5806b005a296c3934033964e0dec1b98d2f1a2e02f42f8402d964e072c0689149049e34bc2c683a706ee345a006c009063e0c3c20990e504d20c2414f800719f2002c5f480bb012e00340e08242801b3aec697803309f60c5a003c30f0012025c18f800d000e070401684131d760a7c1848145006618f418b84fb1a9500ce872809502d216c4445882f11c601fc1108227012500b604b800703660c7c47c831f012e001c0d9830f038237745bb800903960324127858f0b160242003c31f012e0914004802d1dde09a415b86ef22d6008c18d8833001a010c187800b0396052c019824f015200dc00384d103ae32042c8802f052e205a019c0b1048500b60068043061e002c18f8097048a00240e5802d0da6103c1278653016203440a581d7102e00bc0b082450d6e1ae439d911b0b6212e4637402d8aae001e006830f00160c7c04b8005018200b42688243049a0c3c00481cb063e09a43ce87270612176441786fb107e00dc24b858d000d00b612680ac801b0c3c005831f012e09143cb831f17ea00bc5ac8009012e0c6c268800d006607040d98dad1ab605a48728ebb053e02f452d856b005900ce18f8bf5005e13440068d9b188602040218009006636b401f836d06e636446c5833320d500fe0178f7880670c7c6cd8bf51886134401780970e761d72006c0430012072c04b831f000a0c6c0689149049e36b40e080c1194e00dc6d18fa506fa3b52005c30f16ea00240ba800b012e0c7c002800d105e04ec019914900220eb42dd92368067203c85b84130df623e41378122802345240b5400d863e0c6c419803724fd002e18f8cf9061e2dd4402800902ea025c18f80050636329c41980d7046207040d98dad1ab613ec2094009812e0c7c00280091aaa09b40068ca70016018c1b481b906120adc07a908d0dd2035400880d70d7a369c90a817d19f2101c20584a91b46362c87e85ef1f290036004831f012e002c02f8063001a2fd4019813b0d7e3b5c417403386361502006cd5503720014136800d0865002e18d85410015000e2c080028017025c18f80091aaa06e4002826d00660c4418d830f0612210c00581f917ea1afc1408c43007e43e4052877d03d500fe08a82451dae329a005c309000a0c3c6aa81b904da0bfc478890103ba00fc6ad800b207e056427086bd0bfe3c6437487b3056e0ae43ad811d099500fe2b78191041e1b5420d400b9b5a35540dc800504da356c08d903f02b21af426486e91b220adc15c8245007e3e92004c09702f206e418f800504da0464188830f061227ec15b88430dd21a8404c805f018602ec05a800902c620bc0eb8c270276002c37d41638c7a3d443ed4009823206e413682b70dce1b1417f8237053a00240f8817b02c628040cc82111db63cfa04cc0970372))) (q (q (ReplayFast.packedGroup 6 0x2e66086d102da0bd409d800b0946062c0de80c119ed0146830814120c2023400e82828093011c002801d02a6030c04690610505011e882916d027d00fe02a8186800b0014011848b0059007e016800500e6001405480050252447c8ae8062800b0b341608129003a457488f82b1088209d401f801f0916001403388352082492200fc2750a9a0ac4011819d109e19b4033828d003e0ba201fc129223e457400e80cd10860014245819d109d00ee2a68528804b0c3c012402980fe0eda00fc5f9219d0076794864d003a39f477385330a8a007c10d80b90051007e00e830904ca04bc145801f1cfa097c73c921f01a60ca401d848b0092121a01dc08f018500a618482a5038a014200ec2190612097c73c80130106014c10c80e50612097c3268e7904ca39f400981e9007600740148142803b39f42a281e90612099401d801f0676185c12f8e79019e03dc0f78076802701ac23380110645000e009800300ca40cc17f8059003a1244249881b0cfa030c132813300ae01ac12f82331cfa011c30b803b00ee068c2998437007e13042fa401d85fe019402c9033003a017c17f8065018640cc0b8405f8cfa123c17f806500b2039488284230a8e17d413281330221007617f805e80270bfc009400385fe0994001806520660164099801d0186119c07282951dce137a00ec2ff02e1000e17f800304be47ca001c2ff064e01cc81983230116024403281a110a63ca4001801d01a208cc8cc849080ef12ec191406585fe019403b80470cfa1234029c0530be9012630b8049055101de90f80d3090d01ae233902f01220c8a032c2ff002640cc17f8f290652453c016806501a202b2032c113092d01762f0809a808f0c2404140278b62480430f8192804742fc013802300d601940f7803980e600b2011c03900ba01f401180272296030c17f82f5026e242c1e780770926128433b827f000e19f418e804701f605b466081bd0302128c09d876703ee01e404388430c3e02c203cc28502e6060c04380f3048d01de02e807d0046009c8a580390385009e248849500ba01f40138023007202bc06180070cfa01cc18e804701f601dc3c081af113e1d1c04040779982160c6cb818b04d2465c005405d80ba01f401180ab01961254248867d114d017601c830f018500e68b6803905fe0a4c03e917f0046009c084903100f201dc03882a1053a1244249835f01560f3c33b807b243e19f40398007071a050c7ca83ad075e16fc02e84e109ba12f404c80c9031e1d4414480dd0209017602e88430162019a02eca7300b901ee187803880bb37ac6bc8e331c0201747124039a2da01f401381092062048403e802300e202ac8bf807906be124c24880770206192c33e8073071a3e542df85c701d2042c2da816f034e01ec04083a7055a2a1c26180910192207c0d280870072062c13984f110fa053c12440398072354435740c9997e1d4470b40638022018a063c2071885030e16d88fd12a502f683087368177157c273801a816f0d6445990d519dd02d607c806c816315340e740538516099402982670221014e2ad925b04ca0bbc09781108027014c00940118022004a056c5810a41015e2c08056806700cc00940a9845e004a04cc5810755025e2cf80128127160426240918b021b4a045c581081d022693f801280d301a400940818b02144a03fc559002501ee2c0857e80e719fc009406b87ce004a032c3e50025018e2d0801280bf0ca48a7898280a7004433f8328809b018447f404987ea01ca023c0b7022d00ce0088176805707540324013805600cc0fa804705f6004c49b40478026011c0698a02808f00cc015c013008e00ac5014047802608cc81989cd126e3bd44c4402b8056004c17182fb126d011633e802c8087156c0c1807a807f09941998f25025e0222019c01314f100ae00980db0026010c1098033243e29e4501830500560c62019c48102ad00c6160802c80571ec44b08936802700fc0868013006200ac4cc89d900661a8c50c40339cfa251c0f18032807f043400980310c0200ac1198fcf009100c608680310056004c540847b07da118c1098219141e0c143c3893e8057487c086801300620114507860107d600fc0f585e5061e00ac3d2879f0e7239bc023402b800224840159048808f074c79f825103be1522022c10d00260114300810d00260c14348865d0f622584000890e808b00c40868013060a000449f847913a500fe0868013007e011418383db0f623a2c3d680010b56243a022c03f0062043400985ab127d00fe018803f243e283a01fc10d002615bc18383eb07b618043da87b30daa1ce43ad8047007e19f410984451fe61f948cd878f01fe0d3c27083710382487c42489f5032e1be42a491bf03220854106852703b23a9419b403f821a004c1838203007e3e9c09b819718d2001c2ba89bf1dea248201fd21f021a004c18383db0f6a1b544fa8e830b8e16fc183864b124207647f382370aea04fc070802c802700fc0098aa108f600c454685e5046628bc09688d10d0a02cc3d4920e807f004c55089e9006e28bc794895b02560bf43954013a43e000451789e90026094c925895a8027004c51789e904a600c454682ff123a03a40d48ab1007e2962009ca2f13d2094c0188a8d0bca2964009891d007e2ac4175895b0256059201fc5e50566) (ReplayFast.packedGroup 6 0x3c7421e4001800e000c00e80090ac21534000805b0016019c20e87a70f3e1dbc73792a3001a043c17f80150c8d002e00485610002016c0038003003a02cc511800b0f6a1ec4341841d032a26d2005c00d05fe036a000c01d001215844918305001a1ec42f1819b12724a740008948800f007400485610bca176c1de805b1271000e00185e50bb6018449c40038006002c00380db0a9a000c005823700120c1c00687b50ede1ec4341841d000e0074033800f104e15842c486d523c61edc35987b30eb6004c00c925d003d004e2fc837b060e484c10487d7024e00841468c39245a029c02040038012000c00687b10d06107400e8009000615340f5877d009a004c12b86c28007000c18281ea802700242b081eb00b60be406c88f08017004c005400f8ac20904279800e80270024183800d0f621a0c20e80130bf21ecc3ad87b50ede1b5436685610a9a3a040fe82390ec622c41f491e30b1206d405284e109e2049c6af8b431d56357487c8a7d013a23b41978cea80170024183800d0f621a0c20e80130f6e1acc3d9875b0f6a1dbc2a6801d001609a490991710fb21f5c12380e30f92005c11d801b09c213fc93c800f089a0ad41bc8615226600843b982b104d2057442b80fd007d00860518b7524ee056a00dc307002e08ec11e82690bf2006c93c800f089a0ad4136837922661a3c6a9869921ca3df44468b7517e5006e11d823d09e2160c26a815f00360084027832880430c741488ead1ab63d44063401b805a06fc2468fdd0c3e35c200bc5f90ac22324042858900ba13841e781271abe3aac05a400b803a0024183800d0f621a0c20e80130f6a1dbc36a801709d6091c00580b3003324040ee8fe7003d002e275824709e213cc27080090bf20c1c00687b30eb608f42c180190faa1f4c26a801900120c1c00687b10d0610742fc828d1f9e242485f8903000a002c02580a7037e11147a88c3c80330024183800d0f6a1dbc2a68095008601bc7d982d1059e00840a680bf01420a0a00bc3070a9a209c93c800f089a08f411d811d06f2005c12b86c301b1005e3ea87d321f1004e0308009060e007400989490c520b9c4914013803a0004004830702a100364be80098a9a007400680090122026406992130062066a004c00d002627ec0b985db0012006400b800100e9005e4fd8173025a036c05982ff002d006602980d70449005e1cc847b088e091a004c9fb02e600740288001016601d400480628027176c00e80c9083a1e7c74e8e6f1e0e00342a680130032005c02a80472426014200cc00d003a1534043803d2426022a00bc0c91d0e026c01b90210119004e061839f217e008c325801d0192153400c848d004e139c00b861500260b2c18e80df22820122009c0050186032400d80c9000a00940038797036e004c05b40278bb6032420e87a50eb6153440080d7019e1e3c0569213015500962c18ddf1bcd006e00d80351bfd006685f80050186176c00e80c9083a1e9c3b7854d0416125c1e783e107ba02ec00d858903de005c270823701ae1854013808322da0a748e080e6802f02c4523807c801b0074012830f01b6032413a841d0f4e3da4006801700f602e45378062802f0074012800d00760c3c06d8275019210743cf8e9d0f4a1d6c3d3876f1ed2005c065878f003201da01dc4e120fa035200cc0ab14de017a00bc01d01920c3c2a690bf002e01e406080650ac6006400a806a802f076c00b825314de403402c4017810e015c00b807e804b0344048400d861e036c00e80c9001a00942ad830f01b601b4165892b007501b6187806d017a34240a0406d861e050c024d061016d009685f801d1dae041c90a400d861e036c13a855b004a1434024804b001a00ea025c00505920b2c05f806d011e1242024d1c50b7e0e7201dc2af054a4394049400d8ab60c3c06d8025003a032420e87a50e721e9c3b4916d0076012404f925b027a0f3c095813501760032024c30f01fa0404153819123b201247f980ae8077033400e830f01b6032420e879f1d3a1e943ad87a70ede15342e385f70096008c85684e7010202a401d80488097033400e830f01b60324101808f073e450423b804b00e204ac7c99191046e161c8d481c700d63f5c03e40db871a27ec11a80b31d7503660598246816b22dc434848b14f9013e279823d0b0613546be848d1afd010e4f780950ab601bc2709279079e010c92d828521be013a037c55b012a01bc25f809f24b6061405a8142810707bc195403d933a020c01e84b481af04344f040d5821a3822069c10d02610036086800c81a304340aa4075821a01d2067c10d0699033608684588197043406c40c9821a210a061c10d04fd030608687f88173043449240b1821a26b2057c10d151102b60868996815704344eb40a9821a295204dc10d13f1026608689b281230434518408f821a121a046c10d12c9022e0868a1c810f04344ee4083821a267a040c10d153901fe08689c680fb04344f3407b821a270a03cc10d126101de086894280d704344ab4065821a1fea031c10d1449017e0868a8480b3043454b4057821a278a02ac10d13a1014e086893a80a304345034049821a29d2023c10d131900d627080f0803f221c34e400b82ce0bf417d89b8800b007c245801f00920c740028047000e1104028867d1a4a002c0a180350765)) (q (ReplayFast.packedGroup 2 0xc85f8005092e078402280008007000433e802f000219f4002808f092500060008003061e036a000c009000217e400380030ac2153492487b50f661dbc3ad800b00b60c1428b800f0fa61f540e68585104e10f426580c50999002e00380090006000492487b30eb61ed43b7854d003a080c0e3830f104e) (ReplayFast.packedGroup 1 0x1006600040398003000a04a4044400580020044039800303aa01a404b8497005600040508028800700e4000c0010cfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24240 : (runProg 6 (evenMask 217) (s24240,get4 s24240 0) p24240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h86 h91 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u112 (R u102 (R u78 Z2389 78) 102) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s24240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4209 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R Z5546 u106 106),Z1101,Z1101⟩,⟨Z2138,(R Z6838 u64 64),Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R (R Z7694 u47 47) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4565 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1334,Z5792,Z1334,Z1334⟩,⟨(R u112 Z2430 112),(R Z7030 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3317⟩,⟨⟨(R u15 Z506 15),(R Z5074 u86 86),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u15 Z1567 15),Z6114,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2703,(R Z7226 u64 64),Z2703,Z2703⟩,Z3620⟩,⟨⟨Z894,(R Z5265 u103 103),Z894,Z894⟩,⟨(R u68 Z1851 68),(R Z6490 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,(R (R Z7460 u64 64) u80 80),Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4244,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,Z5573,Z1162,Z1162⟩,⟨Z2216,Z6910,Z2216,Z2216⟩,⟨(R Z3073 u64 64),(R (R Z7744 u94 94) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4608,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u91 Z1386 91),Z5834,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7077 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u68 Z580 68),(R Z5111 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1650 96),Z6214,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2728 53),(R Z7280 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3690⟩,⟨⟨(R u91 Z952 91),Z5298,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6561 u94 94),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2910,(R Z7481 u80 80),Z2910,Z2910⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4388,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1203 u32 32),(R Z5721 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z6944 u80 80),Z2242,Z2242⟩,⟨Z3101,(R Z7786 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u4 Z351 4),Z4640,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5974,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2609,Z7123,Z2609,Z2609⟩,Z3493⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z5162 u86 86),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1726,(R Z6302 u80 80),Z1726,Z1726⟩,⟨(R u117 Z2749 117),(R (R Z7361 u64 64) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩,⟨⟨(R u4 Z990 4),Z5337,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z6652 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2934 121),Z7576,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4529 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5763 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2295,(R (R Z6998 u47 47) u94 94),Z2295,Z2295⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7842 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4712,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),Z6050,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2666,(R Z7173 u80 80),Z2666,Z2666⟩,Z3564⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5198 u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1814 u103 103),(R Z6361 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7428 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3783⟩,⟨⟨(R u117 Z1062 117),Z5404,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z6728 u47 47),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u57 Z2950 57),(R Z7639 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4152 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4216 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1141,Z5551,Z1141,Z1141⟩,⟨Z2151,Z6861,Z2151,Z2151⟩,⟨(R u121 Z3028 121),(R Z7708 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4576 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1338,Z5810,Z1338,Z1338⟩,⟨(R u112 Z2485 112),(R (R Z7035 u47 47) u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3341⟩,⟨⟨(R Z541 u79 79),(R Z5080 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6138,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2710,(R Z7245 u47 47),Z2710,Z2710⟩,Z3637⟩,⟨⟨(R Z913 u86 86),(R Z5273 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),Z6502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2883 u64 64),(R Z7466 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4276 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,Z5578,Z1172,Z1172⟩,⟨Z2222,(R Z6917 u80 80),Z2222,Z2222⟩,⟨Z3083,(R Z7754 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R Z328 u79 79),Z4619,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1390 91),Z5857,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2560,Z7082,Z2560,Z2560⟩,Z3420⟩,⟨⟨(R u68 Z592 68),(R (R Z5140 u86 86) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z6234 u80 80),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7287 u47 47) u110 110),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3696⟩,⟨⟨(R u91 Z961 91),Z5303,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u102 Z1954 102),Z6570,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2917 57),(R (R Z7486 u47 47) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4405,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1217 96),(R Z5728 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2250,Z6960,Z2250,Z2250⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7797,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4674,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5989 u94 94),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2623,(R Z7132 u94 94),Z2623,Z2623⟩,Z3505⟩,⟨⟨(R u15 Z708 15),(R Z5169 u86 86),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u102 Z1744 102),(R (R Z6310 u80 80) u94 94),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2753,(R (R Z7396 u47 47) u64 64),Z2753,Z2753⟩,Z3737⟩,⟨⟨(R u68 Z1006 68),(R Z5374 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u47 47),(R Z6672 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7587 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4537 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,(R Z5774 u106 106),Z1288,Z1288⟩,⟨(R Z2320 u61 61),(R Z7008 u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3260⟩,⟨⟨(R u65 Z428 65),Z4725,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z6066,Z1485,Z1485⟩,⟨Z2674,(R Z7189 u80 80),Z2674,Z2674⟩,Z3582⟩,⟨⟨(R u65 Z840 65),(R Z5225 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨(R u53 Z2818 53),(R (R Z7433 u64 64) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3789⟩,⟨⟨(R u117 Z1069 117),Z5414,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z6763 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R (R Z7648 u94 94) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1153,Z5556,Z1153,Z1153⟩,⟨Z2160,(R Z6897 u110 110),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7725,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4585 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1372 91),Z5823,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7050 u47 47),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3355⟩,⟨⟨(R u4 Z555 4),(R Z5085 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6154 u110 110),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2716,(R (R Z7256 u64 64) u94 94),Z2716,Z2716⟩,Z3647⟩,⟨⟨Z917,Z5279,Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z6533 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2901,(R (R Z7473 u64 64) u80 80),Z2901,Z2901⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4293,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1179,Z5585,Z1179,Z1179⟩,⟨Z2233,(R Z6932 u80 80),Z2233,Z2233⟩,⟨Z3092,(R (R Z7759 u94 94) u110 110),Z3092,Z3092⟩⟩,⟨⟨Z334,Z4628,Z334,Z334⟩,⟨Z1394,Z5865,Z1394,Z1394⟩,⟨Z2585,(R Z7094 u64 64),Z2585,Z2585⟩,Z3460⟩,⟨⟨(R u78 Z632 78),(R (R Z5147 u86 86) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),(R Z6254 u94 94),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2740 117),(R Z7298 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3712⟩,⟨⟨(R u4 Z976 4),Z5309,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6606,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2922 57),(R Z7511 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4412,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1235,(R Z5740 u103 103),Z1235,Z1235⟩,⟨(R Z2267 u48 48),(R Z6979 u47 47),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7822 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4683,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),Z6006,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2646,(R Z7144 u64 64),Z2646,Z2646⟩,Z3538⟩,⟨⟨(R u15 Z716 15),(R Z5180 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1770,(R Z6330 u80 80),Z1770,Z1770⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7408 u47 47) u80 80),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3743⟩,⟨⟨(R u68 Z1013 68),(R Z5381 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2036,(R Z6688 u64 64),Z2036,Z2036⟩,⟨(R u121 Z2942 121),(R Z7615 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4542 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,(R Z5779 u106 106),Z1302,Z1302⟩,⟨(R Z2342 u110 110),Z7017,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u96 Z3297 96)⟩,⟨⟨(R Z461 u14 14),(R Z5057 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),Z6082,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2683,(R Z7193 u80 80),Z2683,Z2683⟩,Z3587⟩,⟨⟨Z859,Z5230,Z859,Z859⟩,⟨(R u4 Z1828 4),Z6430,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R (R Z7441 u47 47) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3800⟩,⟨⟨Z1081,(R Z5536 u103 103),Z1081,Z1081⟩,⟨(R u57 Z2102 57),(R (R Z6790 u47 47) u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2976 121),(R Z7659 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4175 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1157,Z5562,Z1157,Z1157⟩,⟨Z2198,(R Z6902 u80 80),Z2198,Z2198⟩,⟨Z3052,(R (R Z7731 u47 47) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z249 u14 14),Z4592,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1379 91),Z5828,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7071 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩,⟨⟨(R u4 Z563 4),(R Z5106 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1594,(R Z6174 u80 80),Z1594,Z1594⟩,⟨(R u53 Z2722 53),Z7273,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3683⟩,⟨⟨(R Z941 u27 27),Z5286,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),(R Z6545 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2906,(R Z7477 u80 80),Z2906,Z2906⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4380 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1186,(R (R Z5716 u103 103) u106 106),Z1186,Z1186⟩,⟨Z2237,(R Z6937 u80 80),Z2237,Z2237⟩,⟨Z3097,(R (R Z7766 u47 47) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z341 4),Z4636,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5954,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2602,(R Z7114 u110 110),Z2602,Z2602⟩,Z3472⟩,⟨⟨(R Z651 u79 79),(R (R Z5154 u86 86) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z6286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R Z7331 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩,⟨⟨(R u4 Z984 4),Z5331,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6626 u64 64),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2930 121),(R Z7538 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4516 u103 103) u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u121 Z1268 121),(R Z5749 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2275 112),(R Z6989 u47 47),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7831 u47 47) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4698,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨Z2661,(R Z7166 u64 64),Z2661,Z2661⟩,Z3546⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5187 u86 86),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1787,(R (R Z6348 u64 64) u80 80),Z1787,Z1787⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7421 u80 80),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3776⟩,⟨⟨(R u53 Z1027 53),Z5393,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2055 u48 48),(R (R Z6708 u47 47) u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2946,(R Z7626 u64 64),Z2946,Z2946⟩,(R Z4135 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4552 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1317,(R Z5785 u106 106),Z1317,Z1317⟩,⟨Z2347,Z7022,Z2347,Z2347⟩,(R u112 Z3307 112)⟩,⟨⟨(R u78 Z478 78),(R Z5067 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u62 Z1507 62),(R Z6098 u64 64),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2691,(R (R Z7201 u64 64) u80 80),Z2691,Z2691⟩,Z3594⟩,⟨⟨Z885,(R (R Z5258 u103 103) u106 106),Z885,Z885⟩,⟨(R u4 Z1836 4),(R Z6453 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),(R (R (R Z7450 u47 47) u80 80) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3809⟩,⟨⟨Z1093,(R Z5541 u103 103),Z1093,Z1093⟩,⟨(R u121 Z2126 121),(R Z6817 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3000 57),(R Z7681 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4185 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4212 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R Z5547 u106 106),Z1129,Z1129⟩,⟨Z2141,(R (R Z6847 u64 64) u94 94),Z2141,Z2141⟩,⟨(R u57 Z3013 57),(R (R Z7696 u64 64) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4569 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1335 u94 94),Z5795,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 Z2433 112),(R (R Z7031 u47 47) u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3331⟩,⟨⟨(R Z517 u27 27),(R (R Z5077 u86 86) u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1568,Z6126,Z1568,Z1568⟩,⟨Z2704,(R Z7235 u47 47),Z2704,Z2704⟩,Z3632⟩,⟨⟨Z899,(R Z5267 u103 103),Z899,Z899⟩,⟨(R u68 Z1853 68),(R Z6492 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,(R Z7462 u80 80),Z2878,Z2878⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,Z5574,Z1163,Z1163⟩,⟨Z2219,Z6912,Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R (R Z7747 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z281,Z4609,Z281,Z281⟩,⟨(R u91 Z1387 91),Z5836,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7078 u80 80) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩,⟨⟨(R u68 Z581 68),(R Z5112 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6218 u110 110),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u53 Z2729 53),(R Z7282 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩,⟨⟨(R u91 Z954 91),Z5299,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1914 117),(R Z6562 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2911,(R (R Z7482 u64 64) u80 80),Z2911,Z2911⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4390,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1208 u32 32),(R Z5722 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2244,(R (R Z6945 u64 64) u80 80),Z2244,Z2244⟩,⟨Z3102,(R (R Z7793 u64 64) u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z352 4),Z4646,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1422 91),Z5978,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2610,(R Z7124 u110 110),Z2610,Z2610⟩,Z3495⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z5164 u86 86),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1734 u38 38),(R Z6304 u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2750 117),(R Z7367 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3732⟩,⟨⟨(R u68 Z999 68),Z5339,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1987,Z6654,Z1987,Z1987⟩,⟨(R u121 Z2935 121),(R Z7577 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4532 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5764 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z7000 u64 64) u94 94),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3257,(R (R Z7845 u64 64) u110 110),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),Z4717,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),Z6054,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2667,Z7179,Z2667,Z2667⟩,Z3566⟩,⟨⟨(R u1 Z814 1),Z5205,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R Z6362 u94 94),Z1815,Z1815⟩,⟨(R u53 Z2809 53),(R Z7429 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3784⟩,⟨⟨(R u117 Z1064 117),Z5407,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z2072 102),(R Z6730 u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7641,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩,(R Z4156 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4217,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,Z5553,Z1146,Z1146⟩,⟨Z2154,(R Z6866 u47 47),Z2154,Z2154⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7717 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4577 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1339 u94 94),Z5811,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2486 112),(R Z7036 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3351⟩,⟨⟨(R u4 Z548 4),(R Z5082 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),Z6142,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2713,(R Z7247 u64 64),Z2713,Z2713⟩,Z3639⟩,⟨⟨Z914,(R Z5274 u106 106),Z914,Z914⟩,⟨(R u68 Z1860 68),Z6514,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2892,(R (R Z7467 u64 64) u80 80),Z2892,Z2892⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4280,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1176,Z5580,Z1176,Z1176⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,⟨Z3084,(R (R Z7756 u47 47) u94 94),Z3084,Z3084⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4620,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u91 Z1391 91),Z5859,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2576,Z7083,Z2576,Z2576⟩,Z3422⟩,⟨⟨Z599,(R (R Z5142 u86 86) u103 103),Z599,Z599⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6238,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2737 117),(R Z7290 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3707⟩,⟨⟨Z966,Z5304,Z966,Z966⟩,⟨(R u102 Z1962 102),Z6594,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2918 57),(R (R (R Z7487 u47 47) u64 64) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4407,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5729 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2256,(R Z6968 u47 47),Z2256,Z2256⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7811 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4676,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5994,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2634,(R (R Z7133 u94 94) u110 110),Z2634,Z2634⟩,Z3506⟩,⟨⟨(R u15 Z710 15),(R Z5171 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u102 Z1750 102),(R Z6318 u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2754 53),(R Z7397 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3738⟩,⟨⟨(R u68 Z1008 68),(R Z5376 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2002 u47 47),(R Z6674 u110 110),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z7593 u94 94) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3958⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4538 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1289,(R Z5775 u106 106),Z1289,Z1289⟩,⟨(R (R Z2321 u47 47) u61 61),Z7009,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3261⟩,⟨⟨(R u65 Z430 65),Z4726,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z6070,Z1487,Z1487⟩,⟨Z2677,(R Z7190 u80 80),Z2677,Z2677⟩,Z3583⟩,⟨⟨(R u65 Z843 65),Z5226,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z6409 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),(R (R Z7434 u80 80) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3791⟩,⟨⟨(R Z1070 u86 86),Z5416,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u57 Z2086 57),(R Z6780 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),(R (R Z7649 u47 47) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,Z5558,Z1154,Z1154⟩,⟨Z2161,(R Z6898 u47 47),Z2161,Z2161⟩,⟨(R u121 Z3039 121),(R Z7726 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4587 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1373 91),Z5824,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z7052 u64 64),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3357⟩,⟨⟨(R u4 Z557 4),(R Z5087 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),(R Z6166 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2717,(R Z7262 u47 47),Z2717,Z2717⟩,Z3649⟩,⟨⟨Z924,Z5281,Z924,Z924⟩,⟨Z1871,(R Z6537 u94 94),Z1871,Z1871⟩,⟨Z2902,(R Z7474 u80 80),Z2902,Z2902⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4301,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1180,(R (R Z5709 u103 103) u106 106),Z1180,Z1180⟩,⟨Z2234,(R Z6934 u80 80),Z2234,Z2234⟩,⟨Z3094,(R (R Z7760 u47 47) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z335 4),Z4629,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1409,Z5867,Z1409,Z1409⟩,⟨Z2599,(R Z7103 u110 110),Z2599,Z2599⟩,Z3465⟩,⟨⟨(R u78 Z633 78),(R (R Z5149 u86 86) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z6262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),(R (R Z7304 u47 47) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3713⟩,⟨⟨(R u4 Z978 4),Z5311,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6610,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z7527 u94 94) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4417,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u57 Z1242 57),(R Z5742 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u48 48),(R Z6981 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7825,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z384 u80 80),Z4684,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u96 Z1433 96),Z6022,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2649,(R Z7149 u47 47),Z2649,Z2649⟩,Z3539⟩,⟨⟨(R u15 Z717 15),(R Z5182 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1771,(R (R Z6334 u80 80) u110 110),Z1771,Z1771⟩,⟨(R u53 Z2760 53),(R Z7409 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩,⟨⟨(R u68 Z1015 68),Z5386,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2040,(R Z6694 u110 110),Z2040,Z2040⟩,⟨(R u121 Z2943 121),(R Z7617 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4544 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,(R Z5780 u106 106),Z1305,Z1305⟩,⟨(R Z2344 u110 110),(R Z7019 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u112 Z3298 112)⟩,⟨⟨(R Z462 u14 14),(R Z5059 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1498 u94 94),(R Z6086 u110 110),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2684,(R Z7196 u80 80),Z2684,Z2684⟩,Z3589⟩,⟨⟨Z864,Z5231,Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z6434 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2833 117),(R Z7442 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3801⟩,⟨⟨Z1087,(R Z5537 u103 103),Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R Z6791 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R Z7666 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4176 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4241,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,Z5563,Z1158,Z1158⟩,⟨(R Z2210 u47 47),Z6904,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3061,(R Z7734 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4597,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u91 Z1381 91),Z5829,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7072 u80 80) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩,⟨⟨(R u4 Z564 4),(R Z5107 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),(R Z6193 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2724 53),(R Z7275 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3684⟩,⟨⟨(R Z942 u27 27),Z5288,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1893 u38 38),(R Z6549 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2907,(R (R Z7478 u64 64) u80 80),Z2907,Z2907⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1189,(R Z5717 u103 103),Z1189,Z1189⟩,⟨Z2239,(R Z6940 u80 80),Z2239,Z2239⟩,⟨Z3098,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z345 4),Z4637,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1418 u27 27),Z5962,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2606,Z7116,Z2606,Z2606⟩,Z3488⟩,⟨⟨(R u78 Z683 78),(R (R Z5156 u86 86) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1706,(R Z6292 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2745 117),(R Z7340 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3721⟩,⟨⟨(R u4 Z986 4),Z5332,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6634,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2931 121),(R Z7551 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4520 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),(R Z5751 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2285 112),(R Z6991 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7832 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4700,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1452,Z6038,Z1452,Z1452⟩,⟨Z2662,(R (R Z7169 u64 64) u110 110),Z2662,Z2662⟩,Z3547⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5189 u86 86),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1789,Z6350,Z1789,Z1789⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7422 u64 64) u80 80),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3778⟩,⟨⟨(R u53 Z1032 53),Z5394,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6710 u64 64),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7631 u47 47) u64 64),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩,(R (R Z4145 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4556 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,(R Z5787 u106 106),Z1322,Z1322⟩,⟨(R u62 Z2354 62),(R Z7024 u47 47),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u96 Z3308 96)⟩,⟨⟨(R Z490 u106 106),(R Z5068 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u62 Z1509 62),(R Z6100 u64 64),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2693,(R Z7214 u64 64),Z2693,Z2693⟩,Z3595⟩,⟨⟨Z887,(R Z5259 u103 103),Z887,Z887⟩,⟨(R u4 Z1837 4),Z6462,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3823⟩,⟨⟨Z1098,(R Z5542 u106 106),Z1098,Z1098⟩,⟨(R u121 Z2128 121),(R Z6828 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),(R (R Z7684 u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4187 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4213 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,(R Z5548 u106 106),Z1130,Z1130⟩,⟨Z2147,(R Z6855 u64 64),Z2147,Z2147⟩,⟨(R u121 Z3026 121),Z7703,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4572 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1336 u94 94),Z5806,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2439,(R (R Z7033 u64 64) u110 110),Z2439,Z2439⟩,Z3337⟩,⟨⟨(R u91 Z529 91),(R (R Z5078 u86 86) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u15 Z1569 15),(R Z6129 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2706,(R Z7237 u64 64),Z2706,Z2706⟩,Z3633⟩,⟨⟨Z905,(R Z5269 u106 106),Z905,Z905⟩,⟨(R u68 Z1854 68),(R Z6493 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2880 u64 64),(R Z7463 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4272 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,Z5576,Z1165,Z1165⟩,⟨Z2220,(R Z6914 u47 47),Z2220,Z2220⟩,⟨(R Z3075 u64 64),(R (R Z7751 u47 47) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4612,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7079 u47 47) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩,⟨⟨(R u68 Z586 68),(R Z5114 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6226,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u53 Z2731 53),(R Z7284 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩,⟨⟨Z956,Z5300,Z956,Z956⟩,⟨(R u117 Z1917 117),(R (R Z6565 u64 64) u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2914 57),(R (R (R Z7483 u47 47) u80 80) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4392,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1213 96),(R Z5724 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2245,Z6952,Z2245,Z2245⟩,⟨Z3103,(R (R Z7795 u47 47) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u4 Z353 4),Z4647,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1423 91),Z5982,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2611,(R Z7127 u64 64),Z2611,Z2611⟩,Z3498⟩,⟨⟨(R u15 Z706 15),(R Z5166 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1735 u38 38),(R Z6306 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2751 117),(R Z7369 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩,⟨⟨(R u68 Z1002 68),(R Z5370 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,Z6666,Z1990,Z1990⟩,⟨(R u121 Z2936 121),(R Z7584 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3938⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4533 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1279 121),(R Z5765 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7006 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3258,(R (R Z7847 u47 47) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z424 65),Z4719,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z6058,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2668,(R Z7185 u47 47),Z2668,Z2668⟩,Z3568⟩,⟨⟨(R u1 Z817 1),Z5207,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u103 103),Z6370,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2810 53),(R (R Z7431 u47 47) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3786⟩,⟨⟨(R u117 Z1065 117),Z5409,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2073 112),Z6734,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7642 u64 64),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩,(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4220,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1150,Z5554,Z1150,Z1150⟩,⟨Z2157,Z6876,Z2157,Z2157⟩,⟨(R u121 Z3036 121),(R Z7722 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4579 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1340 u94 94),Z5813,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2488 112),(R Z7038 u80 80),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3352⟩,⟨⟨(R u4 Z551 4),(R Z5083 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1583 96),Z6146,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2714,(R Z7248 u94 94),Z2714,Z2714⟩,Z3641⟩,⟨⟨(R Z915 u86 86),(R Z5276 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1862 68),Z6526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2895,(R Z7468 u80 80),Z2895,Z2895⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4289,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,Z5581,Z1177,Z1177⟩,⟨Z2228,(R Z6929 u47 47),Z2228,Z2228⟩,⟨Z3086,(R Z7757 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4625,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u91 Z1392 91),Z5861,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2581,Z7087,Z2581,Z2581⟩,Z3424⟩,⟨⟨(R u15 Z615 15),(R (R Z5144 u86 86) u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z6250,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u117 Z2738 117),(R (R Z7291 u47 47) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3708⟩,⟨⟨Z970,Z5306,Z970,Z970⟩,⟨(R u102 Z1963 102),(R Z6597 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2920 57),(R (R Z7488 u64 64) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4408,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1228 96),(R Z5731 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2258,(R Z6970 u64 64),Z2258,Z2258⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7814 u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4677,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5998,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2635,(R (R Z7136 u64 64) u94 94),Z2635,Z2635⟩,Z3531⟩,⟨⟨(R u15 Z711 15),(R Z5178 u86 86),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1762 u106 106),(R Z6322 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7400 u80 80),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3739⟩,⟨⟨(R u68 Z1010 68),(R Z5378 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2003 u47 47),Z6682,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7596 u64 64) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3962⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4540 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1299,(R Z5776 u106 106),Z1299,Z1299⟩,⟨Z2334,Z7014,Z2334,Z2334⟩,Z3263⟩,⟨⟨(R u65 Z431 65),Z4727,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),Z6074,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2680,(R Z7191 u80 80),Z2680,Z2680⟩,Z3585⟩,⟨⟨(R u65 Z845 65),Z5227,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6418,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),(R Z7438 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3794⟩,⟨⟨Z1077,(R (R Z5532 u103 103) u106 106),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z6781 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R (R Z7651 u64 64) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z5560,Z1155,Z1155⟩,⟨Z2189,(R Z6900 u64 64),Z2189,Z2189⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7729 u64 64) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4588 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1375 91),Z5825,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R Z7068 u80 80),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3359⟩,⟨⟨(R u4 Z560 4),(R (R Z5104 u86 86) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1590 91),(R Z6168 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2718,(R Z7264 u64 64),Z2718,Z2718⟩,Z3651⟩,⟨⟨(R Z938 u27 27),Z5282,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1885 53),(R Z6538 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2903,(R (R Z7475 u80 80) u110 110),Z2903,Z2903⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4303,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1181,(R (R Z5713 u103 103) u106 106),Z1181,Z1181⟩,⟨Z2235,(R Z6935 u80 80),Z2235,Z2235⟩,⟨Z3095,(R (R Z7762 u64 64) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z339 4),Z4632,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1410,Z5870,Z1410,Z1410⟩,⟨Z2600,(R Z7106 u64 64),Z2600,Z2600⟩,Z3470⟩,⟨⟨(R u78 Z634 78),(R (R Z5151 u86 86) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),Z6274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),(R (R Z7306 u64 64) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3716⟩,⟨⟨(R u4 Z980 4),(R Z5329 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1973 102),(R Z6618 u47 47),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2928 57),(R (R Z7530 u64 64) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4420,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u57 Z1253 57),(R Z5746 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2273 112),Z6985,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7826 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z387,Z4689,Z387,Z387⟩,⟨(R u96 Z1438 96),(R Z6028 u64 64),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2659,(R Z7151 u64 64),Z2659,Z2659⟩,Z3540⟩,⟨⟨(R u15 Z719 15),(R Z5184 u86 86),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1773,(R Z6342 u80 80),Z1773,Z1773⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7410 u64 64) u80 80),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3763⟩,⟨⟨(R u68 Z1016 68),Z5387,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6698 u64 64) u110 110),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z2944 121),(R Z7620 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4549 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1310,(R Z5782 u106 106),Z1310,Z1310⟩,⟨(R Z2345 u110 110),Z7020,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u96 Z3299 96)⟩,⟨⟨(R Z466 u14 14),(R (R Z5063 u86 86) u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1499,(R Z6092 u47 47),Z1499,Z1499⟩,⟨Z2689,(R Z7197 u80 80),Z2689,Z2689⟩,Z3591⟩,⟨⟨Z875,Z5232,Z875,Z875⟩,⟨(R u4 Z1833 4),Z6442,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2834 117),(R (R Z7443 u64 64) u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3803⟩,⟨⟨Z1088,(R Z5538 u103 103),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R (R Z6792 u64 64) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7672 u64 64),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩,(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z5565,Z1160,Z1160⟩,⟨(R Z2212 u47 47),(R Z6907 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,(R (R Z7740 u64 64) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4604,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u91 Z1384 91),Z5831,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7074 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3380⟩,⟨⟨(R u4 Z566 4),(R Z5109 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1639 96),Z6202,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u53 Z2725 53),(R Z7277 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3686⟩,⟨⟨(R Z943 u27 27),Z5289,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6553 u94 94) u110 110),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2908,(R (R Z7479 u80 80) u110 110),Z2908,Z2908⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1192,(R Z5719 u103 103),Z1192,Z1192⟩,⟨Z2240,(R Z6941 u80 80),Z2240,Z2240⟩,⟨Z3099,(R (R Z7768 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z346 4),Z4638,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5966,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2607,(R Z7117 u64 64),Z2607,Z2607⟩,Z3489⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5159 u86 86),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1712,(R Z6294 u80 80),Z1712,Z1712⟩,⟨(R u117 Z2747 117),(R Z7342 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3722⟩,⟨⟨(R u4 Z987 4),Z5335,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1978,(R Z6638 u110 110),Z1978,Z1978⟩,⟨(R u121 Z2932 121),(R Z7566 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3906⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4521 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1271 121),(R Z5753 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2287 112),(R Z6992 u94 94),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7837 u47 47) u110 110),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4708,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1453,(R Z6042 u80 80),Z1453,Z1453⟩,⟨Z2663,(R (R Z7171 u47 47) u64 64),Z2663,Z2663⟩,Z3550⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5191 u86 86),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1805,Z6354,Z1805,Z1805⟩,⟨Z2806,(R Z7423 u80 80),Z2806,Z2806⟩,Z3780⟩,⟨⟨(R u53 Z1038 53),Z5396,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z6716 u80 80),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R u57 Z2948 57),(R Z7632 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4148 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4557 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,Z5790,Z1328,Z1328⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),(R Z7026 u64 64),(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z493,(R Z5069 u86 86),Z493,Z493⟩,⟨(R u62 Z1518 62),Z6106,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2694,Z7216,Z2694,Z2694⟩,Z3596⟩,⟨⟨Z888,(R Z5262 u103 103),Z888,Z888⟩,⟨(R u4 Z1838 4),Z6486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),(R Z7455 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3826⟩,⟨⟨Z1099,(R Z5543 u106 106),Z1099,Z1099⟩,⟨(R Z2131 u106 106),Z6831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z7686 u47 47) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4188 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4214 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R Z5550 u106 106),Z1135,Z1135⟩,⟨Z2149,Z6858,Z2149,Z2149⟩,⟨(R u121 Z3027 121),Z7707,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4573 u106 106),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1337 u94 94),Z5808,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7034 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3339⟩,⟨⟨(R u91 Z535 91),(R Z5079 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u15 Z1573 15),(R Z6130 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2709,Z7243,Z2709,Z2709⟩,Z3635⟩,⟨⟨(R Z911 u86 86),(R Z5271 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1857 68),(R Z6494 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2881 u64 64),(R (R Z7464 u80 80) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4275 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1166,Z5577,Z1166,Z1166⟩,⟨Z2221,(R Z6916 u64 64),Z2221,Z2221⟩,⟨(R Z3078 u64 64),(R (R Z7753 u64 64) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4617,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1389 91),Z5856,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7081 u64 64) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5138 u86 86) u103 103) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z6232 u64 64),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u53 Z2735 53),(R Z7286 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3694⟩,⟨⟨(R u91 Z958 91),Z5302,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u102 Z1951 102),(R (R Z6568 u64 64) u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2916 57),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4397,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1216 96),(R Z5726 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2246,(R Z6958 u64 64),Z2246,Z2246⟩,⟨Z3104,(R Z7796 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u68 Z361 68),Z4648,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1424 91),Z5986,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2613,(R Z7129 u94 94),Z2613,Z2613⟩,Z3500⟩,⟨⟨(R u15 Z707 15),(R Z5168 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1736,(R (R Z6309 u80 80) u94 94),Z1736,Z1736⟩,⟨(R u117 Z2752 117),(R Z7387 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩,⟨⟨(R u68 Z1004 68),(R Z5372 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),(R Z6670 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),Z7586,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3942⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4536 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R Z5767 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u47 47) u61 61),Z7007,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,Z3259⟩,⟨⟨(R u65 Z427 65),Z4720,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R Z6061 u94 94),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2671,(R Z7187 u64 64),Z2671,Z2671⟩,Z3581⟩,⟨⟨(R u1 Z819 1),(R Z5224 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u103 103),Z6394,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2817 53),(R Z7432 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3787⟩,⟨⟨(R u117 Z1067 117),Z5411,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2076 112),(R Z6761 u47 47),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7647 u94 94),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩,(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4221,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,Z5555,Z1151,Z1151⟩,⟨Z2159,Z6887,Z2159,Z2159⟩,⟨(R u121 Z3037 121),(R Z7723 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4580 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1370 91),Z5815,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2497 112),Z7042,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3353⟩,⟨⟨(R u4 Z554 4),(R Z5084 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6150,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2715,(R (R Z7254 u47 47) u94 94),Z2715,Z2715⟩,Z3642⟩,⟨⟨(R Z916 u86 86),Z5277,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1863 68),(R Z6532 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2898,(R (R Z7471 u47 47) u80 80),Z2898,Z2898⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4291,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1178,Z5583,Z1178,Z1178⟩,⟨Z2230,(R Z6931 u64 64),Z2230,Z2230⟩,⟨Z3089,(R (R Z7758 u64 64) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4626,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u91 Z1393 91),Z5863,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2582,Z7090,Z2582,Z2582⟩,Z3425⟩,⟨⟨(R u78 Z631 78),(R (R Z5145 u86 86) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),(R Z6253 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),(R Z7292 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3710⟩,⟨⟨(R u4 Z973 4),Z5307,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1966 102),Z6602,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2921 57),(R Z7500 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4409,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1231 u86 86),(R Z5738 u103 103),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2264 u48 48),Z6976,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7821,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4680,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1431 96),Z6002,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2639,Z7143,Z2639,Z2639⟩,Z3534⟩,⟨⟨(R u15 Z713 15),(R Z5179 u86 86),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1765,(R Z6326 u80 80),Z1765,Z1765⟩,⟨(R u53 Z2757 53),(R (R Z7401 u80 80) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3741⟩,⟨⟨(R u68 Z1012 68),(R Z5379 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,(R Z6686 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R Z7604 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3970⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4541 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1300,(R Z5778 u106 106),Z1300,Z1300⟩,⟨Z2336,(R Z7015 u64 64),Z2336,Z2336⟩,(R u112 Z3296 112)⟩,⟨⟨Z440,Z4728,Z440,Z440⟩,⟨(R Z1496 u94 94),Z6078,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2681,(R (R Z7192 u80 80) u94 94),Z2681,Z2681⟩,Z3586⟩,⟨⟨(R u65 Z849 65),Z5229,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z6422,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),(R Z7439 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3799⟩,⟨⟨Z1078,(R Z5534 u103 103),Z1078,Z1078⟩,⟨(R u57 Z2095 57),(R Z6786 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2974 121),(R Z7657 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4173 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4237,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,Z5561,Z1156,Z1156⟩,⟨Z2191,Z6901,Z2191,Z2191⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7730 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z228,Z4589,Z228,Z228⟩,⟨(R u91 Z1377 91),Z5827,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z7070 u80 80),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R (R Z5105 u86 86) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1592 91),Z6170,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2721 53),(R Z7271 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3661⟩,⟨⟨Z940,Z5284,Z940,Z940⟩,⟨(R u53 Z1887 53),(R Z6541 u94 94),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2904,(R (R Z7476 u47 47) u80 80),Z2904,Z2904⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4304,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,(R (R Z5714 u103 103) u106 106),Z1182,Z1182⟩,⟨Z2236,(R (R Z6936 u80 80) u94 94),Z2236,Z2236⟩,⟨Z3096,(R (R (R Z7765 u64 64) u94 94) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z340 4),Z4633,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5914 u94 94),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2601,Z7113,Z2601,Z2601⟩,Z3471⟩,⟨⟨(R u78 Z635 78),(R (R Z5153 u86 86) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),(R Z6278 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),(R Z7319 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3718⟩,⟨⟨(R u4 Z982 4),(R Z5330 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6622,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7537,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4513 u103 103) u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5747 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2274 112),(R Z6988 u110 110),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7827 u47 47) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),Z4696,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1439 96),Z6030,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2660,(R Z7162 u64 64),Z2660,Z2660⟩,Z3543⟩,⟨⟨(R u15 Z722 15),(R Z5186 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1782,(R (R Z6346 u64 64) u80 80),Z1782,Z1782⟩,⟨(R u117 Z2780 117),(R Z7412 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3775⟩,⟨⟨Z1023,Z5389,Z1023,Z1023⟩,⟨(R Z2053 u38 38),(R Z6702 u47 47),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2945 121),(R Z7622 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4133 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4551 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,(R Z5783 u106 106),Z1313,Z1313⟩,⟨(R Z2346 u110 110),(R Z7021 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u78 Z472 78),(R Z5065 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1505,Z6094,Z1505,Z1505⟩,⟨Z2690,(R (R Z7199 u47 47) u80 80),Z2690,Z2690⟩,Z3593⟩,⟨⟨Z882,Z5234,Z882,Z882⟩,⟨(R u4 Z1834 4),(R Z6448 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2836 117),(R (R Z7444 u80 80) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3806⟩,⟨⟨Z1090,(R Z5539 u103 103),Z1090,Z1090⟩,⟨(R u121 Z2125 121),(R Z6805 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z7677 u64 64),Z2999,Z2999⟩,(R Z4180 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z5572,Z1161,Z1161⟩,⟨(R Z2215 u47 47),Z6908,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3072,(R Z7743 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4605,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u91 Z1385 91),Z5832,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7076 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3412⟩,⟨⟨(R u68 Z574 68),(R Z5110 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1641 96),Z6206,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2726 53),Z7278,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3689⟩,⟨⟨Z947,Z5291,Z947,Z947⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6557 u47 47) u94 94),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2909,(R (R Z7480 u47 47) u80 80),Z2909,Z2909⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4385,Z88,Z88⟩,⟨Z1198,(R Z5720 u103 103),Z1198,Z1198⟩,⟨Z2241,(R (R Z6943 u47 47) u80 80),Z2241,Z2241⟩,⟨Z3100,(R Z7781 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z347 4),Z4639,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),(R Z5970 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2608,Z7120,Z2608,Z2608⟩,Z3491⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5161 u86 86),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1720,(R Z6298 u80 80),Z1720,Z1720⟩,⟨(R u117 Z2748 117),(R Z7352 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩,⟨⟨(R u4 Z989 4),Z5336,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,Z6646,Z1981,Z1981⟩,⟨(R u121 Z2933 121),Z7567,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3910⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4524 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5762 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2292 u106 106),(R (R Z6997 u94 94) u110 110),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7841 u47 47) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4710,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),Z6046,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2665,(R Z7172 u64 64),Z2665,Z2665⟩,Z3563⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5194,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1813 u103 103),Z6358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2807 53),(R Z7425 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3782⟩,⟨⟨(R u53 Z1041 53),Z5403,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6719,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u57 Z2949 57),(R Z7633 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4149 u86 86) u106 106)⟩⟩,⟨⟨⟨Z175,(R Z4560 u106 106),Z175,Z175⟩,⟨Z1330,Z5791,Z1330,Z1330⟩,⟨(R u112 Z2428 112),(R Z7028 u47 47),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u15 Z500 15),(R Z5070 u86 86),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1553,(R Z6110 u80 80),Z1553,Z1553⟩,⟨Z2696,Z7220,Z2696,Z2696⟩,Z3613⟩,⟨⟨Z892,(R Z5264 u103 103),Z892,Z892⟩,⟨(R u68 Z1848 68),(R Z6489 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2857 u103 103),(R (R Z7458 u47 47) u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3827⟩,⟨⟨Z1100,(R Z5545 u106 106),Z1100,Z1100⟩,⟨Z2137,Z6837,Z2137,Z2137⟩,⟨(R u57 Z3010 57),(R Z7691 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24240 ok24240)
