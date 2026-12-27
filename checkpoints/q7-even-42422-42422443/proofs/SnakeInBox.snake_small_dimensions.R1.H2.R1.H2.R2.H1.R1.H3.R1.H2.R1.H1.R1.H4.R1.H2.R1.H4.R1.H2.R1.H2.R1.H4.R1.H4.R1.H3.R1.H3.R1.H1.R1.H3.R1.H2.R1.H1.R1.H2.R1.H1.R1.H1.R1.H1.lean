import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18003 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1022401787740766228) (lf 548875) (lf 548875)) (node (lf 131403384938639) (lf 96767761055776) (lf 131403384938639) (lf 131403384938639)) (lf 122609976631447) (lf 3244301)) (node (node (lf 5435957261) (lf 1022418282294476848) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051498) (lf 8191291225207982391364) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025212065) (lf 3514795)) (node (node (lf 14564139161) (lf 7010456379322219577356) (lf 14564139161) (lf 14564139161)) (lf 1613893) (lf 1941731) (lf 112162668904506)) (node (node (lf 3288670245) (lf 990879888884105236) (lf 3288670245) (lf 3288670245)) (lf 8117504253868195217548) (lf 16712114405) (lf 123157382692916))) (node (node (node (lf 1253521) (lf 1022425977131155478) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 990910676015448096) (lf 3959857203) (lf 3959857203)) (lf 123709622509721) (lf 3162407)) (node (node (lf 3422724115) (lf 1022431477239513148) (lf 3422724115) (lf 3422724115)) (lf 8389107771) (lf 843875) (lf 3252619)) (node (node (lf 4093911053) (lf 103363488743436) (lf 4093911053) (lf 4093911053)) (lf 118211393167559) (lf 8389501005) (lf 139651667968076)) (node (node (lf 1400875) (lf 8191291198819703324692) (lf 1400875) (lf 1400875)) (lf 131405666967695) (lf 136905641238745) (lf 8412679181188222074958))) (node (node (node (lf 13624270987) (lf 16845586458) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447589) (lf 103365904662576) (lf 103916265447589) (lf 103916265447589)) (lf 15034196172) (lf 3375425)) (node (node (lf 10201768082) (lf 1022435876628267088) (lf 10201768082) (lf 10201768082)) (lf 138551150198964) (lf 108203214782563847118798918) (lf 3408255)) (node (node (lf 11476967587) (lf 7010456380421731205134) (lf 11476967587) (lf 11476967587)) (lf 7047159881) (lf 16040911055) (lf 1835104)) (node (node (lf 90673421238059478307651596) (lf 14765178902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12396644407632502259728) (lf 139104664395965) (lf 138555109113976))) (node (node (node (lf 1216014781417381898) (lf 1022418281489170468) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12819259543) (lf 104466221613116) (lf 12819259543) (lf 12819259543)) (lf 140202833862871) (lf 3473749)) (node (node (lf 5972893719) (lf 5903597691702104670220) (lf 5972893719) (lf 5972893719)) (lf 4228259873) (lf 1117020816129425608) (lf 113261375242286)) (node (node (lf 1026919682631073957) (lf 114358739402766) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 13893198019) (lf 2056403) (lf 6862999537914772619308)) (node (node (lf 8707709974640019669132) (lf 990895282449776666) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 186924762071108) (lf 140204511576254) (lf 1022439170599796748)))) (node (node (node (node (lf 1161964990027153418) (lf 1022420479438716948) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 8781505959783715651726) (lf 8191201133424225517600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 999917878962176150) (lf 3326223)) (node (node (lf 9731956877) (lf 1022431476434206768) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559963) (lf 990906280519008326) (lf 105016045559963) (lf 105016045559963)) (lf 123709890961617) (lf 3359079)) (node (node (lf 10403070090) (lf 6936696424625011425292) (lf 10403070090) (lf 10403070090)) (lf 6778626117) (lf 1958115) (lf 125356808634426)) (node (node (lf 7046832169) (lf 6936768486617095995412) (lf 7046832169) (lf 7046832169)) (lf 8707854109071898083468) (lf 16443547829) (lf 9150620987438333214772))) (node (node (node (lf 1646745) (lf 1022439171270885398) (lf 1646745) (lf 1646745)) (node (lf 1532083) (lf 122056528871456) (lf 1532083) (lf 1532083)) (lf 136904298930329) (lf 3375405)) (node (node (lf 12013707411) (lf 15235252284) (lf 12013707411) (lf 12013707411)) (lf 499765) (lf 1859747) (lf 3449251)) (node (node (lf 1279055281267048460) (lf 118756651761676) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 1035945575462789314) (lf 15906676941) (lf 126457662455886)) (node (node (lf 11745468587) (lf 14765162516) (lf 11745468587) (lf 11745468587)) (lf 122609439662223) (lf 136905574121656) (lf 9150611994532729618510))) (node (node (node (lf 1155085) (lf 1022418281220735008) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 107763951239216) (lf 134702591025301) (lf 134702591025301)) (lf 1826911) (lf 3195205)) (node (node (lf 1237015) (lf 15235416144) (lf 1237015) (lf 1237015)) (lf 4228341807) (lf 131407277777063) (lf 95669054717996)) (node (node (lf 1351717) (lf 990879888481452046) (lf 1351717) (lf 1351717)) (lf 15638012103) (lf 16040714415) (lf 126459138850916)) (node (node (lf 103915460059277) (lf 990879889286758426) (lf 103915460059277) (lf 103915460059277)) (lf 123709085573265) (lf 1139548161054572732) (lf 1022399588180606988))) (node (node (node (lf 95667176464522) (lf 1022435873675477028) (lf 95667176464522) (lf 95667176464522)) (node (lf 101167016493206) (lf 8191246184813662093372) (lf 101167016493206) (lf 101167016493206)) (lf 139653010940118) (lf 3227993)) (node (node (lf 3825475609) (lf 7674485122781442850828) (lf 3825475609) (lf 3825475609)) (lf 3825606689) (lf 1117020816129196200) (lf 136351119769646)) (node (node (lf 1324114368224616482) (lf 5903633724897170210836) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 12249124496039062568972) (lf 1126034062429536434) (lf 117659287601196)) (node (node (lf 26941189316623) (lf 107762474844186) (lf 26941189316623) (lf 26941189316623)) (lf 52232775721031) (lf 3326211) (lf 1022398488803180558)))) (node (node (node (node (lf 1335443) (lf 124809334915092) (lf 1335443) (lf 1335443)) (node (lf 3288719405) (lf 104464342564896) (lf 3288719405) (lf 3288719405)) (lf 1777753) (lf 3293463)) (node (node (lf 10805715085) (lf 15235153968) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 122059079008326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1013431976714764496) (lf 3211625)) (node (node (lf 2214813717) (lf 87970325725196) (lf 2214813717) (lf 2214813717)) (lf 125357748953282) (lf 1859787) (lf 138550948364346)) (node (node (lf 12416524455) (lf 990893083023835156) (lf 12416524455) (lf 12416524455)) (lf 52232238784527) (lf 8523800679) (lf 136351925076026))) (node (node (node (lf 1006739467) (lf 1022420479841370138) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 990893084097576996) (lf 12550824083) (lf 12550824083)) (lf 1117012018962432152) (lf 3424565)) (node (node (lf 14161207443) (lf 1022425980218163268) (lf 14161207443) (lf 14161207443)) (lf 1024061) (lf 107598678076771388835266596) (lf 3391869)) (node (node (lf 10805772432) (lf 127552744914956) (lf 10805772432) (lf 10805772432)) (lf 4899528773) (lf 15906480301) (lf 139651802185806)) (node (node (lf 11745452195) (lf 7231916392896497319958) (lf 11745452195) (lf 11745452195)) (lf 8781587041621250719886) (lf 2072827) (lf 8486529212276024311894))) (node (node (node (lf 112711552868493) (lf 1022431475360464928) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 14765391920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825498701911) (lf 3440973)) (node (node (lf 118207768879251) (lf 15235481688) (lf 118207768879251) (lf 118207768879251)) (lf 12819325103) (lf 1044962122311188646) (lf 125355869110316)) (node (node (lf 10773348927599370633253) (lf 103363622961166) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 14564335817) (lf 974899) (lf 136354877866086)) (node (node (lf 103915728511117) (lf 6936768489915630878746) (lf 103915728511117) (lf 103915728511117)) (lf 941365585509941392) (lf 1720444884563640414) (lf 1022408384273760268))) (node (node (node (lf 113261375774858) (lf 15235055652) (lf 113261375774858) (lf 113261375774858)) (node (lf 8120639541) (lf 8191327249606954909756) (lf 8120639541) (lf 8120639541)) (lf 1843297) (lf 3440987)) (node (node (lf 10805780631) (lf 6936642381429482881036) (lf 10805780631) (lf 10805780631)) (lf 1597507) (lf 892971) (lf 113261777895476)) (node (node (lf 15503515811) (lf 6936669407425293664276) (lf 15503515811) (lf 15503515811)) (lf 121510062301381) (lf 991349) (lf 112161863598126)) (node (node (lf 97318524510351) (lf 14765211674) (lf 97318524510351) (lf 97318524510351)) (lf 12618104422856315822150) (lf 3547567) (lf 1022413881966198798)))) (node (node (node (node (lf 335889) (lf 1022405086409916438) (lf 335889) (lf 335889)) (node (lf 97318457409680) (lf 7969885240535582031904) (lf 97318457409680) (lf 97318457409680)) (lf 8120901705) (lf 3522845)) (node (node (lf 14027071633) (lf 124809335210040) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 122059750096976) (lf 1548349) (lf 1548349)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 4093861909) (lf 8191147079233580695564) (lf 4093861909) (lf 4093861909)) (lf 56630687948871) (lf 9224444023323630321834) (lf 126457528238156)) (node (node (lf 15637749925) (lf 990896381558767636) (lf 15637749925) (lf 15637749925)) (lf 122609573945543) (lf 66527500640313) (lf 9371972922318135263308))) (node (node (node (lf 11476770955) (lf 124809334964250) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447603) (lf 103365233573926) (lf 103916265447603) (lf 103916265447603)) (lf 23220437018) (lf 3440955)) (node (node (lf 1220629) (lf 124809335324742) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 9003074085041039229124) (lf 3506557)) (node (node (lf 123156108083344) (lf 8191020979543525720078) (lf 123156108083344) (lf 123156108083344)) (lf 5973286981) (lf 8523735119) (lf 136353804124246)) (node (node (lf 12550758539) (lf 7969840199041750106134) (lf 12550758539) (lf 12550758539)) (lf 1712209) (lf 208915598835820) (lf 138553766936676))) (node (node (node (lf 112161729912970) (lf 1044959918857977888) (lf 112161729912970) (lf 112161729912970)) (node (lf 12416606359) (lf 8191210153817619808312) (lf 12416606359) (lf 12416606359)) (lf 8523604047) (lf 3260753)) (node (node (lf 1253401) (lf 2056412) (lf 1253401) (lf 1253401)) (lf 139650796044462) (lf 57731273498665) (lf 139649520484396)) (node (node (lf 125906229502117) (lf 107761669537806) (lf 125906229502117) (lf 125906229502117)) (lf 647243) (lf 2007267) (lf 2080894)) (node (node (lf 6936768500368374268044) (lf 8191147086930162090010) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430134467) (lf 14093884494345342271550) (lf 1022425976460066828))) (node (node (node (lf 3288473615) (lf 124809335062566) (lf 3288473615) (lf 3288473615)) (node (lf 136901614280873) (lf 127555966140476) (lf 136901614280873) (lf 136901614280873)) (lf 53332287299617) (lf 3318163)) (node (node (lf 12416393365) (lf 6493929530858903093260) (lf 12416393365) (lf 12416393365)) (lf 14161584323) (lf 811051) (lf 1474612)) (node (node (lf 2751782949) (lf 84672327663636) (lf 2751782949) (lf 2751782949)) (lf 130306960629957) (lf 8389566517) (lf 112162266251316)) (node (node (lf 105015240155279) (lf 90170691190816) (lf 105015240155279) (lf 105015240155279)) (lf 122610110881991) (lf 3227913) (lf 124809334865934))))) (node (node (node (node (node (lf 286739) (lf 1022405086275698708) (lf 286739) (lf 286739)) (node (lf 7010555477762724118670) (lf 8191183119025716002848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 118211661586583) (lf 3162383)) (node (node (lf 3288604689) (lf 1022420481317765168) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455804051482) (lf 114362363281476) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025179345) (lf 3391845)) (node (node (lf 1269787) (lf 990876589812301836) (lf 1269787) (lf 1269787)) (lf 6778560579) (lf 2056429) (lf 113262180548666)) (node (node (lf 3825541157) (lf 87970862596116) (lf 3825541157) (lf 3825541157)) (lf 8707800064226900869260) (lf 16712114357) (lf 125356405981236))) (node (node (node (lf 1384593) (lf 1022431474689376278) (lf 1384593) (lf 1384593)) (node (lf 1482931) (lf 118757993938976) (lf 1482931) (lf 1482931)) (lf 136903762043081) (lf 3211559)) (node (node (lf 1812127763) (lf 1022435875286089788) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 1876195) (lf 3375481)) (node (node (lf 4093812749) (lf 107761535320076) (lf 4093812749) (lf 4093812749)) (lf 127008023109831) (lf 8389500973) (lf 117661569302606)) (node (node (lf 3154485291) (lf 114359142055956) (lf 3154485291) (lf 3154485291)) (lf 122609439695047) (lf 136905641107641) (lf 8486466157483194499150))) (node (node (node (lf 11476885643) (lf 1022407286104293408) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447573) (lf 8191210149419573297200) (lf 103916265447573) (lf 103916265447573)) (lf 16913268957) (lf 3408193)) (node (node (lf 98966248267922) (lf 124809335406672) (lf 98966248267922) (lf 98966248267922)) (lf 138551150198956) (lf 108203214782563847118798886) (lf 3441023)) (node (node (lf 12013838499) (lf 84671925010446) (lf 12013838499) (lf 12013838499)) (lf 13490512069) (lf 16040911023) (lf 136354475212896)) (node (node (lf 90673421238057828838834188) (lf 6936696432321592819738) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12396644407632368042000) (lf 139104127525053) (lf 139654620758136))) (node (node (node (lf 9961593105863934074890) (lf 1022424878559035428) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819161239) (lf 990899682778054716) (lf 12819161239) (lf 12819161239)) (lf 140202833862863) (lf 3490133)) (node (node (lf 2214797333) (lf 6124958620587021942796) (lf 2214797333) (lf 2214797333)) (lf 4094107697) (lf 1117020816129425576) (lf 117659421818926)) (node (node (lf 1368103) (lf 8191327224318187470862) (lf 1368103) (lf 1368103)) (lf 13893197963) (lf 1859795) (lf 98967589650476)) (node (node (lf 8707709976289488437388) (lf 103364428267546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 186924762071060) (lf 1148555359906676926) (lf 1044959917515800588)))) (node (node (node (node (lf 1204363) (lf 1022425976996937748) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 103364830920736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 972895731106496662) (lf 3162391)) (node (node (lf 10805715087) (lf 1022435874480783408) (lf 10805715087) (lf 10805715087)) (node (lf 103916399648923) (lf 8191327255104513048646) (lf 103916399648923) (lf 103916399648923)) (lf 123709890961569) (lf 3408231)) (node (node (lf 12483518610) (lf 7010483400919983849484) (lf 12483518610) (lf 12483518610)) (lf 11953940561512800755778) (lf 2056431) (lf 126456320278586)) (node (node (lf 7046897705) (lf 7674638249566820237332) (lf 7046897705) (lf 7046897705)) (lf 1695823) (lf 8523817079) (lf 136351522422836))) (node (node (node (lf 1646761) (lf 15234940950) (lf 1646761) (lf 1646761)) (node (lf 1466531) (lf 127554087092256) (lf 1466531) (lf 1466531)) (lf 1117015867454570696) (lf 3440941)) (node (node (lf 14161191059) (lf 16845865020) (lf 14161191059) (lf 14161191059)) (lf 8389107765) (lf 57731139018789) (lf 3187075)) (node (node (lf 1318945) (lf 999920072951316492) (lf 1318945) (lf 1318945)) (lf 1035945575865450695) (lf 15906676909) (lf 1687630)) (node (node (lf 11611234467) (lf 122055723565076) (lf 11611234467) (lf 11611234467)) (lf 131406606491791) (lf 136905573990584) (lf 9150621001731984375886))) (node (node (node (lf 5167751181) (lf 1022420480244023328) (lf 5167751181) (lf 5167751181)) (node (lf 103915996881045) (lf 108863462883376) (lf 103915996881045) (lf 103915996881045)) (lf 6510338135) (lf 3260743)) (node (node (lf 152833727062034) (lf 124809335472216) (lf 152833727062034) (lf 152833727062034)) (lf 8523341883) (lf 128108608413863) (lf 98967589650476)) (node (node (lf 55528894341157) (lf 87970459942926) (lf 55528894341157) (lf 55528894341157)) (lf 14027399365) (lf 974965) (lf 1867876)) (node (node (lf 103915728511141) (lf 8191075029336124031002) (lf 103915728511141) (lf 103915728511141)) (lf 123709085556937) (lf 1139548160517701820) (lf 1022401787203895308))) (node (node (node (lf 113259362508938) (lf 124809335046180) (lf 113259362508938) (lf 113259362508938)) (node (lf 104465954029718) (lf 108864268189756) (lf 104465954029718) (lf 104465954029718)) (lf 139653010940110) (lf 3277145)) (node (node (lf 5972959257) (lf 78074720927756) (lf 5972959257) (lf 5972959257)) (lf 1441185969646010416) (lf 1117020815994978472) (lf 138550143057966)) (node (node (lf 1324114368627277863) (lf 7969669061156398088212) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 114912724082829) (lf 2007157) (lf 139649520484396)) (node (node (lf 34637904994319) (lf 114359544709146) (lf 34637904994319) (lf 34637904994319)) (lf 52232775720983) (lf 3416479) (lf 1022399588314824718)))) (node (node (node (node (lf 1597587) (lf 1022439171136667668) (lf 1597587) (lf 1597587)) (node (lf 97318524526761) (lf 990899680899006496) (lf 97318524526761) (lf 97318524526761)) (lf 6510288983) (lf 3326231)) (node (node (lf 11879456909) (lf 16845766704) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029082) (lf 8191327260602071187536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8302034753247350751392) (lf 3359083)) (node (node (lf 2214813709) (lf 7010510422517748121612) (lf 2214813709) (lf 2214813709)) (lf 125358017388738) (lf 1859755) (lf 139650460008506)) (node (node (lf 15637749927) (lf 101165002326036) (lf 15637749927) (lf 15637749927)) (lf 52232104501263) (lf 8523800663) (lf 113263388508236))) (node (node (node (lf 1812062219) (lf 1022425977399590938) (lf 1812062219) (lf 1812062219)) (node (lf 1482805) (lf 103365099356196) (lf 1482805) (lf 1482805)) (lf 9150593986187843141784) (lf 3309881)) (node (node (lf 12013756563) (lf 15235317828) (lf 12013756563) (lf 12013756563)) (lf 4094074925) (lf 130307766132901) (lf 3416479)) (node (node (lf 123156108083344) (lf 6124985643284297842702) (lf 123156108083344) (lf 123156108083344)) (lf 5436416071) (lf 8523735143) (lf 123159664394326)) (node (node (lf 12550791339) (lf 7674638250666331865110) (lf 12550791339) (lf 12550791339)) (lf 8781650092566125297806) (lf 2089211) (lf 125359358771296))) (node (node (node (lf 94567664820362) (lf 1022435873407041568) (lf 94567664820362) (lf 94567664820362)) (node (lf 9002857884217955877012) (lf 122057602613296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701903) (lf 3457357)) (node (node (lf 14429659287) (lf 124809469722718) (lf 14429659287) (lf 14429659287)) (lf 17114325179) (lf 1071983720075411622) (lf 1409068)) (node (node (lf 99517413499043) (lf 7305793436785970806798) (lf 99517413499043) (lf 99517413499043)) (lf 15638077641) (lf 811059) (lf 138553901154406)) (node (node (lf 130304007577741) (lf 7231916395095520575514) (lf 130304007577741) (lf 130304007577741)) (lf 1008921229322190992) (lf 1720444884563640382) (lf 1022413881831981068))) (node (node (node (lf 1187857) (lf 1022413883576811558) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 118759872987196) (lf 8120639529) (lf 8120639529)) (lf 53332690018385) (lf 3473755)) (node (node (lf 12416393367) (lf 7010429357724455305228) (lf 12416393367) (lf 12416393367)) (lf 4765294659) (lf 909411) (lf 117659824472116)) (node (node (lf 15503581351) (lf 7010456383720266088468) (lf 15503581351) (lf 15503581351)) (lf 114912724033677) (lf 8121131061) (lf 117659421818926)) (node (node (lf 105015240155303) (lf 122056126218266) (lf 105015240155303) (lf 105015240155303)) (lf 12618104422856315822102) (lf 3383707) (lf 1022425976594284558)))) (node (node (node (node (lf 598033) (lf 1022413882503069718) (lf 598033) (lf 598033)) (node (lf 97318457376912) (lf 108862389141536) (lf 97318457376912) (lf 97318457376912)) (lf 103972048137830297584074776) (lf 3178789)) (node (node (lf 14027202705) (lf 1044959920468590648) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 14765719640) (lf 4094124085) (lf 4094124085)) (lf 1013430876934635680) (lf 3482023)) (node (node (lf 4093861901) (lf 96766418878476) (lf 4093861901) (lf 4093861901)) (lf 12027664488512367419458) (lf 8389501029) (lf 1671244)) (node (node (lf 12416589993) (lf 104463537258516) (lf 12416589993) (lf 12416589993)) (lf 114912858267791) (lf 13872496543863466164312) (lf 126457528238156))) (node (node (node (lf 13624254603) (lf 1022439171539320858) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 990893084902883376) (lf 101716973740181) (lf 101716973740181)) (lf 23220273178) (lf 3506491)) (node (node (lf 204821) (lf 1022439174492110918) (lf 204821) (lf 204821)) (lf 139100906021037) (lf 9003074085041039229092) (lf 3539325)) (node (node (lf 123156108083344) (lf 82472901722126) (lf 123156108083344) (lf 123156108083344)) (lf 7047028805) (lf 8523735087) (lf 138552827412566)) (node (node (lf 6862972516324592599178) (lf 8191201127926667378710) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53331750412365) (lf 1711436585663037500) (lf 9372063007504822370404))) (node (node (node (lf 112161729937549) (lf 15235022880) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819308711) (lf 104465953177656) (lf 12819308711) (lf 12819308711)) (lf 69825364418639) (lf 3342673)) (node (node (lf 1677910037) (lf 1044959923018727518) (lf 1677910037) (lf 1677910037)) (lf 4228358177) (lf 66527500738633) (lf 98967723868206)) (node (node (lf 810742502202319010) (lf 990900779202691086) (lf 810742502202319010) (lf 810742502202319010)) (lf 13893214411) (lf 2007251) (lf 138555109113976)) (node (node (lf 8707709976289488486564) (lf 96767358402586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 140203773386943) (lf 1022431474018287628))) (node (node (node (lf 5435957263) (lf 1022439172344627238) (lf 5435957263) (lf 5435957263)) (node (lf 136901614280857) (lf 14765506622) (lf 136901614280857) (lf 136901614280857)) (lf 1585320401457315872) (lf 3342687)) (node (node (lf 14563877013) (lf 82472767504396) (lf 14563877013) (lf 14563877013)) (lf 13624729795) (lf 614443) (lf 136351522422836)) (node (node (lf 3288670247) (lf 6936696429023057936404) (lf 3288670247) (lf 3288670247)) (lf 121509793800333) (lf 958565) (lf 8412643138097551884340)) (node (node (lf 131404458762415) (lf 7674638256163890004000) (lf 131404458762415) (lf 131404458762415)) (lf 122610110881943) (lf 3260681) (lf 1022439170734014478))))) (node (node (node (node (node (lf 548883) (lf 1022407285298987028) (lf 548883) (lf 548883)) (node (lf 8781505959783715651750) (lf 101165807632416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122609976533143) (lf 3244303)) (node (node (lf 5436088337) (lf 1022424879364341808) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455803985946) (lf 118760409858116) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123710025179297) (lf 3424613)) (node (node (lf 483355) (lf 84671790792716) (lf 483355) (lf 483355)) (lf 5167980613) (lf 1941707) (lf 117660227125306)) (node (node (lf 7046766629) (lf 990882087907393556) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898132620) (lf 16980549861) (lf 9150611980239078457396))) (node (node (node (lf 1646737) (lf 1022435872735952918) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 999920074293493792) (lf 12550840499) (lf 12550840499)) (lf 136903762043033) (lf 3260711)) (node (node (lf 10134659219) (lf 124809335242812) (lf 10134659219) (lf 10134659219)) (lf 8389107771) (lf 1892579) (lf 3408249)) (node (node (lf 1279055281669750804) (lf 108861046964236) (lf 1279055281669750804) (lf 1279055281669750804)) (lf 963883583378350274) (lf 7315497005) (lf 123159127523406)) (node (node (lf 3959791659) (lf 118757188632596) (lf 3959791659) (lf 3959791659)) (lf 122609439694991) (lf 136904835801273) (lf 117661569302606))) (node (node (node (lf 13624369291) (lf 1022408385615937568) (lf 13624369291) (lf 13624369291)) (node (lf 134702859493557) (lf 104465416306736) (lf 134702859493557) (lf 134702859493557)) (lf 16913244364) (lf 3522881)) (node (node (lf 12080816274) (lf 1022439175163199568) (lf 12080816274) (lf 12080816274)) (lf 138551150149804) (lf 108203214782563297027211302) (lf 3506559)) (node (node (lf 11476983971) (lf 6493974567954688507918) (lf 11476983971) (lf 11476983971)) (lf 14027399367) (lf 17114718415) (lf 138553498501216)) (node (node (lf 97318390292645) (lf 7010483408616565243930) (lf 97318390292645) (lf 97318390292645)) (lf 123709085573325) (lf 1139548161054703836) (lf 1022395190134030348))) (node (node (node (lf 1216014783430656015) (lf 1022425978070679588) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 104465954128038) (lf 107764756545596) (lf 104465954128038) (lf 104465954128038)) (lf 140202699579599) (lf 3424599)) (node (node (lf 3825410069) (lf 6493893502061884063756) (lf 3825410069) (lf 3825410069)) (lf 4094107681) (lf 1049465172316979368) (lf 126455514972206)) (node (node (lf 1324083581899038754) (lf 14765113358) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1679437) (lf 1859763) (lf 9297969755648862617644)) (node (node (lf 1433647) (lf 990896381961420826) (lf 1433647) (lf 1433647)) (lf 186924761907220) (lf 1148555359906676926) (lf 15234859020)))) (node (node (node (node (lf 1335435) (lf 1022431474555158548) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 990896382364074016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 999917878962077846) (lf 3227927)) (node (node (lf 11879456911) (lf 124809335144496) (lf 11879456911) (lf 11879456911)) (node (lf 103916399583387) (lf 118760544075846) (lf 103916399583387) (lf 103916399583387)) (lf 123709890896033) (lf 3424615)) (node (node (lf 12483518602) (lf 7674566187574735667212) (lf 12483518602) (lf 12483518602)) (lf 112163609419970) (lf 1958091) (lf 1523770)) (node (node (lf 11342766245) (lf 8191147083631627206676) (lf 11342766245) (lf 11342766245)) (lf 52232238784583) (lf 8121147495) (lf 9150611983537613340730))) (node (node (node (lf 109962438312080) (lf 1022405086678351898) (lf 109962438312080) (lf 109962438312080)) (node (lf 1466515) (lf 990888686051000356) (lf 1466515) (lf 1466515)) (lf 1008925627905540248) (lf 3457325)) (node (node (lf 10403111059) (lf 1022431477373730878) (lf 10403111059) (lf 10403111059)) (lf 499757) (lf 107598678076773038304280644) (lf 3219847)) (node (node (lf 270361) (lf 14765096972) (lf 270361) (lf 270361)) (lf 1035945575865442498) (lf 16980484301) (lf 136353267253326)) (node (node (lf 12550774955) (lf 7969714098252183502870) (lf 12550774955) (lf 12550774955)) (lf 8781650092566125297862) (lf 1121530463204868280) (lf 138552290541646))) (node (node (node (lf 9887797121270329483274) (lf 1022424878290599968) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9002857885867424759972) (lf 114361021104176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338127) (lf 3293511)) (node (node (lf 1252047977019793426) (lf 1022439175700070488) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 8523341871) (lf 1071984270166999238) (lf 102266124582956)) (node (node (lf 10773132750418941878306) (lf 7674638246268285353998) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14564270277) (lf 958515) (lf 136354743648356)) (node (node (lf 97318390243469) (lf 87971265249306) (lf 97318390243469) (lf 97318390243469)) (lf 123709085556881) (lf 9335178535360133824700) (lf 1022405085738827788))) (node (node (node (lf 927837190414786698) (lf 1022439172210409508) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104465551376534) (lf 114361826410556) (lf 104465551376534) (lf 104465551376534)) (lf 1144037465621446862) (lf 3359067)) (node (node (lf 5973155865) (lf 5682263784414951669772) (lf 5973155865) (lf 5973155865)) (lf 1441185969646010400) (lf 909421) (lf 102266661453876)) (node (node (lf 11745435815) (lf 5903651739295679725588) (lf 11745435815) (lf 11745435815)) (lf 121509793849541) (lf 8389599349) (lf 98967723868206)) (node (node (lf 34637770711055) (lf 118757591285786) (lf 34637770711055) (lf 34637770711055)) (lf 48934106488855) (lf 3449251) (lf 1022401787338113038)))) (node (node (node (node (lf 106663500726410) (lf 1044959918052671508) (lf 106663500726410) (lf 106663500726410)) (node (lf 97318524526737) (lf 107762877497376) (lf 97318524526737) (lf 97318524526737)) (lf 8120901719) (lf 3375389)) (node (node (lf 14026940557) (lf 1022420481854636088) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 118761215164496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1013431976714764448) (lf 3457387)) (node (node (lf 4093911067) (lf 6936768482219049484300) (lf 4093911067) (lf 4093911067)) (lf 125358017413317) (lf 2056395) (lf 113263388508236)) (node (node (lf 11879653541) (lf 990895282047123476) (lf 11879653541) (lf 11879653541)) (lf 122609573945547) (lf 7986798679) (lf 8486466156383682871372))) (node (node (node (lf 9597722763) (lf 1022431474957811738) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 96768163708966) (lf 31339638464533) (lf 31339638464533)) (lf 1117015867454455960) (lf 3359035)) (node (node (lf 14161240211) (lf 1022431477910601798) (lf 14161240211) (lf 14161240211)) (lf 8389107765) (lf 134705812644005) (lf 3441021)) (node (node (lf 15033704600) (lf 6493920524759159963662) (lf 15033704600) (lf 15033704600)) (lf 5973286983) (lf 7449927759) (lf 125358687682646)) (node (node (lf 11745452171) (lf 96767089967126) (lf 11745452171) (lf 11745452171)) (lf 8781650092566125265038) (lf 2056379) (lf 126458870415456))) (node (node (node (lf 112159850864778) (lf 124809335013408) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819308723) (lf 127555160834096) (lf 12819308723) (lf 12819308723)) (lf 6376054863) (lf 3178833)) (node (node (lf 14429642899) (lf 127558584336488) (lf 14429642899) (lf 14429642899)) (lf 140200551866543) (lf 1908841) (lf 136350985551916)) (node (node (lf 125905692565667) (lf 7674728318260832927758) (lf 125905692565667) (lf 125905692565667)) (lf 15638143177) (lf 1666396741098553394) (lf 2031736)) (node (node (lf 103915460010125) (lf 7674638252865355120666) (lf 103915460010125) (lf 103915460010125)) (lf 1008921229322158224) (lf 1720444884563509310) (lf 1022420478901846028))) (node (node (node (lf 1140973581) (lf 1022418281623388198) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 14765490236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 53332690018337) (lf 3490139)) (node (node (lf 14563877015) (lf 990873291277369356) (lf 14563877015) (lf 14563877015)) (lf 13356277955) (lf 909387) (lf 123157382692916)) (node (node (lf 1035923583082487970) (lf 990876590349172756) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 121510062301325) (lf 8389566565) (lf 139649654702126)) (node (node (lf 97318524477583) (lf 127553684439066) (lf 97318524477583) (lf 97318524477583)) (lf 122610110882003) (lf 3178761) (lf 1022431474152505358)))) (node (node (node (node (lf 598057) (lf 1022420479572934678) (lf 598057) (lf 598057)) (node (lf 97318323159184) (lf 7969930276531855818784) (lf 97318323159184) (lf 97318323159184)) (lf 123709622509769) (lf 3195173)) (node (node (lf 1204243) (lf 15235219512) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 122060286967896) (lf 4094124077) (lf 4094124077)) (lf 1859683) (lf 3359091)) (node (node (lf 2214764557) (lf 101164465455116) (lf 2214764557) (lf 2214764557)) (lf 12027736546106405347394) (lf 7315693645) (lf 136353133035596)) (node (node (lf 15637815465) (lf 107762072190996) (lf 15637815465) (lf 15637815465)) (lf 131406606508239) (lf 13872496543863466164280) (lf 136353133035596))) (node (node (node (lf 10403045515) (lf 1044959918455324698) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 8191183127821809025072) (lf 103915996995749) (lf 103915996995749)) (lf 190221820444698) (lf 3522875)) (node (node (lf 434197) (lf 1044959921408114758) (lf 434197) (lf 434197)) (lf 139100905971885) (lf 9003074083391570215076) (lf 3359103)) (node (node (lf 2617548835) (lf 6125012664882062114830) (lf 2617548835) (lf 2617548835)) (lf 5973352521) (lf 7449731119) (lf 139652339056726)) (node (node (lf 1417261) (lf 103364159832086) (lf 1417261) (lf 1417261)) (lf 101553310987325458780586000) (lf 208915598835772) (lf 138553901154406))) (node (node (node (lf 1171471) (lf 1022408385884373028) (lf 1171471) (lf 1171471)) (node (lf 12819308695) (lf 14765457464) (lf 12819308695) (lf 12819308695)) (lf 12913288357932668993614) (lf 3375445)) (node (node (lf 2214797335) (lf 15235530846) (lf 2214797335) (lf 2214797335)) (lf 4228325425) (lf 108807751456828358694338600) (lf 102266258800686)) (node (node (lf 1026915284316102818) (lf 108861181181966) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13758980291) (lf 2007219) (lf 139654620758136)) (node (node (lf 8707655931444491223180) (lf 990893083426488346) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 117661905731730) (lf 140204511707358) (lf 1022435872064864268))) (node (node (node (lf 2214731789) (lf 1044959919260631078) (lf 2214731789) (lf 2214731789)) (node (lf 1116994424494424216) (lf 7674737355146901635140) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 123710025212121) (lf 3375457)) (node (node (lf 12416458905) (lf 5903651734897633214476) (lf 12416458905) (lf 12416458905)) (lf 14161600707) (lf 13355938164704931299370) (lf 138550545711156)) (node (node (lf 3825541159) (lf 7010483405318030360596) (lf 3825541159) (lf 3825541159)) (lf 130306960629901) (lf 958517) (lf 113261777895476)) (node (node (lf 131403519221903) (lf 990888685782564896) (lf 131403519221903) (lf 131403519221903)) (lf 119311441649815) (lf 3293449) (lf 15234875406))))) (node (node (node (node (node (lf 548899) (lf 1022413882368851988) (lf 548899) (lf 548899)) (node (lf 8781442908838841073806) (lf 7969840204539308245024) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 999917878962176198) (lf 3260687)) (node (node (lf 5436219409) (lf 1022425978875985968) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559979) (lf 14765555780) (lf 105016045559979) (lf 105016045559979)) (lf 123710025113761) (lf 3457381)) (node (node (lf 102264984453258) (lf 6493974566855176880140) (lf 102264984453258) (lf 102264984453258)) (lf 6778593349) (lf 1941675) (lf 123157785346106)) (node (node (lf 3825606697) (lf 7010510426915794632724) (lf 3825606697) (lf 3825606697)) (lf 8707854107422429315212) (lf 16980549813) (lf 126455917625396))) (node (node (node (lf 1384601) (lf 124809334931478) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 14765260832) (lf 12148170915) (lf 12148170915)) (lf 136904298930377) (lf 3309863)) (node (node (lf 10403094675) (lf 1130525564877914172) (lf 10403094675) (lf 10403094675)) (lf 4094074925) (lf 1859779) (lf 3424633)) (node (node (lf 1279055281669750796) (lf 114358605185036) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 1035941177416278210) (lf 16980484325) (lf 125358150811726)) (node (node (lf 3959808043) (lf 999920073488187412) (lf 3959808043) (lf 3959808043)) (lf 131406606491847) (lf 136905574121688) (lf 9298122896727891165262))) (node (node (node (lf 7453250302387237781643) (lf 1022413883174158368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 7969876242132420296752) (lf 101716973625493) (lf 101716973625493)) (lf 138553499295948) (lf 3547567)) (node (node (lf 12080840853) (lf 1044959922079203408) (lf 12080840853) (lf 12080840853)) (lf 1564735) (lf 131407277777095) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 7674566188674247294990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564270279) (lf 17114718383) (lf 139653010145376)) (node (node (lf 97318390292621) (lf 7969714100451206758426) (lf 97318390292621) (lf 97318390292621)) (lf 123709085573321) (lf 1139548161054703804) (lf 1022398488668962828))) (node (node (node (lf 113811198713999) (lf 1022431475628900388) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465954128022) (lf 7969885255928744820796) (lf 104465954128022) (lf 104465954128022)) (lf 123160269340878) (lf 3178841)) (node (node (lf 5972893717) (lf 7010402336126691033100) (lf 5972893717) (lf 5972893717)) (lf 4094042145) (lf 9150634525732254580904) (lf 1425454)) (node (node (lf 10847144907794660253730) (lf 122055320911886) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 44535388872717) (lf 1728691) (lf 112161729380396)) (node (node (lf 34637904994343) (lf 104463939911706) (lf 34637904994343) (lf 34637904994343)) (lf 1761367) (lf 3195139) (lf 16845471756)))) (node (node (node (node (lf 1597579) (lf 1022435872601735188) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 8191210140623480274976) (lf 1450033) (lf 1450033)) (lf 999917328870719638) (lf 3277079)) (node (node (lf 14026940559) (lf 1044959919931719728) (lf 14026940559) (lf 14026940559)) (node (lf 105015911211163) (lf 14765572166) (lf 105015911211163) (lf 105015911211163)) (lf 123709622460577) (lf 3457383)) (node (node (lf 102264984453258) (lf 990879888347234316) (lf 102264984453258) (lf 102264984453258)) (lf 1026932878649893058) (lf 1958059) (lf 136351925076026)) (node (node (lf 11879653543) (lf 96766955749396) (lf 11879653543) (lf 11879653543)) (lf 44535523106831) (lf 8121147479) (lf 9150620990736868098106))) (node (node (node (lf 1138699) (lf 1022407285701640218) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 96768029491236) (lf 12550824099) (lf 12550824099)) (lf 1117015867454570648) (lf 3522861)) (node (node (lf 12013723795) (lf 15235268670) (lf 12013723795) (lf 12013723795)) (lf 8389107757) (lf 107598678076773038304280612) (lf 3375485)) (node (node (lf 794657) (lf 122055186694156) (lf 794657) (lf 794657)) (lf 1646665) (lf 16980484269) (lf 138552290541646)) (node (node (lf 11611234443) (lf 87970996813846) (lf 11611234443) (lf 11611234443)) (lf 8191291231262545068174) (lf 136904768684216) (lf 8412724221582542372950))) (node (node (node (lf 112711552835723) (lf 1022425977802244128) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 118759067680816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523620447) (lf 3342663)) (node (node (lf 152837887811602) (lf 1044959922616074328) (lf 152837887811602) (lf 152837887811602)) (lf 69823216705583) (lf 1071984270166999206) (lf 113261241024556)) (node (node (lf 10773348923201055662114) (lf 96766553096206) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 15638012101) (lf 974947) (lf 1884262)) (node (node (lf 130304007577765) (lf 7010510430214329516058) (lf 130304007577765) (lf 130304007577765)) (lf 1008921229322191048) (lf 2089087) (lf 1022407284762116108))) (node (node (node (lf 113261375783055) (lf 1044959919126413348) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515577) (lf 990910677894496316) (lf 1515577) (lf 1515577)) (lf 139652943757518) (lf 3391835)) (node (node (lf 10268893333) (lf 5903624713299868942348) (lf 10268893333) (lf 10268893333)) (lf 1441185969645944864) (lf 893003) (lf 112162266251316)) (node (node (lf 11745419427) (lf 6493947549655459119124) (lf 11745419427) (lf 11745419427)) (lf 121509793849485) (lf 8121131109) (lf 102266258800686)) (node (node (lf 105015240155307) (lf 999920073890840602) (lf 105015240155307) (lf 105015240155307)) (lf 52232641372183) (lf 3514795) (lf 1022405085873045518)))) (node (node (node (node (lf 204817) (lf 15234924564) (lf 204817) (lf 204817)) (node (lf 97318457409704) (lf 7674737335355692335136) (lf 97318457409704) (lf 97318457409704)) (lf 8120967257) (lf 3490077)) (node (node (lf 11879587985) (lf 1022435875017654328) (lf 11879587985) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 14765654096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976714698912) (lf 3539307)) (node (node (lf 1812111373) (lf 7674638245168773726220) (lf 1812111373) (lf 1812111373)) (lf 1630279) (lf 1663147) (lf 117661435084876)) (node (node (lf 12416524453) (lf 103364025614356) (lf 12416524453) (lf 12416524453)) (lf 114912858300559) (lf 2039929) (lf 125358016593996))) (node (node (node (lf 10403029131) (lf 1022435873004388378) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 101166210285606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 23220437066) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1022435875957178438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399665325) (lf 128108474179749) (lf 3473789)) (node (node (lf 15033704592) (lf 7010429358823966933006) (lf 15033704592) (lf 15033704592)) (lf 5436416069) (lf 7449927727) (lf 1753174)) (node (node (lf 12550758563) (lf 7305757412386998288406) (lf 12550758563) (lf 12550758563)) (lf 8781650092016033906830) (lf 2072701) (lf 9150621013826612281444))) (node (node (node (lf 918828891648401546) (lf 1022439171941974048) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416606375) (lf 103366441533496) (lf 12416606375) (lf 12416606375)) (lf 8523604055) (lf 3244369)) (node (node (lf 117657945956498) (lf 1859804) (lf 117657945956498) (lf 117657945956498)) (lf 17114325167) (lf 66527500755045) (lf 138550008840236)) (node (node (lf 125906229436579) (lf 8191237152325639897102) (lf 125906229436579) (lf 125906229436579)) (lf 630859) (lf 2056437) (lf 2064508)) (node (node (lf 130304812884109) (lf 7969786158045244817434) (lf 130304812884109) (lf 130304812884109)) (lf 1008921229187940496) (lf 1720444884026638398) (lf 1022421578413490188))) (node (node (node (lf 2214731791) (lf 1022424878693253158) (lf 2214731791) (lf 2214731791)) (node (lf 16711622837) (lf 122058407919676) (lf 16711622837) (lf 16711622837)) (lf 53332689952801) (lf 3539291)) (node (node (lf 10805780629) (lf 81373255860236) (lf 10805780629) (lf 10805780629)) (lf 13624713411) (lf 909355) (lf 126455917625396)) (node (node (lf 1384489) (lf 8191048004439824875540) (lf 1384489) (lf 1384489)) (lf 130306155323533) (lf 1024117) (lf 9297996781644673400884)) (node (node (lf 131403519221927) (lf 990882088712699936) (lf 131403519221927) (lf 131403519221927)) (lf 119311441748119) (lf 3211529) (lf 1022435872199081998)))) (node (node (node (node (lf 1188989886728962064) (lf 1022424877619511318) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1466419) (lf 114359947362336) (lf 1466419) (lf 1466419)) (lf 136904298930391) (lf 3309861)) (node (node (lf 1543675923) (lf 1022425979681292348) (lf 1543675923) (lf 1543675923)) (node (lf 499771) (lf 14899970142) (lf 499771) (lf 499771)) (lf 827491) (lf 3424627)) (node (node (lf 4093911061) (lf 990895281510252556) (lf 4093911061) (lf 4093911061)) (lf 12027736550504451858498) (lf 7315693613) (lf 138552156323916)) (node (node (lf 15637881001) (lf 8191246162823429537812) (lf 15637881001) (lf 15637881001)) (lf 122609573945487) (lf 13872496543863466033208) (lf 8265105228598277226574))) (node (node (node (lf 11476787339) (lf 15234973722) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 101166881374256) (lf 103915996995733) (lf 103915996995733)) (lf 139103322218701) (lf 3350935)) (node (node (lf 98966248267922) (lf 15235334214) (lf 98966248267922) (lf 98966248267922)) (lf 103916332548268) (lf 57731273252903) (lf 3383707)) (node (node (lf 11208532131) (lf 6493947546356924235790) (lf 11208532131) (lf 11208532131)) (lf 7047094345) (lf 17114718439) (lf 125359358771296)) (node (node (lf 26941055082509) (lf 107762206408726) (lf 26941055082509) (lf 26941055082509)) (lf 12396576851988690042896) (lf 208915598770236) (lf 9372063008604333998182))) (node (node (node (lf 43433863553039) (lf 1022413883442593828) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416508055) (lf 122058139484216) (lf 12416508055) (lf 12416508055)) (lf 123710025162959) (lf 3424597)) (node (node (lf 3825410071) (lf 15571116136) (lf 3825410071) (lf 3825410071)) (lf 4228325409) (lf 136904835916005) (lf 112161863598126)) (node (node (lf 1026919682362613922) (lf 990906276760911886) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13758980235) (lf 2056419) (lf 139654889193596)) (node (node (lf 8707709976289488486540) (lf 101165404979226) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5973254165) (lf 140204511707326) (lf 124809334849548))) (node (node (node (lf 3288473613) (lf 15235072038) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399003) (lf 8191246189211708604484) (lf 34638710399003) (lf 34638710399003)) (lf 123710025212113) (lf 3408225)) (node (node (lf 14563942553) (lf 6936669403027247153164) (lf 14563942553) (lf 14563942553)) (lf 14161633475) (lf 1958125) (lf 139650057355316)) (node (node (lf 7046766631) (lf 7969714097152671875092) (lf 7046766631) (lf 7046766631)) (lf 8707854109071898132676) (lf 16980582645) (lf 9150548929844295155764)) (node (node (lf 96218744414351) (lf 8191147090228696973344) (lf 96218744414351) (lf 96218744414351)) (lf 122609976631495) (lf 3326217) (lf 1022399588717477908))))))
set_option maxRecDepth 524288 in
private def p18003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151c2ee466d8cda11ea5aec5210b712d6e047806e96b314b42e34b49813204ca578c3f908652b0e2a284630bb923fe2bf85a88d7f067427246b387c21ab632786708d570d643578b01086d1aa62b884170b351a9e18484ac8d430674274469d8a8a177234dc1a30cbd0ebe28683ae8d330bd4194469789ae166a34ac4a316911a2622c86448987128426146838b662bc2340c11f11fd130625084c08cf7024c56144ad893e12b233cc6b30d05155635f85548cb31afc34446258d321892303c6990c0d192e34c86588c8f1a64325460d8d421832317c6470c5d186632386188cc71a0433146178d02185a32fc69b0d29196e35486a68c631aa4318464f8d52197a31fc63f0cf5192631f865a8c4f18fc32746218cf2189a30fc6790c3d179e35685e68bff1ab432445fd8d5618822aac69d0aa913f634b84fc803f17fc00f45f78bfa007a2fac5f7003d17a62fa801e801317a400445e78bce0022258c3090a3a15ec1b4804903c2052425844af893e12ba258c49f0961070e29281c285ab151c16a41f7831e07da56dc09315b52bbe2518aee95d306b45744adf8b622b7a56ac18d15a92d5e01b8abe8bc316cc2f045df8b66177a2eec5b30bb917962d985e4852f16d414b45c98b6217220a3c4a9028d134e25284d28977128c25d44d1894a1342267c4a5099d133625284cc852316d414842938b6a0a4a14ac5b5052912f625184bc8b9b16c42e645cb8b62172a2e3c5b10b8d17162d885c496ab01a401f8041808214625a9c329094e0bf42b441b98a2606e40db856916a30f641ed8014969f282c536847914e52d365058a5705d22902261c53309852d2e2ac85a6969312a4289815f03b9297e52f82e91451267e069899e968f276c089891a968b264c08889de9687156c2d54b41881a102417e8326961f03fc09d49038222047448149a181ea03cc2d5499f884a103249cc9a112720e3c4cf4745825e1d12358cb0f0d612cfe2ad83f70b552cf62ba851b0b7518b634d862c967728cc4cb823514ad2ce608b882c8c8319041764aad834e2ab24bdc9831222045c4e6497192e225ec08988f0921323fc4848117138523fe088811d11fd18ae3158554966f117c24c4b3582f221f2343c69b0d0d180e355860300c1130629984c08bf31a842fc801e96670f04591cb23003d2c9600f8b2502991a1634286a90d692cc6079802c965f07cc0ba46678cce182e355860a965b1a3c3394b2b813e03323b2c2a9055a1d9234fc6a90d3e1552594c6ab0c052c9e1a885a6964b18742fb4b23964617e2334c66916471a8432b4b218b6a0b0a58fc08f00592c76080802c8ceb16d4085410d8b26115c21c86750d0218ec362828509ee1762085c10d0016042a277c4370aee13bc2dc4b1b84da2c661328b17815a03cc06b45bf8a460abc2df4af38b66151c579463d8c7a191c33b467d8b6614fc2ef466d8cfa19b2332c6a90cc92c5604d802c9627191c31e468f8d361a3a2a8c551050119fe33f847a962304d442d4b0f8d6619fa262c4a109892c362c885330ba12c2e046806a9613066c13e4405880a09b2177c21105dd2c1e1ad837e8c670d3c01645fb8bf6007a2f1c6790c650b562da82d50bc51a5634a84fc960b0c6454845eb8bd61ac2581c4ef0b7d2c0635f866c95ff0094014813295fb0c8c09b4aab8a72175a553c135145110be2da8aaa88570b345534219885600a421742178432008c10b4afb8b6a0b4c2f2436186c60d8400a4af98b2214cc2e94af7894a150419184d295eb0d6c5684af385aa177a578c2d70bbd2bbe0c9818d09751a4e25284a902e917ce2f9869309f917be2f786748a9711641ac85390a9617441e984368cdf1acc3374aed86be0d7400a43d387a619ba575c01302110bfe02282ff016a0052574c2bb0a5e076a573c68d0d852b9625384a90029194e34d865295bf10fc29685ca95a314c456846bd95be1af2346c6a90d19131618c84c495c7024c10d4ae18cda2b7e35f86ae8bf71a642fd44c985ea0c9a0fbc4c903ee05d256ec18d027e057a56dc1d100a502a605580a90ad12b661118266943b160c06343f587ea15a250cca1714320ccc50e4a17866a0cf450b4ad781f200b256ac13f02b90bee17d835b06492b4e0c7818d03b506ee0a281ba95a316d40d68518958b06a45624acf832200b205fc0a7017d2b360538acb81f202fa564c3ff0ad12b1e07e8130958b150c1034ac383a20872560c5b30ad12afe0ea8052957b014c02a853103b52aee04881308c3b1ab430e413981fa04e2159c3cb0059070e0a582b303852ae62d885270b0a171a328c353005918ae34f86a90c7117b605280c483870c242bd804b093e12c434285ed0c5619440e184fb06d118d635f86348cfb1afc33e43d38bd61b021e7c3cf004a0f4a0e1c52503852ade11282528973128c25c4ab58c1a1a84302464586b210da2f8c5f10c892ace1a685a6956308a42b4454d8b6a08a414844f1850615342784aaf8d8218de35986368387012c0e14aad84420a02555c22903660a42278c28509e216ea554c66d0cde17cc2f586af0d8216e427685d0954f175436085eb0cde2a961ab84368ae715cc138859e95470bd41a1858106210bae108853b059a0bac2e986418c822a8635f86bc826f12942a1817309a504d609a8021026d138e010802704391386270802b09c5) (ReplayFast.packedGroup 6 0x31266cc2bd194615645c580c7018a008400580a700aa20fc08987e4995f128c252819f09ce00a413e47b5894612a465747b38f6a135c3d9484d8956213266bc0dd0199335608e87e499a7015400580c299a3044441f43998ac61294253840b08120e641934ccf91be23442cc889c999b1ab41f14ccb91660f7c4684cc9909a0f7c4294cc78946129c1884cc5894612945ba86bf1955330e25284a707f20ca2660c8d1119211e442d4cbf86e20d2c1874ca399462c460978b10997b03e40634cbb8fbe04744084cb98946129c1a68310996f215444c82e91119316e04a8c5a996b0404016819b032e0772659c17504d12c9e2ac8353164d1a8e2ac86a299631ccc22d8724995f065c0af4cad8d862be2655c85b113a0ba44484829917623341f6882899470aec3838105194532a60538ca7806e2b92652c4a3094a00a401384e48d2b008c04b80910d29328e15d810b107d328633b8b130505327e2c285cc976316245d84c9d89fe141c1044c9b85ea0c4264cc4030ad1325e26585a6992b04fc0ad44d1831e06742684c93897a066425c4c9181162dea647c097161d2f7e2bf8bde991b105c33f4ba985722ea2645c0f101ad3226570843a8b731aac2dc4c8788ca1a72642c5450bc9320e1918406990314ac0ef46298ba613dc14045f38be618a263fc463172d2ace18a834f156531f61a7831498f716cc61d4b07878a2c1a63cc225156e093407c80c098ef09dc56c4c7581f610b25d8c52b176131ce008800b01a23042638c0a918c52fe6194832505f62fe2057c0b1015e15a2637c0350112014c02a8c2700d2314e1ad854918a531b6313860898d7022c0984c6989fe14341c1438989a613921c0c3890a0a0e02633c37d06de1462632c22f036e0a52631c0f70181318625f81668bfb17f40b281e500d118ce07e808b0c65317e1a983d6876b189c30943af875e0ed262ec53f0bc92a7623c8a9c886700842194c5b86ea0f5a62cc02b004e10b262bcc4107ad2fa60138be898ab13fc286838498a714c45df4c5188e204d2627c02b00460f52301c0330c05313605280c09897302406084350b0602a2624c09b07aa00ac10d4c4784460992622c54302e6133a621c52f0b0e1732620c36b06ee146261fc18301be17ea61ecc1d0cad02ce05985689877088c2b44c39891210b261bc0a7018130d612c8568986712dc1884c31806e0152617c043021130b62fe861a98570bd434c84df062130a6116801480c700c403148c7918e18120b5c62102d5309e01a808900d530962b282688aa7153c2a98aaf8ba62abc1404c23832a057a610c19702b9307e06e8c150146181460ec60d019900162fd801f0c1e189c06680050635306e22b8aa8983301e403b89fa982f03e4121827c982b00cc0304945810a01ec4a24a47867a0cdc52348c78c1a032a30fc33d118d17de30f85f6982707e40344c1196a21022331c5790cc52b9e2c88af915ce1302607c5670811303601a80688d330d0c34c414d827a0532605c1cd02b90bb615482ec980f06b46038bde956316d45584c0981f6031a603c55d05292f9e1148be6980b0b8c5024c038d7a16f2600c09100b52ffe045806e97fb15045fdc17109a52fe62a0851897ef00dc0844bf5807a04225f9c08900b52fc62c382b9044a171c2838294846f02f411b4bef8452099a5f6c56d0b79148e2bb852297a708a41698bd317a92fae110829b05052fa6010821a97cf0b440d9829687bb0bf41ee436986ae0da25f2c0bd07c91856580861497c702d41ee800f02112f862bf85a697bf14bc15d85c697bb05cc1364bdb815a035a5ecc10b13892da613b8b6897af04d408589cc97ab0b4c2ef4bd38a1e0a5a5e8c52f0b8d2f0e2c18bc2979f00840604bcd8a820c8c2664bcb8a76175a5b4c22316d12f262bb85bc9753161c2e3429185222ea42e346838a8e1a0a5e3c57f0b552f161158174978709dc2d54bc1835208225dfc1a90a311df60ac82528ef31de41dd877c977b0a2c2b44b6d8b122db25ddc1b905292ee61e2835b173715045cd4bb78b1212e25dac10b13e52ece01a8014821b04140864bb182b212ea34dc53d0d352ebe1ac83570f250ad615a85790b7915562aa86ae975b00ac013843497570d6c2334ba989fe177a148c55d0bbe143c1484ba78512042a5d2c159174714ac25e4ba1853a06941424b238a921462358c2250ad111ee2bb84130b7a1ac423d43bf96460efa554c58b0ada2aa25cfc51b0aea16e25cec03900a52e6e19183ac97330be41864b978a7e17725cac577155313bc55484370d8213d42e84b938bde10e25c8c4d5171f10442cd41438286056a331c0bd056a0f942dd86630d712e36047820896ff0bd41924b6f8ada163c5b78415086e0c5c3388b7f09992e2e21f8b64971314fc5c3c4d3099a064c2754b85943e286c1c7894a97070c5c1d64b818a4e16142e246a3868e0d242d346598b3619643514b7f8cb613542cd4b7d9446286c1f689ae8d670c243594b7b807a01a2352c5eb0d492de65ba85a696ef040421a4b75833e13925b9c56f09ae16725b8c4130cff13bc33f4b6f882a10dc1f886650ce101c601e80708d4f135c28e86a68d671acc5524b6d82b209325b5cae10b75148e29185ba89df19bc2f584ee96d3160c1274b67819a182c2f44b658a5a17125b1c03d00d52d86056810696bf)) (q (ReplayFast.packedGroup 6 0x351e0ce821c8eeb08443ba4d4581360872649c20516160832117c22f1a5e0a5a274c16f040512ee1868c9309d212e2015ccb500560d3c25d4aef95de05d225dc15b0975350e5768384996b12f4649815a988b34bc55b4c21806e016255bc225188a029c55b8c21049d31161128c7902ba009c0cb8cb48b3b05cc622826509aa09bc2ce4d4188c22d7a0a3c1b102de051a257c4f70ba50f3628d8575095d0ace1e682b298cb34bc632454d835a153269fc229052934be00680110211307606d8c1c98af025462b4bbb8b6a2eea11dc0f9047506e62da81b89a0b0cf4697455381463412279c4f30aa52dc62258b708d6715ec3594d39866a34e2672c07b19c9013603f804c99c70cec6714633833e18ca630c17f18c130ae1a78c2a96e716345b94b5b873e2d6a545c35f151533d60778cf499cf0d3c6734249869a09220a6c1790299311e13b8c46980f0aec603406380ea018a605c1951815306603d8c18928b021c4a244c38b22130a595c0db165513062c884c0965f063c597467b833619ea621c0351885326e07b8c36974b0d0c64d47bb81121eea5bfc589174913261a18b7e880b0d0c2644137826e05cc2024b1d83362c7269dc0f91a7534f604a805a9a7723b46774d3987d20e3418d400587da001269bc02b004a086a5dbc15b176e05720a7c17f095604f40a74201836a08040204b63811e0e7c5b14d358a0a0eca699c41f081934c62a483b09a5f11cc1c883bc9a5b024c5494d2b812a0dd46184651833a1942022c04500861462694c36519fd345e04a8d168d6316d43584d278afe2e2a692c40d167e101a691c345064d231e39e84550e61153e07b81308867305405188c68417009421942038416143c10144fd8a9e13f264fc527193d19ae335837e82ab05540a34d2181162d8a68fc55d04cd2a4e01b80529517013c0d7804692c7258c549838f151519ae2988053070117ee2fd866b08350bee1d7869919fe0bec2a083b285ef0c3467f82f7075905ae0b5864c9a3b08b405b40b3816a02ca003c007029d346e1a3802c99cb00cc6724d05810a03746824d1986ca0ef268bc37300a904ce2388132964b120409a41e3812a2c920ecc1d90a0e078a682cd050bd134561da831e9a27004c6194d11863e189c30980cc9a1f002c0294d0d869e0c42685c349065134260488d0786f60152682c60b0195340e04880549a0302440294cff85ea0d0c1864cfd88ca321267dc19f005900c6018807500c133e605780d684c309842b44325868e0c9267bc0350112015267ac0a501ad2ad655a8c1499e700dc55e4cf1814e23c2677c0a9018133b60108025086933ae17b830e943b030c50e80a884930dec186423b818608ec1248568899f15042674acb84862b2a674c243159900e601c803b0a310fee1fd8ce0983b027c60e4ce7896e0c3a619c34f186532560c68c9499cb0e3c0304ce385e612fc18e4ce181ea2f6a621c08900a50e86048802c872f0e5c1d08518955b0a6c1648aac95bb0af462141fd85f20c4a0f8c1f103fa1462026c1bf009918862408132896b12d456e41698c4205a266fc029018502c620080b101ad23c607d80c08ca3026c32848ed849232f2340c68111da04544784cdd8b0e16140af4895912a048408a87ca83b7076c0f0809300a92b4e5698b2f04cd336601e8ae4983f01dc60f4cd5906e11e441a4cd180ee1fd2664c2770f691e7640180e710a51e6e252879b06121e723cdc4d706121e6a59ac4a30f0517de2fb8b3510dd330e07580e3101d30360448c0c912b20c408987d49107220c44a82e71101220e17282e91105308e25184a9184532d6060824e995f021c03c87f4995b093c1338c4d81de313209dc0f70275328e424884b05c6211a141c52f0ab20a0c2e34b2586ea0152466c4a3094e1f0a2fbc18502fe21720a8c5f702a122fe09e8b249013202408f8115100120264048111106121f607c8c3690e701f404287da8fff002c06047c386f60c4a3dbc7b70faa047440447b7823e1eda3dfccc91005091e12387b48f7700d403647b782421f1a3c8c791111e05ec43e4791831205fc439478f868e330a3c2c78510a6215c23988508f0b1e14460847511891e1623c8477119918ae40784791019185e30780cc85070a0c31582bd0f6a328c28485110a26128c25284a70ab214bc2e28b8b08fa122460483130f0a32bc34a877b196a015401a83b3064e185a3c4c851022220d23c2c7b50946129c18984a5084e107c2d283290c2f205c2848511075a128c43888b311be22fc46e88c909560e3430b462b8c560af41418ca30ab22e2c65e87850b4e216c3c488168f1b202c1f687fe8f1704743e7478999aa1e246188cd08f13009466247858c56216c15e82830ef6328c65e85591716205c08e8cd118621f923bdc023004209f234ac029005609f2315c283057a14bc07e86950261185e05e877a8507328c2ac852f19b20a0c24585c48507227466c8ca305760af42ac852f0b8a120446885090bba15642d5812b0532185c14188de8c2f128c25284e0893b03dc0634283893a12942cc862b0af61e143c787890f7e088408280bd05960a0c09286170c751e163c587910f86088416585910d3e32b2315c49d094612943c687b70f0a1eec11081050afa0b2c2c8862b0505336642d8cd9102e32ac0e88cd499b3336442d4cdb814e) (ReplayFast.packedGroup 6 0xb1c16983170d3a1cba18bc16d1bb62e7c357869d062d16760b685831bb6161c2b585b9173e167435a45b98b721cec64387ac8b73105c23887450cd9167620b864f173e32346ee86ae8ae304bc513451f86920c9a24fc49f0a3d05b60b68758883b163435442458a3616e20b6cddb02da2e7c3578aa1048a2be43a78aa908ae1cdc6ed858302da09142c58b9f0d5e2a8427c86b50cb62aa422c844917221b844ee83178e060a8431242458b06162c0b68ddb173e1abc55084f90d6a196c554844f0e82115c22c856b0aba0b1c122859d0dc6107437042459bb605b45cf86b5058e1a343a7416d8b062aa4227874108ae11642248ddb0b0e1574397873b083a1d4c26b8317058e0b2c16687110dd610bc1228ad904ca058c0b68570862f162c2b5855b062d15c66ed85831b5e1a2c33c85710bd62aa4227874108ae116422485870ad6156c2e88411173e1cbc38f873b0a921f04069840700ce0c8401645d189ae196218bcae715f20c5c36184070cb62e3a1e9c3d30ba11a6e20b87408a3f147c34d4aa9955235ba35ec6bd16192aa655485828d1b196c34685831bb615746d78d6d16e535be2c387569797110c51346ad859a2f2a27bc2cb09ed0f960858c31035a077a1b4c3090a360da46b785bb0236048c6af86ad07c933f61918db917362ff406a83608aa3116439644f78bae175427b8550970f0b4c67e4b71825e2dc2314cb6b0c890f9618483e48b07160c3aa45898b2618a220ec5410b12160c2ad845f19060c8c20e8b868a7b127c29e86b7173d2e462b5855b17212776168842f048a27726eecb0107c6044421c447b825e11ea6e3cd5f15c2371a4eec55d13b919fe097867e9bb716243a546598b1a196426145d18a7211642e84b61807a2d826ecc3ad1baf0d1c1944dd5821627c267dc35319f5374e0978a229ba3162c2e84ccd817a0c244ce48bf9b2202f4666417982f222fa6e7c1d11a593736046821a9b9715fc2e24dc9949e263c1ef8a489b6f285451183df13052c8e07b80be94b70b8452d421d8126087211bc2a9046d030e005802101851a160d98b22879b0f343428b9e8617128c6db41c1855a0702117c33b061506de0db822e9a0b01ec6824dc78aee2d726e2c02309d5370e27f85dc9b8311842ee4b658b0e2d926dfc58717151e0e26b87828d532e7c26b86a50d51362622f8d889b7b069c140430f85ea0c3a6ddc5870b912efe2d88bbe978315245e04db98646103a0e7c1a9040d07160e281cf0a31320608d89109773117c5dc4c79835a32025dfc549177d1af635e8b9e8d4f089412980a718f1155624f8555173d15c62b886a69b6f129427088de95df2bbc1344aaf82222692167c2cf0a76069c5574db587c61ab421b453d86b214f26d9c5df0bc215142334db1885e314c1624daf89ae130a5c8cbcd1722320a399c4570e652dbe1ac8b6e9853022c0354a87845630a234fc5870a5e0af42e342a784e2162c15344f9859a13e20d2c1a51aed0c5618a863993522a6c1ef8a868c53115c5ca44f98a76174a176c27105d90bae15885bc854f0a9c17544f38596162c110829b09e61a7c31c86c30c5113ce27c84f29b5b02f44d44c038a760b341588c030ba536ae3a384590e4936a65398a6507be265a6d3c34d086936965138a5d05d229426d1c10b020a27c20d8c4090ac2158c1ed83d9036136862c284bc9b3f09c405e8a5d197a26a26ceca27135204744964d9b8a5a2ea26c3cd87052d36661468518836306c428c4c9f86b60e0a622c34b0629153615d854c8cdb11343368d90821f011408748fd824623f22e6c2b9193e173256ec62f0ced173656e8587057208942e6850718892efe2978283177d365e1a683149b2b161429384bc9b270fd410c4d91889a19125bbc69516ed363e06a83db016d363616486248383068c10881c09b1700e402c4d6f8d5e2c046af86b50c9e1adc3298d6f06d136261e284929b0f06b41624d8189aa36026c2c4550c89360e6268c769b03160c13b85ac861712ac185490f822e243a32fc5490765195619c85fa8c0701ec1de86030ca914f629e865e9aff04146b546258c6a2c0408284fa82cb0594312860e9afb1b4c10886e68edb1db410887629ac704fc0ba4c338452358a17cc2f91865049616f8124815302a406241478456051a0d8c1b5036200526bdc105050b0b240d3828497430f7c5104127853e06940e0829f00962e8417081269af30a7c16481a71aef041430a8d758c7a0a126b9cb011abd35c6337863709f710ec27d828493bb05cc1324615820a357a094cd5f0c2a04a24c8c9dd19b626426b7c11707c935b60b1826f04c91a7e2b8869e9ad70d6421d4d6988c632123e0c35b0f811b5e17c834f0619043e059810e853b1c4414e86d68efb16243be4d678ef62b1a0e0c04b0a4a070202bc09300ad359615486fc95f706b411282b705291f061e283b28f7b151457d47b98f821ee426b87bc9ac70b4c14b850f15f535865f4809689631a1c32984b09abf0d5c21d4d5d8072015269fc1ad1a7d076e0ed803703c1356e049805a9ab313fc286837e988b311414a4b078a5a2c1a217c2d1085d00ae65a802b06192bae0078aea9aaf004c0624d55803e19241de4d53804a354601481308eeb1d7413886fe8ed71dd43b54d4f832205d26a6c0951525352e07a80d69a93138c04bc0970261))) (q (q (ReplayFast.packedGroup 6 0x22cc5b6833f02fe0174075881510661f9400f864902262db441a80f9078620a241ac3c3101920ce46688b2902b235c45984a3094e20843e187e4901701cc3c38873006a341a127c24f0f4720543f1424f9166233446b417f9166235c0bf880b00ba1e8c5b6833f0946129c189836506f61f743ed8479010a20ca0bfc5130aca128c28084a5095205dc41a8189031606140bf888110c221d40ae81cb049e313456948359136061c0c1888f10de2a1c127481580ba22cc08e8113102a32fc41e480b901601743d188b311ae2db419f882100ba01f4459811316da128c2538cc7062600a41b288291067007c32483c29053203461b88349043047402e480b80ba22cc46b8b6d10160474315480b80ba22cc46b8b6d198e00a461b811319a906462848513094a12a40c88175159e096c04d8b8c8f6720e408888108f5320e408a88a48f4f020c03e87d28f4703ac07488968f0f02146684729894a2cd45c7878689b30d9418944ad98461594136405d80ba12b442d44d7833e2b5a256c8b30ffa1e8c63544058f661d0a1dfc4a3094a1afa099c09109ad0176459840502660174466885480bb20b402e85090a22128c25385590f9a219c03a811b19722154425885316da1ea45968a1710a20ec442783131a1a21242d6838f06ca21640768599077d04ce202805d1166142428884d90e5232e45b687a9076220840998cc7189a1e9c23884810b761a1c25647a7804a04ea099c8b300ba1ca43d48133104214445b685090762202c59288b316da32e441481170fba1f6c3d387e0905322cc5b68cb9101a204c40787a7871e1e9a410c7a91972158c592840690171f6408b880a8f53128c5d2413391661ca45b6883500ba20cc1c78133198d1e9e1f48473095904ce419851111662db428483b1197220dc2b18025005204cc310840710760fa425644d989b222ca3d1c029198d13660488d51198d135e07f8130880b017445985090a22129426c87a909ae00dc68b84048f43234c45c83ef104d135e45984d70e531ca466344d780ba22cc2848511094a2db4202c3b3080a135c343cca3118a0e3c45d44d7916632e425284050ac6101c26b85bb095a11c425188b3094e2bfc18844ad916632e43cf88b1095916ee2dd8828895b1e9c15884ac8b7716ec1f483eb104116ee45b83ef1049135e0788bda895b128c25287a10f461e9c28d85750b761adc34384ad09aa135c5a587548f53136402e88b30a1214442b184a510ae1ea41d98851080a0e444278cb910a61e1420383e909321e7a3d5c0ad194d1ea65b6885489b322cc42d8cc7004a00a431088d6877f128c25287ab0f5213641df4cbf814e331c01480c099470e441c988b4991b07741624c7f86ea111a3d9c4a3094a1eca62ec5010ab22cb42e34c2586ea34f23ffc7ff00a5131625284a70989308e0c781f50d252dee0fc8b7a98070244563424f8aca15640e5824f18452f760e8821695b700d456d4b9180ee020c3f84b8f89ae1d525c5c0270261153e045854e96e712a4253803d014e0052467c8831a8d22c625184a70ab22e2c189461f9162213a19fc61f06820cfc460461f8c3e233a5b6c4a3094e32fa458c845097e2162432c8b10956219259cc19b1a892cb61218cbc963f237c45984ab10e121364268858910b221444543e186aa0f82543cc4d13b9219e5438801823a044c40043e1833a0f82431c8670f9e0d9c4314b199996205a573c15d0482077a554c0fd012d2a460f48844951f064c0ba4a879672200a537c18f0d25298e2ac85aa90ef2174255887693bb159425284a904ce2cbc612484d909a210a1c4c3550711259e45a88b106ce1f6240fc7c910460d9c40f4885900e0f7c44241bf90e222440df87e4913b21c444e8235102d220e25184a50d2f009434b451f894a129c28f47a58122153a3bec8831945072e25184a9039606540ae4745913a0b9442d473b891604d2394c51109461404253834b070a0c4a38fc0ad19b11aa61aa84e48d2f008c272468d99da0d441ea468b85a619b233cc41f17c119b623085e08cbf0d4458f46598ada300a312ca27153611e454b45eb8bd629ea149cd87052517ae1708a268bb313fc69a45d18fca205c08e885a8b730b14217459f950e15a22cec319151d166e1e283ae8b1f2a64548838f12cd163649389eb022e268a2c3c58d0d2d160e29c8dd08ad715fc55845558aee300a22dc73708b61caa29ec2e705c2298229ac44f0eb905b6596816c826f08a40b98be717ba04dc58c44e794c626541ef8a6e846f15f411b44db86b6197a262c345065105b62ca816c883b16442ec43f38a7e2fea1f0c4a50946139a18ec57705d50c1e2f786c50cee2c4c27b4245833205720b6c5350989039615b8afb044a1df443e8b6c814315ac6ed816d0b0609142c784151ade146c5cf85550d6e1ad435786870c9e199432d8b01060e0f841f1859f0b36361418180a101ca135c18e844b0e821d3c63f872a863b0fc41f9831d076a032a18bc6830dd5091618b816d048a0b5c37343179ade0c5c6ed851b02da0914169853d034e1c3218bc3170e8205b4561872a848b376c20e816d062e1d042f08461089235a42b582450f4910760b683170e82178423085870e750c1e18384db09590c5e0b685831bb6161c2ce8449089a0c5c62e8c850e5e1074394431782da1674224844d0b0e) (ReplayFast.packedGroup 6 0x17de0508ab68bcf028435344cb8f36017225ac4b509962d4a25ac0a1096917960e68d2c8aa7036c04f83ef0002185a14ec29d05420abc366451789fe14141d844d98ab6102a262c1f11b990eae07d8c4a874b0eac1d2851884a3028412840f38d361d0c2098738816303cc0588c3486370e2c2268daa8003181c323806100020c6a026c367009912b603a85e884d709ac5e2826681a303ec06843f184ee02841148b6904a20adc56a43bf932e047449043a98752284416e8a0487530ba452d439b81c203321ccc63b162617bc35d8b030875050629781d903be05040af4387805a2c740ce85a8868b026c3288b1d0b510d0e1338b2f04d10cfe2bb8b6b08750ca628b8382863f171429782be862708a41364009801225544ab838d12a50c3e0508c7a859f0a8c11082ce85e715fc2e3427f97ce08a457e8173163508be23e85dc83f3328421c41b19302243c4e4416b94262e844c041698a6207720b3c31907e105961658af8800f12ac003822e8273023c09c414d83260d2426584e482770d0c1874139868a0e6c1e840d19812028467740698b6216d4160405f838e2e72004c00915020e3c53f400987260e4453e400390560024001827f026a0022001c009000601a402f8073158d01a602e83010a2214041bf8cf7118601ec3fc405f93ba00240018073003200d46218283184e01a422185090a22140425284a7091612040d883ad1aa20ca200cccaf0fe201ec4444009800601b42b18565094612a409d80d100da04ec41680a3027201b4416800300e6128c254801b0fde01e401988471816032c4218019001213141a2816b01dd006625484a31816017418080cb109a20b45378be7020a1c22004c05d00da213c17988590032211430f813d0012179c313862319c6017c0b3413b80da000c0a6813b10a10536036807300f6021c3f7884716f612b209dcd2b10a904e603680030016078c42a40d190a201ec04387ef108e00d400d8c43181602dc0de80d100da210c6118845027a00640398233067e0532068ccbd13b9006e25484a71765000e3f280d102ca000c03f806d108e01cc09d807f002f017418088848007277406887e500ea01b40398003184604e43f7400393ba07e4065816501de1314068806d002e006c00c807300ba0c4c09c8853108a187c42782f307da0c7c688864d000605a2189c9dd01a201b40398139103103be2b180ef081507e606887e500fe0204036807310a2222409c89dc82cb03440398b0f00da216a068c7e500da03440b2848f091221520b2c081119103463f280810ac60594205840908be034446441658fca01b40fc8165070e0e641898819091a209a1ccc853091a232a1c3c05d060214442808387091a216a189c07f00ea01b402e84a3094a09fc3f78847109e032c61183ed0c3e1e5418487b084ff123446b41658fca0204036805d06021444280838310a2208c46088c3090205920fcc7e500ea020402e83010a22140425284a7098a0cb41c188230fea23041d48165918a0fac02e84a30e6a0c2438b40ef868a0e62036c01b00ba01f403b831300da21cc3e280cb18461f8c3e881650fb20bcc25f80ef0f9209fc3e580a303f20efc18f83b5876a335a1dfc1650fb20f9c1f783ed0fc21f74241835118e907e6036807d01de1f2400d887300ee1f141898c230fa2032c3f181650fb212fc02e82f300e61f1c0fc83ed0fba0d440b5427f80ba05943ec82f316e62d8c3e387e107de07e668a8b2a81df01f403680770f8a1c7c036807d062601dc3e28c230fa221cc06587e302ca1f6425f805d0ac6144c2b284a3094a1f2c1df80ef0aa61f5414a870b04fe1f5c0fc8cf516b6101c32f819509b1154e036807d062601dc3e28c230fa221cc06587e302ca1f6425f805d094612940e584d98f9e12ac3a443bf80fa01b41cfc7cb02221f1a036c313010a01cc036878715b600d44508c1305b622b219fc5fd0c3501b603b806d0ff905ae58e89dc82cb0e6c068406d806a0c4c0368b0a81a312942538d2280db0c4c06588df09520c4c2518c0b019600d4036838b073e0e6c0b28c23003201cc02e83010a120cfc60985e50eb201a40f280d110ee219467184bf02d503461cd839f006a2b942b184a308ae113c39a873f080e03441e2865f04262fca19fc1e3104d05961898c2300ba128c252887b10da22ec46d84ab097e1d22065c353077d01b6189803515ca12a42518c0b013a078c03640c985e60c6a036c3131846005c00c807310d621e409e80c900da07940b280ca8193032400b801b00ba0e2c1cf839b0f4222e406682f30c1e191c18d4313810602145c887a7111200d40f1888c80bb22cc65c88b30946129c686805c849f1f6c08e880c80bb22cc46b84a3094e1f0c02e417f894612a43c88c0b0bed017602e833f0626093c0c2817f02ee062426c87b703961e2c40244d98a26128c28084a910be2b9c3da433f862605fc45988d700ba128c25387c301f230dc3d18247030a1f3c089882e862705fc45988d716da0cfc02e84d911820c4c07c8c37106e154c62688248627136445988d70946129c407831306f620843ee44d989b222cc25184a70c560c4c45988d716da017423c837b023a1f6a315c05d09b211e40bf88b311ae2db425184a70c561f0c07c882902261f6a26cc8b30946129c26c88b311ae2db402e880b11ae)) (q (ReplayFast.packedGroup 6 0x824266826a87530ea44268a4490ef144428483b290a716d45de42e183d2244a0ffc85300a506ee0ff81ba82bb075455f802302b90b7616e8a3d14b20b845014875984e303467b8c4306b62efa28bc4a7094a14442848dd886ff27bc4d38111144905161ad851706fd00360068145157921ce513892d022627c2437cdc30b950e4e1c98a888d430d5435047cf80f6021c4a7407f80fe020452643bf877e282a3c9c97b0f261f3c4bc431f863e0b02436c357067d219e13f810a90cb048408f88f687270e4c4af46bf93e226a408b892c897b12f435f48618d0605d216fca5d05be289a42fc10108591f5603b807d11d50e162ac8ca50b510e0608e891a86bb0e042968b81070a0d74188404f809e1f5442948598222047c4f148538a62072428c484f86b634c2426ca0105be28fa424ca910fdd211663780350fa9210e08b811912411f3e08e8904895b1f3c2564761853e0aa41568760907b15fc5e845c98bb61462172c57f0b91083e1078b4d14020b9451f480d944e29d408a89f0870f024c1c347a38d0609aa100c05503ae00e2035c1d11ab50106037806b0a8e0804020408d811a0e1a0d8c7a303611e263c4880c906f287c4d1811113d520d611e8a00906726a4513811113e108f64c7811113b5050e11e8142902b34bc084836110290ca62838328905f32e4415435f84123274194404786be011a415c5010a220dfa400c28905851f562b285630fa91e9e5af8cb28f47240c4ba811311e91a0634087a30f4e23f44b646f5853e0ac43884235846a1bd21cfc8670f9a20041cf478f8f1e0ec2414c5010a260782412c1c703a61462335c66b00a920661a3832a85bb206416e82e9141d206652182df13fd1a4e2938cb484af095c2b485130d251f6e3ed881890430d841d647db81061f6a40cc7db010e01fc4864815807a0eca407c34715e11a4e10486928fab02dc57247cf81061f52256c7d5010e1f3a031c4ad1652018a0c7c18f0059175e4d883671365114e22985d69017020403a8960900b14242ef47fd912622442b447f18bbe11a23f1c94f19ca292a3edc7db00fa021448b47db920e02044fd47d98fb21f6c040807b11c11f6e4868075128d1f6603e808500ee23a23ebc08900591f5660c894512991f460ca819b04a1083e1078b4d05ce30123e5c0e30f9501060da8041040d1f3e03c894686e70dcc67347cb81ce036c4d647c981ba03ac4b547c783ce07ac49944b98b0212e21c7c5b308d107362808511070503261c78ce518da032202bc1cd00ad1f163e28a3b030228c23e2c183030e28b23e1ca3702f628fa3d8c04b0da91a063d181210d011e9e08c811b11dd1e8e48489708f27044c08888f68aa70e4c2a9473f8e7e27ca37ac12f0de91b5e4728935022e24fa2c7c333071a154a12ac6d70ad1085609a8d27158615fc2d887b10902123424585dd0bc22e5c2d584ff0a122b1c69d85c7004a01cc048808b04aa09745d38b410ad22d4c5cc858f0f261f0c3d187a707be08523e1c7c31505163e004858f0f872a541ef89a28f6304d42bf85c50b9213fc29785df0bba12142d5827705a60afa3d3c95913d226744df80e708651e8e49483671509163e2c78391071a25723cdc183030e28ba1a5c34b07ad1e5620f8b368f2315f45f2478b95da2b42295c2bb15bd148e07e809919f506a60d484a30a56146226bc43915c2148a25bc0a717ed0f46051833d0d3616421d8c5110a120ec2021c03d008608221dac34909ad0d3e1f683b51a7107de04d835307a1071609f81f7069e12dc56a81c515da33aa057c0af19151e1e4b989c5023a24020a5c0bd029626123b8ca0d133204444f24749820a07e23a3c11113551cfe4f5847713991cf6082870c8e270414389473388f227aa38fc117022625f2383c1050e0d1b360b887330e8d1ac649589ef022e269a353c35b0a820ec2342c8f71a7a268a333c9ab022228a2317c57f0b920f265ac844086430c8c1908b78878f0f241e3802c8baf2a7454c45d587da16422c9c3eb0b2105c6227817088a711dc23a8a9488a332c422984510e4507f608281fc853715f445f4281814209dc2d4427f85a61782120c22105360a02106c22304ee09420d9c54303660b440b98be704fe324c01e820c842b23dc1b389a2839f06640cf825080cf019c10a81ce82b709040ad4155835605522c8c0e10836199c1cd453384221dc227ec4a30b0215a20fec1fd089e2e4a20ec1a306ae0704292862f09f908de2c8874e824b08dc05e812480cb0e4403241fd889e1b142ea844f0d8a07f42eb440789be16042d441fd889e1b140fe874f0a72164c29d86e70e6e2bf439541fd8a66107209dc13b03fa365c20344eb9aea35aa1b1c35719122d720c6c18d1ac50a161508399050905c6225873c811f150457b8323179a05c40c9865f0ac22d441b18b9b076e0d4c047802d16aa317c4cf852909d5197e5e68af7032605c4191854119fa101c6dc80d501ea0d8432f83b68ca3016402d800b179d19361a583d08c77077c0d781ad020d18ae14482c08bfb33742e3457b86a22c521b4c57b06d1061605085fc800f061400346298aee18a2313c5b50d091886078862081930cc4064427f85a209fa311c43f160d186e1168d8e8aaf0284358424d81420932129c0a104a508ee2ab85590ab608ea30bc0f901f616ba2fec2231959) (q (ReplayFast.packedGroup 6 0x2ad4456438f83a6024c1c78d5d17562092470c39d09d50b3e3ac86e70df20b3c38648db83720a5a000ca191306252c4d78b850002286a466c5c10b86043c220414195720502006c00d02e922ce16088b28eef09c43bb48c5883e2f1a45fc57f05e602e42d548bd99b6219245dc8bb1902273245dc1150242241245bca0513be044c48e48b38a661c7a44ecb4514091ca6695886486170c2c44e872890b3216408c89cc90cb0efc43289110246260a458c11512f122b64d78b2b1305226e4d489f1023229d206fc0df16cd21264248846912f11e455789ec81932734064894a910327b4089892880bf16c4141809300be35723e5c0c7018a0084687455b8812156c2b38bba88670e4421947c98b6a3662087c1cd10a6043a320c7c90c811e060e481d70a31156e2ad84088ec7247c3b189e0882f105c06346698a5e14b4610439387260e341c8895a8c831f2c32080e112d10d7e634835e89bf0cd419c8a7c88370cf41de86690835023e252808e8973137c25c476585621d921e8c8951095003609f800c835711e41e8416f83562d42023c16f008e2d42299c2a90a651de606380c5181231ca20dc33d08351dde3bc87808ed30864511476794e20fb44dd405f8126017c6334763822e2652363c99313be045c48e45959312245408b89d08a6f03dc50e4533853e0ac43bb41678b2a059a26ec11713d912ae25584dc8a4b11042e544a1893a1afa1f4c3e907de26e21c2c0c7197a0e1405440c380b2030c02d42ef8a661d9a151c2110ed1087e27c86c70be2087c177875504e21d8a0d1c5250942068c29b82a286c7040c1b14821878e2082426c2b117d918c66c1820c8383070455242ef859a0bba2f9c0bd1b69070656e81c089e317bc1acc6c50b050a8e2f981c0824b19dc58986190ce218c41518124863f15fc18f4307820a0d6422c8306887b282c490811313c50e664968a75024626a20b1c163188d0c1e14f830708790a96152810505960e642788ae109f5204e158854a901f0a7c6bd47d594d2299c1f589b68f8f2f0c0688b688f67353c136478794e626f41f58a76863f0c7c172477f81f6203a3a4c7b310a91cce404884a8e3f265c505811113c51c265a38a008857002c02a8872883b10742154125844204945f5470190ae204c08e87e0844f1e1c38f890b022223ca0a9c2c10586089c0a9825085bb0a2416e444d889a29d233fc9d91232045c4c642018cfe080402d467f86fa00e2320c7c90f9625fa2d6c17d030e28d203ac7d500ea252a0e6c05d0602073220bc02900420f520cecd45167206742d64413882e104c3bf445388a61902239c7331399114e22984728c83114c51141b5939a11d44f94047836a011a239ca2908e6287a29ec53d14820b6c522463d8b5e16ac2c08c7c8a0f009c5ed44eb812a34f45ce8c408967289c090892c889b289c08f89a882af12cc0ab8aee835315240d443e3812a30c21c4c0251b890cee3b787588663028461d43138a0e081a170c70906121c0213dc2cb0e1900b613d802c85af156c2d342c9944e2a6c23a8a9e8537310c02c8d3d00760eca13cc9ab125e0474514410f8a0631a4087423993e624bc08b89aa843f0b3432084f883cf087c11c81e703d6238a11cc2e111cd087e10f81170472079c0f5893c847325040f489ce843f1f1c4c381e9126d07fe11481ff04cd04060808b0883ff04043bd8695159e0c4a0fec0fb1b4d07ee02e833b066222f20a1c13503fd02e63a08b110e82050c0fd80b9191e0ae42da80d1113507ee05c8c8f025e2f2a0f9c10509d5050e0fe81fb190e10440a182bd0535050e2bf85b30172108c10b82bf0a8e2d7c2ef83f907ea07cc11c88ff033a0e245c08143088107ee0fe85b30172034464782c303a2110c0fd41fd83fa1d6205cc741112e02e410f82b9190e104414d421f8172225c208821f0cfe1d5a10fcb87031b113439540b9912e02e42d9857f190e063422483f5043e1c3414c82790a8e177c163874884f309e416486e684f31cac3738d910c7a36f20c6c215190e2d7c386872b089a3644440867704ee2c4c13c86e68173225c14c88ad109a1d5c05c82d718ed02e614c8bc90d5e1ad4580864f0aee21342088d9107c61cac05c822304ee08341348465011e0632456c75717921abc58086350e1a09e437388a196be11946c8872a84f32ab437c402d84f200b22a5c54b0b7a1abc5808688912f1d6444b85b101a204d40fe82b90e82226e0978899130507f63a0870d059607f244cc0bd0df1225e2218571826a15c43a0476f85960b343b7429b8df20a6c3954747980224b21ddc71b07761caa25ec251058907ee08581b08287170c2e085b1042e050c5798547057e177c11c81ef03f623fc1b684bc828706540a14667837625ec3a389f289a7199c4f942df85be29ea0fdc1fb03e6134a0f7c1ef03f61462448c9d5122e045c4c5488f8b82110a281c5030a2a0e0a353c3230d4d032650a80c91435175e2eb88f8911b06ec51448858b8221aa000cb2b0002183a1c0c381131d0c6e0568bf683770c6c6d5844f0e61019603d8064826f0b4409b403f807e06ea3c7c78f10ed1f2607187c882b7065c0ad434586a20d12440ca5f14a521ee08987de90f30a0c610486b90a6042a11ac135106507fe44c8855102208d44354039807207fa426c3f7061d133615e8c428413) (ReplayFast.packedGroup 6 0x32f2187c6f5114620742ea889e84d7144c4418abc837f042c0fe82bd0ab2235c23e85a7037e09ac16fc88305210af63998809105a046440142919a4e0a0c02d428f830205ec42e426b91ae11f411fcbc3058108d625184a50ab2169c24d85ab06a62dd20dfc1fd0216010423e81be843f22541e887cd023620b20dfc39f0ab216ac1238501165a0bcc0df83d08083010442a421d859e08062ac8cf110fa16aa0fec485028b2d2c2ac81450b5506fe414829c828b03f4441813081932c7c0df86d0807304d401c40758fa2087201cc3a70071014658f874a808f216c40b8111023a20fc6e787e4808321ec41c403f925213744d24039826a014401c85b1164100e600680470072133401f81fd00a2028410f852d0f2608fc6c9805f01e61194677802109c6010201cc00d008e00fc050821f16ca14b403a836f019200e4200830e8073119c2a28039004233e2064c21f001a011c5b2807506de0dec028803f0a5a07f405081450192090c11f824b19de2b246d08029004e00845c482010bb61e8a064c741001a028406441458e8208640798dd280eb00340fe80a10f26090c11f824b189a364c45b805f0e8203cc1f38ac9025e286c4e68911135e27e419a8075014630fc307839a808f00fc0fe805117a60b0a01fc1fd00a200340508145057211a410f852d08d608d4121823f189a2b2402383a5007e09a2023cb6504d20cc456c82d9109e30940234235801a11a411a8401066108d60a2800d043e01440fe846916ca02843a080c98446032210fc44103fa014411a40c995920f9c3c98c43184a0dec41b821f010a03220a2c44300a207f44198873028a08d611a883283fb00340fe82b9021507f622181fc84170eec3a041fd80a2200400681fd04860b7a0fec1fd001a042c15c844283fb003405081fd00a2003405082c3044a36745498d4d0e82082c31241fd8b8a19a46ce4145988611ac47087410c4a07f43bf8144846b1944439421f906e2b241fa88ee84170fd410541d7867a137a02fc8811445014609a8051001a017c0e882b703ae090c6d241d7821620ca02fc051026a017a028c0510019017e00682b7021621ca028c2bd088500ee02e830118423534415400d801a04d41d3400d807600341c7823500be003469f803b83ae017c02882bb071e1f2c028805f026a0aec006838f0b6a31bc13585c30b82309441b803b06de11a4235838b0c4e085c256874107ce16d41148ab107ea100444b882480770e3c02f8051057609ac6128135001a20dc2e1829900d6016c02c88350ef600ec44e87770c4e1dac3a087550dce04bc2c5821e84d704d40068832846316b43e141d7801a2f4c02f40518886014400681351019014602f800d17a60034162805f00a204d4235883315ea0e746ac81fd11cd01461c7800d058a074409a883311ca305c6d2400d871e017c0eb83950752003433482910a4a0dbc147400d80be0e3c0eb839507522fdc05682311a5e34ac33481350b6a31bc23584690a4a171c353836f0c4e00346968a930ef6083a006c05115a209ac5bb8bad0686003413443a997ee02d44424395871e075c02f8859026a0a246e782bb15261dec1d4428f8b6a0a3c2e441d78886075a135c46b117611a20ebc859026a1edc473805f05121f2433e838f058a196402881d7051a00dc2da8c41072a313c2a383d50d2a136413547c98f6e04d4473838f00be0b140eb839508d51ede02f828907f607fa32cc38f18621dec6e7805f051204d41d444d9815a04221c7c38f09b204d43f2885b022620fa153c76b0eaa1b4c37c82a70dcd136609a838f087a017c1c78417026a21cc26c85c10cb1136602f838f17ce2f4c26c46598b6a02a226cc7550eae1d6437384058b1619621c7c135071e0e9e25184a509c2237c42d812f0809048e3db87cd1096048c401438f871e04d445e438f871e34bc02f828b051213642e083a708d6119c33e8ac115e610043d9c7b304cd0e9e02f84d9071e17042e1828b051a04d42da83a5072a1f64418835b19b61f242a283a708d20fd43a088b10802214a458c12f000120c6220838e872b0e541ce87c889b3110c1c744b3896629d21c7c13503910b3e65d88548393336c6ce405f80be072415f810b046b04d43e5871e8393017c15f88f280bf042c09a81c900be0a0c2998831109604bc383405f916223a429782350bda072409a85cb17a2355c60488ed018e00a4167838f08ce1364193853f00be083a239c47313d90e3e09a81c911d222c411a8bd111da0b3c1c7820e859f23a429781c90a4a16c42358c53059d23ce09a810b087923a608581c9026a110c40648b18216072409a843c846b072408581350e3d0726160828300d208d42e080a9046a0b041418069021604d445881d1039221d44798c6711f2151c2ed8741106a23a4097894b03d61b9a47cc13508d6314c16c88f5867623a2479c441046923be44b800196fa00023bbc7770ea922c60858417826a1e4a11ac2c1050601a40858135046a3024063802910e607244738c57073a105a11ac10b0469216609a8cdb08991c7e38f88591162260a474ca11133604444f343cf86ea0f3a167c7550eb2162c16748e78c4a1d02472c023004e334a471c1050e1d0e3e2a28465071d22ee1d384d8915b24c4515811313e910f645d843c8f631ec438e4805900a2b02412c9cd1296))))) (q (q (q (ReplayFast.packedGroup 6 0x16661879c8007005c002809501820274060809500320014001804119e20132060c005012a03ec00c8351000602e421640958032025409182bd1a56229442a811f10210256002800300320d4405c80c110be0b3c04a85650e922d5c1288142818303040778701000a000c05c85090bba1b32077c0c1073e2e9c0028003017214243f840c18006010400c409d99e2087a046c0fb012607443ff4019811a006414080c0811b001400185630a261294253808d013a02e4211842502460af43d5840f064e1e3c606808918861f5c1098cf3032e1df204ec08d000a000c28485dd01de1d62046c0050006140404680b905e6110c226408d8006142404e8123011a0e7a04ec559003216a40028003013a0014001810b08ce11a45798c0d0f1d027615e867b01f21e3c62c809c81f31424289855f181a211412f825d0409027633d85090a261294254846d184e218410387410dce04bc4244019800a000c2d28355003203ec21680050006140445f80b90402110c0264019800a142404e85dd0eb2000c00c81230e0202e428b845081df145c22888dc813b027400280fb06aa1694001856509461294060842d017209340cc86a881833024002409d800a000c284801902460e7c05c808d974e1fc200cc0050b4a000c2808019117e0234221882e811b00140018cf70f1e220c618820b0f11006600280030946129462c86a8800b005c2ac85ab000a006413b8acc8033298c0028019165a087a026c7a910a9006600280f90ab2169c046804d0031023604a8cfa809b14042ac82830f96090c2e34019998215642d3819f000a091c07c85970a2615946268b2d01820a54005809d04d6024c1da8ad7065e0c3a002c005002f000c09a400580ba001446583df1021001600c8005002e1c0428485590bba169c2d58b27033e013407788831661013600186cc8033005c001805d0602144428083830881005e00b80050006158c25284a700821eac20480191a162d2a00cc5630f5610243c2805d0602142428884a30f7e0eb42dd8c270f5e1e7c1818ca70d0e02743fa87fb0fe61fac1a787f6802f00140018559073e1d2402084430f0a0a0c62185a710ee00b428f86870e49001600c8005059e1d2402e8301006e144433585591106169a002c4a3094a156400b8004808331fc1418c24805b1fb43f781110fd10016001805d0602158c28085590b4e001422182830b8e23344418a92800b15642d385ab000a00b400185630aca010428f846b0816097440240418ab2169c2d58005005a0e7c1418c4309460c841d8402d873e0a0c6218003094a129c68583b108cd00160018447057a0e7c1c7823e800701742848471000a000c026802d083e10a467880c100160104245848f0bba145c3ac8c290fbe234c461883908b21fe419b83670c0501062ac8005009a00b467884270852107c00185090082087c0898489045e2cb43ac8cab011a115c087411390ae20ec08987e0821f129c2528877065a0474391404d91ae000c0028509005a107c2458489045e145c3ac845b0e0100ee02e83010a2214041c18444805b05140268019894612942ac80178b4e16ac5938b74800701741808511002e10a400180c10016043c00c8091091e19aa00cc10f002e10a400180c1001615640028c09094a129c20f8dd7084e00644178095068a00b465b401991a63134284851119ee01541db809507261e843914003821e005c00c8749007606f425284a7083e375c3d58003000a109c214859700ba156424b83e306ca0acc0bb8cc50b5207ec46a8191032e21c400386910bea12ac096861e800f18742ff800680331444002810f094a129c00b841f1bae109c214805d06021564048848f105619ac67b800b070e1fe4461881111a622e46a58019066e154c413411d8d0e11643fd410f802e0014284822f0eb2107c244851708b62372026c005093100be0ea815a802f15642d58c03000a126411a809506ea0a44222400583fa0574002847d043a0102002c5590b56001407c8017178602fa00bc5590b560b7c002c5590b4e05740df81fd08e2017418085090ac6140409182cf073e0a2423f85df021e111414188cf0a020b3c1cf855900ba0c040918563021e11142d384a909460a0c12285ab033e165c25287db16ea0cbc3518005162e097c05683e7021200bc42d824f1986005c403811d0fa5005e02e828f0bf2195430087dd009a21a2002c7db0a120e7c2ac805d0602048c2b182890aca157c320826d0816095c2378bf50716027400b87bf049e0174180836f12ce218c1b3881f030200143ee415d837e0174180815d072a11f42418c0919e220ac1a1439582ba08042ac85ab02ba0b7e0df85130aca2cb414a415d82ba11f446b415d8ab2169c16f81fd02ba08d40df8445071f15642d585130aca0a5414b8bc30a1214442af82c504ba013a0aec15d1a4e21e20aec1fd046a15642d585a7037e11140ae838f033e10bc571438f83fa08d4222815d006e15642d385ab199209aa0aec36503fa08d401b81e30f5619042ac85ab0b4e06fc23885970a12158c25184a509520a246e7815d0bbe2dd419786a3194e102c04e846f07160dbc001881b1116221c44483ed08350dbe001836f10d223040c08d5486df000c02e836f08360f7c3c6436f9046175445a434395f619420dfc55911ae11f42d581bf1786) (ReplayFast.packedGroup 6 0x67c2038156839f02841118281044a07bc0cf81cf05b2054c5cb87a68077049c20f803a845f09dc11a403b807608ba11ac2c118121c7a117c6830eb100be60485b7005d0896050819f18ed087e11480a104ee0fc40cf8268843b116c4634213958a2d0200ac0151822029430d42058a822e6c641832317f60f6c1b041c195fa1c62093c0510382081421f871b0e1a04146bc86150ce619dc092862d0c322c4c09382130d3e1a0c36d42138d061b22102c0cb038100ae5758d2f0055070602881c1087e1d64102871b0e1a1d5430a82cb053e162c2f78d770d8a12ba102c43f0e361cf43868615024a2f0c37c41c180a20704102420b8576076a102c43f0e35080615c8c65040107063ac8051040a014415d82b9053210fc37c86d3017a012c09481030382112422b84990e6e0ee43bc868483830704103cbe70dcd081621f8c651572076c100820483b7319429781ad180e076c2fe8023032a0f92100cab9040108163a586f903861b4a100c5f717e103be394871e80bf1f541f4876680a3014423f80ef172e0814103810b088a0dc41ba87550402017c21e88b705820b0c2cc8b7f09c222b2102c05108fe03bc5cb85b3040e042c5e182c1088a0f2c1ba82050d01081e028847f04fe03ba102c385018e160401384e50c2d08063c98b2d087903be077875683fb116439741fb820a1c42001c0030f0107c6001853683df000c3e341cd800613aa0e5c00306610716001856a837f000c0f741b3800621aa0cfc00319f1066e0018d8a8333000c3c5419780060952057c003015d064600181c48163000c058417f800613120bcc0030c4d05de0018c3482cb000c1d540d1800603420b1c0030b3d02a600180a8808b000c022415d8006314a0adc0030aad051600183968287000c0f840b3800602ca09bc003193104b60018c6e8247000c638411d80062fe2089c0031591043e00185188203000c2b440ef8eb2014422283c500eb204c395405d88b20f4c322405180ba01d406587110932041422484390cee2c4c028407580ba032c24c8ac3089203bc08085ef0d7201d2080c6450872041438140ef95862f0c395870d0df235fc082812481970b4c0db822905a61a2c3418bd30cfa2c6c3d9850702e902563418bd517a60b4c114853f1a5e2c6c6a780ca80eb0ac45f6875480bb03bc04a807500ba040424c40fb81f61cbc2f7845906b10406224845f0eb603ec278872e81df025403a805d088a03bc080872f060e1c42080c1010d8219bc31b86f50e22041416584fa82032ee438881650ea503be02e809500ea03bc360866f0f2a03ee344872e81df017404a80ef00e903e60d986ea81df12643ca84490e5e2c345558753059a04dc37540cb951e16ba064c10901830354608409580ba01d404a84990892117c06084ef0d8103063aa85830e5502763578aa10d6e1a3c6c0809c816f028411288da813b2be426182c702c5025602e879500ea2f0c00c808d8a961caa03ac75f00ea017424c845f08921d7439886ab109901d624c844900ba1e5439886ab063901b63aa8c1b0e6d017602e875680d7000c2da8db080bb00ec3ac4051901e0c5a026c5550dd1011e39386cf03861bc2020cbe70dd100ee2c48736805f042c459402d8006098200fc0031561006e2ae85aa80330ac46b24017918a22fa003c3490969000e00188d6800b001c2fa4003802e001400183a6802f04d4002c0050036032c2448019091a007c28085590b8e000c02e84a3094a12a442d88d11152237c036833901d61d1400b87b9048e2cbc15582af0081007e00c801b0006007a00dc00500321234060848d005a006c62e8caa8037006c655402d8182078c0058acb19550066002848900590016001805d0946001400c81cd005e011c1f0803b11bd011e24580c9018100ee46487e509960d9c3cb402f8032001424585d0803300142458019005e33c4026402f800a006401784a30952302c2b2825300060404185402f8032001424580c0803300142458019165a023465540198aca006403581d1087e01d41624019891612a400c802f1955006600184a50946138402e830100a1005e16d88ae800b001421f8019002d007e00f8a8680330a0c6008d490129005e002801918ba005a00cc005003200ec2808559008e171a01dc2830129006621f80170a0215642e3828300b6356c62180210046000c02e85090ac6144c2af84a30ab209f415c801905c2081c3738d790e350016002803a812b000c25184a5002e138404a4005800a1e94016404f81e22aea002c03b000a00b4654804d90b622a408a883e805b01741808b18800b001401d401f8336305a00dc243013900160028b2d002f000c25184a509c2333c3aa4005893214242228005174e177c3ac844901dd00162b280050396074433d84bc800b0d940028499002e11c400184a3094a13843aa8ccf0036097c0bf804d003e19241e188c880370d942248299002e11c428485110ac615942af80b7009e006c25187570da61d2c01687890a36135c314860281df128c252874f0eae1af43a540c190b615642b1856511520b9c3fe4095812a030205cc41f017103265968caa8183144c28081dd00ba0c0425180c8813b144c28087b51919025602e83010a0212a40cb8bb6809b01b44288087108d0106438817910fd006612d8256802f017419b83391181)) (q (ReplayFast.packedGroup 6 0x342031c0330272088c2448a74806b020c03e807700c629044908951078a00d2090cc4d006603ac0a18121006604e453b8a6d09320e341fe8a6a828704841c58033027229dc1118d4b0286004c5368325071a29aa0a1cc4d006603aa090cc4d0066282c09c8a770e8211dc0758a6c80c722ac041807d00ee2904490895119ee1eec1b58377028500ce019812114da04e453b817512a20e440314175932e22ac09681931086278a031c17d14e6265c073812114da0cf40788131012e022c048800512a224840e38a6103d6018c0c3817b02ea295a0e3c00504ba098c51c823103d2018a0c9cc91085e2d82090c121091a29d20c1cda906e20d2a0bec135091629d20bbc5a302ed04e60be8139193602b45928bf7073105f609c8c4d132e278c44d8843012218820a7c2e90009051652b818302fa28ca09ccc4d027104f60c18a5682731c7c18d88648113313438f4057891a0e6201acbf3037a00d404488ab00ae071c0e98a33028a1eec0fb81e503ea29e4326813914722994535813d029e30b4630419191560214041807714da29044a88cf7188614c41b581c7028a050c3dd418b88ee29d46958a6c82fb295c455817d030e062c51c8a4114f2344c0c8417584be28e209fc335067229ac17a8a64800f04fc0c981750ace057c64a8349000e0bf419383db06c206a2123c35118710916093849a8487028c2c9423f891a049a11ecc6502bd08ee5f3842f02060a6419f423582ba16e2102c72106121bfc10287910e2635cc32e4205840a1c841ab86ff035a0c2428e87910cc619843af82bb0a5e12c2102c6ff0e42070c36c41e38a761072069c1310052034c5a0417986b605e20d9cc09093a049a0d7c44f0e8106ae154829f0dd905be165870e826f0b645ec40678a92019a091c361177d04860788b48823f00340978aa6823b107c0e7411988c2177427f841f042a049c6e540dd8646117c02a80dd0819015622f832300a9011e0238714822f03d42bd40ef85722ae2075c0ef0899038e15d829480ab2f3457b81930a822ff432f805507b6108441040dd979a2bdc0c980d3078e0812061c2170ed6001205ac2a30ee5023e298810f035e05ba03fc48103090186097874080ab2bf404740538a4221b2018c13704d9001600280611401001600289db00fe293c67880b50701001603f8a4f01ba04ac01888930206030c08a8709047a302452088f104962cb40b2800b145e28fc012832f069a0d5402a80530306292452a8365037a0012061c07f149e00c4042807d149a246c1a88c5b14a102ae67a85ed07ee072a052c1e318b6002c66f407f814a1044095803114a202ac48d870900fe048452080391686038a055ca51014a104401880b513b608f408a8c4d148226d401c80eb149a06ac1f383ed1496030c05583dc81d7078c62d800b06a62b2c2d740c3912631344da812d129e02940188479067a06ac38383e707da11a42338a4b071615141d1815b0c06000c1b280c2816b29440188bf7096e02d44c7811f1482038e44781b2814b00c452984750e8101fe48d8a0107021c240908ce9148101962d58aa31a490186018813480670294631403194a201944da8031149e122c6268a01106a0c6c1c0403180ca26d42088127091a293419e848114a611c44498031012204b44a787cf07220c6c4ed80330c0601841b286051a06016c0058c63131e300c0738a3f023229040ea879b0bf100c603289b50822049c0788c6b0822049c48d848d00fe12045298a4d08e2253c1c8803114a60e4419e86090c920f02032c0e314a201945268489024d019603280e3024e2942032c06511260342032c0e314020e044c780e3140203ac527811113b6038c528847d14a601941f78a4b068e0f9c5008893023e2904085828d005e045c61081d5056e2ba405e86fc822f0df4575811c80cb038c528847d14a6280423888931656183c30986070c7e047c520812d129e0e44032845d059a2e9c52240eb81c62944208812681c708d452680e313b6028c52884810916294c52783eb0736183c30380eb131e372408b891b1a120dec01a8cff0fc503ae44980e981ee031c050812281c7294464d898f01c6292411a8a4d08e212042458a53149e0fac19e80e9129e1f3c2a98b2b1496183c67f864b06ca3412074ca531936263c5268893011604b46488d21123615241c5807f01d20d946a882f681d30cf41f5809f01b630f41de40e38602326c6e4848b14a1037644980eb01d203740718a4f147e26d44c780a519ea096411d83f7020108d62468a5080131164004422f84b21022004c00912720f7c4b1422588c2088e0938494833f26840cf421f85762b7c1054051890211f4028420d961a13042248b82839f049c249406d82ae1d62017c02f1586049c23e8b97103201b439b872b160a1d3a036cac3007500be017806d0eb1061623e812682b3042c26940d788ae1bca01dc73708aa1caa017c127083e11f401d802f0b6a09fc06880d70b46007c5f1875902ae134a06bc41f085216d406880d708fa09fc3ac85b7041a055e22b873681af16d413b8156805f049c2db810b045e16dc0938445007610a4213841f091211f401781cf0b660b640c28c770c620b0c06b81d502b2004c1888502839f03440e7420d89a628a44d5820d023e29da106cbdb03df18ac5f7415784520284140821f041a) (ReplayFast.packedGroup 6 0x97c5a0869702461a4a023c57f0116354c12e825b05b2011c2e382bf00ce084a023c4ff0625005611c80ab07ce04d439d84710b6a2f9c11480150afe349c5ef86790372065c14b825d1afa1b5c4488a47008e25bc4eb83df13a5011e1c88c150c0618142eb860d0146033a00ac0ab026a08a42da82390e76165c2388d530526111412e825b0ab61024162828705ae0f6454581690a62135402380150292327c0aa858d007e0cf40748391017503a649d8243128502ae036823880d30b04074403380fa002409880990116354c01a83a104fa02ac01987790b6216d428585150b6601a429983b3043a229a055c1350d6203040558c330d62124420f806c818308541728dcb0922176405c821c80fb00246a980350742031c03e40ab858214cc3b1407d826a01fc35f4009826a00d413e81310132354c1d08b230182042c5758d2f0156002403f863900fe19d4186831106ba31542c082c501660662004c03504fa030405581310132354c1d0809700122bac09a810b05160a3433a8d53008f12441868311087e0de42c084fd058a077417c85a6801334bc0608135006a09f40858289051a2c8c04b81310132022c6a983a101d61cec004843f06be31a416281990a6205a403e84b902bd002614485e11a5e0a3433a84450afe082c0e286930b86169c17f810f0d2e150426387590012011a075c491015702e42d180aa8183030408540e98a660072060c097006a09f46a983a10262022c04c8103026a10bc060801d0eca0bcc55c8d2705ca13fc282807f07662ebc21d86730dce1b4c395849f0e9503060ec8c790181037e3b2801c81b70ca45758310819b1d8400e40c1806a08f205dc7ad079a1c9a055c10b17c6007a053c2050f3102966008d53058a1d943b184e715d60c3204fc4570e2d026e0058011018101e62cb8768804300844398021012614ac04d4023837e085a010c52d0b9614ac0498b810b620a241468079025a373c5498d4d004a008c010877b0712036c24b843107f20fec57583111ab2082203cc09303910126024852f0b96029c0ea81d10b62024c09680a5013e372c0de8365170202ac4c0894913fa27dc05d80bd00f206040668a13188a365c06dc49b01410336184830502a102ae05380a506ca2e046a981330629029e024852f0b960aec08586bf014b0d94049849d0149027e1b280930256027c052ccdb018e0314010842a81431d0400682c8813f012429785cb0576042c095883280930d9404980490256027c024812b1b3a012409588730126336a04fcc2101371f2c419404981360124513809f0126128204fca270136012c0498b231b5a1b2a04dc3650e8e289a049cdbb05721c346dd82b91b45023e15084f681131a7c0a040858ade161a041c561011d0206244823e80fb08b400880ad0f6501de10e823880c7018c46c812c80c71afc2a7887280af02e42d5403580462e2a019c1f11acd007600e803300fa282a019c01d0066254403d8a6d00e600d40318a75091a060a019c8ab025a0074490808114da018c02b8134803b00d400e803318a22d3a019c06301d6314400ec0770112021400e80830cae00d45398033137a018c4cb809f1b5229d42c8869b024e01fc2468a7714da026c0498950813700d45398063132e00cc4de85531a0a34a453540938c6629e455481890009022600e803514e600cc4de8063132e027c06d85e90c160e6a042c01d006626f40318997013e295c06f803500c605146d4401d806a29cc01989bd00c6265c04f80db003a0cf419c8341027e29b45328a7901d6148c52b80cd0c22178c0428b3b083209d2042cce706e60dc41cc4083806626f40318c1d132d01de01a8a73006626f41f68a6b07ce018c6d4841500ee020c3a14077806a00cc3c3807f14e900d601a808914d500d603b817d00c6113403f8a7701d629b41df8085003a282c01a8471006626f44cb809f01b60e341f7858f019a25443078cf70c963462044c06302fa1c7c1df8085068e02242f28093163a04f45194089810a05f450580050a7a083c0bd825b1471021603b817d141600d42388033137a018c4cb80db010a2544075844d14da01fc0448a7707222cca044c333066e29ac53282f502fa018c1df8249089902160be8063115604b41df4077826a01dc4f18a0b00c60efc226808514ee062c3a04085810a110c050857f001901de50580630222265a031c063115603a2031c063141601dc0538cdb10fa295c0448185096600dc08385e70bca053a044c07719b6028453a80858792110a03bc077087a29d4093808518fe309434f80a4810b29d40938b4f0e8101de0318a0b14ea11f40304063941622ac53b806308e211dc23a8a6d14e60d440b2406380ee088c3a0403380c633d40448085006604e407584990e8102160318033141604e453b847708ea29b453a8a7301ea091a01ac085006a29b2044c06300663384044408389921a645518c2b192e133a031c13914ee00cc505806314e611d4041407d80fa0644490406391560fdc03180f50066282c09c8a77010611dc5368351086a05dc52b80ab07fa29ac0e581210b4229e41748a41022e026c0c784d1032a28e459d84bf0ded048607a803314160d140a740838e82018e0418997027200cc031849907ee0ff409088ab10ca04b40e583af017a1bc2041c063027200cc24c80779156))) (q (q (ReplayFast.packedGroup 6 0x4d465e8b77017a1a6c4bf40078012001c00a8d27042a2b0c08c8baf003601fc0938b97082210dc33886650e9e1cdc0b3872a803701a400ac01500360024010869f04021cf403f8bb48043005400d86f9000e01fc0048233017a06cc010810317a61cf2010c86712ed006e024871a802b10fc00a8dd5087e36fc0104015887e36fc00a4009800e11240048d271b7e2b7c21f80470bc22e9c37c80bd12ea0056010873c80130024003870d0e3635e434186e6801f0afc0664009889209fc003c055000e1d6400a800900aa007415682a9001e076c365400f80120154025400980aa00fc38d82bb000e015402481b30051001e693857f00aa003c2d880a90012029c02a8d270dde02f44d4807f010226ac003809e8013015400785b10afe02a4693804900fe02040048007048a365c3ac801b01ae115c66687348037349c02a800f0b6215fc054804900fe00240408007048a10443ac801b0082087c0ac40418d661b4200dc01b01ae115c020401b837a09e461084d280130024245801a800f001c08e40558eb2024c02a810b00fe36fc007870d053e0b2c0868737020a0b2c14f830713ce0b6409d89e91ae21b0457c805903821c5202cc3090e95012e0d5801c804301c4010401b81fa16aa007c75900ee006c2938ba90d3e2e04040807f087e16142d8807d02161cf402589f300b630040cd805900da00942a1800f023a12ea025c10b0e7a2414025871a80fb2ae400d869f042e01dc2938ba905322e0421f876f000a0bbc10881a50db901de00d869f0da5001e00388c48037006c5c0843f007f1cf438d870d007e1be200dcab905762e043ac81b3087e006c014c6f90e3602f43aa86d304e2012c4c988f70ef6016a00dcab905762e0421f85850a4e006c01481570da61c6c0f1820680e70b2c3764071801203fc24e8d5300ce087c5c086390622003c5758d010d7d01ae03380698092349c38d406780ce173444c406780ce1d0409785cd001a04d44c080c51812288404d80f280cf17342bf85b5070a018409a8980805b09740cf8b3f005901960fe875e80bf03cc503405d80e2018a02ac21f0401009e14e8026809b1cf41424047981206cc24e84948083070c39a4035984a114a013c2c3003900666268832802b009c37c801509e61c3200ac027002a006431183010df214b42c581790dce13e4361864f0f2100660138015087e162c02e8d9f0de10056013801501f601d400ac027002a1d5c1528589080a1c1403586e2802b00643ab8bb906b60f1401382a517da101435b86af0d1e2a8400a86ed0dee1b6c2a48179041a14a43c140158d7617c435a865b08be0f142c585730822073c09580091ace0bb407882c70029009e37d8033004e1d6c2bc82a505d6204c2c4870f0d5e1cb439c85b5154200d45dc823709f208d437440358066009c3ad871d0b121ce4409872d054a1c3c6e3810317ce037411b804c804f1bec1548033006a10fc38e857d017a0d5c023820b0daa1ec40948103004e049c20885f308ae15440208738804f00246008026808301543a881a3008100d637d82a9006602f402f80350216238c387816f12ea088408681f91812127439c8d890aa100d6019821f00be00cc03286d50df62e04010874d006a05840a54065893a008202fc0490e39011e471870f007f04946af4033835e047c3a040318c5e0032015c229021500a6462841f170202040778245000f03f4003402781e223ec07f8929026a24b403f892f026a24b4246892701460fac1cd860f0c8e00c44968005004e03dc06c88f707be00a43f3892306f200ac1b6817f11d500c6018803301fe24a2019c087125a03c407e80d9067a04d403f88fb123a24bc051818707d62d9a018c927125a123409a402b80f610ca014c02911ee0f7c4918cff061a24941788d3880372e9c085854d0055005660782668013002400380c70eaa1be405e8271132500260988d53006a0e8409a80070012085406380150e7612142f086bf0c560e6200ac1350b5616bc2c0801500fe118435f8095021500565cb8696801304c404c808b1aa600d41d08135000e025c00485b10afe349c46281f10b5602bc39d848505ca0c7c0248bef05a22f7c1778289018219fa004c0c70262354c01a83a1000e025c0048015088a04d40038d53006a0e84004801b083e33841cc81ef0215006e00380970036002433a8b4309fa00d4697815f0262354c1d08015026a1f1431e80990b5e040c2cb807308e2029454d81d90c56099c1328bdb029a0f9c0eb85fb01da039c4c840158132005433a85810a5202cc018873b0b5500c66978d42802b026401a8d5301b634bc0af8169058a037a004c5970262026404580731aa600d41d0813508e2001c04b86bf00fe1cec222800918d21f0400286c70b1a08e401f8187043a03b419e83e70bf5002603282fb00ed001e04b8d53006a04c413e83a1001201f4019873b197a001c09a8d530d0617845e985dd158608545cb825d09fe143c160853316820cac0ef859500be02d2003c00500e6022c04c8015026a001c21f8068800f022c04c8073002a01a439d808b013202ac0188073002a08e430d81351aa616c42bf8679008e065c03380068063159c11740078afe16c408080070062079c1d7875908b21b82003c6790afe16c412f8d33029a325c0038d9480cf15fc101817309d2) (ReplayFast.packedGroup 6 0x9e34185e100fe19f43368d690dce1d3c395873700ba29ec4b281ed02da3612012c00b044900860c68740803f00e454f40018002019200dc00103f500660008292802f000431540158002110a009c0010e21003e0008756801b0004222400b8d16002c6438461172e0034248809901a5003600584611a82321c5ff8dc10a1e13fc5cb85b3001a354c6b080031682013c0ef400d8002026c6318ba71aa6000c22282c116822a2c0e5825d02a62d42005c41f01fe025c3aa8005800a1cdc0008d410dce19b43ab82d3009a1c32002c0010eae002c231800480172e5c20a8ac30e9e0f9c395800b063200bc2458a8d1aa60caa002c415000a112403f800d0bb61cac5b7800a801b01fc20a8a9b090a17aa005c3e7153620642ce874e8013000416240078012042c0818007089210e42f786b9056a16fc5cf874b0df2039436940098002002402883e700c625944e0800b001a00041f38051001227044f8806312ca11845138115183e001c2a58758801b27c405183e708e2121c2428091152e2a6c03d833d01c216445b38ac704e62972005c00100a227c4051806310e61afc4968487090a03dc08d880b152e2a6c04b801d067a03840028b67030e2cb452e40098002014400c80f1189a2aec35f40078002117c39784610ebe112434485ef0d8a2c343a983070d5a03e43884003804e00060008003000e110403340018002366c001c0070e7a01845eb40018006001c00a8135000200243b082bf00250026007800b0002000c004800517ce0a9a004c007001e00340048754801f01040038001001e105a005c003042e002c000c0010216000c579801a8003005c003800d0afe16c423480b317ea0424235810b001e04d400a80310516015c05c8113159a02c40108045073a1f6400040178216003c0038135002a005c5148cdb10ca3674144828b0b82007c502874116ee009200fc0070d9a04d400a826f003e099c1fb8741004b288c34d8534802f042c0038135002a000c00b80bf159a1de427186cd13fe280c17182dd1411005e0038135002a28a400b80070c5e16c436681bb0172152401080450021005e001801a801f001c09a80150006003c3b082bf0216004e39e89c2801f001c007801308d20b4c6d940138026000c3e58007026a005400b80b90042372c220837b1b6d0086003857f026a0054293852d0b862acc0b540178042004a007c0330006003c5af801a801f004c0018007026a00540078a29004205c405c803500d5004e3aa8007001a000c0098009001d004e003800d0006310c09a80150b6228a40dd80130a92073426d829a8027001c0d780128013002400182d5007d004e00180c280172f9c0074003800e04d400a8003000e002c23486cd1451000e00980070016000c2338bdf0216005410a873d0076272a001c01317be1a7c08585b10afe0c7c1c2883d0a8a001c005869d08822eac00182150f25004e00580070d3e004c37d82a9026a005400b821900bd005e34f8015000e04d40098743001a002c15d810b11c608640da89c680271a7c0048015000e04d40058741082601e2005c00b0056002c2ae8bd10d3e002c2ae8029000e04d43c9800b0d3e00542ae8029002614bc2e282bb0e7a321c0038741026a0f3c39f847301720032009c2bb000e04d400981d10096004c43a8007026a00945e088f48027001c09a8013004a089c00b833a805316c4054402585b2005e5df822b045a0d82009c00708d6199a008cd2f0191002e0058011000e1a7c00681350e821a745af801310de005c2298c4f079e31240444017800e2eb45bb8ced0436083a009c0070d3e0044006800b0bc21a743bc81350e820aec5d380130d1a1cf439f4013801a02843c983cf08a50046003869f026a002c3a0883d00222f7c18f80b907b6110400983ff002e14fc04183f315d9005e34f800b000e1d045ef8c870b6215fc054852f002e20f405c8011026a004c1ff8401004a2f8418f844102161e4c0ea837b17462dd2012cbe1002a001c09a802506a61a0c69b806f095a0002009cbe1190e15fc2d885e1172e114c01683531681002e01483db001600462d8805880171a7c003802907b6002c00880130b62003404d80d502c61de42078bad16ee33b468d8d1d19ba347c0858ae9174e10bc5f440298d3e03142978007006e015402384410092372c0038441026a00a43b84049808e00dc02a869f018a0b640038441026a14bc2e580490246051c0ea81b08093001c09a846b03760dfa023c03700aa005400381350b62011c16c815d0095011e01b8055002a001c09a85b10092057423581bb008e272c13d871280b315fc0804055835a038a025c46b1119012600a8007026a0cec39e8136806f14bc0858d2f185e042415d80370c7607840ca85fc808f001c09a846b0376018450740418afe16c41c2403f842e1db40024033800e1d02014c02900e61bfa014c00902de1d7200dc21700350086003862e8013001c0048740803735f400240098012165c11980070b62003409a806100361a543bd802116ee114c1ea83d70a8a3214296835b058e043c17681a10c8618dc120870c8037001c0308135003500860038135001a1a543bd8b770f7a0f54229401b84e22812004c007026a006c2cb82330eea005450280150b2e08cc004401b8b2e08cc0038032802b001c0304009800e)) (q (ReplayFast.packedGroup 4 0x2c00380010eb200942d98027000637046a08b970eaa001411184ff0a1a1d3c00e802317ba104406886a100521e4c3a58bb1002d002e0058027058e003c15880cb15861a0c386872b0dce069c0f9400b8e6e003c2c48758801306bc3ac40038016009a000c0750002005406e8237045216d4004845f0562000c20f858109fa026c5e486af16022a8427c8013058e00640db810300220bfc6af803d003615240d48815033a010a00dc0dd08be1b7c3d984030b35002600a82b117921abc550807501ba0024009caf90e9d002603a874b059a0b1c00a80dd000e000c20f809b054a15d4004870b00261b941148019078a152440a4009856200540018bc90d6e194c20f82a5013a1c34373836900121c6a00ac0150ae100262da842f02ba0022006c44b0e6d000e2e787550b16000c0368b9480071d542b682b1000216f43578aa1080a000c3a08007001a0b1c04682290032040c00f801b078a014c38d401f8a921b9a00cc0b70031006e40a83db015a026c0ad81fe80271b9438c836317cd00362c58af90ba613b427a853904761b9406e86e080070ac4238844f003a005400f400180020a9438640018216173c00d89f1001a005400082cb0025000600d810b000621044f382d902ba00044f9800708dd0096013841f004900a659e86a50109) (q (ReplayFast.packedGroup 2 0x11ea000c00f00060c74357863515420014238875900021b340474005801e0ac43868005001e000c5e486af160236443958b71170e1cda002c0050206003c00185770b7a1abc550870d17ce001c2388008800f1b9c3568758800b003c00184710e1a2f243578b010872112401087bd0011000e3a0800f0562) (ReplayFast.packedGroup 1 0x7800505620004373831d1b1a1aba000c0070002003c001831d0d5e2c044504007801e000c1588737001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18003 : (runProg 6 (evenMask 217) (s18003,get4 s18003 0) p18003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h56 h64 h78 h79 h91 h96 h106 h109 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4105 u15 15) u56 56) u79 79) u120 120)
  have u66 := (R (R (R (R Z4106 u15 15) u56 56) u79 79) u120 120)
  have u3 := (R (R (R (R Z4107 u15 15) u56 56) u79 79) u120 120)
  have u67 := (R (R (R (R Z4108 u15 15) u56 56) u79 79) u120 120)
  have u42 := (R (R (R (R (R Z5017 u15 15) u56 56) u79 79) u106 106) u120 120)
  have u45 := (R (R (R (R (R Z5032 u15 15) u56 56) u79 79) u109 109) u120 120)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s18003 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6106,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1174,(R (R Z7433 u64 64) u128 128),Z1174,Z1174⟩,Z2228,Z3375⟩,⟨⟨(R u4 Z347 4),Z6450,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1469 u61 61),Z7805,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2484,Z3763⟩,⟨⟨(R u68 Z592 68),Z6770,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1712,(R u117 Z2738 117),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),(R Z7078 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1972,(R u121 Z2974 121),(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6206,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R Z7479 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2275,Z3498⟩,⟨⟨(R u1 Z395 1),Z6546,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u32 Z1504 32),(R u57 (R u53 Z2518 53) 57),Z3854⟩,⟨⟨(R u14 Z666 14),(R (R Z6847 u64 64) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,Z1796,(R u53 Z2761 53),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨Z1023,Z7160,Z1023,Z1023⟩,Z2013,Z3092,Z5719⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z6292 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1325,(R (R Z7651 u64 64) u128 128),Z1325,Z1325⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3614⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6654,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,(R (R Z1549 u78 78) u96 96),Z2634,Z3882⟩,⟨⟨(R u65 Z843 65),Z6923,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1838 4),(R u117 Z2844 117),(R (R (R (R Z5038 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1100,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1100,Z1100⟩,(R Z2055 u56 56),Z3203,(R (R Z5869 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z6358,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u91 Z1379 91),(R (R Z7740 u64 64) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2433,Z3712⟩,⟨⟨(R u4 Z555 4),Z6716,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1614 32),(R Z2713 u120 120),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R Z916 u66 66),(R (R Z7026 u64 64) u128 128),(R Z916 u66 66),(R Z916 u66 66)⟩,(R u117 Z1909 117),(R u121 Z2940 121),Z5074⟩,⟨⟨Z1127,(R Z7358 u46 46),Z1127,Z1127⟩,(R (R u42 (R Z2157 u41 41) 42) u46 46),(R (R Z3260 u123 123) u128 128),Z6018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6130,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1179,Z7450,Z1179,Z1179⟩,(R Z2238 u123 123),Z3390⟩,⟨⟨(R u68 Z361 68),Z6470,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1476,(R Z7819 u46 46),Z1476,Z1476⟩,Z2491,Z3784⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6783,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R u42 Z1729 42),(R u117 Z2742 117),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z7108,(R u4 Z989 4),(R u4 Z989 4)⟩,Z1976,(R u121 Z2981 121),Z5409⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6222,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7487 u64 64) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2287,Z3527⟩,⟨⟨(R u65 Z421 65),(R (R Z6566 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 (R u14 Z1512 14) 32),(R u121 (R u117 Z2551 117) 121),Z3861⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z6877 u64 64) u128 128),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,(R Z1815 u67 67),(R u117 Z2785 117),(R (R Z5007 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2021,(R (R Z3100 u123 123) u128 128),Z5740⟩⟩,⟨⟨⟨Z228,Z6306,Z228,Z228⟩,⟨Z1330,(R (R Z7666 u64 64) u128 128),Z1330,Z1330⟩,Z2401,Z3633⟩,⟨⟨Z493,(R (R Z6670 u64 64) u128 128),Z493,Z493⟩,(R u32 Z1555 32),Z2646,(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z864,(R Z6942 u46 46),Z864,Z864⟩,(R u68 Z1854 68),(R u117 Z2848 117),(R (R Z5042 u15 15) u79 79)⟩,⟨⟨Z1110,(R Z7303 u46 46),Z1110,Z1110⟩,Z2065,(R Z3207 u128 128),Z5962⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6382,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7751,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R Z2450 u79 79) u109 109),Z3727⟩,⟨⟨(R u4 Z563 4),Z6725,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u32 Z1623 32),(R Z2717 u120 120),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z7038,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R Z1949 u46 46),(R (R u121 Z2945 121) u123 123),(R (R Z5161 u56 56) u120 120)⟩,⟨⟨Z1135,(R (R Z7376 u64 64) u128 128),Z1135,Z1135⟩,Z2194,Z3327,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6154 u46 46),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1184 32),(R (R Z7460 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2242,Z3428⟩,⟨⟨(R u68 Z371 68),(R (R Z6490 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1495,(R (R Z7831 u64 64) u128 128),Z1495,Z1495⟩,(R Z2501 u128 128),Z3794⟩,⟨⟨(R u14 Z653 14),(R (R Z6792 u64 64) u128 128),(R u14 Z653 14),(R u14 Z653 14)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2747 117),(R (R Z4977 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z7124 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1986,(R u57 Z3010 57),(R (R Z5581 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6254,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z7518 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2292 u106 106),Z3566⟩,⟨⟨(R u65 Z428 65),Z6602,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 (R u14 Z1516 14) 32),Z2585,Z3874⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z6883 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u4 Z1822 4),(R u117 Z2789 117),(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),Z7230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2026,(R u121 (R u117 Z3136 117) 121),Z5802⟩⟩,⟨⟨⟨Z270,Z6326,Z270,Z270⟩,⟨Z1338,(R (R (R Z7684 u46 46) u64 64) u128 128),Z1338,Z1338⟩,Z2407,Z3674⟩,⟨⟨Z523,(R (R Z6686 u64 64) u128 128),Z523,Z523⟩,(R u91 Z1590 91),(R Z2663 u123 123),(R (R Z4915 u15 15) u79 79)⟩,⟨⟨(R Z890 u2 2),(R (R Z7000 u64 64) u128 128),(R Z890 u2 2),(R Z890 u2 2)⟩,(R u68 Z1862 68),(R u57 Z2922 57),(R (R Z5048 u15 15) u79 79)⟩,⟨⟨Z1116,Z7333,Z1116,Z1116⟩,(R Z2079 u120 120),(R (R Z3232 u61 61) u64 64),Z5978⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z6398 u64 64) u128 128),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u32 Z1407 32),Z7760,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2454,Z3737⟩,⟨⟨(R u68 Z577 68),Z6738,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1659,(R u53 Z2725 53),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨(R u91 Z958 91),Z7058,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1961,(R u57 (R u42 Z2949 42) 57),(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z1158,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1158,Z1158⟩,(R Z2210 u41 41),Z3339,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6174,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7469,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u42 Z2256 42),Z3458⟩,⟨⟨(R u68 Z378 68),(R Z6518 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1500,(R (R Z7841 u64 64) u128 128),Z1500,Z1500⟩,(R Z2505 u128 128),Z3823⟩,⟨⟨(R u14 Z658 14),Z6826,(R u14 Z658 14),(R u14 Z658 14)⟩,Z1782,(R u117 Z2752 117),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z7141 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2008,Z3072,Z5697⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6278 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1315,(R (R Z7596 u64 64) u128 128),Z1315,Z1315⟩,(R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61),Z3593⟩,⟨⟨Z440,(R Z6638 u46 46),Z440,Z440⟩,Z1533,Z2607,Z3878⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6898,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u4 Z1833 4),(R u53 Z2820 53),(R (R Z5026 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),Z7252,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2030,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z5858 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6342,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u91 Z1370 91),Z7702,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u45 Z2415 45),Z3692⟩,⟨⟨Z546,(R (R (R Z6700 u46 46) u64 64) u128 128),Z546,Z546⟩,(R (R Z1603 u79 79) u96 96),Z2670,(R (R Z4920 u15 15) u79 79)⟩,⟨⟨Z908,(R (R Z7015 u64 64) u128 128),Z908,Z908⟩,(R u53 (R u45 Z1885 45) 53),(R u121 Z2932 121),(R (R (R (R Z5053 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1123,Z7340,Z1123,Z1123⟩,(R u121 Z2123 121),(R Z3237 u61 61),Z6002⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6434 u46 46),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1435,(R (R Z7768 u64 64) u128 128),Z1435,Z1435⟩,Z2472,Z3756⟩,⟨⟨(R u68 Z586 68),Z6752,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u65 Z1694 65),(R u53 Z2732 53),(R (R (R (R Z4948 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u4 Z973 4),(R (R Z7067 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1967,(R u57 Z2953 57),(R (R Z5359 u56 56) u120 120)⟩,⟨⟨Z1163,(R (R Z7410 u64 64) u128 128),Z1163,Z1163⟩,Z2220,Z3353,(R Z6086 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6110,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1176,Z7441,Z1176,Z1176⟩,Z2230,Z3382⟩,⟨⟨(R u4 Z351 4),Z6454,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1470 u61 61),(R (R Z7807 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2485,Z3776⟩,⟨⟨Z599,(R Z6775 u46 46),Z599,Z599⟩,(R u42 Z1720 42),(R u117 Z2739 117),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),(R (R Z7081 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1973,(R u121 Z2976 121),(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6210,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z7482 u64 64) u128 128),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2276,Z3500⟩,⟨⟨(R u1 Z398 1),Z6550,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u14 Z1506 14),(R u121 (R u117 Z2538 117) 121),Z3858⟩,⟨⟨(R u14 Z669 14),(R (R Z6862 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,Z1808,(R u53 Z2762 53),(R (R Z5003 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7162 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2014,Z3094,Z5720⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6294,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1326,Z7657,Z1326,Z1326⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3615⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z6658 u46 46),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R (R Z1550 u78 78) u96 96),Z2635,Z3883⟩,⟨⟨(R u65 Z845 65),(R (R Z6931 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1848 68),(R u117 Z2845 117),(R (R Z5039 u15 15) u79 79)⟩,⟨⟨Z1101,Z7297,Z1101,Z1101⟩,(R Z2056 u56 56),Z3204,(R (R Z5870 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6370,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u91 Z1384 91),(R Z7744 u46 46),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2435,Z3713⟩,⟨⟨(R u4 Z557 4),Z6718,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u32 Z1617 32),(R Z2714 u120 120),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z917,Z7028,Z917,Z917⟩,(R u117 Z1913 117),(R u121 Z2942 121),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨Z1128,(R (R Z7361 u64 64) u128 128),Z1128,Z1128⟩,(R (R u42 (R Z2159 u41 41) 42) u46 46),(R Z3261 u128 128),Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R (R Z7452 u64 64) u128 128),Z1180,Z1180⟩,(R Z2239 u123 123),Z3422⟩,⟨⟨(R u68 Z365 68),Z6474,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1479,Z7824,Z1479,Z1479⟩,Z2493,Z3786⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z6784,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,(R Z1735 u2 2),(R u117 Z2743 117),(R (R Z4974 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z7112,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1977,(R u57 Z3000 57),(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6230 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z7488 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2289 u106 106),Z3530⟩,⟨⟨(R u65 Z422 65),(R (R Z6568 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1513 32),Z2576,Z3866⟩,⟨⟨Z758,(R Z6878 u46 46),Z758,Z758⟩,(R Z1816 u67 67),(R u117 Z2786 117),(R (R (R (R Z5008 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7171 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2023,(R (R Z3101 u123 123) u128 128),Z5744⟩⟩,⟨⟨⟨(R u14 Z248 14),Z6310,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1331,(R (R Z7672 u64 64) u128 128),Z1331,Z1331⟩,(R u45 Z2402 45),Z3647⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R Z6674 u46 46),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,(R u32 Z1557 32),Z2649,(R (R Z4905 u15 15) u79 79)⟩,⟨⟨Z882,(R (R Z6945 u64 64) u128 128),Z882,Z882⟩,(R u68 Z1857 68),(R u57 Z2914 57),(R (R (R (R Z5043 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1113,Z7304,Z1113,Z1113⟩,Z2067,(R Z3208 u128 128),Z5966⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R Z6386 u46 46),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z7753 u64 64) u128 128),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R Z2451 u79 79) u109 109),Z3729⟩,⟨⟨(R u4 Z564 4),(R (R Z6730 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R u32 Z1628 32) u64 64),(R Z2718 u120 120),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z7048,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,Z1954,Z2946,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1137,(R (R Z7387 u64 64) u128 128),Z1137,Z1137⟩,Z2196,Z3331,Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1209,(R Z7464 u46 46),Z1209,Z1209⟩,(R u42 Z2243 42),Z3430⟩,⟨⟨(R u68 Z372 68),(R (R Z6492 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1496,Z7834,Z1496,Z1496⟩,Z2502,Z3801⟩,⟨⟨(R u14 Z654 14),Z6809,(R u14 Z654 14),(R u14 Z654 14)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2748 117),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1995,(R u57 Z3011 57),(R (R Z5659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6266,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1288,(R (R Z7530 u64 64) u128 128),Z1288,Z1288⟩,Z2293,Z3586⟩,⟨⟨(R u65 Z430 65),(R (R Z6626 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u14 Z1517 14),Z2599,Z3875⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6888,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u4 Z1825 4),(R u53 Z2817 53),(R (R Z5022 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z7232,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2027,(R u121 (R u117 Z3142 117) 121),(R (R Z5839 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6330,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1339,(R (R Z7686 u64 64) u128 128),Z1339,Z1339⟩,Z2409,Z3675⟩,⟨⟨(R u91 Z529 91),(R Z6690 u46 46),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 Z1592 91),(R Z2665 u123 123),(R (R (R (R Z4917 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z895,Z7009,Z895,Z895⟩,(R u68 Z1863 68),(R u57 Z2927 57),(R (R Z5049 u15 15) u79 79)⟩,⟨⟨Z1118,Z7335,Z1118,Z1118⟩,(R Z2080 u120 120),(R (R Z3233 u61 61) u64 64),Z5982⟩⟩,⟨⟨⟨Z334,Z6402,Z334,Z334⟩,⟨(R u32 Z1412 32),(R (R Z7762 u64 64) u128 128),(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2459,Z3738⟩,⟨⟨(R u68 Z580 68),Z6739,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u1 Z1663 1),(R u53 Z2726 53),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨(R u91 Z961 91),Z7059,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1963,(R u57 Z2950 57),(R (R Z5281 u56 56) u120 120)⟩,⟨⟨Z1160,(R (R Z7396 u64 64) u128 128),Z1160,Z1160⟩,(R Z2212 u41 41),Z3341,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6186,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z7473 u64 64) u128 128),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2267,Z3488⟩,⟨⟨(R u68 Z379 68),Z6526,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1501 32),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2506 u128 128),Z3830⟩,⟨⟨(R u14 Z660 14),(R (R Z6828 u64 64) u128 128),(R u14 Z660 14),(R u14 Z660 14)⟩,(R Z1787 u3 3),(R u53 Z2758 53),(R (R (R (R Z4998 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7144 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2010,(R Z3073 u64 64),(R (R Z5698 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6282,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1317,(R Z7639 u46 46),Z1317,Z1317⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3595⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z6642,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,Z1535,Z2608,Z3879⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6916 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u4 Z1834 4),(R u53 Z2821 53),(R (R Z5027 u15 15) u79 79)⟩,⟨⟨Z1070,Z7254,Z1070,Z1070⟩,Z2032,(R (R Z3180 u61 61) u64 64),Z5861⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z6346 u64 64) u128 128),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R u91 Z1372 91),(R (R Z7704 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2418,Z3696⟩,⟨⟨(R u4 Z548 4),Z6702,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1609 32),Z2680,(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R Z911 u66 66),(R Z7018 u46 46),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u117 Z1900 117),(R u121 Z2933 121),(R (R Z5054 u15 15) u79 79)⟩,⟨⟨Z1124,(R (R Z7342 u64 64) u128 128),Z1124,Z1124⟩,(R u121 Z2125 121),Z3257,Z6006⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6438,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1436,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1436,Z1436⟩,(R (R Z2477 u46 46) u64 64),Z3757⟩,⟨⟨(R u68 Z587 68),(R (R Z6763 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u65 Z1698 65),(R u53 Z2735 53),(R (R Z4949 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),Z7072,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1968,(R u57 (R u42 Z2954 42) 57),Z5367⟩,⟨⟨Z1164,Z7428,Z1164,Z1164⟩,Z2222,Z3355,Z6090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6114,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,(R (R Z7443 u64 64) u128 128),Z1177,Z1177⟩,Z2233,Z3385⟩,⟨⟨(R u4 Z352 4),Z6462,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1471 u61 61),(R (R Z7811 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2487,Z3778⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R (R Z6778 u64 64) u128 128),(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,(R u42 Z1723 42),(R u117 Z2740 117),(R (R Z4970 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),(R Z7091 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1974,(R u121 Z2977 121),Z5405⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6214,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),(R Z7483 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2278,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z6554 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u14 Z1510 14),(R u121 (R u117 Z2544 117) 121),Z3859⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R Z6868 u64 64) u128 128),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,(R Z1813 u67 67),(R u53 Z2763 53),(R (R Z5005 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7166 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2018,Z3098,(R (R Z5721 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6298,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1327,(R (R Z7659 u64 64) u128 128),Z1327,Z1327⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3619⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z6662,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R (R Z1552 u78 78) u96 96),Z2639,Z3885⟩,⟨⟨(R u65 Z849 65),Z6934,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1851 68),(R u117 Z2846 117),(R (R Z5040 u15 15) u79 79)⟩,⟨⟨Z1103,Z7298,Z1103,Z1103⟩,Z2058,(R Z3205 u128 128),Z5954⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z6374,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z7747 u64 64) u128 128),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2444,Z3719⟩,⟨⟨(R u4 Z560 4),Z6719,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u32 Z1618 32),(R Z2715 u120 120),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z1924,(R u121 Z2943 121),Z5086⟩,⟨⟨Z1129,(R Z7366 u46 46),Z1129,Z1129⟩,(R (R u42 (R Z2161 u41 41) 42) u46 46),(R Z3263 u123 123),(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R Z7457 u46 46),Z1181,Z1181⟩,(R Z2240 u123 123),Z3425⟩,⟨⟨(R u68 Z366 68),(R Z6478 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1481,(R (R Z7826 u64 64) u128 128),Z1481,Z1481⟩,Z2495,Z3787⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z6787,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2744 117),(R (R (R (R Z4975 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u68 Z999 68),Z7115,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1982,(R u57 Z3001 57),Z5574⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6234,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7508 u46 46),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2290 u106 106),Z3531⟩,⟨⟨(R u65 Z424 65),Z6578,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 (R u14 Z1514 14) 32),Z2581,Z3868⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,(R Z1817 u67 67),(R u117 Z2787 117),(R (R Z5009 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),Z7197,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2024,(R Z3102 u123 123),(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6318,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1336,(R (R Z7677 u64 64) u128 128),Z1336,Z1336⟩,(R u45 Z2403 45),Z3649⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6678,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u32 Z1562 32),(R Z2660 u123 123),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R Z885 u2 2),Z6976,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u68 Z1859 68),(R u57 Z2918 57),(R (R Z5044 u15 15) u79 79)⟩,⟨⟨Z1114,(R (R Z7306 u64 64) u128 128),Z1114,Z1114⟩,Z2071,Z3209,Z5970⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6390,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z7758 u64 64) u128 128),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R Z2452 u79 79),Z3733⟩,⟨⟨(R u4 Z566 4),Z6732,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R u32 Z1629 32) u64 64),(R u53 Z2721 53),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R u91 Z948 91),Z7053,(R u91 Z948 91),(R u91 Z948 91)⟩,Z1955,(R u57 Z2947 57),(R (R Z5204 u56 56) u120 120)⟩,⟨⟨Z1146,(R (R Z7391 u64 64) u128 128),Z1146,Z1146⟩,Z2198,Z3333,Z6038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6162,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1211,(R (R Z7467 u64 64) u128 128),Z1211,Z1211⟩,(R u42 Z2245 42),Z3451⟩,⟨⟨(R u68 Z373 68),Z6494,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1498,(R (R Z7836 u64 64) u128 128),Z1498,Z1498⟩,(R Z2503 u128 128),Z3806⟩,⟨⟨(R u14 Z655 14),Z6819,(R u14 Z655 14),(R u14 Z655 14)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2749 117),(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R Z7133 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2005,(R u57 Z3013 57),Z5675⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6270,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R (R Z7577 u64 64) u128 128),Z1302,Z1302⟩,(R Z2294 u106 106),Z3589⟩,⟨⟨(R u65 Z431 65),Z6630,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u14 Z1519 14),Z2601,Z3876⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z6889,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,(R u4 Z1827 4),(R u53 Z2818 53),(R (R Z5023 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7237 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2028,(R u121 (R u117 Z3149 117) 121),(R (R Z5843 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z6334 u46 46),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u91 Z1368 91),(R (R Z7687 u64 64) u128 128),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u45 Z2412 45),Z3689⟩,⟨⟨(R u91 Z535 91),(R Z6694 u46 46),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1594,Z2666,(R (R Z4918 u15 15) u79 79)⟩,⟨⟨Z897,Z7010,Z897,Z897⟩,(R u68 Z1864 68),(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R (R (R Z5051 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1119,Z7337,Z1119,Z1119⟩,(R Z2081 u120 120),(R (R Z3234 u61 61) u64 64),Z5990⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6406,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1418 u27 27),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2461,Z3739⟩,⟨⟨(R u68 Z581 68),(R Z6744 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u65 Z1689 65),(R u53 Z2728 53),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨(R Z966 u67 67),(R Z7064 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1965,(R u57 Z2951 57),(R (R Z5309 u56 56) u120 120)⟩,⟨⟨Z1161,(R (R Z7397 u64 64) u128 128),Z1161,Z1161⟩,Z2216,Z3351,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6194,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7474,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2273,Z3489⟩,⟨⟨Z387,(R (R Z6530 u64 64) u128 128),Z387,Z387⟩,⟨(R u32 Z1502 32),(R (R Z7847 u64 64) u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2507,Z3833⟩,⟨⟨(R u14 Z663 14),(R (R Z6838 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1788 u3 3),(R u53 Z2759 53),(R (R Z4999 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2011,(R Z3074 u64 64),(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6286,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1319,Z7640,Z1319,Z1319⟩,(R (R u45 (R Z2321 u41 41) 45) u61 61),Z3596⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z6646,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,Z1544,Z2611,Z3880⟩,⟨⟨(R u1 Z814 1),Z6919,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1836 4),(R u53 Z2822 53),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨Z1076,(R (R Z7256 u64 64) u128 128),Z1076,Z1076⟩,Z2052,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨Z281,Z6350,Z281,Z281⟩,⟨(R u91 Z1373 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2426 u15 15),Z3707⟩,⟨⟨(R u4 Z551 4),(R (R Z6706 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u32 Z1611 32),Z2690,(R (R Z4923 u15 15) u79 79)⟩,⟨⟨(R Z913 u66 66),(R (R Z7021 u64 64) u128 128),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u117 Z1903 117),(R u121 Z2934 121),(R (R Z5055 u15 15) u79 79)⟩,⟨⟨Z1125,(R Z7349 u46 46),Z1125,Z1125⟩,(R (R Z2131 u106 106) u109 109),(R (R Z3258 u123 123) u128 128),Z6010⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6442,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1446 u96 96),Z7797,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2481,Z3758⟩,⟨⟨(R u68 Z589 68),Z6764,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u65 Z1700 65),(R (R u53 Z2736 53) u61 61),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z7073,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1970,(R u57 (R u42 Z2956 42) 57),(R (R Z5369 u56 56) u120 120)⟩,⟨⟨Z1165,(R Z7430 u46 46),Z1165,Z1165⟩,Z2224,Z3357,(R (R Z6098 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6122,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1178,Z7448,Z1178,Z1178⟩,(R Z2236 u123 123),Z3386⟩,⟨⟨(R u4 Z353 4),Z6466,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1475,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1475,Z1475⟩,Z2489,Z3780⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6781,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u42 Z1726 42),(R u117 Z2741 117),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),Z7098,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1975,(R u121 Z2979 121),(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6218 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2285,Z3505⟩,⟨⟨(R u65 Z418 65),Z6560,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1511 32),(R u121 (R u117 Z2550 117) 121),Z3860⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z6873 u64 64) u128 128),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,(R Z1814 u67 67),(R u117 Z2784 117),(R (R Z5006 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z7167 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2020,(R (R Z3099 u123 123) u128 128),Z5723⟩⟩,⟨⟨⟨Z225,Z6302,Z225,Z225⟩,⟨Z1328,Z7662,Z1328,Z1328⟩,(R (R Z2400 u78 78) u106 106),Z3620⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6666,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,Z1553,Z2645,Z3886⟩,⟨⟨Z859,Z6940,Z859,Z859⟩,(R u68 Z1853 68),(R u117 Z2847 117),(R (R Z5041 u15 15) u79 79)⟩,⟨⟨Z1105,Z7302,Z1105,Z1105⟩,Z2061,(R Z3206 u128 128),Z5958⟩⟩,⟨⟨⟨Z317,Z6378,Z317,Z317⟩,⟨(R (R u91 Z1390 91) u123 123),Z7749,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R Z2449 u79 79) u109 109),Z3725⟩,⟨⟨(R u4 Z561 4),Z6722,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1620 32),Z2716,(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z940 u3 3),(R (R Z7035 u64 64) u128 128),(R Z940 u3 3),(R Z940 u3 3)⟩,Z1937,(R u121 Z2944 121),(R (R Z5134 u56 56) u120 120)⟩,⟨⟨Z1134,(R (R Z7369 u64 64) u128 128),Z1134,Z1134⟩,Z2189,Z3319,(R (R Z6028 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6150,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z7458,Z1182,Z1182⟩,(R Z2241 u123 123),Z3427⟩,⟨⟨(R u68 Z367 68),Z6486,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1487,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1487,Z1487⟩,Z2498,Z3789⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6789 u46 46),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R Z1761 u66 66),(R u117 Z2745 117),(R (R Z4976 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1984,(R u57 Z3002 57),Z5578⟩⟩,⟨⟨⟨Z175,Z6238,Z175,Z175⟩,⟨(R u121 Z1279 121),(R (R Z7511 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2291 u106 106),Z3534⟩,⟨⟨(R u65 Z427 65),(R (R Z6598 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u32 Z1515 32),Z2582,Z3873⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z6882 u64 64) u128 128),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z1818,(R u117 Z2788 117),(R (R Z5010 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7201 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2025,(R (R Z3103 u123 123) u128 128),Z5796⟩⟩,⟨⟨⟨Z264,Z6322,Z264,Z264⟩,⟨Z1337,(R (R Z7681 u64 64) u128 128),Z1337,Z1337⟩,(R u45 Z2404 45),Z3651⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),Z6682,(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,Z1568,(R Z2661 u123 123),(R (R Z4910 u15 15) u79 79)⟩,⟨⟨(R Z887 u2 2),(R (R Z6981 u64 64) u128 128),(R Z887 u2 2),(R Z887 u2 2)⟩,(R u68 Z1860 68),(R u57 Z2920 57),(R (R (R (R Z5047 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1115,Z7323,Z1115,Z1115⟩,(R Z2077 u120 120),Z3211,Z5974⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z6394,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1394,(R Z7759 u46 46),Z1394,Z1394⟩,(R (R Z2453 u79 79) u109 109),Z3735⟩,⟨⟨(R u68 Z574 68),Z6733,(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R u32 Z1630 32) u64 64),(R u53 Z2724 53),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u91 Z954 91),Z7056,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1959,(R u57 Z2948 57),(R (R Z5231 u56 56) u120 120)⟩,⟨⟨Z1157,(R Z7392 u46 46),Z1157,Z1157⟩,Z2207,Z3337,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z6166 u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7468,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u42 Z2254 42),Z3456⟩,⟨⟨(R u68 Z377 68),Z6514,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1499,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1499,Z1499⟩,(R Z2504 u128 128),Z3809⟩,⟨⟨(R u14 Z657 14),Z6823,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1765,(R u117 Z2751 117),(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2007,Z3052,(R (R Z5694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6274,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R (R Z7587 u64 64) u128 128),Z1311,Z1311⟩,(R (R (R u45 (R Z2316 u41 41) 45) u46 46) u61 61),Z3591⟩,⟨⟨Z436,Z6634,Z436,Z436⟩,Z1531,Z2602,Z3877⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6892,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,(R u4 Z1831 4),(R u53 Z2819 53),(R (R (R (R Z5025 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u117 Z1067 117),Z7250,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2029,Z3158,Z5854⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6338,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u91 Z1369 91),(R (R Z7696 u64 64) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u45 Z2413 45),Z3691⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u91 Z1597 91),Z2668,(R (R Z4919 u15 15) u79 79)⟩,⟨⟨Z899,Z7013,Z899,Z899⟩,(R u53 (R u45 Z1879 45) 53),(R u121 Z2931 121),(R (R (R (R Z5052 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1122,Z7338,Z1122,Z1122⟩,(R Z2082 u120 120),(R (R Z3235 u61 61) u64 64),Z5994⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1424 91),(R (R Z7767 u64 64) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2463,Z3741⟩,⟨⟨(R u68 Z583 68),(R (R Z6747 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u65 Z1692 65),(R u53 Z2729 53),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨Z970,Z7065,Z970,Z970⟩,Z1966,(R u57 (R u42 Z2952 42) 57),Z5338⟩,⟨⟨Z1162,(R Z7407 u46 46),Z1162,Z1162⟩,Z2219,Z3352,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6202,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1235,(R (R Z7478 u64 64) u128 128),Z1235,Z1235⟩,Z2274,Z3495⟩,⟨⟨(R u1 Z389 1),Z6542,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3837⟩,⟨⟨(R u14 Z664 14),(R Z6844 u46 46),(R u14 Z664 14),(R u14 Z664 14)⟩,(R Z1789 u3 3),(R u53 Z2760 53),(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),Z7155,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2012,(R Z3075 u64 64),Z5718⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6290 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1320,(R (R Z7642 u64 64) u128 128),Z1320,Z1320⟩,Z2388,Z3613⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z6650 u64 64) u128 128),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R (R Z1547 u78 78) u96 96),Z2623,Z3881⟩,⟨⟨(R u65 Z840 65),Z6920,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1837 4),(R u117 Z2843 117),(R (R Z5036 u15 15) u79 79)⟩,⟨⟨Z1088,(R (R Z7271 u64 64) u128 128),Z1088,Z1088⟩,(R Z2053 u56 56),(R (R (R Z3182 u46 46) u61 61) u64 64),Z5867⟩⟩,⟨⟨⟨Z291,Z6354,Z291,Z291⟩,⟨(R u91 Z1375 91),(R (R Z7731 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2432,Z3710⟩,⟨⟨(R u4 Z554 4),(R (R Z6710 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1612 32),Z2694,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R Z914 u66 66),(R Z7023 u46 46),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u117 Z1907 117),(R u121 Z2939 121),(R (R Z5056 u15 15) u79 79)⟩,⟨⟨Z1126,(R (R Z7352 u64 64) u128 128),Z1126,Z1126⟩,(R u42 Z2151 42),(R (R Z3259 u123 123) u128 128),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6446 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1450,Z7800,Z1450,Z1450⟩,Z2482,Z3759⟩,⟨⟨(R u68 Z590 68),Z6769,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u65 Z1703 65),(R u117 Z2737 117),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),Z7077,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1971,(R u121 Z2973 121),Z5387⟩,⟨⟨Z1167,Z7431,Z1167,Z1167⟩,Z2226,Z3359,Z6102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18003 ok18003)
