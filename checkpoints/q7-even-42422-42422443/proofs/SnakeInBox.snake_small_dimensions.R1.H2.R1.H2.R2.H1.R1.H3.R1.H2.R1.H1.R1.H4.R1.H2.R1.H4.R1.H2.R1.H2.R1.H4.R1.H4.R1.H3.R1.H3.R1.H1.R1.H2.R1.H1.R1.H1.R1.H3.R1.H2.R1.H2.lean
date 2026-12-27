import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19622 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116988373152940060) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 1117010363385856086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043081) (lf 999883789603913748) (lf 136903762043081) (lf 136903762043081)) (lf 2089211)) (node (node (lf 13624270987) (lf 1035953265466703900) (lf 13624270987) (lf 13624270987)) (node (lf 1564857) (lf 124809334915092) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229124) (lf 108861986488346) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 963853893275631750) (lf 139646433132596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6107553867) (lf 1022425979412856888) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 14899675192) (lf 1859755) (lf 1859755)) (lf 3449251)) (node (node (lf 123156108083344) (lf 131956697071716) (lf 123156108083344) (lf 123156108083344)) (node (lf 123709085573265) (lf 122060555780108) (lf 123709085573265) (lf 123709085573265)) (lf 811091) (lf 15436128358))) (node (node (node (lf 1597579) (lf 15033171996) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 9150621013826612281444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1835229) (lf 14899380244) (lf 1835229) (lf 1835229)) (lf 1148555359906676926)) (node (node (lf 927837190347636870) (lf 113261375242286) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 990896382364074016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063)) (node (node (lf 10805780631) (lf 688186) (lf 10805780631) (lf 10805780631)) (node (lf 130306960629901) (lf 16845946950) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941733) (lf 122060556337232) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 1035923583082487942) (lf 1144026463994478650) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839167571) (lf 5903651735997144842254) (lf 5839167571) (lf 5839167571)) (lf 1859763) (lf 8926216250))) (node (node (node (lf 581639) (lf 1008918473160097820) (lf 581639) (lf 581639)) (node (lf 1974449) (lf 1022431474018287628) (lf 1974449) (lf 1974449)) (node (lf 193520556769360) (lf 101165136543766) (lf 193520556769360) (lf 193520556769360)) (lf 3293463)) (node (node (lf 10805715085) (lf 927837186790375470) (lf 10805715085) (lf 10805715085)) (node (lf 98530627489893313900199942) (lf 1022435873407041568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 104464611000356) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 10403070090) (lf 13825163342) (lf 10403070090) (lf 10403070090)) (node (lf 122609573945543) (lf 2056414) (lf 122609573945543) (lf 122609573945543)) (lf 16175194287) (lf 139646903238684)) (node (node (lf 15637749927) (lf 1144039658134208570) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419557713788950) (lf 7305658328797149446158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121147495) (lf 125353386082388))) (node (node (node (lf 1253521) (lf 126450682986524) (lf 1253521) (lf 1253521)) (node (lf 1405189058262794264) (lf 1022435872199081998) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1013431976714764448) (lf 7969714100451206758426) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260721)) (node (node (lf 12013756563) (lf 737332) (lf 12013756563) (lf 12013756563)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 990899681972748336) (lf 892971) (lf 892971)) (lf 3359083)) (node (node (lf 4228128783) (lf 136353804124246) (lf 4228128783) (lf 4228128783)) (node (lf 53331750412365) (lf 990874390789013516) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809) (lf 125353251864628)) (node (node (lf 11879669901) (lf 8265105228598277226574) (lf 11879669901) (lf 11879669901)) (node (lf 9076798002144061472918) (lf 108861181181966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456473) (lf 1026943869269082208)))) (node (node (node (node (lf 286739) (lf 3892740124) (lf 286739) (lf 286739)) (node (lf 97318524510351) (lf 1080981566635507798) (lf 97318524510351) (lf 97318524510351)) (node (lf 1117015867454570696) (lf 990879888884105236) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 208915598884972)) (node (node (lf 81000833945388945089052676) (lf 126452159528988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308705) (lf 1022401787874983958) (lf 12819308705) (lf 12819308705)) (node (lf 9003074083391570215076) (lf 999917874867535898) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293511)) (node (node (lf 1253401) (lf 1035953265466703924) (lf 1253401) (lf 1253401)) (node (lf 13758980235) (lf 1044959920468590648) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 114361960628286) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375485)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353741) (lf 7010429358823966933006) (lf 132506252353741) (lf 132506252353741)) (lf 2023669) (lf 16107044871))) (node (node (node (lf 7158066364012550996100) (lf 16643981340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369121227842846736) (lf 1117019159747559526) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 123710025162959) (lf 990876590483390486) (lf 123710025162959) (lf 123710025162959)) (lf 3383707)) (node (node (lf 3288473615) (lf 123156980039726) (lf 3288473615) (lf 3288473615)) (node (lf 97926681115943860034904068) (lf 1022418280818081818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 108862389141536) (lf 66527500755045) (lf 66527500755045)) (lf 3490135)) (node (node (lf 12416393365) (lf 15435874362) (lf 12416393365) (lf 12416393365)) (node (lf 8707854109071898132620) (lf 1044959922079203408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 14765719640) (lf 8523751535) (lf 8523751535)) (lf 1105948)) (node (node (lf 3288670247) (lf 117653516222522) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 990876589946519566) (lf 14430134419) (lf 14430134419)) (lf 8121131109) (lf 8321974277))) (node (node (node (lf 1630343) (lf 113255335444508) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 138003608600588) (lf 1466419) (lf 1466419)) (node (lf 1585320401054597152) (lf 104463671476246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490077)) (node (node (lf 14027071633) (lf 95665833803822) (lf 14027071633) (lf 14027071633)) (node (lf 8486430125394151096454) (lf 1044959918857977888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 101166210285606) (lf 136904835899561) (lf 136904835899561)) (lf 3490145)) (node (node (lf 10403070090) (lf 13825441870) (lf 10403070090) (lf 10403070090)) (node (lf 122609439695047) (lf 5903597691702104670220) (lf 122609439695047) (lf 122609439695047)) (lf 17114718415) (lf 11678031918)) (node (node (lf 15637815465) (lf 112158508220492) (lf 15637815465) (lf 15637815465)) (node (lf 122610110881991) (lf 990888684574605326) (lf 122610110881991) (lf 122610110881991)) (lf 7986798679) (lf 9060712532))) (node (node (node (lf 1646745) (lf 139646433132572) (lf 1646745) (lf 1646745)) (node (lf 11585104751532957909034) (lf 1044959917650018318) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 7010510430214329516058) (lf 827491) (lf 827491)) (lf 3522869)) (node (node (lf 46732801187861) (lf 1015860) (lf 46732801187861) (lf 46732801187861)) (node (lf 14027399367) (lf 15235072038) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 114361021104176) (lf 614443) (lf 614443)) (lf 3285391)) (node (node (lf 4228046863) (lf 15301640282) (lf 4228046863) (lf 4228046863)) (node (lf 53331750412305) (lf 84671790792716) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367919587536) (lf 9060712500)) (node (node (lf 11879620749) (lf 117656066375764) (lf 11879620749) (lf 11879620749)) (node (lf 66526426882133) (lf 999917874062229518) (lf 66526426882133) (lf 66526426882133)) (lf 136905641107641) (lf 1080989262411497479)))) (node (node (node (node (lf 1204357) (lf 131948911951900) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 1117019159478976602) (lf 96218744414351) (lf 96218744414351)) (node (lf 9150593986187843141784) (lf 990888684977258516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14093884496544902529086)) (node (node (lf 1171471) (lf 1144046255204073500) (lf 1171471) (lf 1171471)) (node (lf 1450145) (lf 1022413882503069718) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798886) (lf 14899429402) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440975)) (node (node (lf 5972893719) (lf 1144039658134208564) (lf 5972893719) (lf 5972893719)) (node (lf 12249124497688531386436) (lf 1022425980218163268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 127556100358206) (lf 7584194637) (lf 7584194637)) (lf 3473789)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 132506252353681) (lf 5903633721598635327502) (lf 132506252353681) (lf 132506252353681)) (lf 2007219) (lf 16643981319))) (node (node (node (lf 565253) (lf 113254932627484) (lf 565253) (lf 565253)) (node (lf 11879702673) (lf 1022399588180606988) (lf 11879702673) (lf 11879702673)) (node (lf 1144037465621446862) (lf 7674566193072293806102) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3260681)) (node (node (lf 5435957261) (lf 136351119769646) (lf 5435957261) (lf 5435957261)) (node (lf 1026930679425286276) (lf 124809334964250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 122060555943968) (lf 66527500755017) (lf 66527500755017)) (lf 3277145)) (node (node (lf 14564139161) (lf 17046683706) (lf 14564139161) (lf 14564139161)) (node (lf 44535523106831) (lf 124809469689944) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 15571058792) (lf 7449927759) (lf 7449927759)) (lf 9060384796)) (node (node (lf 3825541157) (lf 8322187322) (lf 3825541157) (lf 3825541157)) (node (lf 12544308436063486623764) (lf 6493974567954688507918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8389566549) (lf 1008918475777507404))) (node (node (node (lf 79791760605869320014184452) (lf 1080977167783411740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638579221) (lf 1022399588314824718) (lf 31339638579221) (lf 31339638579221)) (node (lf 123710025179345) (lf 114359276273686) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 1812111379) (lf 1008901980485795886) (lf 1812111379) (lf 1812111379)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 114360350015526) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457381)) (node (node (lf 18143888187405) (lf 15301640276) (lf 18143888187405) (lf 18143888187405)) (node (lf 131406606491791) (lf 7674485122781442850828) (lf 131406606491791) (lf 131406606491791)) (lf 1974385) (lf 95666572050478)) (node (node (lf 3154468899) (lf 8412724216084984234060) (lf 3154468899) (lf 3154468899)) (node (lf 135804250415255) (lf 101164599672846) (lf 135804250415255) (lf 135804250415255)) (lf 17114783975) (lf 123154362794074))) (node (node (node (lf 1006739467) (lf 1144031961552699420) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124557991190806554) (lf 16845488142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 96767358402586) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 10000416900) (lf 112155823800372) (lf 10000416900) (lf 10000416900)) (node (lf 14564270277) (lf 1022425978875985968) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 14765391920) (lf 2056429) (lf 2056429)) (lf 3506545)) (node (node (lf 2214830105) (lf 1015898) (lf 2214830105) (lf 2214830105)) (node (lf 101553901350691461298487368) (lf 990879888347234316) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1085497268139327664) (lf 1105978)) (node (node (lf 1941645) (lf 125352647884884) (lf 1941645) (lf 1941645)) (node (lf 66526963769429) (lf 14899331086) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521802424) (lf 1144046255808168048)))) (node (node (node (node (lf 1335431) (lf 13825064988) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 8486529217773582450784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1558312547386998810) (lf 990899680093700116) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 140203773386943)) (node (node (lf 113811198713999) (lf 95663149187118) (lf 113811198713999) (lf 113811198713999)) (node (lf 13356277955) (lf 124809334931478) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 990888685782564896) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 3825475609) (lf 1144046255204073524) (lf 3825475609) (lf 3825475609)) (node (lf 114912724033677) (lf 124809335324742) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 118760544075846) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 17046683772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8855446076609906966672) (lf 7969669057857863204878) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023603) (lf 113258623778874))) (node (node (node (lf 1613957) (lf 136347495383068) (lf 1613957) (lf 1613957)) (node (lf 16174686383) (lf 1022408384273760268) (lf 16174686383) (lf 16174686383)) (node (lf 1144037465621446862) (lf 87970996813846) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3244301)) (node (node (lf 9731956877) (lf 918829987535618094) (lf 9731956877) (lf 9731956877)) (node (lf 56630151028807) (lf 1022408385615937568) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 14899478560) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440987)) (node (node (lf 6107144219) (lf 125358016593996) (lf 6107144219) (lf 6107144219)) (node (lf 12322920480632667160590) (lf 15235530972) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7449731119) (lf 136347495137287)) (node (node (lf 7046897705) (lf 8322236474) (lf 7046897705) (lf 7046897705)) (node (lf 48934106488855) (lf 999887087736193038) (lf 48934106488855) (lf 48934106488855)) (lf 7852433461) (lf 113258758373454))) (node (node (node (lf 1646727) (lf 117653516222492) (lf 1646727) (lf 1646727)) (node (lf 11363716796102272647188) (lf 1022405085873045518) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890961569) (lf 14899396630) (lf 123709890961569) (lf 123709890961569)) (lf 3309863)) (node (node (lf 14161191059) (lf 1026916380874407982) (lf 14161191059) (lf 14161191059)) (node (lf 7047028807) (lf 1044959919126413348) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 127554489745446) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424615)) (node (node (lf 2214813711) (lf 123159664394326) (lf 2214813711) (lf 2214813711)) (node (lf 8781650092566125297806) (lf 7674512144379207122956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312605488510992464) (lf 8925954100)) (node (node (lf 1400995) (lf 113255738146894) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061571270) (lf 104463134605326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66527500640313) (lf 8322236423))) (node (node (node (lf 11476770955) (lf 8322236444) (lf 11476770955) (lf 11476770955)) (node (lf 8523341883) (lf 1022418280415428628) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 7969849208440028119066) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875)) (node (node (lf 5838659603) (lf 113258019799092) (lf 5838659603) (lf 5838659603)) (node (lf 15638143177) (lf 138003608895536) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 108863999754296) (lf 2056431) (lf 2056431)) (lf 3252619)) (node (node (lf 6509830161) (lf 136354475212896) (lf 6509830161) (lf 6509830161)) (node (lf 123709085573325) (lf 990888684440387596) (lf 123709085573325) (lf 123709085573325)) (lf 958515) (lf 1089620)) (node (node (lf 34637904994343) (lf 136347764326484) (lf 34637904994343) (lf 34637904994343)) (node (lf 103972048137830297449857048) (lf 990874391325884436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1024123) (lf 927837185984806940))))) (node (node (node (node (node (lf 90119) (lf 95665833492508) (lf 90119) (lf 90119)) (node (lf 91277957943850287122137102) (lf 117656066408534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136903762043033) (lf 84672327663636) (lf 136903762043033) (lf 136903762043033)) (lf 1711436586065756268)) (node (node (lf 11476885643) (lf 1117018059967332380) (lf 11476885643) (lf 11476885643)) (node (lf 1564849) (lf 124809469132820) (lf 1564849) (lf 1564849)) (node (lf 9003074085041039229092) (lf 990906277566218266) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)) (node (node (lf 963853893275631750) (lf 131948912263220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6107521091) (lf 1022431476971077688) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 127555697705016) (lf 2056395) (lf 2056395)) (lf 3473785)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 132505178595473) (lf 14765096972) (lf 132505178595473) (lf 132505178595473)) (lf 811059) (lf 15436144742))) (node (node (node (lf 1335443) (lf 15301640220) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1035953266943115364) (lf 1450033) (lf 1450033)) (node (lf 15034196172) (lf 5903651740395191353366) (lf 15034196172) (lf 15034196172)) (lf 3162371)) (node (node (lf 1187857) (lf 11677630510) (lf 1187857) (lf 1187857)) (node (lf 55531042086981) (lf 1022405086678351898) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 104464342564896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 12416393367) (lf 737338) (lf 12416393367) (lf 12416393367)) (node (lf 8707854109071898132676) (lf 1022435876628267088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 14765654096) (lf 1941709) (lf 1941709)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 113255335444538) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 6125012664882062114830) (lf 6107603027) (lf 6107603027)) (lf 9224480056518695862450) (lf 9060433978))) (node (node (node (lf 1171591) (lf 1080976068271767580) (lf 1171591) (lf 1171591)) (node (lf 16174686353) (lf 1022435872064864268) (lf 16174686353) (lf 16174686353)) (node (lf 193520556769312) (lf 7969849206241004863510) (lf 193520556769312) (lf 193520556769312)) (lf 3326231)) (node (node (lf 11879456909) (lf 8265069182209072152622) (lf 11879456909) (lf 11879456909)) (node (lf 98531217821732469624815622) (lf 124809335013408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 118758262374436) (lf 136905372803301) (lf 136905372803301)) (lf 3375457)) (node (node (lf 1269906) (lf 125358150811726) (lf 1269906) (lf 1269906)) (node (lf 114912858267791) (lf 15570108515) (lf 114912858267791) (lf 114912858267791)) (lf 17114718439) (lf 139646432673799)) (node (node (lf 12416524453) (lf 131949717749818) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419007622332438) (lf 990883187016384526) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121147479) (lf 126452897726548))) (node (node (node (lf 1384593) (lf 131948912214044) (lf 1384593) (lf 1384593)) (node (lf 16711622825) (lf 124809334865934) (lf 16711622825) (lf 16711622825)) (node (lf 1013431976714698912) (lf 990879889286758426) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309873)) (node (node (lf 14161240211) (lf 15033172020) (lf 14161240211) (lf 14161240211)) (node (lf 7047094345) (lf 1022431475763118118) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 107763951239216) (lf 909387) (lf 909387)) (lf 3391851)) (node (node (lf 1812127759) (lf 14362312790) (lf 1812127759) (lf 1812127759)) (node (lf 62127843434573) (lf 7674539165976971395084) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 125351036878855)) (node (node (lf 1400997) (lf 113258019897422) (lf 1400997) (lf 1400997)) (node (lf 9076798001593970114710) (lf 990906276760911886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775456441) (lf 1026943869403299936)))) (node (node (node (node (lf 548899) (lf 113254932578332) (lf 548899) (lf 548899)) (node (lf 97318524477583) (lf 1117010363654537302) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008925627905540248) (lf 87970862596116) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1711436586065756268)) (node (node (lf 9887797112474236461060) (lf 1144040757645852700) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819243169) (lf 1130488178931875862) (lf 12819243169) (lf 12819243169)) (node (lf 57731273252903) (lf 118757591285786) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 1677910037) (lf 1080989262411497524) (lf 1677910037) (lf 1677910037)) (node (lf 13893198019) (lf 15235219512) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 118760007204926) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 10773132748219717271556) (lf 136354877866086) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 123709085556881) (lf 999880490666328078) (lf 123709085556881) (lf 123709085556881)) (lf 2056437) (lf 16107233392))) (node (node (node (lf 106501) (lf 1015836) (lf 106501) (lf 106501)) (node (lf 11216124826914795094032) (lf 1144046255204171888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 140202833862871) (lf 999883789738131478) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 5435957263) (lf 125356003328046) (lf 5435957263) (lf 5435957263)) (node (lf 125907840344261) (lf 1022425977399590938) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 990906277968871456) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)) (node (node (lf 14563877013) (lf 16107044922) (lf 14563877013) (lf 14563877013)) (node (lf 8707854107422429315212) (lf 15235416144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 14899937368) (lf 7584211023) (lf 7584211023)) (lf 9060171804)) (node (node (lf 3825541159) (lf 6040485946) (lf 3825541159) (lf 3825541159)) (node (lf 48933972254741) (lf 999883789201260558) (lf 48933972254741) (lf 48933972254741)) (lf 8121131093) (lf 9060712506))) (node (node (node (lf 204817) (lf 113255738097692) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 1044959917515800588) (lf 3959857203) (lf 3959857203)) (node (lf 123710025212121) (lf 990900779739562006) (lf 123710025212121) (lf 123710025212121)) (lf 3408159)) (node (node (lf 14027202705) (lf 1144009971320127534) (lf 14027202705) (lf 14027202705)) (node (lf 8486466154191170060422) (lf 15235022880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 990896382766727206) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 18143888236565) (lf 139651802185806) (lf 18143888236565) (lf 18143888236565)) (node (lf 122609439694991) (lf 6124958620587021942796) (lf 122609439694991) (lf 122609439694991)) (lf 17114718383) (lf 11678048302)) (node (node (lf 15637881001) (lf 1144026463994544204) (lf 15637881001) (lf 15637881001)) (node (lf 135804653084887) (lf 8560081961807954444302) (lf 135804653084887) (lf 135804653084887)) (lf 17114800375) (lf 139647037456468))) (node (node (node (lf 1646761) (lf 117653784674332) (lf 1646761) (lf 1646761)) (node (lf 11585104751532957909018) (lf 9530269710) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 7010555466210603302938) (lf 843875) (lf 843875)) (lf 3277113)) (node (node (lf 83418980732527781374738436) (lf 17046683700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14564270279) (lf 16845684774) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 990910677089189936) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408241)) (node (node (lf 1288063580436119566) (lf 15435874394) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 62128917192781) (lf 6493974566855176880140) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587504) (lf 139646903238708)) (node (node (lf 1450125) (lf 1144031961552699476) (lf 1450125) (lf 1450125)) (node (lf 48934106603545) (lf 118756785979406) (lf 48934106603545) (lf 48934106603545)) (lf 136904835801273) (lf 1117018059967332359)))) (node (node (node (node (lf 1335429) (lf 8321925148) (lf 1335429) (lf 1335429)) (node (lf 105015105904783) (lf 131949717749850) (lf 105015105904783) (lf 105015105904783)) (node (lf 1117015867454455960) (lf 96766955749396) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1720444884832141374)) (node (node (lf 3154255887) (lf 136347764326428) (lf 3154255887) (lf 3154255887)) (node (lf 12416589985) (lf 1022425977131155478) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563297027211302) (lf 127553684439066) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 2214797333) (lf 1080990361923141684) (lf 2214797333) (lf 2214797333)) (node (lf 114912724082829) (lf 15235317828) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 990906280384790596) (lf 8389501029) (lf 8389501029)) (lf 3506557)) (node (node (lf 56628003282983) (lf 16107143280) (lf 56628003282983) (lf 56628003282983)) (node (lf 8855446076609906966728) (lf 6124994650483552600078) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056439) (lf 1089660))) (node (node (node (lf 1155205) (lf 5637619740) (lf 1155205) (lf 1155205)) (node (lf 16174686383) (lf 1022401787203895308) (lf 16174686383) (lf 16174686383)) (node (lf 123160269340878) (lf 7969714098252183502870) (lf 123160269340878) (lf 123160269340878)) (lf 3293449)) (node (node (lf 3288604689) (lf 11677958190) (lf 3288604689) (lf 3288604689)) (node (lf 1026932878448541828) (lf 138003608715290) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 1044956070567280672) (lf 66528037642341) (lf 66528037642341)) (lf 3342681)) (node (node (lf 7969822190145161576596) (lf 13690896460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12322920481182758551622) (lf 1044959922616074328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 15571075176) (lf 7449927727) (lf 7449927727)) (lf 117656804573212)) (node (node (lf 7046766629) (lf 139646433132602) (lf 7046766629) (lf 7046766629)) (node (lf 12544308434414017740820) (lf 7010483402019495477262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389566517) (lf 112159246745676))) (node (node (node (lf 1187975) (lf 1117005965339246620) (lf 1187975) (lf 1187975)) (node (lf 31339638464533) (lf 1130485979371716622) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025179297) (lf 118757322850326) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 10134659219) (lf 1026916379263713326) (lf 10134659219) (lf 10134659219)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 118758396592166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506533)) (node (node (lf 1279039888305635348) (lf 16107044948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8781650092566125297862) (lf 78074720927756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856716849) (lf 1144009971790233646)) (node (node (lf 3959808043) (lf 1008918475039309900) (lf 3959808043) (lf 3959808043)) (node (lf 122609976631447) (lf 7969849201842958352398) (lf 122609976631447) (lf 122609976631447)) (lf 17114783959) (lf 125353386082394))) (node (node (node (lf 1812045835) (lf 126450683035676) (lf 1812045835) (lf 1812045835)) (node (lf 1564735) (lf 1022401787740766228) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 999900282681229338) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 10201768068) (lf 1008918473160097844) (lf 10201768068) (lf 10201768068)) (node (lf 15638012101) (lf 1022431476434206768) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 14899609648) (lf 1941707) (lf 1941707)) (lf 3359091)) (node (node (lf 2214830097) (lf 17046683738) (lf 2214830097) (lf 2214830097)) (node (lf 101553310987325458780586000) (lf 87970325725196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974965) (lf 13691297868)) (node (node (lf 1062946280492531852) (lf 1144039658134208596) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 103971162662587912732344344) (lf 127552879132686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9187586568371679461560) (lf 139646903238780)))) (node (node (node (node (lf 1597575) (lf 688156) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 1026943868665102432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696388194831515674) (lf 118757188632596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1148555360443678942)) (node (node (lf 783705509597364358) (lf 95665833541678) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 13624713411) (lf 124809469149206) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 8560081971703559094304) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 5972959257) (lf 139646433460276) (lf 5972959257) (lf 5972959257)) (node (lf 121510062301325) (lf 124809469542470) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 14765572166) (lf 16175177933) (lf 16175177933)) (lf 3408255)) (node (node (lf 783718705347707014) (lf 112156226453562) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8855446076609906933904) (lf 990874390923231246) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056419) (lf 113258757996602))) (node (node (node (lf 122887) (lf 139646432919580) (lf 122887) (lf 122887)) (node (lf 1450153) (lf 1022418279878557708) (lf 1450153) (lf 1450153)) (node (lf 139652943757518) (lf 91269531746326) (lf 139652943757518) (lf 139652943757518)) (lf 3195157)) (node (node (lf 10805715087) (lf 8265060175009817395246) (lf 10805715087) (lf 10805715087)) (node (lf 56630687899719) (lf 1022413883174158368) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 127554087092256) (lf 132506789404901) (lf 132506789404901)) (lf 3473755)) (node (node (lf 50031738724379) (lf 131955086458956) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912858300615) (lf 1859804) (lf 114912858300615) (lf 114912858300615)) (lf 16175194343) (lf 8321728517)) (node (node (lf 11342766245) (lf 1026943867054456890) (lf 11342766245) (lf 11342766245)) (node (lf 47834326425623) (lf 87970459942926) (lf 47834326425623) (lf 47834326425623)) (lf 16712114405) (lf 117656804573268))) (node (node (node (lf 1253509) (lf 6040485916) (lf 1253509) (lf 1253509)) (node (lf 1515577) (lf 1130491476929937422) (lf 1515577) (lf 1515577)) (node (lf 123709890896033) (lf 127553416003606) (lf 123709890896033) (lf 123709890896033)) (lf 3408175)) (node (node (lf 10403111059) (lf 9371972905825460846638) (lf 10403111059) (lf 10403111059)) (node (lf 5436416069) (lf 15235055652) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 101166881374256) (lf 909421) (lf 909421)) (lf 3457383)) (node (node (lf 4228128795) (lf 125358687682646) (lf 4228128795) (lf 4228128795)) (node (lf 8781650092566125265038) (lf 7969660049559096819724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577312605488510795824) (lf 9060384820)) (node (node (lf 11745452195) (lf 1117005965339295822) (lf 11745452195) (lf 11745452195)) (node (lf 8191327264458147414166) (lf 999906878945787918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466164312) (lf 9060712538))) (node (node (node (lf 13624254603) (lf 139646433181724) (lf 13624254603) (lf 13624254603)) (node (lf 8523341871) (lf 1022425976996937748) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 990896381961420826) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 10256777027746147745798) (lf 6040485940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1663051) (lf 1044959919931719728) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 114361557975096) (lf 1958091) (lf 1958091)) (lf 3375481)) (node (node (lf 10625756950164750401552) (lf 15033401440) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 132505178595533) (lf 96766418878476) (lf 132505178595533) (lf 132505178595533)) (lf 974947) (lf 1089626)) (node (node (lf 26941189316623) (lf 1144050653250650196) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709622509769) (lf 7674539170375017906196) (lf 123709622509769) (lf 123709622509769)) (lf 1040507) (lf 95663149137948))))) (node (node (node (node (node (lf 155659) (lf 1144009971319816220) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 8486529212276024311894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136904298930377) (lf 7674566191972782178324) (lf 136904298930377) (lf 136904298930377)) (lf 1711436586065756268)) (node (node (lf 13624369291) (lf 125352647884828) (lf 13624369291) (lf 13624369291)) (node (lf 1564833) (lf 1044959918052671508) (lf 1564833) (lf 1564833)) (node (lf 8707908163813707907236) (lf 999913476820959258) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211591)) (node (node (lf 117657945956486) (lf 8322236468) (lf 117657945956486) (lf 117657945956486)) (node (lf 13893214411) (lf 1022435875017654328) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 108864402407486) (lf 2056363) (lf 2056363)) (lf 3187075)) (node (node (lf 11208532131) (lf 15301836900) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556937) (lf 14899314700) (lf 123709085556937) (lf 123709085556937)) (lf 679987) (lf 16107044869))) (node (node (node (lf 1597587) (lf 15435874332) (lf 1597587) (lf 1597587)) (node (lf 62125695688745) (lf 9371981942711529554020) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810636) (lf 7010456384819777716246) (lf 1810636) (lf 1810636)) (lf 3416479)) (node (node (lf 1140973581) (lf 117659421818926) (lf 1140973581) (lf 1140973581)) (node (lf 97926090784102505085681668) (lf 1130491477735243802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 990899680899006496) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 14563877015) (lf 15033172026) (lf 14563877015) (lf 14563877015)) (node (lf 8117504253868195217548) (lf 124809335406672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 14899871824) (lf 1957999) (lf 1957999)) (lf 1105925)) (node (node (lf 1384489) (lf 1117005965339246650) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 7010456380421731205134) (lf 6107619411) (lf 6107619411)) (lf 2007157) (lf 123154362794042))) (node (node (node (lf 1237127) (lf 1117004865827602460) (lf 1237127) (lf 1237127)) (node (lf 16174686377) (lf 124809334849548) (lf 16174686377) (lf 16174686377)) (node (lf 193520556703776) (lf 990896381692985366) (lf 193520556703776) (lf 193520556703776)) (lf 3375389)) (node (node (lf 14026940557) (lf 927837189072076846) (lf 14026940557) (lf 14026940557)) (node (lf 127008023109831) (lf 124809469231136) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 990888686185218086) (lf 132506789388489) (lf 132506789388489)) (lf 3408225)) (node (node (lf 1269898) (lf 131955220676686) (lf 1269898) (lf 1269898)) (node (lf 131406606508239) (lf 15571116136) (lf 131406606508239) (lf 131406606508239)) (lf 16040911055) (lf 139647037456412)) (node (node (lf 15637749925) (lf 136347764326458) (lf 15637749925) (lf 15637749925)) (node (lf 122610110882003) (lf 91268994875406) (lf 122610110882003) (lf 122610110882003)) (lf 8523800679) (lf 131950455947348))) (node (node (node (lf 1646737) (lf 136347495596060) (lf 1646737) (lf 1646737)) (node (lf 16711622809) (lf 124809469083662) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976446263456) (lf 999887088541499418) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375413)) (node (node (lf 7748434236364146507923) (lf 15301640244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047159881) (lf 138003608813606) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 108863462883376) (lf 909355) (lf 909355)) (lf 3457387)) (node (node (lf 4228079639) (lf 139652339056726) (lf 4228079639) (lf 4228079639)) (node (lf 53331750412361) (lf 7969687071156861091852) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081) (lf 136347495333895)) (node (node (lf 1400973) (lf 8412724217184495861838) (lf 1400973) (lf 1400973)) (node (lf 1777753) (lf 114358739402766) (lf 1777753) (lf 1777753)) (lf 136905641238745) (lf 1035953267547095140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637570588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 1026943867054456922) (lf 105015240155279) (lf 105015240155279)) (node (lf 1117015867454570648) (lf 7010510426915794632724) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 208915598835820)) (node (node (lf 13758505101) (lf 1117024657037197340) (lf 13758505101) (lf 13758505101)) (node (lf 1515697) (lf 1022405086409916438) (lf 1515697) (lf 1515697)) (node (lf 65427854647335) (lf 122060555894810) (lf 65427854647335) (lf 65427854647335)) (lf 3457357)) (node (node (lf 2214797335) (lf 1117018059967332404) (lf 2214797335) (lf 2214797335)) (node (lf 13893197963) (lf 16845832248) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 14765506622) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 15369314469) (lf 15436054630) (lf 15369314469) (lf 15369314469)) (node (lf 132505178579089) (lf 81373390077966) (lf 132505178579089) (lf 132505178579089)) (lf 2007267) (lf 16643981317))) (node (node (node (lf 172037) (lf 17046683676) (lf 172037) (lf 172037)) (node (lf 1369155862660448272) (lf 1022395190134030348) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 140202833862863) (lf 84672461881366) (lf 140202833862863) (lf 140202833862863)) (lf 3211529)) (node (node (lf 2214731789) (lf 126455514972206) (lf 2214731789) (lf 2214731789)) (node (lf 918844288368394372) (lf 1022431474957811738) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 114359947362336) (lf 62129454243913) (lf 62129454243913)) (lf 3211609)) (node (node (lf 12416458905) (lf 16643981370) (lf 12416458905) (lf 12416458905)) (node (lf 8707854109071898083468) (lf 16846028880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 127557845188696) (lf 7584210991) (lf 7584210991)) (lf 112159246352412)) (node (node (lf 7046766631) (lf 125351037141050) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623812) (lf 8559982882616152113166) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121131061) (lf 139646903238714))) (node (node (node (lf 335889) (lf 1008919572671741980) (lf 335889) (lf 335889)) (node (lf 3959840803) (lf 15234859020) (lf 3959840803) (lf 3959840803)) (node (lf 123710025212113) (lf 108861718052886) (lf 123710025212113) (lf 123710025212113)) (lf 3522847)) (node (node (lf 1204243) (lf 963865983809404974) (lf 1204243) (lf 1204243)) (node (lf 8486466157489772093574) (lf 16845635616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136905372803241) (lf 104464745218086) (lf 136905372803241) (lf 136905372803241)) (lf 3375461)) (node (node (lf 18143888236557) (lf 737364) (lf 18143888236557) (lf 18143888236557)) (node (lf 131406606491847) (lf 6493893502061884063756) (lf 131406606491847) (lf 131406606491847)) (lf 16040714415) (lf 95666572001326)) (node (node (lf 8560118009301034123428) (lf 8486466156383682871372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122610110881943) (lf 96766553096206) (lf 122610110881943) (lf 122610110881943)) (lf 16712130791) (lf 1026938369496236039))) (node (node (node (lf 7379454317793767374980) (lf 1117010363385823260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104751532957843482) (lf 15234875406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 999895884634652698) (lf 1876195) (lf 1876195)) (lf 3309881)) (node (node (lf 83572884127876) (lf 5637619764) (lf 83572884127876) (lf 83572884127876)) (node (lf 15638012103) (lf 1022418282294476848) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 118759067680816) (lf 1958125) (lf 1958125)) (lf 3457393)) (node (node (lf 1288063580033433614) (lf 16107044954) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 53331750395921) (lf 7674566187574735667212) (lf 53331750395921) (lf 53331750395921)) (lf 1085498367919390896) (lf 475141)) (node (node (lf 15906250893) (lf 136347495645268) (lf 15906250893) (lf 15906250893)) (node (lf 66526963769431) (lf 14765113358) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521933528) (lf 1144039658604183652)))) (node (node (node (node (lf 1138823) (lf 475164) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 1144046255204073562) (lf 105015105872015) (lf 105015105872015)) (node (lf 1558312547387064394) (lf 990896381558767636) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1720444884832075838)) (node (node (lf 5301739535) (lf 1144050653250650140) (lf 5301739535) (lf 5301739535)) (node (lf 104465954111648) (lf 1022431474689376278) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777063) (lf 990882088712699936) (lf 131407277777063) (lf 131407277777063)) (lf 3490127)) (node (node (lf 3825410069) (lf 1117019159478976564) (lf 3825410069) (lf 3825410069)) (node (lf 121509793849485) (lf 1022431477910601798) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 14765555780) (lf 7315693645) (lf 7315693645)) (lf 3539325)) (node (node (lf 10846892702916925472774) (lf 139654083887216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8265082710607389065360) (lf 7010438366023221690382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023651) (lf 17046741118))) (node (node (node (lf 1220741) (lf 117653516009500) (lf 1220741) (lf 1220741)) (node (lf 11879702697) (lf 1022405085738827788) (lf 11879702697) (lf 11879702697)) (node (lf 139653010940118) (lf 990879889018322966) (lf 139653010940118) (lf 139653010940118)) (lf 3326217)) (node (node (lf 5436088337) (lf 139649654702126) (lf 5436088337) (lf 5436088337)) (node (lf 1026932878649892996) (lf 1044959918455324698) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 14765260832) (lf 62129454227529) (lf 62129454227529)) (lf 3359067)) (node (node (lf 1269787) (lf 13690945612) (lf 1269787) (lf 1269787)) (node (lf 12322920481182758551566) (lf 15235481688) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523735119) (lf 125353386082332)) (node (node (lf 3825606697) (lf 125351037190202) (lf 3825606697) (lf 3825606697)) (node (lf 12544308436063486509076) (lf 7674566188674247294990) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7852564565) (lf 1144026464598868044))) (node (node (node (lf 1253511) (lf 113258019799068) (lf 1253511) (lf 1253511)) (node (lf 64325255864341) (lf 1022401787338113038) (lf 64325255864341) (lf 64325255864341)) (node (lf 123710025113761) (lf 14765178902) (lf 123710025113761) (lf 123710025113761)) (lf 3260709)) (node (node (lf 10403094675) (lf 95665833852974) (lf 10403094675) (lf 10403094675)) (node (lf 5436416071) (lf 1022425978070679588) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 14765309990) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 17046683732) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8191291231262545068174) (lf 6051198665889813790732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695761) (lf 425989)) (node (node (lf 3154468875) (lf 9371954907919625748556) (lf 3154468875) (lf 3154468875)) (node (lf 122609976533143) (lf 990896381156114446) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975) (lf 126452897726554))) (node (node (node (lf 9597722763) (lf 131948912263196) (lf 9597722763) (lf 9597722763)) (node (lf 4228341807) (lf 1022405086275698708) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 7305766421785276301338) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 1237015) (lf 112158508154932) (lf 1237015) (lf 1237015)) (node (lf 14564335817) (lf 1022435874480783408) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 127555160834096) (lf 1941675) (lf 1941675)) (lf 3424627)) (node (node (lf 6509830173) (lf 125359358771296) (lf 6509830173) (lf 6509830173)) (node (lf 101553901350691461298454544) (lf 7010510422517748121612) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 958563) (lf 13691314252)) (node (node (lf 1433647) (lf 126452159529044) (lf 1433647) (lf 1433647)) (node (lf 103972048106303450790821912) (lf 5903633724897170210836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1121531562716496056) (lf 11677319196)))) (node (node (node (node (lf 1204363) (lf 14362001436) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 9371972933313251541088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696388194831515674) (lf 122060555845652) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1148555360443678910)) (node (node (lf 927820697673220230) (lf 11677417518) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 14161584323) (lf 1044959918186889238) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 96767761055776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)) (node (node (lf 5973155865) (lf 13690830906) (lf 5973155865) (lf 5973155865)) (node (lf 130306155323533) (lf 1044959921408114758) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974509) (lf 14899789894) (lf 1974509) (lf 1974509)) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 1008918473160097850) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8855446076609772716176) (lf 999881590177972238) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2056403) (lf 9060384826))) (node (node (node (lf 188423) (lf 927853678659469340) (lf 188423) (lf 188423)) (node (lf 16174686377) (lf 1022421578413490188) (lf 16174686377) (lf 16174686377)) (node (lf 1843297) (lf 8560081966206000955414) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 11879456911) (lf 918829989817319470) (lf 11879456911) (lf 11879456911)) (node (lf 56630687883331) (lf 1022425977802244128) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 6789149506826970382372) (lf 136904835916005) (lf 136904835916005)) (lf 3490139)) (node (node (lf 6107389979) (lf 13691224140) (lf 6107389979) (lf 6107389979)) (node (lf 122609573945547) (lf 2056412) (lf 122609573945547) (lf 122609573945547)) (lf 17114734831) (lf 9060712476)) (node (node (lf 11879653543) (lf 1144037459110920250) (lf 11879653543) (lf 11879653543)) (node (lf 65426780905495) (lf 90169483231246) (lf 65426780905495) (lf 65426780905495)) (lf 2023543) (lf 9060434004))) (node (node (node (lf 1384581) (lf 123151745450012) (lf 1384581) (lf 1384581)) (node (lf 1405154423310975000) (lf 1022413881966198798) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709622460577) (lf 7010483408616565243930) (lf 123709622460577) (lf 123709622460577)) (lf 3457327)) (node (node (lf 12013723795) (lf 1035923580129165358) (lf 12013723795) (lf 12013723795)) (node (lf 5973286981) (lf 1022413883576811558) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 990896383437815856) (lf 893027) (lf 893027)) (lf 3506535)) (node (node (lf 2214780943) (lf 126458199326806) (lf 2214780943) (lf 2214780943)) (node (lf 8781650092016033906830) (lf 990873291277369356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449) (lf 6040223749)) (node (node (lf 11745452171) (lf 113258019848270) (lf 11745452171) (lf 11745452171)) (node (lf 9076798002144061571222) (lf 107761669537806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164280) (lf 139646903238746))) (node (node (node (lf 10403045515) (lf 1080987063388209180) (lf 10403045515) (lf 10403045515)) (node (lf 17114325167) (lf 1022431474555158548) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 999903581216161818) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 118207768879251) (lf 136347495596084) (lf 118207768879251) (lf 118207768879251)) (node (lf 5302231115) (lf 15235153968) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 118759604551736) (lf 1958059) (lf 1958059)) (lf 3408249)) (node (node (lf 15100813465) (lf 139653010145376) (lf 15100813465) (lf 15100813465)) (node (lf 123709085573321) (lf 990896381021896716) (lf 123709085573321) (lf 123709085573321)) (lf 974931) (lf 15033491552)) (node (node (lf 34637904994319) (lf 139646433460308) (lf 34637904994319) (lf 34637904994319)) (node (lf 136904298930391) (lf 7969687075554907602964) (lf 136904298930391) (lf 136904298930391)) (lf 1007707) (lf 963865983540641820))))) (node (node (node (node (node (lf 548875) (lf 426012) (lf 548875) (lf 548875)) (node (lf 105015240155307) (lf 9150621006130030886998) (lf 105015240155307) (lf 105015240155307)) (node (lf 136904298930329) (lf 7969714097152671875092) (lf 136904298930329) (lf 136904298930329)) (lf 208915598884980)) (node (node (lf 42333143965709) (lf 1117019159478976540) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819308721) (lf 15234924564) (lf 12819308721) (lf 12819308721)) (node (lf 9003056068993060733092) (lf 114359544709146) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743)) (node (node (lf 117657878806662) (lf 123153624596532) (lf 117657878806662) (lf 117657878806662)) (node (lf 13758980291) (lf 124809469427768) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 990906279982137406) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579145) (lf 6124985643284297842702) (lf 132505178579145) (lf 132505178579145)) (lf 111830139851395718072385586) (lf 16107217008))) (node (node (node (lf 1597603) (lf 16107044892) (lf 1597603) (lf 1597603)) (node (lf 62125695688721) (lf 1117018060235931748) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034196172) (lf 7969687076654419230742) (lf 15034196172) (lf 15034196172)) (lf 3514795)) (node (node (lf 2214731791) (lf 11677679662) (lf 2214731791) (lf 2214731791)) (node (lf 97926681079912863791333380) (lf 1022413882771505178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 990900780410650656) (lf 62129454243941) (lf 62129454243941)) (lf 3473751)) (node (node (lf 10805780629) (lf 15301640250) (lf 10805780629) (lf 10805780629)) (node (lf 8707800064226900869260) (lf 124809469624400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 127557308317776) (lf 7584211047) (lf 7584211047)) (lf 3489890309)) (node (node (lf 2751782949) (lf 113258019799098) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 7969687072256372719630) (lf 14430134467) (lf 14430134467)) (lf 8389599349) (lf 131950455947322))) (node (node (node (lf 1368199) (lf 112158508154908) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 124809469067276) (lf 16174686353) (lf 16174686353)) (node (lf 1585320401054597152) (lf 999903580947726358) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440925)) (node (node (lf 11879587985) (lf 1026916379263664174) (lf 11879587985) (lf 11879587985)) (node (lf 7896134315035445444742) (lf 138003608764448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 96768163708966) (lf 136904835899593) (lf 136904835899593)) (lf 3440993)) (node (node (lf 10403070090) (lf 136353267253326) (lf 10403070090) (lf 10403070090)) (node (lf 122609573945487) (lf 16846225512) (lf 122609573945487) (lf 122609573945487)) (lf 16040911023) (lf 95666437521454)) (node (node (lf 12416589993) (lf 927853681746493516) (lf 12416589993) (lf 12416589993)) (node (lf 119311441748119) (lf 7305703364793423233038) (lf 119311441748119) (lf 119311441748119)) (lf 8523800663) (lf 136347495596039))) (node (node (node (lf 1384601) (lf 8322187292) (lf 1384601) (lf 1384601)) (node (lf 136351858360472) (lf 138003608616974) (lf 136351858360472) (lf 136351858360472)) (node (lf 1013430876934635680) (lf 87971265249306) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424565)) (node (node (lf 1220629) (lf 16107044916) (lf 1220629) (lf 1220629)) (node (lf 13490512069) (lf 1044959919260631078) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 990906279042613296) (lf 811051) (lf 811051)) (lf 3506539)) (node (node (lf 4228079631) (lf 15033172058) (lf 4228079631) (lf 4228079631)) (node (lf 62128917192783) (lf 990876589812301836) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 8321925125)) (node (node (lf 1450149) (lf 1026933973060452430) (lf 1450149) (lf 1450149)) (node (lf 53332287348821) (lf 990910674807488526) (lf 53332287348821) (lf 53332287348821)) (lf 136905641238713) (lf 1035953267681312868)))) (node (node (node (node (lf 1138821) (lf 6040223772) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1117018059967332442) (lf 131403519221903) (lf 131403519221903)) (node (lf 1117012018962432152) (lf 7010555462912068419604) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1720444884832141422)) (node (node (lf 918813498284261508) (lf 131949717749788) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515681) (lf 1130491477466808342) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798918) (lf 14765211674) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)) (node (node (lf 3825410071) (lf 125352647884852) (lf 3825410071) (lf 3825410071)) (node (lf 1679437) (lf 15235268670) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 14899724350) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 1026913085091496068) (lf 139653412798566) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132506252353737) (lf 5682272792713718054926) (lf 132506252353737) (lf 132506252353737)) (lf 2007251) (lf 16644087928))) (node (node (node (lf 303109) (lf 112155286781980) (lf 303109) (lf 303109)) (node (lf 1450159) (lf 1022398488668962828) (lf 1450159) (lf 1450159)) (node (lf 140202699579599) (lf 7010483406417541988374) (lf 140202699579599) (lf 140202699579599)) (lf 3227913)) (node (node (lf 3288473613) (lf 131953073193006) (lf 3288473613) (lf 3288473613)) (node (lf 8412634141899923931268) (lf 1022435873004388378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 990910676015448096) (lf 62129454243881) (lf 62129454243881)) (lf 3227993)) (node (node (lf 14563942553) (lf 1015866) (lf 14563942553) (lf 14563942553)) (node (lf 1695823) (lf 124809335472216) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 1818844) (lf 8523735143) (lf 8523735143)) (lf 113258757996572)) (node (node (lf 3288670245) (lf 136347495596090) (lf 3288670245) (lf 3288670245)) (node (lf 12544182333624451366932) (lf 84671925010446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8389566565) (lf 139647037456442))) (node (node (node (lf 598033) (lf 1026933971449659420) (lf 598033) (lf 598033)) (node (lf 12013813906) (lf 1022398488803180558) (lf 12013813906) (lf 12013813906)) (node (lf 123710025212065) (lf 990906277297782806) (lf 123710025212065) (lf 123710025212065)) (lf 3211553)) (node (node (lf 1543675923) (lf 963865986091106350) (lf 1543675923) (lf 1543675923)) (node (lf 8486466157489704943750) (lf 1022408385884373028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063176) (lf 108862791794726) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424613)) (node (node (lf 15944730714125) (lf 15033172052) (lf 15944730714125) (lf 15944730714125)) (node (lf 122609439662223) (lf 7010402336126691033100) (lf 122609439662223) (lf 122609439662223)) (lf 9372026984762097385646) (lf 963865986829303854)) (node (node (lf 1400875) (lf 1026932871938129996) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 7305739393590442262542) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775) (lf 1117010363385823237))) (node (node (node (lf 1138699) (lf 117656066375708) (lf 1138699) (lf 1138699)) (node (lf 11585104749883086422042) (lf 9530466318) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 8560081968405024210970) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 83572884127876) (lf 139646432919604) (lf 83572884127876) (lf 83572884127876)) (node (lf 14027399365) (lf 1022424879364341808) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 122060556075056) (lf 1941731) (lf 1941731)) (lf 3482023)) (node (node (lf 1318945) (lf 16643981402) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 7969714092754625363980) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367650955440) (lf 1089594)) (node (node (lf 1351821) (lf 8322236500) (lf 1351821) (lf 1351821)) (node (lf 53332287332425) (lf 1044957168870948878) (lf 53332287332425) (lf 53332287332425)) (lf 1121531563521933496) (lf 1144039658738401380)))) (node (node (node (node (lf 1204359) (lf 13690830876) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 139646433460314) (lf 131403384938639) (lf 131403384938639)) (node (lf 1558312547387064346) (lf 104463537258516) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 14093884496544902529086)) (node (node (lf 5301985295) (lf 139646433460252) (lf 5301985295) (lf 5301985295)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 91270202834976) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 5972893717) (lf 1117024657037197364) (lf 5972893717) (lf 5972893717)) (node (lf 121510062301381) (lf 1022435875957178438) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 14899773508) (lf 8389501005) (lf 8389501005)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 16644014200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8855378520966094717072) (lf 7305586271203111387150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023635) (lf 112159246352442))) (node (node (node (lf 1351813) (lf 131948912001052) (lf 1351813) (lf 1351813)) (node (lf 11879702673) (lf 1022407284762116108) (lf 11879702673) (lf 11879702673)) (node (lf 139653010940110) (lf 999887088273063958) (lf 139653010940110) (lf 139653010940110)) (lf 3195149)) (node (node (lf 5436219409) (lf 1080959575597203502) (lf 5436219409) (lf 5436219409)) (node (lf 1630279) (lf 15234973722) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1044957170078908448) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 3959660571) (lf 123158993305676) (lf 3959660571) (lf 3959660571)) (node (lf 12322920481182758518798) (lf 16846094424) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8523735087) (lf 126452897726492)) (node (node (lf 7046832169) (lf 131948912263226) (lf 7046832169) (lf 7046832169)) (node (lf 1761367) (lf 990879888481452046) (lf 1761367) (lf 1761367)) (lf 7852564533) (lf 113258758045774))) (node (node (node (lf 1384583) (lf 1144027563506122780) (lf 1384583) (lf 1384583)) (node (lf 11363716797751741530132) (lf 1130488178395004942) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709890961617) (lf 1044957169407819798) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)) (node (node (lf 12013707411) (lf 8412724199592309817390) (lf 12013707411) (lf 12013707411)) (node (lf 5973286983) (lf 1022431475628900388) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 14899527718) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408231)) (node (node (lf 2214813719) (lf 14362034262) (lf 2214813719) (lf 2214813719)) (node (lf 8781587041621250719886) (lf 7231790286609372577804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 62129454063665) (lf 1089588)) (node (node (lf 1433771) (lf 1035940072803582028) (lf 1433771) (lf 1433771)) (node (lf 135804653068439) (lf 999903580410855438) (lf 135804653068439) (lf 135804653068439)) (lf 2039929) (lf 8322236421))) (node (node (node (lf 10403029131) (lf 136347495645212) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705583) (lf 1022413882368851988) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 7674701303260138422298) (lf 57731139018789) (lf 57731139018789)) (lf 3506491)) (node (node (lf 5838675991) (lf 1144026463994478644) (lf 5838675991) (lf 5838675991)) (node (lf 15638077641) (lf 124809335144496) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 104465953177656) (lf 1958115) (lf 1958115)) (lf 3473779)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (node (lf 101553901350691461164236816) (lf 7010555458514021908492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 958547) (lf 13825531982)) (node (node (lf 26941189349415) (lf 1144046255204073556) (lf 26941189349415) (lf 26941189349415)) (node (lf 103972048137830297584074776) (lf 7969669061156398088212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1121530463204868280) (lf 918829986595848220)))) (node (node (node (node (lf 1335435) (lf 737308) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 1080987064193646688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15034196172) (lf 14765162516) (lf 15034196172) (lf 15034196172)) (lf 1148555360443547838)) (node (node (lf 927837190414786694) (lf 112161863598126) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 13624729795) (lf 15234940950) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 101165807632416) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749)) (node (node (lf 10268893333) (lf 13825065018) (lf 10268893333) (lf 10268893333)) (node (lf 121509793800333) (lf 15235334214) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 127556637229126) (lf 15906676941) (lf 15906676941)) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 112158508154938) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 82472901722126) (lf 1728595) (lf 1728595)) (lf 1859795) (lf 117656804573242))) (node (node (node (lf 319495) (lf 112156226453532) (lf 319495) (lf 319495)) (node (lf 1450129) (lf 1022425976460066828) (lf 1450129) (lf 1450129)) (node (lf 53332287299617) (lf 96767089967126) (lf 53332287299617) (lf 53332287299617)) (lf 3277079)) (node (node (lf 14026940559) (lf 9371864819434403758126) (lf 14026940559) (lf 14026940559)) (node (lf 56630687948871) (lf 1022431475360464928) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 96768029491236) (lf 136905372803303) (lf 136905372803303)) (lf 3539291)) (node (node (lf 10403070090) (lf 117661569302606) (lf 10403070090) (lf 10403070090)) (node (lf 114912858300559) (lf 1859806) (lf 114912858300559) (lf 114912858300559)) (lf 16175194319) (lf 139646432673797)) (node (node (lf 12416524455) (lf 125352647884858) (lf 12416524455) (lf 12416524455)) (node (lf 12618104419557713788998) (lf 6789149494732342476814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523817079) (lf 125351037140999))) (node (node (node (lf 1646725) (lf 125351037141020) (lf 1646725) (lf 1646725)) (node (lf 11511308765289616048152) (lf 1022431474152505358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1013431976714764496) (lf 7674566195271317061658) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244337)) (node (node (lf 14161207443) (lf 1080959576402952238) (lf 14161207443) (lf 14161207443)) (node (lf 7047028805) (lf 1022424878693253158) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 104465416306736) (lf 893003) (lf 893003)) (lf 3342697)) (node (node (lf 4228128791) (lf 131955757547606) (lf 4228128791) (lf 4228128791)) (node (lf 1712209) (lf 81373255860236) (lf 1712209) (lf 1712209)) (lf 132507192074417) (lf 123154362794036)) (node (node (lf 11879669925) (lf 1144027563506171982) (lf 11879669925) (lf 11879669925)) (node (lf 9076770979996205891734) (lf 999907978457432078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466033208) (lf 139647037456474))) (node (node (node (lf 11476787339) (lf 123153624596508) (lf 11476787339) (lf 11476787339)) (node (lf 17047216302) (lf 1022435872601735188) (lf 17047216302) (lf 17047216302)) (node (lf 134705543946405) (lf 104463939911706) (lf 134705543946405) (lf 134705543946405)) (lf 3195205)) (node (node (lf 83573018345606) (lf 8322187316) (lf 83573018345606) (lf 83573018345606)) (node (lf 6107537483) (lf 16845766704) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 14765457464) (lf 1859787) (lf 1859787)) (lf 3424633)) (node (node (lf 15100813457) (lf 126459138850916) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353743) (lf 104463000387596) (lf 132506252353743) (lf 132506252353743)) (lf 974899) (lf 15301910628)) (node (node (lf 34637770711055) (lf 1080981565830021206) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709622509721) (lf 990876590349172756) (lf 123709622509721) (lf 123709622509721)) (lf 1007675) (lf 95663551791132))))))
set_option maxRecDepth 524288 in
private def p19622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388e29b8ddb8bf2376a710c58f078e17c270fc7190e2e36c23f6c75704e617e401c85050b661dbc3bf87491816144c6b64753807214143a987ec9c3b16bc2898e1b8bf2181270cc5cb1549385e1808d3a9c2b053c5514d418a7e0dfc1ad46078bf2181a605c1d31a812dce6058b73029e319a709c53f06fe15b2703c4bf0a7615aa702c3a5082d376e3028d819b02376a701c6ef0d251d4e28985b30bf21eb43a981d3049609a46b6cd6d0cdd37ee12785a2966f1c8c6d84b21806600dc11981d703e52be627e856c95cb10a423241a7834e2b9a045c05115ca022a552c53d0c392a3e01980370ad613f40f94a8b8b9e0ff42f64a578a8208e42b5450588da16ec2618480886310c401980371c0a141452b856703e51b4637786d094af13e452b4a678a5e123a52dc6f90c5e01421bac3751bf60142218c4f90862295e120856c8d9f1b3c380870e94a7048c036474f8e9e299c52b83d502ae294a3a7c15d02b22a2c1ea8ab2818f381c06385f08e972b1c5528a5b07aa058c54740c7825a031a218ce051c061d2c2c9858b086217c42b386f3166e2bfc2ce85930a0a13e40228043008e01245508a7115d6087459083df03f60ee43a746ad8d5a18ee383863a95cb18dc31647e38ca205ea218c4310e970e441c687e28863159c266843108a2383c0218a6715ca011c27c8505008608743a58af895cb011c57244318fc60dec21884f900861414023821d15fe29c4575874b83f61d2a218c60100da100c2184e11824a03fa707c4071c1b0e4403646e38e1a1b8a705c24b11d11bd638086f50b0d36762e2852f06ae0adc30b8d9d091d36262e483bf1b12123a31bc7070c6d38260558d7c9c0f04bc063c0c700d9381627c82410ad5380e2c984f90b16132c2b48e0185ea17b26ffc0c900d91f8e20f8b3c886310c45a047e18d360ec2318c7e10fc601b21fcc3f900a218c43584dfb9bf618ba6fec3770d5f1abc6fdc6f90d2d37e63f687ef00d937de05f806c9beb04c4036414584720a520a1c145003a050a123c247048a01b26f8c2330a82087a6b2cd3b0b62359220ec26d1be210726f9c175088937c633c867d0d7d37be30085d10a8618726f6c4451aaf355c35a4deb8e021a926f4c6cb0d29379e09881c7019601b26f2c67d0cf1378e117821a9bc308bc10f4ddf8dde1b6a6eec2c50939376e38b866f0c2317ec308857f04d137666ac87089baf17fc09e84189bab1c343624dd38b8a14bc3074dd1817a02726e7c2bf091d366e3648d9a9b9b01f40a04da986f60d5a371c6b70dc636a26e5c3a50829372631880509b8f025c5f8466d8d8219b26e2c3a50781370e29486289b8314a43074dbf8a8215b2372c6e509d536f629e861a9b77174c30d4d95857e347247ec5b111f91896312870a9ad717f417f85171b2918a62fe86c91b361ad430786290ae635aa6dcc7190d69366e2fe8419082e138c6cd4db782ea32e230ac5fb0c2936d603280690301359e29e86208d9317e438b871b0c52189438486b71acd189e31386c8881b036c0834409884634ba1f0c40900d210321edc3e10b2e0f6a6d9c5fb0c0636346d8c5fb0b8a14bc3084daf88d6124a6d6c46f0a8a0b142ea84a28c1b16c43064dab838206ec2414d9189fe01ac0e081bb1b2106762378473033936a620a858109d51b8631486e109d5369e30584eb0e121c643704da58c4e1af26d1c5171aa717ec6d186030e1218a435a87171aa5368e18085350bf615cc2bb860f073210526d0c70d0d6d367e307839987321ada6cecd8b0e39366e2be860e9b3311c423980289b2f171c307468d8dde1a326cac71b0c4a1adc38b86290e12180c2bb84149b2717ec3084d9189e60c1418582ad0909363e38486290e2e183a6c6cd810e2d362e38086d89b131b6c37786a69b0f13ac35d86ef0dc9183e2fd860e9b0b1ad46c0c7190e11080e2fd86171b02080a32ec6ef0cb9360e2fd81d304ee081430b8d818cba1bbc38f41018142027c00e8061020135fe0cd8547033d35f613080510cd618c637486309af30a6416440d9806e06ec0c2818e81af036406b85a281e700d407943cb878a0f2c2d14497892e0bb46bc434986920a7c1634d7b860a14226bcc0471af103b606a80ec9af3067c01382ca9aef0124176806c9aeb32ec2ab8cac9ae706ec0238185033d000e02381bd03410006003800300020144160862b0d071c143414d718c02172c6b14d6f8bf235a420c826b0d6a15e46b6c6291ad71c243054d698bf219bc33b86290c4e1c2435e8d67882e10642bb8d6589be182a6b1c54b04fa18726b0c275012e05aa379c26304ca01b226ec4dd0c161c24314866f0de609a4273858689bb1374270858704d21bd438086729abf034c0784d5d80c2102a6adc68f09d6189c3734d598e3219ba6abc7190d850e66312871a87270e4c03283989aab11b42404d538bf614d4180860f0afa10526a8c2f10bd9353e09e82709a9b17ec6a64d438bf6350a6a6c6130c2a15cc26d86049a9709ac2bc8d3e9a9317ec09b8d439a8618a438486070ae615e4309826b1a8f1c6c6a2c70d0ce1350e2fd866f0e2e09ac2bf86129a83092c1344d3f84da13843024d3d8bf61ad435b86290c4a1c2438d860309b6183a69dc5fd0746105269cc29905ce16ec1584d378bfa04f41364d358e321c5a268c6270e41133e267806b09a1) (ReplayFast.packedGroup 6 0x1b6445287190e022f1437d871d02d2176c6d883ed132a06344bb429f8d2a0cbc4c4846b115e257c3c48785020a33a457f8c3f114a03dc5e6829f02d2024c1ba843d031a089c4ca8ce5069236721bac99112be10444bb83ed19d907de4c8898912be1724457853308d604140fc81fb06ea07dc4ca8d6d0e2e1c7c38c86ef0df61b6c2ed83b9091d07de34a899112be18040c688a5082225dc1f68bea83471724299846b168e2d1467a8c5b114a2fcc0fd8cd90922068c36a80270e320b2c37d8d1f0772176a0c6c601085a186c14f8595114906264c98787031a07dc2498cc715fe2bf40d08d73034606240318cbf004e14243118d91060a2604157847719c5124e2eb895f0f121e1408281b70926018c05181a119a2332461d82e30dc5124e0db85d7094a26244af85c9115e14cc23585f90f121e14082862f0d2a197c4ca827b1ada1c7c37786db09260adc16c878d0346007c04d8357060a25b46b5893a8f1b334461d870b816e1b8e07b8d7c8d2b22bc4af8989059a251404f80970ce30afc5f0462f8bf222bc4c48b0d19922c2c31781a30312142432f8305132a25b449d827b1ad635b2311c8af12be26241668945013e025c15f8bc6801b188c006466f816e089a32fc5f50c02172c30d842d081518be457895f13120b344a2809f012e0afc5e741f7831a07364af8991081e1e1c0e685d919a635cc0d18cc3004603bc47382531835073667e83e912a506364c489930f121e1408281ad091606342eb81cd19e6336c6748c3f19ca043c17182cd069e38245e641cd894a17d41f289890916257c2e488af0a6617e40fb81f9039a26546b6871d0e021a942d6c3bf074a25b22a9c175104d07362fa83e50bf2257c30085cb0c3617bc2dd89810816254c289842d074225144b683bf06021b8c351418d9312064425287871322089425481cd031a26021bacb9f153e2a84452422589ae16b4112806d06ea264426b88e886eb26441ba8105034222bc2a98cc90bb2103c6694553931212c44af81b70146122c0fd84af0bb2154c317811901ee30e2317c7890f0a1816028862f0df2197c116455381762f845f582cd0822114c14f44af97a233e4166834f1a010dd64c881050bf2068426b85a71312257c45785c118b633640fd81f917e638b405d83e51976176c0ab86fd0e1a1c2c3388d3f1255089e16a8374844b06842a9860500c20424458898b0f1a1e441128cf5095a12bc0d08cc719d2122c67282cb0042009404d8107179a02ac33742259796089c11281fb0d2a155c2568d7d19f51a566938d0317e635f404d82d500420b2c68f46058aa60684082806d014622c44c5878d0f22181467a84ad095e19be66d866f187d181608287910f1a262c0518bcb044a07ec3028557095a33ec628866f821e35f2302c10512c2103c71645538342154c03086050d2a04bc0928c9d187e05740ab8bcd175a31c2302c061179622b4302840d024219bc08348ad8956155c4568b2d165607ec5f288a5813601fc450c0810a111816030850f18b622841f2812f1976181445681fb02ae2fcc5d68c928c0b169c2fc85c10c09228645281f911420a1468848a59a5a316c4528e2d07da0574454817d1ae9154e0d0806d0aa623a620786948aa704145e585530956155c4568c5103f62f9405d8d7502ae050c6434553820a169c28785f90aa622b44ae81fb0b8638b41f286058bb61bf4386870b0c09154e082855303f62fcc05d88a19976316c0ab81431925154e2e08d270aa604145a185a7114a23a41f284110bb61c0c37d86ef0e321b6c38b8dcf114234cc6e0842d116923a64528c5b1c5a34b40ae83ed1aea05fc454466f91d232ea2d6c1a109ae19bc4c985ad132d2f2e66c855719a116b603085ad0d2a04bc092898d095630f464d815702ba31bc5e58bad80fa026a2d6c061116626342558cd903f607e42d6840d020e007404d892f105604dc5d645ad931a12ac2d6896291d3007404d8bf302b2324a337c1a109ae264c3378997131a12ac67a466f932e0414459898d12c612ac66c81fb03f216b671683e5125e17fc25585c911d216b4605866f0e321bec2ed4e2d98b634b45f983b91a66347c1a782cc8d2b33d467685d919b50a7e1ad8359053e0b2a1d3c3a7075200a230bc52f092113462fd8535066a185c2688694867f02fc19f8e2c9c63075c05f80c5043a35cc0f9433b86760a7c1644e2f8b1a16542f64e2d81020272715c043008e0872714c5bb098617b2713c5fd0bf6285a6eec5cf0a7e11bc25f8ddc9c4701241ed4d6d8a66171430b4d5188e614040c781f2994311a42358a22992b090c1c14c1599ae07ec5f844818b7635442404b7d8b9e0f742c785f091bb14dc29788dc8bef329423b8c948beb17d42c485f696cf2df460a815119412cde0a5815116cd2c8620183de8fdb100c1ed47dd80ae00640c7476b98c630d40b18bb68ec3005400b81408eb314fc1bd856c870714fc1c1856c8e8f2c843a347538cf219f459b47418bf235b2305c5f90e82182c38487190cde09bc09d87dc8e8f10c43c980390a0a1fb470c87530e8e1d843ac876b0a2616bc0e98e228ea710c43f687530f25388e13b8e228ea700e4282877f0ea61d22712c4491bab375438547539c321d4c3b782770f291d4e28985b31c3200cc01b87530a6e09040f981cf1bb61dba3f6c7ed0f25)) (q (ReplayFast.packedGroup 6 0x347c24782cd1bbe10b4381897709230fb42ed434d83a609c2101c5a7000626244af85c9020a22bc299899504f61ba438f871d0406377c35984910cbe12a424589810e960b341a6834901f2077c2858db283bf11b46aa84850b16077c284474b915e265413d8d05189a1d2c1458be102ba32a232fc5c9091e176c1dc8c5a89d7072426b4491915e265413d8d0f18b21d2c1458bf103ab057465c41d18b9603de2a48504801b17e4049898912be1724457853308d61e2c3c287890f0e1e342e580f7128a152432f84a50392134c4b6806d0b760e9405180bd0be20f9438082b705760af41ab82fb060a1b2c49d86bb0d72369428b8ddf1bd613ac2488dc503aa07440c9800c81ef26244af85c90a660afc04b80f7095f129425747dd92be22bc4c485050a920b344a282bf012e2f7c3c8c0bd013d1d664ca827b0eb1080e13d8223199a080c61d828b02ba325a3c6c8af132a09ec4c487598dd21c6c3128da112da1bdc4a9474f8272209a1aac4fb06a91d2e3c58787017a08ee11d806c81271e2c049471999a6122c68c44939a02176469540f985320b2a07bc98912be0afc23586ef0dba37a4249400d81ee03e4006862a8e2f0fa42ed470d92a625b4385c2ff1a75022e015808a883b17fc20e44dd8bf21372383c043114908c61188e308e0b11b46a8470188d6362237fc74f0e951be61c78e0e8def17e46b242038a6e080a240c46d09011bbe2e48dce8ddb17fc6a746e98bf635b2373c5971c411b962ff8c0a8dc711ac53346df8bf6381236ac5cf16411b2e2fe8dca82030114080426d8bfe09b223cc46908f1123e235848e831700bc0c542a780620a9a152c03105490226015808881f700f407d4197807e065a0ccc03f0331065601f8194855300c415440eb805a03aa161c04105850b0602082c08c2717ec309449188d61242350c7190da91a1e38c86a08cab1ba432a46618dd21982340c6e90d0d19f637c86808cd319f4334464d8cfa1932354c6cb0d511a3e365868e8c931b2c32446db8dde1b92360c6ef0dd91ace38086fe8ccf1c04333469d8e021a7233dc67b0dbd1a6633d86b28d1719ec34c467f8cf61a2a331c6c10cc5196636086588caf1c1c33f400d8e0a003231ac7050cad161e37b858689d71b9c27540518c6a0142319c63300a118b631680508c5718ac02846798cf219f43918d928d6f09e409e826b0b0a17ec13684e90afe13946c9871b0e1a1adc20d42698bfe09a2138c5ff04e109ae2ff826a84df17fc13746098bf2182220cc5fd083110562fe8414882f17f420b441b8bfa106a23dc46908f50cee024833a8db3147464a46bd808a384235ac6011c311a9e3008aa48d4b010c6e846938a361d62337c1d71be118be3008d668c4718046de46218c0236ea30fc0471afd18762368daa8c3701246bc440d808a103230bc5351b2d0d260248348892f070424b40ed806a03b2301c6011ac5066e023819a833f011c0cf42cb80920b2a167c049059d0b2602482c8858f012416342cd80920b322eec6010c3d16b6300861c8a9f180431045058c02186a0d0c0470341023e019808e81e300d407840a180860282251c46f0945128601a8d5e820701140814107808a041a082c0450209027e021809e8137010c04d409d80860272077c03501dd03fe02280fe890711b4241448788da121a24fc46f09411276237849e891311bc24e418f806e063a157c039055d0ab601c82ac856700e415942b180720ac215ac03905691216236848486eb11b4244433f80860cfa14fc5f91c4d089601b87dc839b1464282419d808e06720c6c0391a71024e4c9809312be25b428585f90a42148c4c0893b0b5e0bfc3018d851b95062609e8d691a6d024e4c4895f0b9222bc4c98105031207340c689950a9e09ec6d8871d0e021a9404984a50bea0f942d681051312257c0e6818d0a9e024c24582b7115e13ec2e48533044a02441aa84a50bea102c22985dc844b26544578d831255024e457899504f636c438f86ef0db6175c2e4853308d61e243c2848f0c2e0aec0c9822519b630fc67980f706a22f340498d7c844b1e143c485d7115e265413d846b1b621c7c37786db0b92185c0c98533091e0aec112878703f60a7c4c084c900da028c1ba835117a21b8c5cf45dd84fe0a52257c95f0bea0f944a983a1077e1a9c377869309270ce4113c30112d907364c4895f0b9222bc299846b0f121e1408289910b4e06344ca854f04f636c419787170e3e1c6437786fb0db6073424785db0bba185c08e83b907da064c628866f187d07364c488af132a09ec6d8871d0e021a940e68991131212944af85c9091623a40fd84af0bb216b20c6c8af12be26242a482cd128a1a5415f806319ca34740d08619199e07e468241899312264c0c4818d034604143c2878912be175c457899504f611ac2e48db10e3e1bbc36d8617032614cc24782bb044a373c3c3829f130213240368227087a028c21a837598b21b8c6804227814622bc4ca827b0f121e1413f8c491a1203dc113429f8a2616bc6d942259a4e340c67a870b18b5068e0d1895e83ef050c63841a38c02172c4b683a50c3a09cc2fc892b027a105c35a86bd0e321b2c38486771a9506360c4898912be1724457853308d6264c2fc8787020a264411285a700c6069434a81a3099e0704236829f03ee12445758c3b0daa) (ReplayFast.packedGroup 6 0x32061a283ff1322135c637c4931a6531363018c4d131210b45a34c4d8c06000c030806713122514640899109ae1e344af82cd057e33e468f85d91a3204bc0928ca9189a05740ab8c6e8f1b2624215878d132932063018003080e019c2fa84d30b7617c42e58345087530f64af896d074a25dc4c883ed0eb1180e301895f12ee25b44a983a5175b0f9c3acc8270def05d409c8bac8dc7368431286f68c072624001806700c20d144c884d7168e180c5ef870d115e027c6e389448c07174c2178603128a262445781a1013e025c5e28bd117e6122c2ec8be107922faa1a2c5cf00ce100c2fa81df0be1000e4c48003068a32045e589950dc6257c5e78aa10a9a25b46e9871b1b420e943ac82b712a61c2c61e46e3800632043718bcb132a26245a08b3f1ba62d0c4b6871b1b42264c3a589450a9a35ac49d83050a3e32560eb85088dc71b8c640c98912da32044ca8c9512be330e6e98c9b8e36368464bc74f0dbd32564c48c81132a0d143c6cdd30e3636843c64c81868a000c4c4878b0f0e10b42158945059a04144af82bf19023132352c07d0d49320613e8c0b1a0a0a540b4816502fe31be5f08c8118a701f404e4c3d927630ee1bc830506a5306e2a58a678b961412371c3451312299c2e783fd132a17d438185f10b8a129415b85a50b761b8c4c989810dae144c60ac6251c351d662e4871f0eb21c72605c237046a01b23accddf1bd61b8c1df84a507ca17d21a2c3450eb2000c1a28989181607445a34c0b93122f3c5a38bdf8a9618825e7c9451312257c1668d94979709f45bec54b0a9d0d161a28b7d0822257c4bb899112da0fb44958bc7828604f46454b7d868a2df40014bad882e355c2214b7d9ae210d21a2c345131210bc5a3c995115b25b46e9871b1b42254c1d188a58e9e105a1a2c345086d12be28b8e1a868b25144bb80031312089c4af82cd057e0d144c8841107da34621a2cd710005089e2e986028347074c4564003800622bc4c481a3095e089c1bc893b068a2a84386899504f622925a1c9911312260426784a91a652cb62d384d09543257c4c88953081e0fa469544d18a2e1344374cd851c350d16216899512da09ec374871b1b420d12456ce1b0ce337641364227895e000c1af88af1312251404b8227132a17e45f8842b12be0b3433845f9817e027a299ce030d7512be0d1800306be22bc4c48977095e14cc362870d0bf11d664bb899112a6104c1f88d2a8e1b152431046c592ee26444af841107da34aa299c35f115e0d1c299469587e21102348c0c9030114ce4bb85f912ee2644217810512be10444b683ed074a2fac629844102c61b146d08416895f264445789890736251403180bf012e068426b8bd1178a2fcc5f885d909162fac5f083c90821068e001835f115e26240d184af132a09ec3748227128a0de449d871b1b421c321a2c70b12a5068e00189890a66068c0e888af132a09ec37487210c4e25dc1af83448347068c4c945538c4e11020d1c0030a6625dc1af88af1312154c0d185f9932a09ec37487210c4e0d166f988268347000c1a281a28aa710bc3ac453392ee22bc1cd8945019202fc04b8553177513461d284c985fe1052113c27b0b8a025c11384d0895f000c45789890b96299c25789450a9210b428244af92be17241af8533012e0afc19b86911b1612bc24741778bf2074c6d3400380061a542e9848d085605dc4c9448d915e14142a48945012e2fc404f80a10176007403e8cb901fe0d96648815718b105de0bb869500060d944bb85d3115e141469284ed09f615244a2809706c22fc449d809f01720c9c30d84130e050d964bb81771322169c2fc89890b821a54001846b085e25144b688e712a6104c1f883a31c2e33f435c869d0dea09441d8417782ee264a124c09717d9064e5dd815f173d05de001869514ce25dc457817712a616c44c085131c361c246dc81930ba6177455088e6832710bc456417792a616c42fc85d70ba622bc4c4878b0f0e11b42dd85ef0be2132403681a102ee02f40c9850517e2152404b894483271804235842f07920f2c4a2896d0492025c1d18e1717c22f1435c848d0de905de05185d30f0a1e24596850519e6335c6808d250a9230540c9894501760d9465c81771af92cb61f285b10bf21804299846b0f0a1e2421783cb128a25b412480970746385c18086bb0d7236e4701869d0dea1b0c19c83b1091a110c15c8113198e3324590c1b51af92c360e484d2847f0c0420a416b8d7e19344b6882702ea04e40b5423b847e08ea575c3ad154b1a7435c4aa184e624ac70d8a9f9bb21b92533c5d308560ff4282870316fa15244aec2c9004a03fa474c5a70c0d22b64a28e1712d9229613f8d0e8fbb0fc44a9478d885225144b6874b86021c6669d89528e070f6c1ec83a901fd1a563c689928cbf154c22143498b62181a101c1c903bf16ec26940938b6a003615184788007264c049800d09d626442d38105131222bc29982030cbe12a44c0852113122644254898109d6000c457878b0e061c640ef82cd128a1a5404b80bd17c1077e275899112be1524216897708220fb468c834901f2077a38cc99112be0adc24582bf199225142ec842d08221c62381c00313121f7466b85890916355407c8d1c8cbf26444af89891a66316c32f82bf07722514696842d0821197e4c4895f0b92))) (q (q (ReplayFast.packedGroup 6 0x87a3c4c13d04dd1d661d1841686730c0429c83388e9f0e8c04a4719860a16f62a285bc8e07172c2ee46fb80ea00a236ec5b31c351b5e36486128403025c29c82008d870c0404b853906691a8e6b4826a8d3f0494082467d837e068232fc06300ce0602301c0610739131e09b826a8983048407f448380c2104a1e1c51f05610efe2d884af1b0a1c2a1d6c2791a9102562df869e812701fc050400392da264c00180950aa6265404984c10759024e4b68993000602542a9899501260eb6301899086070e8c33e409392da264c00183c3012a131c4a2865f12be254c2a989950b8e15142e683030746120c4c08513077e24ec38583ad0d760f943688092877f1e2c3c38379060a0d4c15b83bf07ca17c436e8464877f0efc35186250c19197e2e683fd058a17c41328702898f254c2a989951c2e1aec6d286d10e26024c1fe895f0b8e120c4c085130c19024e2e683030f161e1c2f685f101261b74379893b071611921e1c9770786131c4b645bd858a0d4a263c4c11322254c1d183f10eb10f0e4b68003012a154c4ca83c31322180c4c943c3812a254c00185bd0aa626541e18992812712f4049851513010f0e2e683a30cfa131c2e3898112be12f416283c28b7b25dc2a98995128a254c1808535074610546d28db90e421b0c30785bd0b7e26444c984c70cbe26041f284bd0bd91a1e14e82ac8aa717442a18504898316ec2a98952812b0254260842d085226544b6895f0d0e254a34fc5a71a7a105426f84e30d2f363c70d4687874a171c4c9867d8b621b8c69e84150e3619f2301c5bf0b4e34f43a78d9a8983254c4bb8003012a15144b683a30982265421a82c50baa12242528603132216fc1f885ab0bb61bf437d8da11a6a105433ec4e30c1d180e00180950a8a25dc4b684c1086a17541628489097a154e4c08993098f16d41d185131c361c246dc88a489830e8c2178bad12bd024e25284bd012626021d6c2a30a2a16d41d083ad0d3e1a6c368868708f20efc258c4a5056e122224fcda5082d120e2e683a5097a0f0c24185ed056e1a8c301862509be18321e1c489093e13b42a3861d0786066a246cd8d1c35120e2e684bd0bda17bc1f28263077e0adc244849f09da187c1e1c18509050f06257836106e3154c38942c782ae0f0215ece1b1bb209aa0d1c137034502564a2800312da0c0415e895f087617442a18095058e169418085bb12a6264c1b88980812b000c15e843b0a8617444b6895f128a0c0404a82c79322264c4a985a70b8612c41f48d3b056e1ae42638488812b000c15e843b0ba225b404a894506060b1c4c08953060216d44c983718a261ba469d4303880a13042f642c78a86174425e85ef091212740df82c7004e35c40cd42bd812a25144b6842b132a14d415e89910b7e1b5c30742bd812a10ac4ca896d128a0c0c2dd82bc860702541fe89450856265400185d512da17b425e82bd9302264c2898d528557055c62442a9850217c204ac945012a10da08fc1c1033502560018def12ee25b4139830104fa22bc4958097023d000e00187dd012a25141be896d087a0f0c4c48d25091a257c38c89911686264c23a85c905a22cb449d837105561a5c68b867d054e0aa415e830309611c660e88cc3132912361e18789131102564b68989012a25b41e18989091a1c644ca4095812a257a550c7131c3522b62d884ae8fbb25dc1e1800300d2019441381811b6d1ace17582ed0bd91a8637785db0d421bea263c6b3094a176a240c4c709011e3628f82ab1aa91e161518aea8bbf01f404d43eb8c4a1bf2001c98907d6177c1e180030f0a1e262468b468f0b257c5e78aa1025a048c0988cb918b234ac232815d07722fc41a18d1c82ef0bf40bb474b824603fa362c0250591177e1e1800312ee0fac4c885df132a12344af86c507da04c4695448d8e1a174c24643eb878626241f5895f179e07444ca8dd3193625b21f5c3c307d6173c0e8848d97be2514457848d012e018404f8bf08e33374c36bc71b1b421d2a1e1c3c313121e344af86d7132a374c4b6871b1b42265464b895e8dbb05fc37946d7885a25b404a89448cf3072c26943c387860fae1f589948bbf26246e9871d0d66171412d89911326169c3ee85de87d722b44c443c387d60f0c61e43eb92da0f0c4af84331326172c2a485ad074a26242e4827311ce24ac2d9824b09b90f0e4c9896d085e251418083c30e1236e438c43c391ce06562d98606812b264c3c28789012a254a0c1c301074a1b5c36e8da11bd21aa420d833902c60f0a04ac2bf0a620c041d285fd0b9211ac2d88d3b0d761ae47018ddf1bd61bd419c83330dde36bc1df8097012a0b8c0d6818307d618cc32c81948c070e941f283bf12a61a8c6d08d3a83b7087c11081db033d12c61d283e91a760efc6f586b88927198c319448f825203ba206c2790cf21ada09fc01f027d05ae03e80a0823f05ac6eb4003989a000c084806100ce26243c287891a02047c4c884d71a66124c0dc84b1025e049465c8c5902ae05740af8c9117e2343c03e809b041a07d467980b3045718cc331822a823f26240018603189a32044af85c91952101c0e885f51a562654252852f1ba61c7c6ef848f07723164090811f081a32e46108c910296209a640c0671901003628a800c95d72bac3854ccd8e3636843854ca9989a180c0018067179e) (ReplayFast.packedGroup 6 0x163c2cb85f087b70f6c2e786e707b1394e238846f0b3e16541ec850585d20b22110c6010a9614142ca85088433088427e82189ca32524216897a9c9f12fc2fa43c387860ca2726c0bb18a51a862e483e90d41334e2d386968d63165c2c785ec8537042c66942999b921ac41fb40e3855a0a6414d835281c3038c070407180e202940444e4b8626023a724c0410fc5391e18c808e9c8b0d1c05f809c9c8704bc209435b81f60d6c1614e41825e1a1271fc47d09a9187e0cf861f091138f617982b085db0bb4165447f88fe063a71dc31f011d38e609885eb05f2103a71bc0c1011d0a6614c82e7055938d6178840a8cdb01cc04446418cda1902719c4c30a3215aa718c0750172023a2a7c5490a9d38b617a845d08210c76020831c8023004400b806c801f003c00a806c80f70bd4064839480f301e403d85089c4f0bd409283cd0815335e1798cd68c7b00b431e470d805a045c170863c8487147412146858066030403642a585a60a5c16082a50cae1a12107c42f0e190826104820f0a11388622781808cb304941e68102833319640cc46ad80ca018c1588027031d03ae07586ad07e50f4e1e980df020535760328d5c953b0ee454e4e1980fa3662702caaf087e2ab256cc43f160924360538a5e921729d408b8ac0921311b42378909121a12ac48541a79c0a069c56c4e118236044c53f463d9b9218f40754e0f817201d404d4e098256104a48bc0b70152297a48ac917122938160d981ad159d380605680b5148137ce18f82b29be30054029808e95f72ca421f8b3295bb2b7457d81a915cd2b760db81ad15b936761758d9c9bd32b14598cb27087e2cc26ecca7f087e29f26e9c12701e51926135815382a6192433b4dd1895612cc4404917894e245a3e3c46d08e61f1a6e7c01d011d2a4e020803d1525372e2ca859f08de11c41ef83dd06820b2259acb45166a17645854dbd88de11cc0cf4dbb84de13a420d4db788da11cc0e2818e9b672a941d84daf96260eac59a4dab874a105a121c2430ad9369e236847105613676237847107920b2a115c1fb0455223659a8b2b087e2b2a157c31705de0aba441c883111a129c4434d55825203ca680c71b1a8a09aa3a9c2770ea61b9254dca4502a22a02538c19f04350e76062839c8927124c1144a6d818a0e523f5c5950b1a0bdc70046b38b2a163435947c78386063a3dfcb1b16620ee454d476588da11bc3b1c06900ce134a340ca4d02a22a1a290c6bf1bca09aa24ec3010831063601e818d173d126e27684f5043d126616b829707560b0c1fa86810d61125e129848781de2e3223fc5211aa90f3e14c82b0831b01045f087eb031a01a4082418d890e2fac0208be1007e2f1424b8bf3020e0f3c0208be1004a008c06982cb171a06341e7803f178a34045e885d90f8e1d941d5825317ba2ef423f82b0831b01045f0803f178a12642c4818d0b7612745ee8bbd075611dc3df448780822f8401f8bc5092e2fcc1e7812505d6040c20780d3031a17a42dd8b8d17ba2f4406c8bbd04a611dc3b143cf807e2f140208be114e229b42438125079e0bac08180251a32126c1654d919a3203fa243c48700822f843f5c3d517e1121e01f8bc500822f84243849b14da29c43e6cd19020d121e5f5803f178a01045f080f917ba36446b98497177a121c5f984770f7e1f341f487ea9b23125c6c881230be936460818497004617d46c7c1bf033d12760c780d9038a127208fc4a3023e12226c6c56f052617d26c5c6f300da13342fa4d89884a118a2dec30506f616f26c1c53b097e15a22b8c2470adf15c4276856e9aaf146c1c485688ddf11ac37746959aae1a526bfc5c307da176e70d83eb87d6176a6bcc2c512be35e41f184a30d7a0704011819a8d4314ac23584ab0d4135f609181049af71c4436085589af30b142ea83d88fc7296c3f14d6d891a185a6b5c4a50ab1359e6c984e504d1359625d853b0ad1188629e86209ac710ac2a94d5f885a07426a8c6d10d7511e623c83110da71a3c3694d4f857e185c38f8e030665352e12d83e50be11c0615f87009a93143c3044d3f8a1e386a69dc50f0db934e629183229a6f122c6984d338d7a037406f83a78bca17842d140fd8046007407e83a69a3f040c68cc0df01ba168a68bc0750172023c667809b1a230c142a68c94865b13b427d8326864b0cb427983249a0b0c8418a85089a07049c07741978916065a680c123037e099a67ec2b1055a147c6bd413f804604fa67dc15101d5190e28c84d486b719fc321435586aa0d6a1cec31b073933e627684fb065132562918c9499b301ac031839a854f129c153431d85b2296a189c313063a14222c3cddf0b0d335e23e82b081c303842d14cd3819e03aa0c3c187031d06ee0dd819a99a301dc0474ccf80ea02e404e46118db619d438f86109987364c654cd4704d1326e1d283a113dd325e2bf826899030b8459443a7874e0f7207cc2e701f1313609580f2987b04bc205806503012f3e0908104976702ec04f4bad80ee05025a3c16317650ece07483b2965b37245964b438b7e184a596c6b107e92bae2be84e30829265639087131a9926260e98d36915f1afc6d28de50e4222ba4afc5450baa0b14244494585f2136249dc13d0eb124ae13d8612915f09e430a861309ca15fc13848a584f614dc30a46ed84ea074c37647dd83ae)) (q (ReplayFast.packedGroup 6 0x5b60b6841a8c9704f418086db0cea1aec70686ec869b04f41808d610c9636846a2841b0b0a0d320b6c6bf0c9a05b2248c5c309210ce604b83391c2d1b4e28a86d300191b862ff86e09dfb04dc1374efb884234ba77cc3890849068e13a81a29def2edc2298be68733385c1cc8ea887e30fc43174ef584f2184a6cdc13b1b351b4e36984ba84db09d41364c978c2a184c2728c968db7074c36d4d5b854614546ad4ef39c061b0a778c71f114918462fd853505fa18426adc3611ab5195632a866a891b04dc246857f05793bbe2e383029ddb14a430a41838b92060a775c0cb072d1b3e00686cf1c353ba613e86a68c1b143c3064e679baa181a6bcc5451af10ce635d8e030671360629b81d304ee36041a44de78a9616b2513c5c10a1e12ac2ed49bf9cce1b7a4cfc4ab094e289a3c2c9bf0f0a267a240c5bb09012a86261856e890314f42e584808daf0d4c2b4c2eb0595120628c84c31c6638a424085691bce17ba364c6c91b361b5c30a8da50ae6136c5504ee78286323a60ac14318293b965f8815d18b13b8e6dc870a9dc309042b7460f8b7e183a6d9ce1701d20e8c6d94c1582723242273c5ab0a1e30542734edf820a03fc2e78d1899c733b460983ab19c53b76182837b06453b6e00e806101dd11ee23d86cf1c393b5e28d8ed689c709e42714eb388da3aca02dc05500b50ad628d82b4801b16d400645a98b6a16a276cc51b0ad5355e17a8394860f0e24194832519f20c1c71e8d569daf0e242b64ed586f60d4a766c0691d993b4e09b8c8a9da30e24767c53d1ce51b2e6d086ca89770a8c767448589761212241c0650905356e17e8d5a9d9f0d841884ecd80c20e5a765c42b0c413b160e9826883b31754762419b83b2066a764c5290ab13b0629d8e729c270e247394ccd8a3a384a3eec4fb06551ade6668d92847f08fc760454d8a9a1f72271c6b71a8e138a730c3891cc13b1e25586ee84e309c420d4ec5858a0f8a761c51d14ad3b0629a8d929d7f075c10e4ebd92f604c42304e618a3636fa4bdc4611cc2118a3a7c3890add19c62a08e728c5f18bc3a7892504fa22a40e9897b04e616ac4108607026e19c275dc0970671122629d85d509761222732ce651d75095e07482569d7712342728de09277005c49d4e9b81ba041a74cc51d0ad537863a0826892ef04e474d860e92b3152c6f0493b80aa03ba49bc12d030112c617e855909620cca317c5ab1d3224943a7897b12ce18bc4bb850f1c361c246dc893a8c5f16ac3178e5712b2259c2198275115208e434984d1126d1d3e4bd89670e9e25f210cca57043207040ed4c15982a1bf2370c1d30dc13a7629a8e9d1b253ae60e081a09b8316fc6e04d978dbe0e646cb4eb78a52365a75ac2410d253ace23784cf168938de03b8e369d63092c12c4d018a6a34026dfc2391b7d330e13b853703a6330a680c13704f234046c94eaf8e4224aa552c5371b3d10561d88aa508291b8629c82fd0dc11b6e18086da9d5b16b42ee854908653aae28e81f29acf34d46ac8d669d5314d43074a1989662862753c275153d262613a89889d4b174c2d14d9f9b3e1c2a751c13d115e105a750cda50e153a7e60f8d290756345274ec3991c2d08fe1cc823e9d370e643ac4e9988423432734ce690dc939ae2a08e6a9d2f32d460f815117053a563748e1698d7146c1bd8c6a856b0dec182832681c30bbc15a40838106038234ac3670d2a385a749c2f10569356e6ad83109d2300e401b83748f0b0e8c3c247158c0e19a633487149d1f04f409b887a9d1b01a41cb4e8b85ba0a62744c5cd091105de28b853902ed1b6e29c86da8e2f35646dc83a302761c5a743c0470092128a742c50703e53a0e09e8e7881af035c0784dfb804a009c6fd4dbb86c60c42657c3ab195d139e2d584e68e2f106c274826c8d7336e46ac8dba89cf170c38b44d980d2019c26c42718bfe1ae435f86f51bca139c1384e8185e20ab20c1c2bf03061bba73fc137027a21e220ec13d05fe1072607c021181d31ae1828328981f00940a440e181c205225bbcc0f18d6053c5bb4e7d840239e46d0865a9cf704a40764e7987460c0420d4e77896628a273ac079011d361e27684fb064533ae17882b099c3361c20d46a18b561a82608cceb18220eac6704e73848239c628e856c88f7144c2d7847a9cdf04e46cd45a98b5216bc4fc4e6d8b9616b2735c1d70a3a1422271c13d0c2a184c27284e30afa1072706c585083512362468d9299a70e3c7064a9f953e1b72263c24b098d12662df8cd281fb045c24c405b80b603f26a7c5351a9d1e162da8784868b01a41a2470589de1c126ffc0451bfd33ee0898cfa832f06b40cb4e5f85e2103a71fc1c51c7d11f60e2847c9c5b04bc7164e2788a2389a03dc45d00f51bbe29886ee9acb14646b243cf8172397a0c6c03b03190b9e17383ce89e30bc46d3433b85d20cea218c4f10861186e173861a81d7045c0754e699bca1c54303478d8b96188a262c4c50f19399e1cc8d929ccb136c2708cc29cc70be42094df5838e37d2730c2f5081d38fe1798e3e9cbf01d4667854d0135085e0ee82171141397605f834718a511f623e818e8ca7006c15840858cc2194a041c08501061422723c0c51c8d06ee0c281ba9cb714fc1828e598a3614226ffc1211bfd395e2e986a68413082472ac0bd0e0d0c4617e83108dcf) (q (ReplayFast.packedGroup 6 0x2c4c23682e71c922c72045ca51162605440a68a8501de2ad2014ca51162600a40458151029a29e40778aa881172c4c59d82af00520a6c52880ad005624341718c811c922c02014c29b14a202b401585950b1a17cc4868b1316760abc171846d08e2022c1fa8a7f1b4e0acc1738069061e2c5c076831d155e18e40a6802887eb2944056802b162611b42ec83f5029a0b9c157846d08e2369c1598069061e1a641fc80411526128453d43f988da11bc02883f90d1619ec1bb83730aaa129c25c8a11145216a474a44a7933e129c2d88e95141d1a6653e80ed15590fd62ec83f514a1022e14d8a51015a00ac2ca858d0be624345898b3b055e0b8c0a88c81011617641fac7390fc5022e0458b16853729444868b1316760abc171846d15f62b5c6ec829b160a022c1738b16811706e45288151015a2c4c020846d08e20acc187808a853729445898b3b055e2bec56b8dd902a22cc421e80ad005616542c685f3121a0b8c01c859f08de10fc58185d9037201cc56c8b1500820c7431680510c7218ec34c829b07ce364c6d38a5f00b201ac48d8dbd07be2b8c503429b89ee13fc14d83f5152a0edc022891b06ae10ca56ccc81162501ce528815116262cec15780ad1c0a01cc6408b1480e701cc015846d08e20c7431c8daf01112b5e52880ad005624345898b3b055e11b42388da705660b9c034830f01da3814039814d011218e456b831d162e10fc58a4ad795ae06e456c4a61871a329a014c08900e201cc5308029155d2b8651b87c714752b5e0dc81b316061f1c56b484990b2218415f8848953b2ac40a58a80810b05ec0428228922b010416b87e29227010401f8ae0921b046c08c8b04921302d448644b396662a7458e44a988de242448a84a90966244a6d7c30f056536a62278b3e9b2b38fc0f9491588de24544844d9388da11c41598b25061e0c7c0388a40961b11b423785671619347659783b915312d1623684711be5289e5a28a2716552c6e2ca84f71635320623682e696370a142d64a5194a22cfa588cb2706622c6a0dec04501b606f252bc12f030129465898acb1b4e01940348e2116751e8e060818081df03546d3806901dd1e26022804907bd1bee02186fa8cab0bd420842c18636108a014c0430051082e23784711bc506f6239847100661e220cec1bd041606720cbc32f0581002e0cb848b00160b0a0c5c25f0caa062a11ec4f709de08f43d18d1d0ad51e8e52884ef14ae36fc0e087a294a316542c68aef16211ebe2ca858d0f5e17ba254c4a9094e264201ac03502ae05645284b11962217ba4fec59508da11bc2c689fd0bdd01f62378473037a067a01aca8d02c62962014c03508e611c403e80d500512c4623784730382067a280c4f70a020a34140821a95c72b8c58a4ac995922af2171cb1105ca0b8c5914b1199022cca157c46d08e20aba571cb2909162b8a564cab909162b22574cae916892bbe23784731b1d2b56588847715a92ba6574848b163d1b3e5a28b1308ee2b6a2dac5b50d9d2a265778af4818f072c2ca846d08de163433c80c7151129d653a8aa382a205345394a8989ee13bc2b646cf8a261b3a543cdaf150d29565448a5502ba2a8a53ace1514e92b460d881b515a135ee2ca858d0be135860da80b304592b7e567847715bd08f6119823d03392bbe53b83ab15dd353e56d8b0b04a62a1a68ec1c10339329e236846f00ca018c2694a278aae2bf24fec5f105f22c3248dc0db1c311ebe2ca846d08de163426781c10be21eae17c84d28f4f120c3d2c2f507351e8e17b8d608f3f246c44b80e913f91e7627a84fd0ad5177621585dc8f370bd46fb47978c5e25e22f4ccb51a5210fc69143cb8bd20f2a071c2f301c51bde28b85a7095635ec25742c78996133403641498f3a010c02481490dee1e9416387970c421e6a3cec6f70f4a115c0a48d2e8f2f0de41aa42c7858e1eaa395c5a7144d0b1e16387a70f2e1bdc3d2814900a6012402180590e561e6c1aa84571a5d1cae1978363072e3492163c6f70f4a052439582c70f5d1cae3cb80430092052437b87a51a821e6c6d187a28c43349468e833117e10b1e02180491a821e6c1638621125236543cf46f7887a016402a840b0f460f940a4843d0e563b541cf86f68e57015402c85cf082505263d181490f4a0f94395879c989714fc0248043060a36a2395c3a30def1bdc395471d85fa353a307c5350c1d0b1e2a185d11d0d0526229844b00aa01641f281490f3610a43cf87a3074a0b1c49485451d0e1734207414988a2112c38e84530092005c00a804307ca312c77b815702922ea2625c15d194e0cc4655471d8092010c0228c4b189e0cc45cd42c78b92005c00a8043008a10b40a487a30f5e1dac2978eff1b2626fc38e8deb058d3bfe0af815b185119a60ca866904b13b56022804907c5077e0ef85f49c1b08bc0f94c1985463062458c27b1161310613e8c40995314dc6544c1981d230626f1c2e90595051613e81449bc3092c2d98de08e83171c6c9426f8e8209ba6edc5810aea15ec2c184dc84db074c1364d6188de11b426a4ca99bb635842bc8ca89ac3364c2b98dda9883075c62042678396099a34bc5c50d2d356e2dc80e904b1327e28b86dc9883152c6f1478980ee00a236dc4691ab519361828ed48c972f44620815d193d17fe2ff864a883704f43c48585082d) (ReplayFast.packedGroup 6 0x1a7a242c12301fe04141eb8d1888ef1e441a88e5488eb004c3794395867e027c04e839b072a01fc2a08e58883736d420843f98a1a143c4c243e7811e07b403c43b58b4e16c44f643af8b4e16cc47e432b8a561b04701836309610ace0fe81fb19950abe5e48bc303f22f520e7c3b50aee0eba02fc01300da37d40e485ee80bb004c0228a5280731b0c2998e788027004c3ab82af0f261d24019876e806f141c19340338a1e3a9a009c7870656004c3ab82b30efe1e4c3c787950ede1dec28c80391d2216cc12587790f0216241d185c10d4e09cc26e40138eae0f9c01980130f2500ce1f3875705661eb40e9824b05661fcc28985b70c15004e289853d0b6e11d41578033002600dc02e805f0a3a39cc120835f151e07cc26a81cf0ba237bc08f855304e60d0470d8de10e221e6477987a085670acc3c943f38496330a159c2af05661d221f3c2af0e910ace3b782b30a1e0d6e13b835a85670acc3bc435b83a632a2159c78705660cae28e8746863f16c474a40398a3200e2159c2b30f1d0c7613b86e4807300dc01c8484855f0c740198037055d0c763bd87930ef20efc3b942e988420c92171cd591a6a09e464b42cf829a052c5af42b38b7e0c0c3bd42af83ae148c70642a5980e2dbc0a78c608417375c274841a83d3058c61b41a7827a0bfc6b7419d98ba2d1c6174199827a148420b4129994a32bc60440878bee32ca03ec5a71afd012e3cb885c80130acc02582af0566028c52b804b032e082c03e8001056600240f58af7165e2c640548d1d14c638c418780870756374c540408780020a941978cce80fb012c160800880970acc148804a809f00041508a868097013c004859f0b420134025814301c9013e6e982b2809b245c52e80ab15e5012e019847308e21bea004ca4d015e069c16781e9032e082c0048af1152202bc57a83b900e62aec05180ed015e029452e80a300020a8453b8a8910b2053c0438aa7054a0cbc629400980fa29340528073001206741498a58801301f40f4808b059e065c10580730096013c026800102520a4c5608ab915922af414b83b905860d6c3448009033104a603e807305262a3203ec1e9059e01f42ca808b0b1a17cc0cb820b03ce2cd4236846f1306262c4b081290965065e2ca859f032e0f7a0f4c1e914990b3e0d380a314ae0ace0398aca834f293403981a703d2117422b8ac283d302c459541a7949a02c42ca859f034e0f7c1ee842901de2caa0d3ca4d00e6069c0f482cf05c60acc546845b15310b8e560845b165d0b3e00082a109fe13bc195845b15950ace21e80af014a01cc025804f000211b423782af14b22aec55e808b033a0a5c1dc8ac905862734502868305461aac1f942af88b62cea0f4ca4d016201cc55f8b25089e2c9a0d3ca4d014a02c4237847104160b3c52f834f164d065e1748dca81db049c0c04073815a029c0768e01145a01cc518819702ae28ca0cbce5d148d01ce05680ed00e638040458a4b014e28b40ce8a39032e28fc24581e90086246c0d341e9800211b423780370fca11dc51b41a781da02b403982831466056c51e4197868603ba094c00105422b542458ade81df11bc238850481db07ac039408b85ee2c32039c0b315f9000658984f1000100a616a8dc8800f0b646e44001962611b42388e3d0001001656e81e9034d000600080290f8e2bbc0d34001805229440008005025203b4557815709422a5a002c00115b22c5c0028a5116262cec1578b23016a2ccc23684711c2229fc016831d0ca20acc18f84b9148500165898b3b055e29440b7888c80032c4c59d82af14a203bc528800100522c4c59d82af05c62b641fa808b023611b423883f9005a18b402886370c7619fc1598b1316760abc56c8a51087e2c54598843d023600e42ca859f061e0c7c520815100e602240388005000e297c67d804312360f9c1ef819708650fe65288001087e00a45898b3b055e0b8c56c83f50236096c23684711bb237cc09482b30d320fe4520830f0c5a18dc2534001962611b42388daf16262cec1578a5101de2cec58982af05c600a40458ad900020fd4528811b04b615542d483f9149a18b402886370d16129c2ec8a7b1cf62aaa2ecc2af0bb204a40768ab68bb30cbc53e8a7306ee0cc42ab8a4f0d4a29da2d4cb451625155659d8b13055e0b8c0148ad907ea294408d846d08e200b452d8651097237cc52644b994a205440bd400187ea294408d825b16260abc01c846d08e2369c159805900d20c7c70083f90c5a014431b868b06e62c5452084a70d322ab40a8808900e2000452f83b912362a52253c14d0cd90fe6017802b15c10fd657789128537052c1fa40ef8146242470080751c75022e589846d05ce29445898b3b055e2ca405a8afb02360b8c2368471163a01040778a4b0056022c31680510c6e1a2c6d382b300ca0c3c044807106e601bc534832f013903be5898b45167500a65898b3b08da11c40778029053637cc52543f581a218f214dcb13167603bc01485950b1a17cc528890d055e0b8c236847105660b9c187831f147e290c5208a3b0082176421f80b505361284517802d07f10a6e51f8041148616542cf83df14620ee43e7829881df03bc0db81b903662bb40f38ad281df06942378473161206ac0cf8ae680530a6c528890d16262cec15782e30052022c52880ad0056))))) (q (q (q (ReplayFast.packedGroup 6 0x34c20aec8410f02057248bc69f01e9243634f850692131544237846d0f56289a450c7550566333c07a48839956318c6048b71029e1d520aecbaf02ba30b23c0c15902ae2e7a283c50719691dae3c08c708a0f141c647450d9212327207ac8a101ea14343b542b3910632d2157cc1f196a052c64741ff85660abc0ff8cdc9213304c0a58c7090bb35d464e47a196ce21743d048fd8e0e026c27980210dad21765b3815f10b91e8661a8169176d13c66418157189d00de27a8036878713c41914309864a008418483c280ff01fc04e45a1829605445b1432389de13fc19141ff83fe3312072c5a10b3e039201ec03d0f4122a60328061081d228e17c84d700ce103a450c0f5185122363d2832691072cdc5ff814d16b91eb63d687730a1e3894304487d94ea28d45518a2f029628ca42ecb6102a22fe2159c2b3055d20f66ce863483db07840f685088eaf34e404742eb8aa20baa3aac5510eaa1d5c1b3883c85d7374444142cd85d60b3242cc14f16d90ca6291832881030204050446988d211ac512407f803e01fc538485189e63a123d6c99f1cee288a14dc113053511fe020803f00762f02239c02d006200ac5ab418788fe061c23947a180821eb234cc7a117dd00be016802f00562d52185c35505d60c2a25ac30506ad067625a84b7095a2882058c0b1033903960728698909b11c46fd47cf807a1f3a185c54906b20d5418582ca8eff00c405a884c83b7152c0ed419d833a1dfc5d0816918450216059808488e711cc2d1484d85b61f8a3e7c03f00762e4a3e6cc9d179a057461f4781993a055c61f419383262f64651815d18911dce3e7897885b3010c3b940b18efe1e040b0815f171d02963e68bb1014a2daa055c2d9109a02c40558b48909b2db40528bb485b302b405a80a716a1002e16c800a9083319c5dd816318711fce5f2815d18a11f9602180b900d91f3e2558a188f9b02b40538b4c8f8f321c656815718a1045e0898116843b0774450821c8f5b00ec5cb40fb815202bc5a440cf819e03ea3d4cc5b02ba2fca3d0c15d18ad045e08b810b18651e6e086811b17ed001e02080068f3307e40fe8b868f2f146c76e4795825e38d23c9c60108691e3e27784ff064d190666481a919b50976320825c893f0e8c24f47878baa0f7a3c0cc2518ba05745d2477f8efe059c0ad816517211dfe0ce815902ae2e520f4c77f03d2055c5ce477f98ca07a45dc46ab836206d465f469b885a153a122c69b071e0e443558475048a0a52341c3fd15c90ece2dc83b28027010c009463589fe13dc1ab400b8c6a1a0c005477b825e102a0f4c15903d11d062638d470e8103d607a876b02ae05745d44779829630823b9c0bd00d91dc621a84330a9239b23b7c0bb017a0a523b6c27711451d9e6a38eec8d7330840a58cb882a705d409b81531df9096612583a302761ae412c475d87020df4036475786d60d84428475590fa21041b1884c8d9b31c46438557192516de4be892504ee22a223cc27504f624c2154c5cb05521ad20a3c5b70496145400682a30d9a11e46ac84e904d1003e0078011028d1d3e035806708151d260068e1f0d991cee109833f0a111cae2dc8db28e4f307c6268d288d9309e409e86c88e2b0f9439546f982fe05f437c82c7080a11742b846f982fe05f437c82c7071e363234dc391071e11d42fa8567052911162228dd50c1119a609c81751bda10622fec5fd19c1180e03486028ccb07344e0429d85e60a74158407980f2392a323c02b015e37222b9c46d0b76168a24fc49f0ae5185675085728c2715cc30986151b4a2baa315c02d022602cc31544bd8b9a12f42bbc5bb0bdd15ce3908eed132a000c39086150c8e15cc39085350c26171c2bb45738e422d0c38986130c2a15cc26d8e1b132d191e39085799b6226322bbc9631bba252212cc69b0cca16e407482571a960ec20aac76d04b2055439385b30e2a15e20aac259005e00b40aa813b0aee1d742d986688aef092c3aa4155805600b40aa86470cce15e43aa4259805600bc016873b0f521d9c125874902aa191c33382590aee1f5a3a4c13b0fad15e62d985788e8f173c1fe8e288e73172c2f847018a5e1c02262c5bb09861d3c2628247080e1ce2322c3891dc115e6017802d1d6115de2bc8577005600b409d81550d72191239cc2650be9004e009879a818f004c06342c780260b1a240c013090115c600985708e0b004c66946fb802637fa37cc0131b151bce0098c0a8d87004c382423b802608ea355c0130df1091e00982468d33004c6cc4689802635da036c01300d919f60d481b5177d19ee3008ea48cdb068433e81c10be919462cf85970b3a163c3e64193832605a40b08c388053010401444b1896206ea20dc12f08350d3613a834c8c7b18bc4a7463b8b8e26fa0d1c5b1034514c60908180830714c40c142578b72095a2eec5d30bb9176613e85d8860f146c18346399b4e33f2305c5d51af1095e12582568bef16cc73445f38a2236ea2ecc1d712b1035606a8dcc805302d401445a99972343c0b08bf08aab18946a2824b0dba13841344533826e09b2290cc5517da057465a451998aa058c5f6450d82b22e6a283c15718a914161518d1289bb05840b48c3089ab16242c783de897309e43b841d597e2075462c44b38e16354400644b19ae612fc76144a786a20d2c284448b879a) (ReplayFast.packedGroup 6 0xf9e0618125008a08ea07dc3e7018615441418291084234bc07d819287cf030c092804505ea08ea175c46d08de15441758eb287930f241f3816502ce2e7a1f3cbaf02d230b21e4cbd91892058c63f40c38842030a192c77919210b361928c12858704f424f42a78f5a32ea14bc0410c5a014432b867f052e0a9c16140c39676030a07ac3c9163d030e06180f5059a0be472142cd9a5e050c1e6850681f70d1c16640f59082030c17a8413025e04942a887a7028603dc1a380f4818703ec06185e508062cf476f40fb87ce030c2f582950806060405d81430a31030e06180fa87cf0a1406184030b9e03ec2f28b3d1b22050c28342ab8b2a1fca01ec0c10079042e41e82aa819f042c0674127824e1e8a1f1c1130f350f8629f864c86cb075c706434384f212320c5c1b103150c2629386f68187030c1e68d2e81870c242e784030d220d941a3834307c60ea4061436588061a4429040c39b9a030a135c27904d50c2e13d827911390c262a88309059a0c2a1acc14d14890c2e0a1830a84d71d9c1354321816602d4673430d89f2140c1ae430b991e32d40ac8bec86130bd4064839a859f18f44bc42cd817e1e92155c4ff09ee0d62145c1fb16e90a1e62a8d0d02ca323a10dc5950b26148a106c4ed09ea086a103cc8d183a052c65841d1970232340a68cb081ef0d9465c40c386ca32d205cccb517060534647403d9b9e340a010cc4d0d3e0084143803d017203dc0618321062a081c70781d4818703dc01082870aa6154406181d105160c2c5e58e0e8187008405c80c319a200f4143820d03d1088617c84ea81ef00f414382ab01ee0c3414380b9007a083429040f78556008405c80c3007a0a1c30080f7050e0b3207bc0f70b2a15241f3420796fa081c11042cd8aa215dc16740b9807a00842a882ab07c20b3414385530c0215441848ccf079e02e470780f70a9e084c2ca8d0519a2228c3664309850e154c2a888a306110f861438d2e861b0b3c1bc83e0859f118c1f042cd86360a2a155c28703a2008466781d5007b0a4401e40e590aa21bc0c18888807b15443e682870aa6228c71685570835008634f802101ca0a1c2a98bcb07c222a401e809f013615243e38c3a807b00f407283e108b20a1c0ea403d850e00845e580e507c20aac256855308c60de4166803d12f6042475e843d0aa2228c74b830d0d32192c65c82cf0372029c3f142ab825e38b415544ad88c60de42fc430d805a00ac5af40218d3e0082167c4b7095a221a010c2870aa603945e5870700421544186828b059e0e0436b85df0a0d1b5e07282870e0e154c5e5802103a90c36143855301ca2f2c38380f70b2a1524300830b115223f2010c5491c5a0c2c05d809b00420c3436b47078e0e1cec143820d0506064a39dc2910e0f0a1c2a98bcb01ca15441f088a91146027c383873b05160c2239dc97b1d1a118a383c28701ca0f842a88553114638b42ab46998d3232da2bbc2f51dd508361068b7d0f2113c639d8706859f0bd4498428b85ea115c498410396e60b3c48b8c0281cb0a1c0e885770e0608342a88a670516039408184f103a915de143855103a2299c14580e5020613c4381828114ce13f42768c1b03a2172c0f985770042303c3a7457799d6335c2bb40e589f613b43ee832708ae1d52052c0e501491d566ae87a48207172c30081250206009406f80dd121113c627d84ed09e235743ca888c89e3116422e8cf8872f115c1c9428b82860a1c0e8855105160e5c27884051dd63622278c28b050e07442a88393083e0acc44187550d3e13c21cbc28b072e0a1c2f281d118361e0434f842508c621662fc80f48f0315441c9878085170a1c1cb85e50e060a2c14381d100f624342abc459108107a60f48c90872f10941438a670aae101c20284f703a2172c30085510f9a118c1cb80bf1a3e03d23e6c287050a1c0a3d4cc8f183e053c5c14557884e155a2d0c7a917f6168462f47a98f5216840a68b588f5321646024557850e0744381869f0aa20e4c14288a11a410a1e0a1828689bb1d5468384dd17c50c2642e87a90f9a155c18449098ae633aa351c24b0d451dfe00087e30efe0b4c58a41318262102a053c0a7015a2d4a3f9c58d0eca17ba192c15116f50c263f98cac8557397c19241db9bde076a143c69f050e114c155842d199e0572155c2ab050e1144225832505e210b44848309115202742078125050e114c0ae49098d3e0a1c155845108960c94178842d08a60c246b8874f81420572143c28705ea15446ae87a5068e1dec713842101e90a1e1f085cb0e9e38e407d82871d591d3e4ac81eb187a25643a782ab0c02242414a861908660c14291c52303ca14224acc2ab08661084182832881f710844204035806a2952072c0b301f501d60218d1700ea039248bc15116d11f7627687dc921b1dec17c8781883e2102155c90d089610b44ac82ab11521e0413e869f013e03d23c0c69f12910aae486844b08a2348c4ac890d085a112c1558781041a245a3c0c6010f02141a155c90d0896256465a869f05552436213890d12b3114c61e45198a32323a106c20d0f21017e061805e8f8f00842b446cd90ba1b340ab87c70ed6155c62d49498556319c61c816519450aae1558c7f02be30b2155c15b055524c63018410923705645ec48419a4633c42ab8d308f0333c42ab8b3b1a66)) (q (ReplayFast.packedGroup 6 0x98e6338bbb02ce328a12cc2791029093e3fa827b105908ee0628cd0846f09ec3fa423584f224ba116c5291b2d08ae1c6838700d908861bd8e5b18d613f40f08e708367132c0d9421989e613ec2b640fb8a7e0dec07d8692840f32445c2814f184107e606c84891ae5073e0e7820703f207f45a5420785162d3a0e7c177029e06de0db81f903fa2e8a0dbcba503f631a20bbc799181a07ec5c44153817e0e520a4c16702d230a20a3c541043104fe09f8c99015e2dc209fc0b3015a2de2013c51b004d00460088421167503ee104835681eb1d84058408d8746105203dcd1b1a6e3352008c07b0b9e0bac35382830021020e29f84b480f701ec120801080f700442018401018601ec0618401080600441488283010608dc11a86f3001e0b6402280b08107020c04683490e1234d41718296811b1fc411d40839456270c50980f5058501ee3e2823a80c714bc2e286b6804f0cb42b640118b9e009c6b8820f00220bac29e86230d4e0f341428143083e21647394011804e180420185cf08020bac29e86230a363b641e2856d099a0e9c1c682c7002200641274027811a04fc1758c4d004e018c20085cf01f614747038427080601ec76182ad039d01ee21384a50bd6051c60f8cff0106052444c807b118d052613b835b0bee145c478408391da26b403dc25308f5018e20085cf01f614747038427080627244d888670f9227c465082ad058e14540a386d91192277413b81d30c21009e04684010b9e0bac07d8e930a3a381c2138c4d0186020c2b7879d0ad614fc6ab8a6d00f6018c05180bf03e603640c78473004e0b2423f8cf11a2a307c6988bed196a33540db82df022608aa07dc4310b760734343884d1d01020e175851d1c0e0234213813f189a100c20080c3094a130c0a3808301f605240a986d902ee22ec2da88d682ef16c413b8ddb040e27440bb89e4840f144c2da8a9f11e5054e26184cd094a0b1c31885b50f6105264ce85b5137503ee2f585d707ca0d246788c1f19fe1c4c08a81b50c4e09843358661045a358405b84488107130c7498427189a020c07d41478a3a381c2a081d71c56106c16340fb90fe274c4838c191435020e46e84c31d2612942138c4d07ca08840418e730a7e03ec0a48147117a23641b085048293271c47c8c1913cd051e0e982770bf6051c6d8871b1a8a1b9447a86db121d051e4eb86db144503ee42388850da62152041c3e5084e129426182211d2631341af80fb010622f444d8c1911b1020e201855d07ca130c11085e50a3a10c413b80830db20b1c3ed86150f65020e21385cf189a1004536807b01060aca07dc847102622144018277028d0236175813f0292100c2e7840107ca054c046856f1d860d7c1c6894f040e03ec2f784750eda1d6c2fb874c81f7169407d420787ca23b42d980fa839f203441988610ea61fea046c51b1c0e1a4c261808d0f6e1f043e185350a2616bc34b41538a36381c47f89b10f9227d4125808d0b8a3b0c66188c88293054c1758693027e10c46268403080205242b78ec3071a073c12c828f04c611d40088019049e0f2c2108143040d09660e785cf07ca17bc2dd835f04b216dc49282a711ae230c289831f11a10a9e47180e9153e0ba42898a0c84b30dc41a441cf902a0d2438488070fea356418e414982a616c4175851b1c0e1a4c09f840307ca130c2f2808d0292073c2e782a70ebe09643e842a78a360d246c087090e2636e43138d9b08820d7c6df8750839f1cbc39a87370a6a144c34b415385d6146c7038693027e100c0a9808d1d86073c1f282a71136231439588d4854f24bc70582771d8a37943918578839f205440988890ea6200a0a9c3e50e7a1ee43b4872b0fb504fe15382eb189a100c200851d1c0e20b41948427027e130c234815313661f2c48089cb058e145c64f86d908361c244ef86e11195054e1f28153039d04fe28e856f0f3a15ac348853f1aae29b409f41538a3a381c25284c306d60e7420d83e702a623dc2da891082a703a40a9441b8a3a15041188dbe87cf22fc2da88da855b1474200856f0f3a15ac29f8d5714da01ec09fc063056607cc60782ad039a04fc0c7439d93aa16d450e436b8986133425282c71bf216d43da41cf934223bc64f80e90e1e1a740e782a105461992194c3e505d60ca441641538496074c0a9432992aa1a4c47589730e56252a046c51d09860b1c1c6808d1ce60cb427e86ad03e50a9e1f2879f054d0bae0618c4d12a6239c41380e90842307a174c5b10e2e0e8c3f042a788421c9a14bc9b7116e09ec30942218f0a26e20d9c4c30ca60b1a0cec513153d03ee733844081eb270c13b88de8187030c07d81e708da11bc2a8828d052227f4759819d01ea088459d40f5800200c4236846f0aa20edc56d8b0b15963acc59581b3023201cc3b9836b052e03d459f42218aa211bc4fe822107ca0d7c17a839d1c1211b423782eb0d020a9a0afc3e7197103ee0618283052203ec2138cb51a1a10241e6815f18a903ee20d80fb060a0ba42108b3d1a2e0ca220dc0c30522118c77d86a50835118e061846303d60a0c14880fb0b520f342138c4d0f42137220dc3cd0835118e061828d05220a0c174876f1df60f34629841b8842141a192c32516e50f9e610815117090ba607d83e705e2030c0f582e887cf030c141829107ce064a209c50f1b85) (q (ReplayFast.packedGroup 6 0x1fa456f8ae680630024237846d09ee13bc2b684cf144e01cc000803100a21a2c1bb8b2a801316542c68009009e17ba004c03505f22cec0088009025e1164205404f851e002659d8035002216542c6800902563554063804e80230ff4008404f88160be42f74009806a002422b8420801303242ca858d0bde00d406482f9009e000415084ff09de07ac193800900020a8427f84ef03d6053a004c9fd006a0024000846d080e022c123404f806a032402784f708da13bc23781e7038a15b43d5404f85f213dc277856d00ee01cc3b2804f01921ebc01a800908de11c421e83fd089615a4489800100622b145838a83022a1dfa064c0c708de11c401a80110ad217ac050800900020a842368aef15d21b3c44040c7806a02de2258b3e8143000415085950b3e166c236858d0386061a047c3d5020901ce0398abf016e2aea045c7350e620a8c396407781422b440d78ad280eb000416d82dd16450136708890a807b27bc4ee89f5030627a201ac5950b1a13dc2f8800905022bbc7368501049e2c3a004c04d001200f400882eb09ee002427782910ada0024026803d0b2a11b4237858d0cbe0a3c3d585ee80130024026812b006a0bd401e804f8022102a004c04d007a00d417a8011025a04c40db81ef06962bdc000846f08e215a458c82d30816049454980090212000401882ab0aa208f40278604806b022c59f804d007a004403b85950b1a00d42f7804d007a050c03a810b011d01d62cd8d7d00e9023e2ca84f701de10e201acb3f009a00f4008804d006a04ac17c803d0815022e626804c806b00d403bc14310f900d60268d9d007a167c03b83cd0daa00d421083c280ef013401e859509ee10cc21a810b0b5a383c10a8c40806b013417c859509ee13bc2c68df11c62017c2b68ca719a2023c00e86590069013e09d80a0809b35ec6aa85950b1a17c4026804f00ca014c06480c71c5d013e01e85950b1a24dc2f8404d80ee2ce423685950b1a17b423785f1009a1fac33c81cb011601dc01e84270d262984027404d809a00f400082a109fe13bc0a7c327084d01360a78077007a16542cf846f08e20b040de83dd009a0bb4717404d8b3e16540de83dd1bd213dc27f83530f7e333c02689e0829f00f4210835880ef01dc09681b706b206f40cb823b0fd60004150846d0b2a16342f6846f0be219e43cb82a9007a10e203bc12d036e0d6400082a100ee13fc3ab859509ee16342f68243194d04b601e842081df0a042d640a195a22bb2027ce5301de01743df858d0b2a17c423a804f0f7501365888a64807b2cfc2c68b3b0b2a112c2f88d550b1a2cec2ca844b0be20a342c68b3b0b2a112c2f8846d0bda11bc27b844d09de15b433c86b307ea0b4401e8143080204b45778db705021404707804d02762b2c00080311c220284249413b835e06a4567412d807a050c1a4844b0b2a16342f685f103960a34361403d80020a842ca858d089e114c22a8e2f0be20c8c0e5812d029e030401e8e371c621a2431a8ab1164a2cbc5408b1914c60eac19889d90276268a0a7c44f0286374c5588a45029e2a02088c1110c090d2e0f581b6828f126c0a3433d8a7a086a049cc7f194605345bf40818a7a146c1048093010108261a5853f068e08242b642df9a1210fc68542b5890a0a52131c2df0c810586131816102b62eba040c509094e0202152c53f0a120cf42b641b795362b0a0bbcca3182e052c63f40a1836e052c0bb409f81423b6c04f421b8ade190c2b641f18906295a013c0271ce5035e0f8829101ad030e061802083e3035c093c1eb024d03e615a830501f203ea06bc1f101ae050c21087a883e307c403080f283e3035c076812782860f9a06bc0d7051e049c0a1832881af035c30081f101822c6c14285311a2e0fda0f8c12701ae18040a182950c3207c421182ae83e307940f881ef02860abc18d8d050ada0a92093cd5501ae049c14a827d1c1e050c09384a102b9035e06b80c10a62050c1428421050d035e0a18329086a035c2508437083638c41e7834f0696086c62683de883710842904415803a03c2200ca771576052c55343f7828610840a443eb858a1e1a1d3c2e11bfa0e9a152ceb31a9e12a20a8c15105490f9e21080b881af163c2ce85970b3e035a1f1c241052903162e786e707bd009e29d802709ea2be2013c56f0a3a36540134079818a01e202dc5cf00b50f862e0898e879734d475442e9835e06d40d48cbc822f0f8c08b82e902222fd20a8c15116b605345fe415182a2052c5b2437385c20dcc35783a6878b100c200806c80b703cc0788c4d00b50e9e17083f683c30784682432b8a861744195407d892201f437e84df0d950e861b38334873b151c744439b8a8e087a1cac4a102050e1e15a80f907c109be70d87091b7204ec20c841709d21614137437b8b3217c21b8c5cd0a8e0cae288832a86d715041198e3286c30e842c3435b8b4e0fac4744359953a2b0a1a4cac306b22ac2194c421055d0c7635c8c9085d70bd43bd41cf839e2dda174c3e3022e301a16fc1ab036a331a16cc2411d310b1e00082a10f1d0b0e0348061073505260a48bd5188a058c63d414982922ea40b28b9a855b0ab41618c4302c62f4a161c16502ce2e62156cba718f205a461342a7867e15942b08208852f2f5c63e8163188d0a2e05780a9169d09ee2f385e30b45) (ReplayFast.packedGroup 6 0x9c012874a80b719446be81051d3617d42b987628073016c01c887900e30014212844d06f20e2c18d8cb9170a053404a405b800a3be401c8005089a01c421283790636016c03a887510f6212c43b80730b7e0f2c3844075800a113401c8071084a0c6c02d897300ea25b202dc38507160d7c02d887510f6143c08a87110d823b2425284750be9016e02d8143020501c601c8005084a0de41c5838500e221d4435885b10f6212c28785b11ad901c64b9813108ea17d4252800306be143c29485590dd61894304406f9d6e207201cc039000a113421e8425061e0de41c5831b197234ac5c2811b015a05ec3278637011201c4037809d17e10006000820880f3000403c4081800202020cac0010549061e000827a82ef00041534173800208820b8c00103d905b60008e7482c300042784153800208720a7c001090904ee0008476825700040a94111800219ea085c0011dbd03ee0008d1081f3000473540e98002085a064c0011a31031e0008d16816f000464a40a180020c4a04fc0010a1102566488cb902be314c2508ee48117143c7644039800a113460a4027868a2572002c005103e00144158027000a1094232842d0856206c371865b10320c7c28780391cc2209a01cc7f50a720ce404b82b700721744045403980722072045c5431bde128c1398191040a074c40a4039857e2092013c00510560014212808b103611941d18027012a3a8c41c402787461cfc3a1883b013e10a442b81431d1e0c0470b86bb1b4a19747018713014215447308e7304822014292853b004e074c1a68ebb012e09d473e80391116333c05a82b902da08145d381a9022102860398890813f20ec44a887107d22f1a045c005084a119404583a3105a027c28d84c51cc2360c0508429046e02dc11f857f0b8a066449440b790621fe4427819d101502862188036813f0e8c04f8429014220dc4088279027a1a8a050c50f1aa63a8c418409f87463bbc7518834811721a4419808b10c61314730885f0ff6144c13b80c6811704f420940378002146c21d808b060a396c29f869301f635940f082e7006d022e000851b087603e429f81e10d250016045800512e211944a6809f028610ac4ab8923029e25ba04fc94d1ae23b3c491896d013e229a045c005084a119404580b7085a04e405086bf1bca1aec6ef842b087a258c72880c904fa39846f78997131a3b1c4c940c9916614cc49740b788ca10b409c80a10d7e37946b888b3125e382c376408b800a11940458ecf085a04e405b849d1b4a1c4c6a48002816f000c4a3891f0a1e169c137409f8a1e068a045c005084a04e4232842d1ae2050c0008601013e040c18a8e0f0a46013430c8c7e800b00140458970800b04ac09c80b7011600142128465085202846d28721114a265c6e0860f0006398446240b7800a175c045812b076e10f434180b713de1f5c3ec890513c603a42dc80c9137209e412584c70c923404339817102e615f434e866707660ec412b8d5b03623a2a05bc0050d06022c0958139014222bc49740a1893a1d644ee408b814204ac002842508ca10a405b810b1cc2050c185827f011605da085c3b5000634fc3848d351b8225ba05bc10b016e39844b781390276369439088b11b623b044c5413b893a1d644ed40a18256001421283b70286175c187843d01421544730827f061604ec09c8137124504ee62e8c7918ee05c40b983a6814304ec4a685b10006143c050413b8272104c001412b82562662096c51b1b0504ae4b9812b025a04e44aa87591b4a1c4c303412b800a1a0c4b9813902561d1c09d87591b4a1c4c70e8195122104ae09c812b0b621d646d287131a7e065448c412b93ee143c095413b8256144c4f9412b8272277c480849d1b0a1b72002c425000a04aa098c10b00060ed409d410b816e042c4c8412b88ca04ac098897108ca04ac09881610272061c4f48a0b14121d642df8e611b4a3abc46741878272171c36f8da50e4224ac4c98e61116505862948139045a27a450585bf12ed04c621d8131076a04ec097414f87d23b4a09dcd3f0e1234d46e08eb7140104c608580b71d6a2642095c99912e61194095843b025f3ad4001412b8a1e04b4374812a825b169c2d889fa800b000421284650876001428d84310d2614fc6c181e101f104ae09c87591b5627aa002c12b025a285c5018a13120a26e42948004825b26640968529000504b609c82350c76258a095c12d0256285448189ff136e001413c84e509b63782096c003025a042c4b2412d874a042c09c841712aa3694389860c825725cc08a87091a6a3adc4ab41159a7e34ec2d888fa8217143c29481390c5103be2878517108503562df88288163000405840c9827239fc4dc40c7901a2a7c3fd40b78b7e169c69e8e6e81630ad405840a18a520d0c491408b8942022a04fc4a1013e0572045c19301aa252203bc83904ee200203ac529075e143c1a18499125901ce69f85b10b4e2192028c59106f5013e00085e7090901361398160806b1be41224009821e0022018c5bf07c100260d5825e800b09e43a0400196761084000844d167d000605b8da900020b1c21240018002002427b846d09de11bc0f5856d099e289c4c88d551669000621281eb061e013403a843d0012000415084f708da13bc237856d099e289c4c88b3501422bbc0028031007e)))) (q (q (ReplayFast.packedGroup 6 0x14d404b815680af113c04440498cea1c7c64b404798fa0a14632402b861601ca014c2df19450066651891b18fd003e05d80ec801306641e8869e800f1ca40038bd1051e2eec0038bd1002e123c5c6805500b2015c029814b001e2eba003c00712762e340228b9f0012011c067810f178a06ac12e400781462ef40f7801901462ef40048047008a2f140d58b9f021e01245f0818d16a600ac49d8b8d019e18fc0f38025015e191c00382d317e611f45ee400980aa005c2438055076e00a40228b9f00922f841dc8beb17e2114432a85d70efa0d7c392800907760ef4087825b14d629bc0c6825304aa09445de86f5044a1b1c25e81e703de111c3c18025014e0aec5904029808a2e7c0248be107722fac1db8047178a06ac087805500b200a4335840f0bae0982004c045173e01245f08bf107722fac1db8047178a015402c80ab005219ac00485d70822112c5f6402980922f845f282d5008e01143928b9f17e20ee45f58bc50356043c0c680291b922eec229877d06d20dbc1b687770f16020c3ba40ab808a2e7c0248be117e20ee45f583b700aa0164228840a8147015400b8496806f0b8408e8632804b009464e8037187e050c6388165050a337a02fc0110d3d01061a3812a806f00dc298828519be010463880bb02ce2f32020c0db098100de01b8025193900de679844f19e10096012816f02861daa012ccf302de009401b84a10a1a2eb4166403783ee02ac05183d519ca0f5c1db802502b2056c5e68cdf0e9602fc01b8159179a33b416b804115fe039c678805f02f210fc058829a80bf33b416b8cf101a2039c02f8aff01d602d4058cce3016233a205fccdb034a098c0dc86ab030a067c10a8cf5092a047a05ac0b5005a2452058c347089a0bbc09540a3820e00960558ced00be05bc012801d019a034c06d850d18e205640ad8bcd19be028c0588351068e0d3c6748ce5087e010405f8d7d020a304c6768aff00d2018404d82150426098c386863919c502fe67682e1065e034c60980cd004a2bfc1db83d7085203ac064862f19c625e41b985bb1b5d02c606d8c7102b22f340b780d30a1a304c06f80dd019a007401280ab19da011457f809d00ca018405f8ce9087e0b8408283b707ae03ac6788ce3004e0ac42b982ce8157122c67940a3814602d404e834719d1017e0868113187e00de2508c12806b15146d6809f0c3a066a006c3fd0b9e0034545858f0f1217d401a856f071e0e4423a4035806a0ff400685f5038e173c545858f0f1209940138705035100d61fe800d0bea0a4c1fe800d0ade115408b400d87fa0034765801b08621be400283910ace158c2ae803504fe05b40b08ebf09620d92006c01b0eea0ff400d8ecb0e8e129402f80450b9e01241ef839f097e00dc13980ab09921aec6d286d10e4236c43e1800d0fcd02ae3e987d50e921ef201bc037008a010c07a403787fa05ec0228049018a113c01b405f8f6a1f2c3ef84b30fdd00de021804505121d840a4401b81ca006c3228389086200dc2e785e10156017c21d846480bf017c37c40ab860a14fc0b8869280bf006c21880e5006e173c0638389189619c45e7843b0ec2054201bc01b0862031c01b805f01ca19141c480c108ca0014233804500921d8418a84d50ce202ac13f80b0818300dc00d8645071204b4060815f089e10a40b98d871c2505ce261861b03660a7409086d482bf00dc02f811782f61be201bc05f01ca0e242188117006e11940af87610df1057e02f8389022e0394218803708ca006c322817d179e10c406384cb099a1a143388151850a0a5c25c8072822f10c40b9838900be117c072843a8157157c0b8405f8036191426684cb080e1f942f2843103320ff407280ab1c82017c349843b03a902ae072801b0c8a133426584070fca0ff41c48c4b08761ddc024862080cf01140ae401b8bae019c07280ab0df219142618389003638f41968e7281570e24002846512761ca41c480430156011408b8c4b061e154421e843b0ec20edc0a840e58b9614f435382831dad019e32284c3060e0e2409683e507fa178422c8c4d0896188c1c3815f053e191426184a5071204b403380e50e661cdc39787450b0a1c020a8c151074e1682072c73d0e661cdc39a87310e5e16bc0724005800a119a0c1c929135226ac0c189a2835317d41498466833b10ac0c4419981921af20cbc3fd00410626013846080e3113c225807082f701147114157866a380c778403984fa00e2098c279022b0b8c2aa87090e363532031c27900c503be385887681cb11ac2e483610ddd02b66d286270d5236ac22181571b8902562d385da8113112c013407583a60622039c4791169019e013844b08ae101420382470ae217ac14a878d084a398413f405b8a2e144c4e740398ce203e419f866e804f00e40028071004e11341c4837f0f1a14f47658553179617e441482d9094a016c072897080b7169c02d8dc71031016e3fe87f709a21ffa013c14300e200e4002844d01ee009c2268bcb01ee016c2fc84a1084a0c5c3fa881f1032025c5f48bab17b62e2c09e83ab1065016e2a9837d0a920de41c0820f1afa04140838067004a007426b82cb0136016c17d835c80b731bc4498991110e20e4400886d10ee03bc296846b027a074c1d285fc804f11342a986010b96357c02d842507160e1423a83db0592) (ReplayFast.packedGroup 6 0x20672e8e4d08cd01de6a284c680e3050c031c06300e2022c28c406380e2018c647808b17da059c1428d0c80eb169c2e183ed00ee34fa036c19302d6252202dc1770bf239142a0805a80af261402b898710460eb44934057930a01d40368981002e260c04a84a500ae25a203ac975130a01b44c08075130e020400b89828103169c036898100ea261c040893909a225a2040c06d1da2260203bc0ad0e2501b6040897500ee261c0368021041e25a44a1830106ce19a4411406d80ee261c036827d1156249c04c898480db02044ba8077130e15446f7897f013e260c26784ab1a5a0fb44ad820f044e250c455809700da17e45f9409f810225d403b89871cda26141fc854912860d9c4118175088902064c28077130e020413e88ab124e02662878ea711c902064b48077130e1a6c4a1898507f20c7c4a84077924e138c4b44075930a01d44c1800d12b6006c49c8969074a13246d28713193e239203ac5bf12d22614181895080d3031c0ae404d84b220b200cc04d0031004e091801280c71284157405b83ba054c074821e80a7114c6974045827a23a46b480438e1236e41054017802e0a1435a4017802e14f40228241008624bc02d899b136a253402985b480b7010c497805b077e248202dc017123a010e02d897100b6005c09e8063131219dc6d2804280c735c4459405b802e1ad41398d7100b604f403a8d6904da227a02dc94d002e011402d80630b96188c6b885b11c361c443468069119a234c217842b1182234425d88b880d3005c022805b0d6a09cc54f88e080c7005c35a82731ae2018c034851700ea253445381a3103d01d628b81a680d31ad41398d7112e2326c20e81d31165018e49e889f00ea24d2029c4a51d31005e120853d0a3615b41c68ed9099600542e584cd00a604241af8e071ae23ae400d84310c46020434986b504e615440a184210866100c0aa86e700c601a41598133014a1fd440a83d503a611fc04c86750d76005c372807681331fd432e8e03103214e404b8201066e19f45f382d70c09025629e82d8811f03fc08283a901ba0442045c08b167a031a045c0b9050a1ea425082868113173c00885f080df116c3484013829e16442c483d3037e1d2c04780130046187a02ec1c705de032c02e405988b2295a025c821009604e44b3404b88423b9a01cc6010071009e40c804b004e01640378da3103d016644b88790a56224c2df8d9f10cd00260048088804f2064037802710ce368c42d4027804e0c3c2138098804f206402c85cf012a0ff41878551004e028a037c04b10590166025882d10320bf404a809f00b21fd4037881905fa14ac04a808a813f027c437408b8e3e1c6c70186c10c4a0ccc04588ad056e12941ce8848813f0bf430b871d00b21c7c44483710fe9012e1878425012a0c3c2a880a10096027c44985cb10ce206404a8197014714ac288830f0aa2348c76680f31d3e0a8407083110b761a3c2f686f11ad5027e02588190a560254288809f014622b438887090d1a1b046dc85f30ab20a8425280ef032e17d46aa8e9e8147012c4328819012a348c6b887f50bf20922025c819012a175c05185ab014e012c1f88695078221e2053c0951032028c28880a70856008469483e910de0c7c43540a7812a20640518553105622b418487091dc621ca051c8670b4e0c24257886106561c42013c027000e3492050c3931a45027e18780998aa20e4c04a8d22804f0e4c1cb8026812b0d8c40c408d903a20a441085c30a7a0b6425283ed06b5021613a8301027a17fc2c085750af6160c138402788b6009a03ec23303ae3aaa002cc4d1ba6001203bc80f10163a0c404406983ca0282031c4a1189a03cc07883df00d21b1200bc0171019010e3ac841905fe24ca018c2791dd9005e37288328013005c6b183fd105a002440c881b01aa0e6440f40098852002200bc81b07fe0fec1fe83e5087a01f4765801700c616ac03b81f51cc2150402181a50062207c40b82ff012a115c22e845119de02346588113010902562b78dbf094a142c04a882a8087010c10d40778fea018c03e83ff07f6005c765881b103e20b42df8537154a1034495882f0e361a4c6d08e171061018e03e83fd110e0ff476588950b8a01dc42288391036018c43b407787fa3b2c44a83ff07f6005c40d8e610d2601dc43b8e9d10a501f603e83fd105101f6413882b0e2a2092004c2c50011015e2d3807c800f001c02b4089800e0622002c007000901c6003807080cf001c0ce4027800e009a02ac0070789014e003822a808b001c2404043800e1c1201ac0070d09005e0038246802b11d4003c76100aa014c00381810069001e0338007089e005c00a8043008a050428c4007802a005c0a080068107114c22c8d2e80e716fc732406d86ce349a003c043008a001c62c81631921019e3b080358086019a009c18704cd00262ea85451b5a257c74381c105f200241ff80730eba01b46a08353017a0862004c03503b204944af8e630a8a257c6d681c1006a076409285e50106004c186800881070d4c281810a806b257c01a80111cc500d61e380350e32102201ac7ed006a16f420440358b3a163c4af8dad0a8a136430183050a3e0d7404f8211006901ce4af82f91b5a07042ea85451d0e0ff461d83ff128a1d74036835306aa038c27980990c1606ec2c7837480b3)) (q (ReplayFast.packedGroup 6 0xc92002c001000602e400080030206001c20a80f300c2026c00e809c800300140058001051e05bc0068c73175600ec1488025008e31b4644816903fa06d40548c2b045212840908663180201bc0168037190900360028001050a343c0b38bf0800b0004010800b0002000c0028206801734bc000c00300e2003400180d70cbe0a441478285004a002c0148013003e00fc01581a1002a008c097803d0002012c020816d030203b429881e306822ddc0e7828b02120ab43e7802f05d22274249813705ae31d200ac00301ae0a1400580088027000c06b828500160024001828f004a035c02886e7005236d432f82910026173c00c85730a8a36b416283eb0842036409086fb011600d4428835680270a143b8400d8006035c1478d71050a0094014800d002602ec2988015069e03143b840159ae20022009c1d7050a35c4148854d0736006421c400d8522075c00f8038801301c421b4003902a201c1258009001a000c41585b3002604c40228894802721dc009887a800720ac00480170ba6205402487f5000609cc00a401384f201ca004c009102a005c00d887909c6225c0098027009d006e4038815002e34ec01987090fea36e46ac81310416089c43d400980a6005c0048807102a006c021400980a6005c004842b009900260298009002d013640a88070496013441585b30a1e34ec15e87091d1e03546b34053900e205400b8027009e04c469d80330e121fd46dc8d5904162f7c43d404f902a050c73f8c90804f208440a8807002e010c217882b004e180469d80330e221c243fa8e031b7235642ec854b04160244425883f0a5602dc17d83a08087013c747889710f635a40218d3a809f092c0988e7f04d5003600680168073012c21b40198aa200e2001c0190005000600080028097065400140499dd2000a020ce73000500fe7278002807b0e0c00140238a7e000a00fc51d0005007607d84228033395c00b400b8016172c00f8eac8017172c6f385ad0a92002c00c828f00d9006600f80190d6a37bc01c829480171c0c30083cd0942172c2d6854909fa13b46f386b51bde007c02584210cda00e42f485f919b20b0c07f808f004600742dd818f003201e40f981ff009e391c0058129010e231a01cc011051e36d432f81df0111003e00284a101ed0016007845b000900c65638ab3029a2922014c58b01121e4a00cc29105060a341f18029008200640188891112e143c403822f1d4e1fd2018c291024d00664de883b02ea2b340a18949007e0062014c283052200a440a822f03d60c2c0a1809280533bec01485d701ae16fc01e40299df6014c01c8279051a0a0c67b82911946046402983e300aa05d44478029049609340c581e7198100a613c80490d82088c018852904d61c6c09a8d45129209a4270855b06be017c014405585220a0c14683e300a609e450f8eed0e36208403b890680a709e46a18137022a201a01ec22f007a1fd2020c22f04820a0c77d804b0082035c02985ad0ba6005a029cefb0c020a0c14884ed0276050c00c4041850637bc14682911cda010406180028083172c39c80670bea17a42dd81c909a60bcc0f5832d084500e606b8892804b0094041801103e1005e00b881c801b173c0068826802f00e400b882c807b20541f988068073205441586c9103d00865a080c6802f205400b80211ae200e2010c017102a0084410801f04fa00e63fa882b0066201a010c017105620a403a881e802f20ac00b87f50072000a00bc01700062084010853d1dae205440f88170a2e02146668818802f10f41db8003002e023200dc01f07fa017200bc5cb001b20ac00b8815001a1fd412780158bee201a006c01b103a00342a0824108623b0c26584cd097e147433880f900a608c419d81f9002a015475f804107b5006e00d80171059006e00b881500361c6c6a286251c3a015c1b587f5049e1b94403401b8b8e3bd2006c00d0036207440b803d1056015c2d784d1103d00f612085bb039a130c7148aa105e217bc1c8801480430a0c00fc02100f62df46f7869b0c0208e4032814700fa115402d8e45028a083400f8d8e804301ec5be80070a9639b46f785dd0d3601640018021010201ac4b1897100fe00f44fa84ab13f101fe4c6807f138a1a844d3407f827a322c1f4899680d701ac4ab894112de2534350896a80d7143c035807f135e0c7c4d2407f9252143c255818309ce0c7c49f406b827a323a032c07b0a9637bc34d806500d601fc0ed407d80f6152c7368def0ada0cf42b781c1041901ee2ee869b00b204040b58bb3129101e614a80678bea17c417b820280b317740a1805880bb0a14033405980322f3c1e440538a8214740eb867100f201f201fc0c707290096012817f1ab9009602c805314ad004e14285dc8017173c2f685bb0b161ac42fa84a100f6002c74f8cd505ce004c1ec400b80f6173c2f684a10b1634a41db85f50bae00fc0c88095087a17a469783ef00ba0f546988e9f183e009468d81ad05de18ac005804103f62fb204ac03f00f6173c2f684a10b7634a408d83b70bae34c460f82e5035a00b414c809501660c8409f8c110632038203dc4a11a520edc2eb807b012a00fc08d8d31183e009417281ad005a02cc596407b8b9e17b42c585f51a5e004c66a405d876e17a4697805d07aa307c68d807b01fa345204ac28d0be9) (q (ReplayFast.packedGroup 2 0x31c004400b800e2d02004c1e909420c72003c00300c600140008003000e1284004860100d1002603480d70b2616743c9800900220f7c1a786fe800f000c0008328800b000c0008103094200040ae8001000600142c9859d0c022cf40188009000e035c3c9834f00220e541ef40058002000c00281d1001e) (ReplayFast.packedGroup 0 0x1430002001c00280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19622 : (runProg 6 (evenMask 217) (s19622,get4 s19622 0) p19622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h47 h64 h78 h79 h86 h91 h94 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19622 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4781 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,(R Z5793 u109 109),Z1153,Z1153⟩,⟨Z2276,(R Z7065 u47 47),Z2276,Z2276⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z214 65),(R Z4889 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z6154 u46 46),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2607,(R (R Z7382 u64 64) u128 128),Z2607,Z2607⟩,Z3635⟩,⟨⟨(R Z541 u79 79),(R (R Z5381 u90 90) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u53 Z1885 53),Z6506,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5495 u27 27) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2065,(R (R Z6878 u46 46) u47 47),Z2065,Z2065⟩,(R u57 Z2926 57),(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1180,Z5854,Z1180,Z1180⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z333 u79 79),(R (R Z5211 u27 27) u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1712,(R (R Z6232 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2663,(R Z7457 u46 46),Z2663,Z2663⟩,Z3716⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z5421 u27 27) u91 91) u93 93) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1970,(R (R Z6652 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7837 u46 46) u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3885⟩,⟨⟨(R Z968 u91 91),(R Z5531 u93 93),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2086 57),Z6917,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2943 121),(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4842 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z6006,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3428⟩,⟨⟨(R u68 Z371 68),(R Z5260 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1787,Z6330,Z1787,Z1787⟩,⟨Z2700,(R (R Z7538 u64 64) u128 128),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z5456 u27 27) u91 91) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2008,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2008,Z2008⟩,(R u117 Z2836 117),(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5576 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2212 u47 47),Z6964,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3001 57),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4863 u78 78) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6082,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2503 u128 128),Z7302,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3548⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5319 u27 27) u90 90) u91 91) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z7663 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩,⟨⟨(R u15 Z713 15),(R (R Z5478 u27 27) u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2032,(R Z6760 u46 46),Z2032,Z2032⟩,Z2895,(R Z4290 u90 90)⟩,⟨⟨(R u86 Z1105 86),Z5718,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2240,(R (R Z7021 u64 64) u128 128),Z2240,Z2240⟩,Z3086,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4785 u78 78) u90 90) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,(R Z5812 u126 126),Z1158,Z1158⟩,⟨(R Z2289 u106 106),(R Z7078 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z250,(R (R Z4896 u78 78) u126 126),Z250,Z250⟩,⟨(R u96 Z1638 96),Z6170,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2611,(R Z7389 u47 47),Z2611,Z2611⟩,Z3649⟩,⟨⟨Z546,(R Z5403 u90 90),Z546,Z546⟩,⟨(R u117 Z1907 117),Z6526,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩,⟨⟨(R u65 Z849 65),(R (R Z5499 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,(R u121 Z2930 121),(R (R Z4355 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5866 u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2432,(R Z7184 u46 46),Z2432,Z2432⟩,Z3341⟩,⟨⟨(R u4 Z340 4),(R (R Z5215 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1738,Z6250,Z1738,Z1738⟩,⟨Z2668,(R (R Z7473 u64 64) u128 128),Z2668,Z2668⟩,Z3722⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5426 u27 27) u91 91) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1974,Z6666,Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R Z5542 u93 93) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2125 121),(R Z6928 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2948 57),(R (R Z4413 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4849 u78 78) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R Z6020 u47 47),Z1235,Z1235⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3456⟩,⟨⟨(R u68 Z378 68),(R (R Z5275 u106 106) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1814,Z6342,Z1814,Z1814⟩,⟨Z2707,(R (R Z7587 u64 64) u128 128),Z2707,Z2707⟩,Z3762⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z5462 u27 27) u91 91) u126 126),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z2014,Z6716,Z2014,Z2014⟩,(R u117 Z2846 117),(R (R Z4194 u27 27) u91 91)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5670 u106 106) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2220,(R Z6978 u46 46),Z2220,Z2220⟩,(R u57 Z3013 57),(R (R Z4584 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4867 u78 78) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1469 u30 30),Z6094,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7323,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3570⟩,⟨⟨Z459,(R (R (R (R Z5325 u27 27) u90 90) u91 91) u126 126),Z459,Z459⟩,⟨(R u68 Z1851 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2039,(R (R Z6778 u64 64) u128 128),Z2039,Z2039⟩,(R Z2906 u128 128),(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R u86 Z1114 86),(R (R Z5759 u106 106) u126 126),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2245,(R Z7028 u47 47),Z2245,Z2245⟩,Z3094,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5829 u109 109),Z1167,Z1167⟩,⟨Z2293,(R Z7114 u46 46),Z2293,Z2293⟩,(R Z3233 u64 64)⟩,⟨⟨Z281,(R Z4900 u78 78),Z281,Z281⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6186,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2635,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2635,Z2635⟩,Z3683⟩,⟨⟨(R u4 Z555 4),(R Z5407 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1945 u46 46),Z6602,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3877⟩,⟨⟨Z917,(R (R Z5503 u27 27) u91 91),Z917,Z917⟩,⟨Z2076,Z6902,Z2076,Z2076⟩,(R u121 Z2934 121),(R (R Z4359 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4815 u78 78) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1211 86),Z5962,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2448 u109 109),Z7196,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3355⟩,⟨⟨(R u4 Z347 4),(R (R Z5219 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1762 u106 106),(R Z6278 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2674,(R (R Z7483 u46 46) u47 47),Z2674,Z2674⟩,Z3729⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5430 u27 27) u91 91) u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1984,(R Z6678 u47 47),Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2159 u46 46),Z6934,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z2952 57),Z4488⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4855 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1291,Z6034,Z1291,Z1291⟩,⟨Z2485,(R (R Z7282 u64 64) u128 128),Z2485,Z2485⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R Z5285 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨Z2714,(R (R Z7622 u64 64) u128 128),Z2714,Z2714⟩,Z3780⟩,⟨⟨Z663,(R (R (R Z5467 u27 27) u91 91) u106 106),Z663,Z663⟩,⟨Z2023,Z6725,Z2023,Z2023⟩,Z2859,(R Z4224 u109 109)⟩,⟨⟨(R u53 Z1036 53),Z5687,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2225,(R (R Z6991 u64 64) u128 128),Z2225,Z2225⟩,(R u121 Z3036 121),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4875 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1473,(R (R Z6100 u64 64) u128 128),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5353 u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u68 Z1859 68),Z6466,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3831⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5486 u27 27) u91 91) u109 109) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2051,(R Z6789 u46 46),Z2051,Z2051⟩,(R Z2911 u128 128),(R (R (R Z4316 u27 27) u91 91) u93 93)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5777 u106 106) u126 126),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2254,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2254,Z2254⟩,(R Z3101 u128 128),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1176,Z5838,Z1176,Z1176⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7148 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3257⟩,⟨⟨Z317,(R (R Z5198 u90 90) u106 106),Z317,Z317⟩,⟨(R u65 Z1689 65),(R Z6218 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7430 u46 46),Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u4 Z563 4),(R Z5414 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1963,(R Z6638 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2780 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3881⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5508 u27 27) u91 91) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2080,Z6912,Z2080,Z2080⟩,(R u121 Z2938 121),(R Z4378 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4823 u78 78) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1217 96),Z5978,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2452 u79 79),(R (R Z7201 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3375⟩,⟨⟨(R u68 Z361 68),(R Z5250 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1771,Z6298,Z1771,Z1771⟩,⟨Z2690,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2690,Z2690⟩,Z3737⟩,⟨⟨(R u15 Z603 15),(R (R Z5448 u27 27) u91 91),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z2003 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2822 53),(R Z4039 u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5564 u93 93) u109 109) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2198,(R Z6943 u47 47),Z2198,Z2198⟩,(R u57 Z2956 57),(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4859 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1313 u30 30),Z6042,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2493,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2493,Z2493⟩,Z3505⟩,⟨⟨(R u65 Z422 65),(R Z5301 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1828 4),Z6394,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R (R Z7632 u64 64) u128 128),Z2718,Z2718⟩,Z3787⟩,⟨⟨(R u15 Z707 15),(R (R Z5474 u27 27) u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2027,Z6742,Z2027,Z2027⟩,(R Z2880 u64 64),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5709 u106 106) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2236,(R (R Z7008 u64 64) u128 128),Z2236,Z2236⟩,Z3072,(R (R Z4643 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u15 Z1569 15),Z6126,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2581,Z7365,Z2581,Z2581⟩,Z3596⟩,⟨⟨(R u15 Z506 15),(R (R Z5371 u90 90) u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u68 Z1864 68),(R Z6484 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R (R Z5491 u27 27) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2058,(R Z6825 u46 46),Z2058,Z2058⟩,(R u57 Z2918 57),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨Z1134,(R (R Z5786 u106 106) u126 126),Z1134,Z1134⟩,⟨Z2268,(R Z7049 u46 46),Z2268,Z2268⟩,(R u57 (R u53 Z3110 53) 57),(R Z4773 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4782 u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,(R (R Z5794 u109 109) u126 126),Z1154,Z1154⟩,⟨Z2278,(R (R Z7067 u64 64) u128 128),Z2278,Z2278⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z4891 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z6158 u47 47),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2608,(R Z7384 u46 46),Z2608,Z2608⟩,Z3642⟩,⟨⟨(R Z543 u91 91),(R (R Z5393 u90 90) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u53 Z1888 53),Z6510,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3862⟩,⟨⟨(R u1 Z825 1),(R (R Z5496 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2066,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2066,Z2066⟩,(R u57 Z2927 57),(R (R Z4352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5855 u126 126),Z1182,Z1182⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z7173,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,Z3317⟩,⟨⟨Z334,(R (R (R Z5212 u27 27) u91 91) u106 106),Z334,Z334⟩,⟨Z1729,Z6234,Z1729,Z1729⟩,⟨Z2665,(R (R Z7460 u64 64) u128 128),Z2665,Z2665⟩,Z3718⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z5423 u27 27) u91 91) u93 93) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1971,Z6654,Z1971,Z1971⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3886⟩,⟨⟨(R Z969 u91 91),(R (R Z5532 u93 93) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2945 121),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4845 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1224 86),Z6010,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7260,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3430⟩,⟨⟨(R u68 Z372 68),Z5261,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1789,(R Z6334 u46 46),Z1789,Z1789⟩,⟨Z2703,(R (R Z7560 u64 64) u128 128),Z2703,Z2703⟩,Z3758⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z5458 u27 27) u91 91),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2010,(R (R Z6709 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2843 117),(R Z4047 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5582 u93 93) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2215 u47 47),(R Z6967 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3002 57),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4864 u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1438 96),(R Z6086 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2504 u128 128),(R Z7303 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3550⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5320 u27 27) u90 90) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1837 4),Z6426,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩,⟨⟨(R u15 Z716 15),(R (R (R Z5479 u27 27) u91 91) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2033,Z6773,Z2033,Z2033⟩,Z2897,(R Z4291 u90 90)⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),(R (R Z5730 u109 109) u126 126),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2241,(R Z7023 u46 46),Z2241,Z2241⟩,Z3087,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4788 u78 78) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1161,(R Z5814 u126 126),Z1161,Z1161⟩,⟨(R Z2290 u106 106),(R (R Z7081 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R Z254 u22 22),(R Z4897 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1640 96),Z6172,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2623,(R (R Z7391 u64 64) u128 128),Z2623,Z2623⟩,Z3651⟩,⟨⟨(R u4 Z548 4),(R Z5404 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 Z1909 117),(R (R Z6530 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R (R Z7790 u64 64) u128 128),Z2753,Z2753⟩,Z3874⟩,⟨⟨(R Z885 u22 22),(R (R Z5500 u27 27) u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2071,(R Z6898 u47 47),Z2071,Z2071⟩,(R u121 Z2931 121),(R (R Z4356 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5871 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2433,(R Z7185 u47 47),Z2433,Z2433⟩,Z3351⟩,⟨⟨(R u4 Z341 4),(R (R Z5216 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1750,Z6266,Z1750,Z1750⟩,⟨Z2671,(R Z7475 u46 46),Z2671,Z2671⟩,Z3725⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5427 u27 27) u91 91) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1975,(R (R Z6670 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5543 u93 93) u106 106) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2151,(R Z6929 u47 47),Z2151,Z2151⟩,(R u57 Z2949 57),(R (R Z4416 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4851 u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),Z6022,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2481,(R Z7274 u46 46),Z2481,Z2481⟩,Z3462⟩,⟨⟨(R u68 Z379 68),(R Z5276 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1815,(R (R Z6346 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2709,(R Z7601 u46 46),Z2709,Z2709⟩,Z3763⟩,⟨⟨Z653,(R (R Z5463 u27 27) u91 91),Z653,Z653⟩,⟨Z2018,Z6718,Z2018,Z2018⟩,(R u117 Z2847 117),(R (R Z4196 u27 27) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z5671 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2221,Z6980,Z2221,Z2221⟩,(R u121 Z3026 121),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4868 u78 78) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1470 u30 30),(R (R Z6097 u64 64) u128 128),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7334,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩,⟨⟨Z462,(R (R (R Z5326 u27 27) u90 90) u91 91),Z462,Z462⟩,⟨(R u68 Z1853 68),(R (R Z6448 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z7678 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3827⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2044,Z6781,Z2044,Z2044⟩,(R Z2907 u128 128),(R Z4310 u90 90)⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),(R Z5760 u106 106),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z2246,(R (R Z7030 u64 64) u128 128),Z2246,Z2246⟩,Z3098,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1169,(R (R Z5833 u109 109) u126 126),Z1169,Z1169⟩,⟨(R Z2294 u106 106),(R (R Z7117 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u15 Z289 15),(R (R Z4901 u78 78) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1649 96),Z6206,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2639,(R (R Z7397 u64 64) u128 128),Z2639,Z2639⟩,Z3684⟩,⟨⟨(R u4 Z557 4),(R Z5408 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1954,(R (R Z6626 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z7804 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩,⟨⟨Z924,(R (R (R Z5504 u27 27) u91 91) u126 126),Z924,Z924⟩,⟨Z2077,Z6904,Z2077,Z2077⟩,(R u121 Z2935 121),(R (R (R Z4362 u27 27) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4816 u78 78) u93 93) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1212 86),Z5966,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7197,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3357⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5220 u27 27) u91 91) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1763 u106 106),(R Z6284 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2677,(R Z7484 u46 46),Z2677,Z2677⟩,Z3732⟩,⟨⟨Z595,(R (R (R Z5444 u27 27) u91 91) u106 106),Z595,Z595⟩,⟨(R Z1998 u47 47),Z6682,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5550 u93 93) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2161 u46 46),Z6937,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z2953 57),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4856 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1302,Z6036,Z1302,Z1302⟩,⟨Z2487,(R (R Z7286 u64 64) u128 128),Z2487,Z2487⟩,Z3472⟩,⟨⟨(R u65 Z415 65),(R Z5286 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,(R (R Z7626 u64 64) u128 128),Z2715,Z2715⟩,Z3782⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5469 u27 27) u91 91) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z2024,(R (R Z6730 u64 64) u128 128),Z2024,Z2024⟩,Z2869,Z4250⟩,⟨⟨(R u53 Z1038 53),(R Z5691 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2228,Z7004,Z2228,Z2228⟩,(R u121 Z3037 121),(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4878 u78 78) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7350 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5356 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u68 Z1860 68),Z6470,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2052,(R (R Z6792 u64 64) u128 128),Z2052,Z2052⟩,(R u57 Z2914 57),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u86 Z1125 86),(R Z5778 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2264,(R (R Z7036 u64 64) u128 128),Z2264,Z2264⟩,Z3102,(R Z4730 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,(R Z5841 u126 126),Z1177,Z1177⟩,⟨(R Z2320 u46 46),(R (R Z7166 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z328 u79 79),(R (R Z5206 u90 90) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u65 Z1692 65),(R Z6222 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z7432,Z2659,Z2659⟩,Z3707⟩,⟨⟨(R u4 Z564 4),(R (R Z5417 u90 90) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1965,(R Z6642 u47 47),Z1965,Z1965⟩,⟨(R u117 Z2782 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3882⟩,⟨⟨(R Z964 u91 91),(R (R Z5524 u93 93) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2081,(R Z6913 u46 46),Z2081,Z2081⟩,(R u121 Z2939 121),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4825 u78 78) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5986,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7226 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3413⟩,⟨⟨(R u68 Z365 68),Z5251,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1773,Z6302,Z1773,Z1773⟩,⟨Z2693,(R (R Z7488 u64 64) u128 128),Z2693,Z2693⟩,Z3738⟩,⟨⟨Z609,(R (R Z5450 u27 27) u91 91),Z609,Z609⟩,⟨Z2004,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2004,Z2004⟩,(R u117 Z2833 117),(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z5566 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2204,(R (R Z6945 u64 64) u128 128),Z2204,Z2204⟩,(R u121 Z2974 121),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1394,Z6044,Z1394,Z1394⟩,⟨Z2495,(R (R Z7292 u64 64) u128 128),Z2495,Z2495⟩,Z3538⟩,⟨⟨(R u65 Z424 65),Z5302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1831 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3789⟩,⟨⟨(R u15 Z708 15),(R (R Z5475 u27 27) u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2028,Z6743,Z2028,Z2028⟩,(R Z2883 u64 64),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u117 Z1062 117),(R Z5714 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2237,(R Z7013 u47 47),Z2237,Z2237⟩,(R Z3073 u64 64),(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4882 u78 78) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u15 Z1573 15),Z6142,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2582,(R Z7366 u46 46),Z2582,Z2582⟩,Z3613⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3858⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5492 u27 27) u91 91) u126 126),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2059,(R (R Z6828 u64 64) u128 128),Z2059,Z2059⟩,(R u57 Z2920 57),(R (R (R Z4338 u27 27) u91 91) u109 109)⟩,⟨⟨Z1135,(R Z5787 u106 106),Z1135,Z1135⟩,⟨Z2273,Z7062,Z2273,Z2273⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4774 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4783 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,Z5802,Z1155,Z1155⟩,⟨Z2285,Z7076,Z2285,Z2285⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z4892 u78 78) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6162,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2609,(R Z7385 u47 47),Z2609,Z2609⟩,Z3644⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z5395 u90 90) u109 109) u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u117 Z1900 117),Z6514,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R (R Z7781 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5497 u27 27) u91 91) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2067,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2928 57),(R (R Z4353 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1189,Z5856,Z1189,Z1189⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),Z7179,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,Z3331⟩,⟨⟨(R u4 Z335 4),(R (R Z5213 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1734,Z6236,Z1734,Z1734⟩,⟨Z2666,(R Z7464 u46 46),Z2666,Z2666⟩,Z3719⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5424 u27 27) u91 91) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1972,(R Z6658 u46 46),Z1972,Z1972⟩,⟨Z2806,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2806,Z2806⟩,(R (R Z3914 u27 27) u91 91)⟩,⟨⟨Z970,(R Z5539 u93 93),Z970,Z970⟩,⟨(R u57 Z2095 57),Z6923,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2946,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4846 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1226 96),(R Z6014 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7261 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3451⟩,⟨⟨(R u68 Z373 68),(R Z5266 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1808,(R Z6338 u47 47),Z1808,Z1808⟩,⟨Z2704,(R Z7574 u46 46),Z2704,Z2704⟩,Z3759⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z5460 u27 27) u91 91),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2011,(R (R Z6710 u64 64) u128 128),Z2011,Z2011⟩,(R u117 Z2844 117),(R Z4048 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5584 u93 93) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2216,(R (R Z6970 u64 64) u128 128),Z2216,Z2216⟩,(R u57 Z3010 57),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4865 u78 78) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1439 96),(R Z6090 u47 47),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2505 u128 128),(R Z7304 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3563⟩,⟨⟨Z436,(R (R (R Z5321 u27 27) u90 90) u91 91),Z436,Z436⟩,⟨(R u4 Z1838 4),(R Z6440 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩,⟨⟨(R u15 Z717 15),(R (R Z5480 u27 27) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2035,Z6774,Z2035,Z2035⟩,Z2901,(R Z4303 u90 90)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),Z5732,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2242,(R (R Z7026 u64 64) u128 128),Z2242,Z2242⟩,Z3092,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R Z5817 u109 109),Z1163,Z1163⟩,⟨(R Z2291 u106 106),Z7098,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u86 Z270 86),(R Z4898 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6174,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2633,(R (R Z7392 u46 46) u47 47),Z2633,Z2633⟩,Z3675⟩,⟨⟨(R u4 Z551 4),(R Z5405 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1913 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3875⟩,⟨⟨(R u86 Z903 86),(R (R (R Z5501 u27 27) u91 91) u126 126),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2072,(R (R Z6900 u64 64) u128 128),Z2072,Z2072⟩,(R u121 Z2932 121),(R (R Z4357 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5954,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2435,(R (R Z7187 u64 64) u128 128),Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u4 Z345 4),(R (R Z5217 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1760 u106 106),Z6270,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,(R (R Z7478 u64 64) u128 128),Z2672,Z2672⟩,Z3726⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5428 u27 27) u91 91) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1976,(R (R Z6672 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R (R Z7848 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4004 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5545 u93 93) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2157 u46 46),Z6930,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2950 57),(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4852 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1253 57),(R (R Z6026 u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2482,(R (R Z7277 u64 64) u128 128),Z2482,Z2482⟩,Z3467⟩,⟨⟨Z387,(R Z5277 u109 109),Z387,Z387⟩,⟨Z1816,(R (R Z6348 u64 64) u128 128),Z1816,Z1816⟩,⟨Z2710,(R (R Z7604 u64 64) u128 128),Z2710,Z2710⟩,Z3775⟩,⟨⟨Z654,(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),Z654,Z654⟩,⟨Z2020,Z6719,Z2020,Z2020⟩,(R u117 Z2848 117),(R Z4216 u106 106)⟩,⟨⟨Z1018,Z5675,Z1018,Z1018⟩,⟨Z2222,(R (R Z6981 u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z3027 121),Z4599⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4873 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1471 u30 30),(R (R Z6098 u64 64) u128 128),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7340 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5330 u90 90) u93 93) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u68 Z1854 68),Z6450,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3829⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R (R Z5484 u27 27) u91 91) u109 109),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z2045,Z6787,Z2045,Z2045⟩,(R Z2909 u128 128),(R (R (R Z4313 u27 27) u91 91) u93 93)⟩,⟨⟨(R u86 Z1118 86),(R (R Z5765 u106 106) u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2248,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2248,Z2248⟩,(R Z3099 u128 128),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4799 u27 27) u78 78) u91 91) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,(R Z5834 u109 109),Z1172,Z1172⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7141 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u15 Z290 15),(R Z4902 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6210,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2646,(R Z7407 u46 46),Z2646,Z2646⟩,Z3686⟩,⟨⟨(R u4 Z560 4),(R Z5409 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1959,Z6630,Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩,⟨⟨(R Z938 u27 27),(R (R Z5505 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2078,Z6908,Z2078,Z2078⟩,(R u121 Z2936 121),(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4817 u78 78) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1213 96),Z5970,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7198 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3359⟩,⟨⟨(R u4 Z352 4),(R (R Z5221 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1764 u106 106),Z6286,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2678,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2678,Z2678⟩,Z3733⟩,⟨⟨Z599,(R (R (R Z5446 u27 27) u91 91) u109 109),Z599,Z599⟩,⟨(R Z2001 u47 47),(R (R Z6686 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2820 53),(R Z4028 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z5560 u93 93) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2162 u46 46),Z6940,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2954 57),Z4512⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4857 u78 78) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1304,Z6038,Z1304,Z1304⟩,⟨Z2489,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2489,Z2489⟩,Z3493⟩,⟨⟨(R u65 Z418 65),(R (R Z5290 u109 109) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1825 4),Z6374,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2716,Z2716⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2025,Z6734,Z2025,Z2025⟩,Z2871,(R (R (R Z4253 u27 27) u90 90) u91 91)⟩,⟨⟨(R u53 Z1039 53),Z5692,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2233,(R Z7005 u46 46),Z2233,Z2233⟩,(R u121 Z3039 121),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4879 u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u15 Z1567 15),Z6110,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2560,Z7363,Z2560,Z2560⟩,Z3594⟩,⟨⟨Z493,(R (R Z5361 u90 90) u126 126),Z493,Z493⟩,⟨(R u68 Z1862 68),Z6474,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3837⟩,⟨⟨(R u15 Z762 15),(R (R Z5488 u27 27) u91 91),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2055,Z6809,Z2055,Z2055⟩,(R u57 Z2916 57),(R (R Z4324 u27 27) u91 91)⟩,⟨⟨Z1129,(R (R Z5781 u106 106) u126 126),Z1129,Z1129⟩,⟨Z2266,Z7038,Z2266,Z2266⟩,(R Z3103 u128 128),(R (R (R Z4769 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z5842,Z1178,Z1178⟩,⟨(R Z2321 u47 47),(R (R Z7167 u46 46) u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z5208 u27 27) u91 91) u93 93),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u65 Z1694 65),Z6226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R (R Z7433 u64 64) u128 128),Z2660,Z2660⟩,Z3710⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5419 u27 27) u91 91) u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1966,Z6646,Z1966,Z1966⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3883⟩,⟨⟨Z966,(R Z5525 u93 93),Z966,Z966⟩,⟨Z2082,(R Z6914 u47 47),Z2082,Z2082⟩,(R u121 Z2940 121),(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4838 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1221 86),Z5994,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2454,Z7236,Z2454,Z2454⟩,Z3417⟩,⟨⟨(R u68 Z366 68),(R Z5256 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1779,Z6322,Z1779,Z1779⟩,⟨Z2694,Z7490,Z2694,Z2694⟩,Z3739⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5452 u27 27) u91 91) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z2005,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2005,Z2005⟩,(R u117 Z2834 117),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R Z5571 u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2209,(R (R Z6958 u64 64) u128 128),Z2209,Z2209⟩,Z2999,(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4861 u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6054,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2498,Z7298,Z2498,Z2498⟩,Z3540⟩,⟨⟨(R u65 Z427 65),(R Z5305 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1833 4),Z6402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z7656 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3791⟩,⟨⟨(R u15 Z710 15),(R (R Z5476 u27 27) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2029,(R Z6744 u46 46),Z2029,Z2029⟩,Z2891,(R (R Z4281 u90 90) u109 109)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5715 u106 106) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2238,(R (R Z7015 u64 64) u128 128),Z2238,Z2238⟩,(R Z3074 u64 64),(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4885 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1588 96),Z6146,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2602,(R Z7367 u47 47),Z2602,Z2602⟩,Z3620⟩,⟨⟨Z523,(R (R Z5379 u90 90) u106 106),Z523,Z523⟩,⟨(R u53 Z1874 53),(R (R Z6490 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3859⟩,⟨⟨(R u96 Z803 96),(R (R Z5493 u27 27) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2061,(R Z6852 u46 46),Z2061,Z2061⟩,(R u57 Z2921 57),(R (R Z4344 u27 27) u91 91)⟩,⟨⟨Z1137,(R (R Z5788 u106 106) u126 126),Z1137,Z1137⟩,⟨Z2274,Z7063,Z2274,Z2274⟩,(R u57 (R u53 Z3122 53) 57),(R Z4775 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4784 u27 27) u78 78) u90 90) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1157,Z5808,Z1157,Z1157⟩,⟨Z2287,Z7077,Z2287,Z2287⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨Z243,(R Z4895 u78 78),Z243,Z243⟩,⟨(R u96 Z1637 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2610,(R (R Z7387 u64 64) u128 128),Z2610,Z2610⟩,Z3647⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5401 u90 90) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u117 Z1903 117),(R Z6522 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z7783 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R (R Z5498 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2068,Z6888,Z2068,Z2068⟩,(R u57 Z2929 57),(R (R Z4354 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1192,(R Z5860 u126 126),Z1192,Z1192⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7183,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3337⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1735,Z6246,Z1735,Z1735⟩,⟨Z2667,(R Z7470 u46 46),Z2667,Z2667⟩,Z3721⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5425 u27 27) u91 91) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1973,(R Z6662 u47 47),Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z3985 u78 78) u90 90)⟩,⟨⟨(R u4 Z973 4),(R (R Z5540 u93 93) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2123 121),Z6927,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2947 57),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4847 u78 78) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1228 96),(R Z6018 u47 47),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7262 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3454⟩,⟨⟨(R u68 Z377 68),(R Z5271 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1813,(R Z6340 u47 47),Z1813,Z1813⟩,⟨Z2706,(R (R Z7577 u64 64) u128 128),Z2706,Z2706⟩,Z3760⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z5461 u27 27) u91 91),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2012,(R (R Z6712 u64 64) u128 128),Z2012,Z2012⟩,(R u117 Z2845 117),(R Z4190 u90 90)⟩,⟨⟨(R u68 Z1013 68),(R Z5661 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2219,Z6975,Z2219,Z2219⟩,(R u57 Z3011 57),(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z6092 u47 47),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R Z2506 u128 128),(R (R Z7306 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3566⟩,⟨⟨Z440,(R (R (R Z5323 u27 27) u90 90) u91 91),Z440,Z440⟩,⟨(R u68 Z1848 68),Z6442,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z7674 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3808⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2038,(R Z6775 u46 46),Z2038,Z2038⟩,Z2904,(R (R Z4305 u90 90) u126 126)⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),(R Z5741 u126 126),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨Z2243,(R Z7027 u46 46),Z2243,Z2243⟩,Z3093,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R Z5825 u109 109),Z1165,Z1165⟩,⟨(R Z2292 u106 106),Z7109,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4899 u78 78) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6176,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2634,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2634,Z2634⟩,Z3677⟩,⟨⟨(R u4 Z554 4),(R (R Z5406 u90 90) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1924,(R (R Z6598 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3876⟩,⟨⟨(R Z914 u90 90),(R (R Z5502 u27 27) u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2073,Z6901,Z2073,Z2073⟩,(R u121 Z2933 121),(R (R Z4358 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4814 u78 78) u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5958,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2444,Z7193,Z2444,Z2444⟩,Z3353⟩,⟨⟨(R u4 Z346 4),(R (R Z5218 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1761,Z6274,Z1761,Z1761⟩,⟨Z2673,(R Z7479 u46 46),Z2673,Z2673⟩,Z3727⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z5429 u27 27) u91 91) u93 93) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1977,(R Z6674 u46 46),Z1977,Z1977⟩,⟨(R u53 Z2817 53),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5548 u93 93) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2158 u46 46),(R (R Z6931 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 Z2951 57),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4853 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z6030,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2484,(R Z7279 u46 46),Z2484,Z2484⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R Z5283 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1817,Z6350,Z1817,Z1817⟩,⟨Z2713,(R (R Z7617 u64 64) u128 128),Z2713,Z2713⟩,Z3778⟩,⟨⟨Z657,(R (R (R Z5466 u27 27) u91 91) u106 106),Z657,Z657⟩,⟨Z2021,Z6722,Z2021,Z2021⟩,Z2857,Z4220⟩,⟨⟨Z1023,(R Z5681 u109 109),Z1023,Z1023⟩,⟨Z2224,Z6985,Z2224,Z2224⟩,(R u121 Z3028 121),Z4609⟩⟩,⟨⟨⟨Z175,(R (R Z4874 u78 78) u126 126),Z175,Z175⟩,⟨(R Z1472 u30 30),(R (R Z6099 u64 64) u128 128),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7341,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5339 u90 90) u93 93),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z1857 68),Z6462,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R (R Z7682 u46 46) u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3830⟩,⟨⟨Z758,(R (R (R Z5485 u27 27) u91 91) u109 109),Z758,Z758⟩,⟨Z2050,Z6788,Z2050,Z2050⟩,(R Z2910 u128 128),(R (R (R Z4314 u27 27) u91 91) u93 93)⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2253,(R Z7034 u47 47),Z2253,Z2253⟩,(R Z3100 u128 128),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1174,(R (R Z5837 u109 109) u126 126),Z1174,Z1174⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7144 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u15 Z301 15),(R (R Z4903 u78 78) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R (R Z7422 u64 64) u128 128),Z2649,Z2649⟩,Z3691⟩,⟨⟨(R u4 Z561 4),(R Z5412 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1961,Z6634,Z1961,Z1961⟩,⟨(R u53 Z2761 53),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3880⟩,⟨⟨Z940,(R (R (R Z5506 u27 27) u91 91) u126 126),Z940,Z940⟩,⟨Z2079,Z6910,Z2079,Z2079⟩,(R u121 Z2937 121),(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4822 u78 78) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1216 96),Z5974,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7199 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3373⟩,⟨⟨(R u4 Z353 4),(R Z5231 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1765,(R (R Z6290 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2683,(R Z7486 u47 47),Z2683,Z2683⟩,Z3735⟩,⟨⟨(R u15 Z602 15),(R (R Z5447 u27 27) u91 91),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R Z2002 u47 47),(R (R Z6688 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u53 Z2821 53),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z5562 u93 93) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2189,(R Z6942 u46 46),Z2189,Z2189⟩,(R u57 Z2955 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4858 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1311 u30 30),Z6040,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2491,(R Z7290 u47 47),Z2491,Z2491⟩,Z3498⟩,⟨⟨(R u65 Z421 65),Z5292,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1827 4),Z6378,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2717,Z2717⟩,Z3786⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2026,Z6740,Z2026,Z2026⟩,Z2878,(R (R (R Z4254 u27 27) u90 90) u91 91)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5700 u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2234,(R Z7006 u47 47),Z2234,Z2234⟩,Z3052,(R (R Z4641 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4880 u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1568,Z6122,Z1568,Z1568⟩,⟨Z2576,Z7364,Z2576,Z2576⟩,Z3595⟩,⟨⟨(R u15 Z500 15),(R Z5362 u90 90),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u68 Z1863 68),(R Z6478 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3839⟩,⟨⟨(R u15 Z765 15),(R (R Z5490 u27 27) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2056,Z6820,Z2056,Z2056⟩,(R u57 Z2917 57),(R (R Z4328 u27 27) u91 91)⟩,⟨⟨Z1130,(R Z5785 u106 106),Z1130,Z1130⟩,⟨Z2267,Z7048,Z2267,Z2267⟩,(R Z3104 u128 128),(R Z4772 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1179,(R Z5848 u126 126),Z1179,Z1179⟩,⟨(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z332 u79 79),(R (R Z5210 u27 27) u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z6230 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R (R Z7443 u64 64) u128 128),Z2661,Z2661⟩,Z3712⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5420 u27 27) u91 91) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1968,(R (R Z6650 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3884⟩,⟨⟨(R Z967 u91 91),(R (R Z5530 u93 93) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2083,(R (R Z6916 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2942 121),(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4841 u78 78) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z6002,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2472,(R (R Z7237 u64 64) u128 128),Z2472,Z2472⟩,Z3427⟩,⟨⟨(R u68 Z367 68),Z5257,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1782,Z6326,Z1782,Z1782⟩,⟨Z2697,(R (R Z7511 u64 64) u128 128),Z2697,Z2697⟩,Z3741⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5455 u27 27) u91 91),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2007,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2007,Z2007⟩,(R u117 Z2835 117),(R Z4045 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5575 u93 93) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2210 u47 47),Z6960,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3000 57),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4862 u78 78) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1418 u27 27),Z6078,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2501 u128 128),Z7301,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3547⟩,⟨⟨(R u65 Z428 65),(R Z5308 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1834 4),Z6418,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3800⟩,⟨⟨(R u15 Z711 15),(R (R Z5477 u27 27) u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2030,(R (R Z6747 u64 64) u128 128),Z2030,Z2030⟩,Z2892,(R Z4288 u90 90)⟩,⟨⟨(R u86 Z1103 86),(R Z5716 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2239,(R Z7019 u47 47),Z2239,Z2239⟩,(R Z3075 u64 64),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4887 u78 78) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),Z6150,(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2606,(R (R Z7369 u64 64) u128 128),Z2606,Z2606⟩,Z3633⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5380 u90 90) u106 106) u126 126),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z6492 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3860⟩,⟨⟨(R u96 Z804 96),(R (R Z5494 u27 27) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2064,(R (R Z6855 u64 64) u128 128),Z2064,Z2064⟩,(R u57 Z2922 57),(R (R Z4346 u27 27) u91 91)⟩,⟨⟨Z1146,(R Z5792 u109 109),Z1146,Z1146⟩,⟨Z2275,(R Z7064 u46 46),Z2275,Z2275⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4776 u78 78) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19622 ok19622)
