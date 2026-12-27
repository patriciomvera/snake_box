import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543363628) (lf 90117) (lf 90117)) (node (lf 8781505959783715651750) (lf 9372081008709192351820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 1044917583901540372) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 1204243) (lf 8855419035764380090414) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 1022420479036063758) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288929) (lf 7231916392896497319958) (lf 6510288929) (lf 6510288929)) (lf 3244303)) (node (node (lf 14966595739) (lf 12214796342) (lf 14966595739) (lf 14966595739)) (node (lf 69823216672815) (lf 936845487771353136) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958059) (lf 8560081973902582349860) (lf 1958059) (lf 1958059)) (lf 3260741)) (node (node (lf 126456052375714) (lf 15436775526) (lf 126456052375714) (lf 126456052375714)) (node (lf 5167947789) (lf 8560009903114404757516) (lf 5167947789) (lf 5167947789)) (node (lf 9445818464107209818288) (lf 1153040264211398712) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3473779))) (node (node (node (lf 565253) (lf 918828890037256236) (lf 565253) (lf 565253)) (node (lf 16107577516) (lf 1135024768069632086) (lf 16107577516) (lf 16107577516)) (node (lf 1549304248486510616) (lf 1044926379994693652) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 1153060609606975676)) (node (node (lf 10256777027746147745798) (lf 837768491972378676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511025036863824265240) (lf 124808529051668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 8560226081394077073430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162395)) (node (node (lf 14966841487) (lf 12483035194) (lf 14966841487) (lf 14966841487)) (node (lf 8338874188302428700867) (lf 999902478013808700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 7674674288259443916838) (lf 7315497005) (lf 7315497005)) (lf 3342673)) (node (node (lf 11745468587) (lf 131956025983066) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 8560172032700990390284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 1153040264614051902) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 131955623395440) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956382669815962) (lf 1044939574134423572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445881521099734106334)) (node (node (lf 5973155865) (lf 918833286473154612) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 1022425977399590938) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 1153040262198132762) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 11476967587) (lf 8043744288718243676218) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1022439175163199568) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 7010609521500759752752) (lf 7449927759) (lf 7449927759)) (lf 3244381)) (node (node (lf 90673421238059478307651620) (lf 15436021862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 6789077437138304417806) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 1153049061915164752) (lf 8389566565) (lf 8389566565)) (lf 12214255621))) (node (node (node (lf 9961448974183116652550) (lf 918829987938271278) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098979476296319140) (lf 1135033558256894048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451407) (lf 140753058463764) (lf 69825364451407) (lf 69825364451407)) (lf 3514795)) (node (node (lf 14698111123) (lf 1144013269855109172) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064065580) (lf 1022418281489170468) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 893027) (lf 7674692299359418548256) (lf 893027) (lf 893027)) (lf 3178809)) (node (node (lf 125356406513826) (lf 138552156323916) (lf 125356406513826) (lf 125356406513826)) (node (lf 1908945) (lf 720652908340871180) (lf 1908945) (lf 1908945)) (node (lf 13577312605488510992432) (lf 1153040263674527792) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457383)) (node (node (lf 34637904994343) (lf 981901280690257996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1098997070630109380) (lf 8560081961807954444302) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523800631) (lf 17046683653)))) (node (node (node (node (lf 548871) (lf 11543511084) (lf 548871) (lf 548871)) (node (lf 8781505959233624260750) (lf 981902372551442510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1044919782924828692) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 1812127763) (lf 8855464071760653877294) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1022431474152505358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827491) (lf 7674674279463350894614) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 12819112079) (lf 9298077847537477845046) (lf 12819112079) (lf 12819112079)) (node (lf 12819325103) (lf 1022420481854636088) (lf 12819325103) (lf 12819325103)) (node (lf 1663147) (lf 1153022670682914852) (lf 1663147) (lf 1663147)) (lf 3227975)) (node (node (lf 3288670247) (lf 17047388286) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 6494001588452941152268) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 1153029269363392572) (lf 958563) (lf 958563)) (lf 3375481))) (node (node (node (lf 581639) (lf 1035922479140945964) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 119860995489882) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 936845484885409812) (lf 1794139) (lf 1794139)) (lf 14093884496544902529118)) (node (node (lf 14429642899) (lf 14228553780) (lf 14429642899) (lf 14429642899)) (node (lf 12416630964) (lf 1022405086409916438) (lf 12416630964) (lf 12416630964)) (node (lf 9003074083391570215076) (lf 1153049058022850582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785)) (node (node (lf 999903581619568782) (lf 12483231802) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1459221259950268420) (lf 1022424880303865918) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16175177901) (lf 1153024869840420902) (lf 16175177901) (lf 16175177901)) (lf 3473751)) (node (node (lf 11745452195) (lf 15301640288) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434573) (lf 1153040261258608652) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 1153035866970128452) (lf 2023603) (lf 2023603)) (lf 3359103))) (node (node (node (lf 13624369291) (lf 14228504622) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 9371927891819419615318) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402701) (lf 936857579513495572) (lf 8389402701) (lf 8389402701)) (lf 9408965512754617893054)) (node (node (lf 1270046982567772170) (lf 9298077846437966217268) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029098) (lf 1022408385615937568) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454243881) (lf 8560027928508030550048) (lf 62129454243881) (lf 62129454243881)) (lf 3457325)) (node (node (lf 8338730055520019054755) (lf 1080966172667281466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511622) (lf 140751448006736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449731119) (lf 8560145030894435418160) (lf 7449731119) (lf 7449731119)) (lf 3277151)) (node (node (lf 97318390243469) (lf 138554572243056) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 6493974567954688507918) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1153049062854688862) (lf 16980549845) (lf 16980549845)) (lf 1736709))) (node (node (node (lf 11745222795) (lf 981880382318821422) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 1022405085738827788) (lf 31339772796951) (lf 31339772796951)) (node (lf 140202699612375) (lf 1153006177068728342) (lf 140202699612375) (lf 140202699612375)) (lf 3227913)) (node (node (lf 12684894363) (lf 9371972909123995729972) (lf 12684894363) (lf 12684894363)) (node (lf 12685107373) (lf 1022431475628900388) (lf 12685107373) (lf 12685107373)) (node (lf 909355) (lf 7674728328156437577760) (lf 909355) (lf 909355)) (lf 3309881)) (node (node (lf 30239724199971) (lf 14630469710) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107537483) (lf 140746883760140) (lf 6107537483) (lf 6107537483)) (node (lf 141303419363537) (lf 8560136028093227171896) (lf 141303419363537) (lf 141303419363537)) (lf 3457387)) (node (node (lf 34637770711055) (lf 116561923735628) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587207) (lf 1153024868229808142) (lf 48934106587207) (lf 48934106587207)) (lf 17114783975) (lf 7527055302971760164908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543707692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695672361) (lf 1135026961187029070) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 936836688792256532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 124804904730644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876195) (lf 8560136009401529499670) (lf 1876195) (lf 1876195)) (lf 3293461)) (node (node (lf 12819062935) (lf 9298140897932261146678) (lf 12819062935) (lf 12819062935)) (node (lf 140200551833775) (lf 140749837197368) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389533805) (lf 8560172045895129923620) (lf 8389533805) (lf 8389533805)) (lf 3359055)) (node (node (lf 3825541157) (lf 126458199326806) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697804) (lf 7969786150348663422988) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 8560226102284798001212) (lf 974931) (lf 974931)) (lf 3473785))) (node (node (node (lf 335897) (lf 1035944474071318572) (lf 335897) (lf 335897)) (node (lf 12148170899) (lf 14228062304) (lf 12148170899) (lf 12148170899)) (node (lf 6107521051) (lf 140749299908628) (lf 6107521051) (lf 6107521051)) (lf 115457101795695841518534718)) (node (node (lf 2214797335) (lf 125356405981236) (lf 2214797335) (lf 2214797335)) (node (lf 1515700) (lf 1044959918186889238) (lf 1515700) (lf 1515700)) (node (lf 108203214782563847118798886) (lf 1153018271965249562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293473)) (node (node (lf 158331889188880) (lf 918836585008037946) (lf 158331889188880) (lf 158331889188880)) (node (lf 125907840311491) (lf 1022435875822960708) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484301) (lf 8560226090190170095654) (lf 16980484301) (lf 16980484301)) (lf 3227993)) (node (node (lf 12550758539) (lf 16912449632) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 792711602964168718) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 1153035867104346182) (lf 1859795) (lf 1859795)) (lf 3473791))) (node (node (node (lf 9887797105876965343236) (lf 125356003328046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025196665124454420) (lf 1135026961187078234) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034775) (lf 999913472794427412) (lf 53332690034775) (lf 53332690034775)) (lf 141304291885296)) (node (node (lf 1269907) (lf 1035926877187457076) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 1022421579755667488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738601) (lf 6789194540624220913696) (lf 66527500738601) (lf 66527500738601)) (lf 3309873)) (node (node (lf 88255274378863047984037892) (lf 14228750412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630405) (lf 1044959922616074328) (lf 1630405) (lf 1630405)) (node (lf 17114718439) (lf 1153029268558086192) (lf 17114718439) (lf 17114718439)) (lf 3375461)) (node (node (lf 6936768500368374268044) (lf 139654889193596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698602707) (lf 1153009475066789902) (lf 14698602707) (lf 14698602707)) (lf 16443416757) (lf 14630469639))) (node (node (node (lf 3288473615) (lf 1135002771931119662) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 1044959917515800588) (lf 34638307581975) (lf 34638307581975)) (node (lf 139652943790294) (lf 8560009908611962896406) (lf 139652943790294) (lf 139652943790294)) (lf 3178765)) (node (node (lf 10738679948) (lf 12214452278) (lf 10738679948) (lf 10738679948)) (node (lf 139100905971885) (lf 846767996055027750) (lf 139100905971885) (lf 139100905971885)) (node (lf 109412288176133264657432618) (lf 8191291205416773091360) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473723)) (node (node (lf 88859811120682653817520134) (lf 16107044942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 6789077436038792790028) (lf 13758980235) (lf 13758980235)) (node (lf 132507057660081) (lf 8560145035292481929272) (lf 132507057660081) (lf 132507057660081)) (lf 3408241)) (node (node (lf 105015240155303) (lf 9298140910026889052236) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 1153035863346249742) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943) (lf 954862088592195628)))) (node (node (node (node (lf 106663500726410) (lf 8043699245025388494892) (lf 106663500726410) (lf 106663500726410)) (node (lf 132503030849709) (lf 1135032458745249870) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 882795691481792532) (lf 66526963769431) (lf 66526963769431)) (lf 141304224719037)) (node (node (lf 1243022085866012676) (lf 819754094670823476) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136297) (lf 103360737280020) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 1153025968278323222) (lf 1876069) (lf 1876069)) (lf 3227927)) (node (node (lf 14966841499) (lf 12482887738) (lf 14966841499) (lf 14966841499)) (node (lf 4765294659) (lf 891816086956720188) (lf 4765294659) (lf 4765294659)) (node (lf 7315693645) (lf 1153049058962374692) (lf 7315693645) (lf 7315693645)) (lf 3490127)) (node (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1153022669072302092) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 1153043563014766652) (lf 679987) (lf 679987)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 1035922480349102124) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 125358553628772) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868874) (lf 936852081955274772) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304358887647)) (node (node (lf 3825410069) (lf 138550545711156) (lf 3825410069) (lf 3825410069)) (node (lf 33539064422427) (lf 1022407285701640218) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266394278) (lf 8560145018799807512602) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260709)) (node (node (lf 1297089471455625232) (lf 1026922976333381690) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369674949) (lf 1022431477910601798) (lf 15369674949) (lf 15369674949)) (node (lf 8523751535) (lf 1153049059096592422) (lf 8523751535) (lf 8523751535)) (lf 3391835)) (node (node (lf 26941055082509) (lf 15301804132) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 140747017977870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 8560262142076933308496) (lf 2007157) (lf 2007157)) (lf 11543085063))) (node (node (node (lf 112711552835723) (lf 138550143057966) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 1135026961187274842) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1044953867785797652) (lf 69825498701911) (lf 69825498701911)) (lf 3195139)) (node (node (lf 12550627475) (lf 1144030865665278004) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1022435873407041568) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175145191) (lf 1153018272367902752) (lf 16175145191) (lf 16175145191)) (lf 3473717)) (node (node (lf 125906229436579) (lf 125358016593996) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712325) (lf 5534662810227242549260) (lf 1712325) (lf 1712325)) (node (lf 1974385) (lf 8191291214212866113584) (lf 1974385) (lf 1974385)) (lf 3539301)) (node (node (lf 8707709974640019669132) (lf 1035940071326990412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 6789194530728616263694) (lf 14698569875) (lf 14698569875)) (lf 8121147479) (lf 983045))) (node (node (node (lf 5435957261) (lf 1144030865262624814) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 1022407284896333838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690018385) (lf 8560027923010472411158) (lf 53332690018385) (lf 53332690018385)) (lf 3293453)) (node (node (lf 12617777292) (lf 12214599734) (lf 12617777292) (lf 12617777292)) (node (lf 1564735) (lf 846773493613166640) (lf 1564735) (lf 1564735)) (node (lf 1941707) (lf 1153040262600785952) (lf 1941707) (lf 1941707)) (lf 3547567)) (node (node (lf 127005875298467) (lf 14363033686) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 6493947545257412608012) (lf 1679437) (lf 1679437)) (node (lf 141303419117745) (lf 8191246182614638837816) (lf 141303419117745) (lf 141303419117745)) (lf 3539313)) (node (node (lf 131403519221903) (lf 9298185946023162839116) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511405016791359471638) (lf 720658405899026452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543863466164312) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 548869) (lf 14228488236) (lf 548869) (lf 548869)) (node (lf 8781442908838841073806) (lf 126458065109070) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 140747554865172) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 1543675923) (lf 9298140893534214635566) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1022421578547707918) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 7674638250666331865110) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 10805764239) (lf 138550679928886) (lf 10805764239) (lf 10805764239)) (node (lf 105015911309487) (lf 1044959919931719728) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859787) (lf 1153018272636338212) (lf 1859787) (lf 1859787)) (lf 3342661)) (node (node (lf 126456052433063) (lf 16107864176) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827885064449117683724) (lf 6493992581253686394892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9445818464106941382832) (lf 1153043562746331192) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3506547))) (node (node (node (lf 122887) (lf 9371864818334892130348) (lf 122887) (lf 122887)) (node (lf 1466419) (lf 119860995293274) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297240) (lf 828759092217905172) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 1153060609606910140)) (node (node (lf 10256777044238889312262) (lf 837768493180338228) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511308765289750364184) (lf 124809065988116) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9003074085041039229124) (lf 1153035863883120662) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 855771900466610318) (lf 125356808634426) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 1044938474623098940) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 8560118003799113007142) (lf 16175177957) (lf 16175177957)) (lf 3359063)) (node (node (lf 11611234467) (lf 14630715482) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 1153029266142167052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007219) (lf 1153043563148984382) (lf 2007219) (lf 2007219)) (lf 3473789))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 138552693194872) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510305357) (lf 140750239547412) (lf 6510305357) (lf 6510305357)) (lf 9445881521099734106302)) (node (node (lf 1269787) (lf 8412634130898297126964) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1022435873004388378) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243941) (lf 1153043560733065242) (lf 62129454243941) (lf 62129454243941)) (lf 3375405)) (node (node (lf 12013838499) (lf 963872581281824826) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 1044959922079203408) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927727) (lf 8560136023695180660784) (lf 7449927727) (lf 7449927727)) (lf 3277149)) (node (node (lf 90673421238057828838834188) (lf 138553901154406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839151123) (lf 7674521152677973508110) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 8560289168072744091736) (lf 8389566517) (lf 8389566517)) (lf 12482723845))) (node (node (node (lf 9961593089371192508422) (lf 8855355985369596788782) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098981675319574692) (lf 1135039055815114848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364418639) (lf 6493947550754970746902) (lf 69825364418639) (lf 69825364418639)) (lf 3383707)) (node (node (lf 14698111115) (lf 8486529193584326639668) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 846766896543399972) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007725) (lf 7969840204539308245024) (lf 1007725) (lf 1007725)) (lf 3211577)) (node (node (lf 1026919682631049378) (lf 139651667968076) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1908953) (lf 792710503452540940) (lf 1908953) (lf 1908953)) (node (lf 13577312605488510795824) (lf 1153043562209460272) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3359083)) (node (node (lf 26941189316623) (lf 116561923539020) (lf 26941189316623) (lf 26941189316623)) (node (lf 134154714497220) (lf 1153018271159943182) (lf 134154714497220) (lf 134154714497220)) (lf 7986798679) (lf 17046683655)))) (node (node (node (node (lf 155659) (lf 125355869110316) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 1135024762163740750) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 140747823333396) (lf 122609976533143) (lf 122609976533143)) (lf 2089211)) (node (node (lf 5570256915) (lf 8855473078959908634670) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1022435872199081998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843875) (lf 8560117995003019984918) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 14966595727) (lf 981884780365332534) (lf 14966595727) (lf 14966595727)) (node (lf 140200551866543) (lf 1022424879901212728) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224444023323630321834) (lf 7674692301558441803812) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3260743)) (node (node (lf 3825541159) (lf 119861129461846) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027697860) (lf 7231916387398939181068) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958547) (lf 1153030368875036732) (lf 958547) (lf 958547)) (lf 3408249))) (node (node (node (lf 204807) (lf 1135001672419491884) (lf 204807) (lf 204807)) (node (lf 12282405043) (lf 1135026967092887642) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 972874282441244692) (lf 6376087635) (lf 6376087635)) (lf 14093884496544902529086)) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (node (lf 12416630964) (lf 846759199962005526) (lf 12416630964) (lf 12416630964)) (node (lf 1892455) (lf 8560009910810986151962) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 999903581619536014) (lf 138550948364346) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13758931139) (lf 1022431477373730878) (lf 13758931139) (lf 13758931139)) (node (lf 16980484325) (lf 7674701309857208188966) (lf 16980484325) (lf 16980484325)) (lf 3490135)) (node (node (lf 12550791339) (lf 15435874400) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 1153043559793541132) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 1153043563551637572) (lf 2056419) (lf 2056419)) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 117659421818926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1135024762163822678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 191321466421324) (lf 1044943972181000212) (lf 191321466421324) (lf 191321466421324)) (lf 141304359002353)) (node (node (lf 1270064574753816586) (lf 981883680853704756) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029082) (lf 1022413883174158368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500754985) (lf 6494001599448057430048) (lf 66527500754985) (lf 66527500754985)) (lf 3522861)) (node (node (lf 1351717) (lf 1135009369001033786) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 140754334384208) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 1153025970023153712) (lf 16175194343) (lf 16175194343)) (lf 3318163)) (node (node (lf 103915728511117) (lf 139654083887216) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 6789122473134578204686) (lf 14698586323) (lf 14698586323)) (lf 16980549813) (lf 1736711))) (node (node (node (lf 11678113930) (lf 95663954706478) (lf 11678113930) (lf 11678113930)) (node (lf 34638441930791) (lf 846753702403866636) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070935) (lf 6493974572352735019030) (lf 14967070935) (lf 14967070935)) (lf 3260681)) (node (node (lf 12684845197) (lf 8855473082258443518004) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 972867686110003236) (lf 139100906021037) (lf 139100906021037)) (node (lf 811083) (lf 8560172043696106668064) (lf 811083) (lf 811083)) (lf 3359035)) (node (node (lf 56628540203047) (lf 786510) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 5903633720499123699724) (lf 6107553867) (lf 6107553867)) (node (lf 132507191877809) (lf 1153024871048380472) (lf 132507191877809) (lf 132507191877809)) (lf 3506539)) (node (node (lf 91277957943850287122169894) (lf 1135023668021133388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 8560145012202737745934) (lf 48934106587159) (lf 48934106587159)) (lf 17114783959) (lf 98967589650476)))) (node (node (node (node (lf 1335435) (lf 138550008840236) (lf 1335435) (lf 1335435)) (node (lf 62125695672337) (lf 1144034160575987790) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 1044923081459761172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389566525)) (node (node (lf 945853788618670227) (lf 7527091336166825705524) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515577) (lf 124805307432980) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 1153024868766679062) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 14966546583) (lf 1135007169977778230) (lf 14966546583) (lf 14966546583)) (node (lf 17114325175) (lf 855787289937690684) (lf 17114325175) (lf 17114325175)) (node (lf 7584194637) (lf 8560226089090658467876) (lf 7584194637) (lf 7584194637)) (lf 3408207)) (node (node (lf 7046766629) (lf 131955757547606) (lf 7046766629) (lf 7046766629)) (node (lf 1062962225558880396) (lf 8560081960708442816524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 1153035866433257532) (lf 974899) (lf 974899)) (lf 3506553))) (node (node (node (lf 9740061028098951397380) (lf 116559776251948) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 12550856883) (lf 138552693194848) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 936849882931986452) (lf 52232909905947) (lf 52232909905947)) (lf 141304358953199)) (node (node (lf 3825410071) (lf 126455917625396) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 140747555495958) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 8560117997202043240474) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178789)) (node (node (lf 1297089471455625232) (lf 8855355991966666555450) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125908377182403) (lf 1022439174357893188) (lf 125908377182403) (lf 125908377182403)) (node (lf 16980484269) (lf 1153035864956862502) (lf 16980484269) (lf 16980484269)) (lf 3277145)) (node (node (lf 6862972516324592599178) (lf 17046683744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 882783596853755918) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 1153043563685855302) (lf 1859763) (lf 1859763)) (lf 3506559))) (node (node (node (lf 9887797121270329483268) (lf 126455514972206) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593222676) (lf 1144034160576036954) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332690034767) (lf 1044949469739221012) (lf 53332690034767) (lf 53332690034767)) (lf 17249059056)) (node (node (lf 1269899) (lf 98964100202548) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1022424878290599968) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 7231916398394055458848) (lf 66528037642281) (lf 66528037642281)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 117661435084876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712327) (lf 140752387334238) (lf 1712327) (lf 1712327)) (node (lf 16040911023) (lf 7674737344151785357360) (lf 16040911023) (lf 16040911023)) (lf 3391845)) (node (node (lf 8707709976289488486564) (lf 981896874993238092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 7305658328797149446158) (lf 14430134467) (lf 14430134467)) (lf 2023543) (lf 786437))) (node (node (node (lf 5435957263) (lf 981901278676992046) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 124804099375118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338137) (lf 1153009475603660822) (lf 6510338137) (lf 6510338137)) (lf 3195149)) (node (node (lf 12617777306) (lf 14228570166) (lf 12617777306) (lf 12617777306)) (node (lf 16980091061) (lf 1022424878693253158) (lf 16980091061) (lf 16980091061)) (node (lf 1958125) (lf 8560226086891635212320) (lf 1958125) (lf 1958125)) (lf 3522875)) (node (node (lf 88859811120685952419553286) (lf 983118) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 7674521151578461880332) (lf 14698504387) (lf 14698504387)) (node (lf 141303419314385) (lf 1153025970560024632) (lf 141303419314385) (lf 141303419314385)) (lf 3441009)) (node (node (lf 97318524477583) (lf 9371927886321861476428) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 1153040261392826382) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871) (lf 810742497369554988)))) (node (node (node (node (lf 106501) (lf 918828888426643500) (lf 106501) (lf 106501)) (node (lf 11879694508) (lf 1135033558256894030) (lf 11879694508) (lf 11879694508)) (node (lf 66526426882073) (lf 936838887815544852) (lf 66526426882073) (lf 66526426882073)) (lf 141304224653501)) (node (node (lf 1243022086067363844) (lf 8412535051706494795828) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 66524279136281) (lf 124807186710548) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731139018789) (lf 7674728322658879438870) (lf 57731139018789) (lf 57731139018789)) (lf 3277079)) (node (node (lf 12819030159) (lf 14228602938) (lf 12819030159) (lf 12819030159)) (node (lf 13356277955) (lf 1022425979681292348) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 6789194543922755797030) (lf 7315693613) (lf 7315693613)) (lf 3178833)) (node (node (lf 3154485291) (lf 14630518874) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 1153024868095590412) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1153049060572987452) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485))) (node (node (node (lf 1812062219) (lf 6715425586424339398702) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 1135032464651026532) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868826) (lf 1044938474622779412) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358887615)) (node (node (lf 5972893717) (lf 139650057355316) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 1022418280818081818) (lf 34638576050203) (lf 34638576050203)) (node (lf 8781695141208057757862) (lf 1153025968546758682) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309861)) (node (node (lf 1335331) (lf 1080966172667134010) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1022439174492110918) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584211023) (lf 7674674293757002055728) (lf 7584211023) (lf 7584211023)) (lf 3440987)) (node (node (lf 33538393350157) (lf 138553766936676) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948557) (lf 5903633721598635327502) (lf 16174948557) (lf 16174948557)) (node (lf 8389599349) (lf 1153040265822011472) (lf 8389599349) (lf 8389599349)) (lf 1080958476085460999))) (node (node (node (lf 13758734477) (lf 139649654702126) (lf 13758734477) (lf 13758734477)) (node (lf 846777897163571364) (lf 9372081016405773746266) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701903) (lf 140751984590868) (lf 69825498701903) (lf 69825498701903)) (lf 3260675)) (node (node (lf 12550627467) (lf 981883681256456244) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 1022439171941974048) (lf 68723570810925) (lf 68723570810925)) (node (lf 16175145189) (lf 7674674284960909033504) (lf 16175145189) (lf 16175145189)) (lf 3522869)) (node (node (lf 125906229502117) (lf 126457528238156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777861) (lf 5903597691702104670220) (lf 1777861) (lf 1777861)) (node (lf 62129722695729) (lf 8560226095687728234544) (lf 62129722695729) (lf 62129722695729)) (lf 3359079)) (node (node (lf 8707709976289488437388) (lf 112158239735884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098997070630109380) (lf 7010555459613533536270) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8121147447) (lf 983047))) (node (node (node (lf 3288604689) (lf 8043744282121173909550) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1022408384407977998) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690018337) (lf 7674593214670058078230) (lf 53332690018337) (lf 53332690018337)) (lf 3326221)) (node (node (lf 10805797015) (lf 125356540198966) (lf 10805797015) (lf 10805797015)) (node (lf 34638576148527) (lf 1022424879364341808) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941675) (lf 8560289137286418513952) (lf 1941675) (lf 1941675)) (lf 3178821)) (node (node (lf 127005875364007) (lf 14631469146) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436448837) (lf 6493974566855176880140) (lf 5436448837) (lf 5436448837)) (node (lf 9445818464107210014928) (lf 8560226100085774745656) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3359091)) (node (node (lf 105015105904807) (lf 9298194953222417596492) (lf 105015105904807) (lf 105015105904807)) (node (lf 103367511432038939215052822) (lf 792716001010696212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13872496543863466164280) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 90119) (lf 117659287601196) (lf 90119) (lf 90119)) (node (lf 8781505959783715651726) (lf 14228062286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 792718200033984532) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 1812111379) (lf 1080959575597514798) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1022424877082640398) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287299617) (lf 7969786155846221561878) (lf 53332287299617) (lf 53332287299617)) (lf 3293455)) (node (node (lf 12819112087) (lf 139650191573046) (lf 12819112087) (lf 12819112087)) (node (lf 12819325111) (lf 140752723509296) (lf 12819325111) (lf 12819325111)) (node (lf 1859755) (lf 7674674287159932289060) (lf 1859755) (lf 1859755)) (lf 3162439)) (node (node (lf 1035927981531652258) (lf 1736824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 7231862344203410636812) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818463007429755056) (lf 1153049060304551992) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3539315))) (node (node (node (lf 188423) (lf 981879282807193644) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1026940576035799130) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 882802288551657492) (lf 14564384981) (lf 14564384981)) (lf 1139548161054703804)) (node (node (lf 10256777044238822162438) (lf 112162266251316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308765289750265880) (lf 127558583386132) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9003074085041039229092) (lf 1153040261929697302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315)) (node (node (lf 999887088542466190) (lf 126456320278586) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1459208065340948484) (lf 1044959920737026108) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16980517101) (lf 1153022670817132582) (lf 16980517101) (lf 16980517101)) (lf 3408215)) (node (node (lf 12550774955) (lf 138553095848026) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1153049060707205182) (lf 2023651) (lf 2023651)) (lf 3506557))) (node (node (node (lf 10403045515) (lf 112161863598126) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 139652204839032) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389402715) (lf 936856480001851412) (lf 8389402715) (lf 8389402715)) (lf 9445881521099733975230)) (node (node (lf 50031738707987) (lf 8486421107193269551156) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1044959918455324698) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 1153049058291286042) (lf 66527500755045) (lf 66527500755045)) (lf 3391789)) (node (node (lf 11476983971) (lf 981886979791339578) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 140751447810128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523735119) (lf 1153024870511509552) (lf 8523735119) (lf 8523735119)) (lf 3162463)) (node (node (lf 90673421238059478307602444) (lf 139653412798566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107586627) (lf 8559964868217642598414) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 1153043564893814872) (lf 7852564533) (lf 7852564533)) (lf 12482723847))) (node (node (node (lf 81605370723237347941498886) (lf 9298077843139431333934) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098981675520925860) (lf 1144052852273938528) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12913153249393756520526) (lf 7674539171474529533974) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178761)) (node (node (lf 14698373275) (lf 8855464075059188760628) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1022420480512458788) (lf 12685107381) (lf 12685107381)) (node (lf 892971) (lf 8191201133424225517600) (lf 892971) (lf 892971)) (lf 3227961)) (node (node (lf 125356406571173) (lf 1736782) (lf 125356406571173) (lf 125356406571173)) (node (lf 1663051) (lf 936825693675880460) (lf 1663051) (lf 1663051)) (node (lf 13577312605488242360368) (lf 1153049059767681072) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3391851)) (node (node (lf 34637904994319) (lf 1026937276964044876) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154915848388) (lf 8560117990604973473806) (lf 134154915848388) (lf 134154915848388)) (lf 7986798647) (lf 14227865605)))) (node (node (node (node (lf 548875) (lf 126455380754476) (lf 548875) (lf 548875)) (node (lf 62125695688749) (lf 1144031961552699470) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068439) (lf 792721498568917012) (lf 135804653068439) (lf 135804653068439)) (lf 2056411)) (node (node (lf 10403111059) (lf 9298194936729743179822) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1022439170734014478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 811075) (lf 1153022669743390742) (lf 811075) (lf 811075)) (lf 3227925)) (node (node (lf 14966841505) (lf 1135023666544738358) (lf 14966841505) (lf 14966841505)) (node (lf 17114325179) (lf 1022431476971077688) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 1153024869706203172) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 7046766631) (lf 14362083414) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 7305703363693911605260) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 7969930291925018607676) (lf 958515) (lf 958515)) (lf 3424633))) (node (node (node (lf 204805) (lf 963886880033259564) (lf 204805) (lf 204805)) (node (lf 12550840499) (lf 125358553464928) (lf 12550840499) (lf 12550840499)) (node (lf 6376087579) (lf 999895880608120852) (lf 6376087579) (lf 6376087579)) (lf 14093884496544902398014)) (node (node (lf 117659959222418) (lf 119858847760436) (lf 117659959222418) (lf 117659959222418)) (node (lf 12416630964) (lf 1022424877619511318) (lf 12416630964) (lf 12416630964)) (node (lf 57731273252903) (lf 8560036932408750424090) (lf 57731273252903) (lf 57731273252903)) (lf 3244321)) (node (node (lf 999903581216882830) (lf 139650460008506) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14295802051) (lf 1022425980218163268) (lf 14295802051) (lf 14295802051)) (node (lf 15906676941) (lf 8560145025396877279270) (lf 15906676941) (lf 15906676941)) (lf 3178841)) (node (node (lf 11745452171) (lf 16107044960) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 1153049057351761932) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 1153049061109858372) (lf 2056403) (lf 2056403)) (lf 3408255))) (node (node (node (lf 1155085) (lf 119858445107246) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1144031961552781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 191323345518682) (lf 140750776483860) (lf 191323345518682) (lf 191323345518682)) (lf 141304291885296)) (node (node (lf 1270064576834265106) (lf 98962489589812) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150619963546) (lf 1022418281220735008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642341) (lf 7674593220167616217120) (lf 66528037642341) (lf 66528037642341)) (lf 3457327)) (node (node (lf 55528894341157) (lf 1144016568389992506) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 999917871176597592) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114734831) (lf 7674728336952530599984) (lf 17114734831) (lf 17114734831)) (lf 3490145)) (node (node (lf 103915460010125) (lf 16912449656) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 7674566188674247294990) (lf 14295916739) (lf 14295916739)) (lf 16443547861) (lf 14362001413))) (node (node (node (lf 1140973581) (lf 1026916379263615022) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 1022424876948422668) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114587355) (lf 6789122477532624715798) (lf 17114587355) (lf 17114587355)) (lf 3293449)) (node (node (lf 12684894349) (lf 102266795671606) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 1022435873675477028) (lf 16980091067) (lf 16980091067)) (node (lf 811051) (lf 7674737335355692335136) (lf 811051) (lf 811051)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 15301640270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 6051207673089068548108) (lf 13758980291) (lf 13758980291)) (node (lf 141303419347153) (lf 7674701319752812838968) (lf 141303419347153) (lf 141303419347153)) (lf 3285391)) (node (node (lf 105015240155307) (lf 981896875395989580) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775721031) (lf 1153025967741452302) (lf 52232775721031) (lf 52232775721031)) (lf 17114783927) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795126800) (lf 138546787385422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 140748226035732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389500989)) (node (node (lf 1243006692703223812) (lf 819754093462863924) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772813353) (lf 124805575901204) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859779) (lf 7674701301061115166742) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 12819062927) (lf 1144014369366736950) (lf 12819062927) (lf 12819062927)) (node (lf 17114325167) (lf 882808887701962812) (lf 17114325167) (lf 17114325167)) (node (lf 7584194605) (lf 1153035864822644772) (lf 7584194605) (lf 7584194605)) (lf 3440975)) (node (node (lf 3825606697) (lf 14362280022) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027648652) (lf 1153018271025725452) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 8191327249606954909756) (lf 811091) (lf 811091)) (lf 3539321))) (node (node (node (lf 1138699) (lf 1135001672419639340) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 1035953272848695396) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825607806998102042) (lf 1044936275599491092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304358953183)) (node (node (lf 5972893719) (lf 131953475846196) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 140754333909014) (lf 34638710399003) (lf 34638710399003)) (node (lf 131407143297191) (lf 1153022670011826202) (lf 131407143297191) (lf 131407143297191)) (lf 3195173)) (node (node (lf 158336117121048) (lf 981886979388588090) (lf 158336117121048) (lf 158336117121048)) (node (lf 14295867589) (lf 1044959921273897028) (lf 14295867589) (lf 14295867589)) (node (lf 15906480301) (lf 8560289140584953397286) (lf 15906480301) (lf 15906480301)) (lf 3342681)) (node (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 936826793187508238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 1153049061244076102) (lf 1728691) (lf 1728691)) (lf 3539327))) (node (node (node (lf 11610988683) (lf 131953073193006) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447603) (lf 9298185953719744233562) (lf 103916265447603) (lf 103916265447603)) (node (lf 69825498701915) (lf 140751447654420) (lf 69825498701915) (lf 69825498701915)) (lf 17249042672)) (node (node (lf 1532059) (lf 1135006070466002996) (lf 1532059) (lf 1532059)) (node (lf 33539064504365) (lf 1022425977802244128) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404901) (lf 7674638256163890004000) (lf 132506789404901) (lf 132506789404901)) (lf 3391797)) (node (node (lf 99517413499043) (lf 119860458373196) (lf 99517413499043) (lf 99517413499043)) (node (lf 1777863) (lf 140754334498910) (lf 1777863) (lf 1777863)) (node (lf 17114718383) (lf 8560181059691454447664) (lf 17114718383) (lf 17114718383)) (lf 3424613)) (node (node (lf 8707655931444491223180) (lf 112156629123148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 8560036925811680657422) (lf 14430134419) (lf 14430134419)) (lf 8523817079) (lf 786439))) (node (node (node (lf 2214731789) (lf 116559910273070) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 1022401787338113038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338129) (lf 6493992586751244533782) (lf 6510338129) (lf 6510338129)) (lf 3244301)) (node (node (lf 103364831690892) (lf 117659958689846) (lf 103364831690892) (lf 103364831690892)) (node (lf 16980091053) (lf 1022431475763118118) (lf 16980091053) (lf 16980091053)) (node (lf 1941731) (lf 1153035864554209312) (lf 1941731) (lf 1941731)) (lf 3309885)) (node (node (lf 100617059360931) (lf 16912449614) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504331) (lf 8559964867118130970636) (lf 14698504331) (lf 14698504331)) (node (lf 141303419314353) (lf 8560172056890246201400) (lf 141303419314353) (lf 141303419314353)) (lf 3457393)) (node (node (lf 105015240155279) (lf 1135019264605683788) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 1153043559927758862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528306077753) (lf 6863008545114027376684)))) (node (node (node (node (lf 172037) (lf 8486421102795223040044) (lf 172037) (lf 172037)) (node (lf 131953275027628) (lf 139646433427534) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526963769369) (lf 1044925280483049492) (lf 66526963769369) (lf 66526963769369)) (lf 1153060609606975724)) (node (node (lf 1237015) (lf 819754096281436212) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 124807723646996) (lf 66524279119913) (lf 66524279119913)) (node (lf 107598678076773038304280644) (lf 7674737329858134196246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463)) (node (node (lf 14966513807) (lf 117660227125306) (lf 14966513807) (lf 14966513807)) (node (lf 13624729795) (lf 936852083230507068) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 8560081975002093977638) (lf 8389501005) (lf 8389501005)) (lf 3244369)) (node (node (lf 3959791659) (lf 125358956118106) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 8560145011103226118156) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 1153035866567475262) (lf 2023669) (lf 2023669)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 98967723868206) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 1080990368634110054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331803290) (lf 140750105313300) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358756543)) (node (node (lf 3825475609) (lf 918833285265195060) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 846761398985261082) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076843046387410583718) (lf 8560226083593100328986) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162407)) (node (node (lf 2617548835) (lf 1135009369000886330) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 1044959921408114758) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584210991) (lf 8560118009296671146032) (lf 7584210991) (lf 7584210991)) (lf 3473755)) (node (node (lf 33538124849165) (lf 139653278580836) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107839692) (lf 6051207674188580175886) (lf 16107839692) (lf 16107839692)) (node (lf 8121131109) (lf 8560289163674697580624) (lf 8121131109) (lf 8121131109)) (lf 12080021511))) (node (node (node (lf 112161729912970) (lf 918829986730311726) (lf 112161729912970) (lf 112161729912970)) (node (lf 9002857885867424759972) (lf 1035953265466703968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909938767) (lf 1044957166320730132) (lf 52232909938767) (lf 52232909938767)) (lf 3326211)) (node (node (lf 14698373275) (lf 1026919677798645812) (lf 14698373275) (lf 14698373275)) (node (lf 1423171021246464044) (lf 1044959918857977888) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 131957033582820) (lf 8560118000500578123808) (lf 131957033582820) (lf 131957033582820)) (lf 3424567)) (node (node (lf 98967590576290) (lf 131955086458956) (lf 98967590576290) (lf 98967590576290)) (node (lf 1908933) (lf 6493893502061884063756) (lf 1908933) (lf 1908933)) (node (lf 62129454063665) (lf 1153035865627951152) (lf 62129454063665) (lf 62129454063665)) (lf 3408231)) (node (node (lf 1433647) (lf 1135019264605536332) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 7674638246268285353998) (lf 118761551708356) (lf 118761551708356)) (lf 8523800679) (lf 16912449541))) (node (node (node (lf 5436088337) (lf 9298122879135705120814) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1022418280012775438) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332689952801) (lf 8560036930209727168534) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 10805797007) (lf 126456051843126) (lf 10805797007) (lf 10805797007)) (node (lf 69823216705591) (lf 936845486160740400) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958115) (lf 1153043561135718432) (lf 1958115) (lf 1958115)) (lf 3195205)) (node (node (lf 100067236438178) (lf 1736800) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388872717) (lf 6789122472035066576908) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014896) (lf 1153035866164822072) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3391859)) (node (node (lf 105015105872015) (lf 9298239989218691383372) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110882003) (lf 828744798566531092) (lf 122610110882003) (lf 122610110882003)) (lf 13872496543863466033208) (lf 102266124582956))))) (node (node (node (node (node (lf 155655) (lf 119858310889516) (lf 155655) (lf 155655)) (node (lf 8781505959783715618958) (lf 138552693194830) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 936833390257324052) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 5570207763) (lf 1135002771931267118) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1022425976594284558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738332016672) (lf 1153018271696814102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326223)) (node (node (lf 14966595735) (lf 918834387595395126) (lf 14966595735) (lf 14966595735)) (node (lf 140200551866551) (lf 846777891659677752) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056363) (lf 8560118002699601379364) (lf 2056363) (lf 2056363)) (lf 3211591)) (node (node (lf 2751782949) (lf 16913170556) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 8560027917512914272268) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 1153025970828460092) (lf 974965) (lf 974965)) (lf 3252619))) (node (node (node (lf 319495) (lf 1026915279751987244) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1035947775290556506) (lf 3959857203) (lf 3959857203)) (node (lf 14564376788) (lf 891809487940616212) (lf 14564376788) (lf 14564376788)) (lf 2089087)) (node (node (lf 12282159251) (lf 12080234548) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289616048152) (lf 17181925396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003056068993060733092) (lf 1153043560464629782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083)) (node (node (lf 999903581619568790) (lf 131953878499386) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1459221259480481796) (lf 140754334220348) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177933) (lf 8560136018197622521894) (lf 16175177933) (lf 16175177933)) (lf 3424599)) (node (node (lf 11611234443) (lf 139652607492186) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 1153035863212032012) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 8560226106682844512324) (lf 2023635) (lf 2023635)) (lf 3539325))) (node (node (node (lf 11476885643) (lf 11677581358) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1144052858045317244) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389353549) (lf 1044942872669356052) (lf 8389353549) (lf 8389353549)) (lf 9445881521099197104318)) (node (node (lf 50031738707979) (lf 918833288083767348) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 1022407286104293408) (lf 105015911211163) (lf 105015911211163)) (node (lf 66528037642343) (lf 6493992592248802672672) (lf 66528037642343) (lf 66528037642343)) (lf 3440941)) (node (node (lf 12013854883) (lf 9298140900131284402234) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504384708614) (lf 140752723771472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523735087) (lf 7674701315354766327856) (lf 8523735087) (lf 8523735087)) (lf 3244383)) (node (node (lf 103915728511141) (lf 16107110512) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586579) (lf 1153003977508569102) (lf 6107586579) (lf 6107586579)) (node (lf 16980549861) (lf 1153049062452035672) (lf 16980549861) (lf 16980549861)) (lf 638983))) (node (node (node (lf 9961593105863934074886) (lf 963865983540903982) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1499191) (lf 1035953266674679908) (lf 1499191) (lf 1499191)) (node (lf 12913288357932669026382) (lf 8559982887014198624278) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3211529)) (node (node (lf 10805797005) (lf 9298185932829023305780) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 1022424878559035428) (lf 139100906021045) (lf 139100906021045)) (node (lf 909411) (lf 1153024869437767712) (lf 909411) (lf 909411)) (lf 3277113)) (node (node (lf 1368103) (lf 14362001486) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1044912086343385100) (lf 5302231115) (lf 5302231115)) (node (lf 13577312604388730732592) (lf 7674692312553558081592) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441003)) (node (node (lf 34637770743823) (lf 1035944476218802252) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761367) (lf 1153022669206519822) (lf 1761367) (lf 1761367)) (lf 7986667575) (lf 95669054717996)))) (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (node (lf 62125695688721) (lf 1026940568519524430) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571270) (lf 828750296124751892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 12013723795) (lf 6863008549512073887796) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1044959917650018318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 811043) (lf 7674692293861860409366) (lf 811043) (lf 811043)) (lf 3277077)) (node (node (lf 10403111055) (lf 1144030865799495734) (lf 10403111055) (lf 10403111055)) (node (lf 12819292335) (lf 1044959920468590648) (lf 12819292335) (lf 12819292335)) (node (lf 7584194661) (lf 8560145024297365651492) (lf 7584194661) (lf 7584194661)) (lf 3457357)) (node (node (lf 3288670245) (lf 125358687682646) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 7674638245168773726220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 8191291220809935880252) (lf 974947) (lf 974947)) (lf 3449251))) (node (node (node (lf 204817) (lf 1026937274816561196) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 126458065109088) (lf 12148170915) (lf 12148170915)) (node (lf 6107586587) (lf 1044931877552914452) (lf 6107586587) (lf 6107586587)) (lf 14093884496544365527102)) (node (node (lf 1677910037) (lf 12080382004) (lf 1677910037) (lf 1677910037)) (node (lf 1515702) (lf 1022431474689376278) (lf 1515702) (lf 1515702)) (node (lf 108203214782563847118798918) (lf 8560081968405024210970) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277089)) (node (node (lf 1318945) (lf 918836583800078394) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1022431477776384068) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 8560181054193896308774) (lf 15906676909) (lf 15906676909)) (lf 3211609)) (node (node (lf 12550758563) (lf 983136) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 720654007852498958) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 7969930297422576746566) (lf 2056371) (lf 2056371)) (lf 3441023))) (node (node (node (lf 9887652990688889487364) (lf 11677728814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568007182266614972436) (lf 9372081014206750490710) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1826911) (lf 972891874627551252) (lf 1826911) (lf 1826911)) (lf 17249059068)) (node (node (lf 1270064576834265098) (lf 1026919677798498356) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224218816401005428890) (lf 846764697520144416) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454227497) (lf 8560036935707285307424) (lf 62129454227497) (lf 62129454227497)) (lf 3178801)) (node (node (lf 88253503491431971867082756) (lf 13690847308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200121538) (lf 1022439175700070488) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175194287) (lf 8560172052492199690288) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 130303739076749) (lf 17046683768) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8560009904213916385294) (lf 14295916691) (lf 14295916691)) (lf 16443547829) (lf 14362001415))) (node (node (node (lf 2214731791) (lf 1035923578652573742) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 1022431474018287628) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 7674566193072293806102) (lf 17114587351) (lf 17114587351)) (lf 3326217)) (node (node (lf 103364831690892) (lf 112162400469046) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685058221) (lf 1044959919126413348) (lf 12685058221) (lf 12685058221)) (node (lf 614443) (lf 7969930276531855818784) (lf 614443) (lf 614443)) (lf 3440955)) (node (node (lf 88859811084653856798556166) (lf 15435874382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 6493929530858903093260) (lf 14698520779) (lf 14698520779)) (node (lf 141303419347121) (lf 8191210153817619808312) (lf 141303419347121) (lf 141303419347121)) (lf 3375473)) (node (node (lf 97318524510351) (lf 981896877006602316) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775720983) (lf 1153030365788028942) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975) (lf 810742496161595436)))) (node (node (node (node (lf 1597603) (lf 918828887218683948) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795094032) (lf 139646433230926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 792723697592205332) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 10182836929063844724740) (lf 8043600170231632674868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 124806918242324) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 8560145016600784257046) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 14966546575) (lf 112162668904506) (lf 14966546575) (lf 14966546575)) (node (lf 1144019321196298414) (lf 1022424880169648188) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8389501029) (lf 1153040262869221412) (lf 8389501029) (lf 8389501029)) (lf 3457359)) (node (node (lf 7046832169) (lf 138552827412566) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 8560117989505461846028) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 1153040264479834172) (lf 811059) (lf 811059)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 8486529189186280128556) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 1080989269122482276) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 140749836845076) (lf 122610245066907) (lf 122610245066907)) (lf 141304358953151)) (node (node (lf 2214797333) (lf 12080578612) (lf 2214797333) (lf 2214797333)) (node (lf 33539064487963) (lf 1022405086678351898) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076870068535266394310) (lf 1153024869035114522) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227941)) (node (node (lf 158336117121040) (lf 102261024473146) (lf 158336117121040) (lf 158336117121040)) (node (lf 15369609413) (lf 140752723673156) (lf 15369609413) (lf 15369609413)) (node (lf 7584211047) (lf 1153043561538371622) (lf 7584211047) (lf 7584211047)) (lf 3359067)) (node (node (lf 33538393350181) (lf 131956697071716) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540220432) (lf 1044913185855012878) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056518695862450) (lf 8191327260602071187536) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11543085061))) (node (node (node (lf 13758472331) (lf 11677925422) (lf 13758472331) (lf 13758472331)) (node (lf 103915996995749) (lf 9298194960918998990938) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690001999) (lf 999917870841004052) (lf 53332690001999) (lf 53332690001999)) (lf 3162371)) (node (node (lf 1794203) (lf 116560313122868) (lf 1794203) (lf 1794203)) (node (lf 68723570860085) (lf 1022431475360464928) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257893) (lf 8560081971703559094304) (lf 15638257893) (lf 15638257893)) (lf 3424565)) (node (node (lf 125905692565667) (lf 13690994764) (lf 125905692565667) (lf 125905692565667)) (node (lf 1908935) (lf 140753059471464) (lf 1908935) (lf 1908935)) (node (lf 1144046262788341934) (lf 1153030368069730352) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457381)) (node (node (lf 8707709976289488486540) (lf 1026932871938031692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1153012773601722382) (lf 14698569923) (lf 14698569923)) (lf 8121147495) (lf 15435874309))) (node (node (node (lf 3288473613) (lf 1135023666007867438) (lf 3288473613) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 1022405085873045518) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338081) (lf 6789140491931134230550) (lf 6510338081) (lf 6510338081)) (lf 3260685)) (node (node (lf 12617728140) (lf 119858981978166) (lf 12617728140) (lf 12617728140)) (node (lf 1135011022429913260) (lf 1044959919260631078) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056429) (lf 8191327234213792120864) (lf 2056429) (lf 2056429)) (lf 3350935)) (node (node (lf 127005338427555) (lf 17046683726) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 1153003977374351372) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789224625) (lf 1153029269094957112) (lf 132506789224625) (lf 132506789224625)) (lf 3482023)) (node (node (lf 131404458762415) (lf 1144026463994642508) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151126) (lf 1153049057485979662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66527500640313) (lf 100067101294636)))) (node (node (node (node (lf 303109) (lf 8855355984270085161004) (lf 303109) (lf 303109)) (node (lf 16107577518) (lf 1026938377012543574) (lf 16107577518) (lf 16107577518)) (node (lf 1549291054346977304) (lf 936839987327189012) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 9445872513900345131196)) (node (node (lf 10256632912558071889926) (lf 102266661453876) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279119897) (lf 124807857881108) (lf 66524279119897) (lf 66524279119897)) (node (lf 107598678076773038304280612) (lf 8560181045397803286550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231)) (node (node (lf 14966841495) (lf 119859250413626) (lf 14966841495) (lf 14966841495)) (node (lf 14161600707) (lf 972880880249536572) (lf 14161600707) (lf 14161600707)) (node (lf 8389500973) (lf 1153018272770555942) (lf 8389500973) (lf 8389500973)) (lf 3260753)) (node (node (lf 3959808043) (lf 126458467762266) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 7674728317161321299980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 8191327250706466537534) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 810743596881182766) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 126458065256550) (lf 1482805) (lf 1482805)) (node (lf 1126020317460381850) (lf 936853181466918932) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 140204310257855)) (node (node (lf 5972959257) (lf 8043699249423435006004) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1022424877887946778) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870067985174806694) (lf 1153035864151556122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211559)) (node (node (lf 11208532131) (lf 1135023666813173818) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1022435876628267088) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 1153022671488221232) (lf 8523735143) (lf 8523735143)) (lf 3539291)) (node (node (lf 90671650296583557193433100) (lf 131956831289446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728595) (lf 6493929531958414721038) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 1153043564356943952) (lf 8121131061) (lf 8121131061)) (lf 98962489376775))) (node (node (node (lf 1171471) (lf 8043699246124900122670) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 1135032458745249888) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825364451415) (lf 140752387293204) (lf 69825364451415) (lf 69825364451415)) (lf 3416479)) (node (node (lf 12550627475) (lf 1135006070466150452) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114740) (lf 1022408385884373028) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 909421) (lf 1153022670414479392) (lf 909421) (lf 909421)) (lf 3473719)) (node (node (lf 125355869642914) (lf 13691191372) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777873) (lf 7674485122781442850828) (lf 1777873) (lf 1777873)) (node (lf 13577312605488510992464) (lf 8191327243009885143088) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424615)) (node (node (lf 26941189349391) (lf 963886882180743244) (lf 26941189349391) (lf 26941189349391)) (node (lf 134154915848402) (lf 7969786151448175050766) (lf 134154915848402) (lf 134154915848402)) (lf 8523800663) (lf 16912449543))) (node (node (node (lf 5436219409) (lf 981880382721572910) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 846754801915494414) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288977) (lf 6789194535126662774806) (lf 6510288977) (lf 6510288977)) (lf 3211535)) (node (node (lf 12819112091) (lf 131953610063926) (lf 12819112091) (lf 12819112091)) (node (lf 69823216705583) (lf 1022431476434206768) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958091) (lf 1153049058693939232) (lf 1958091) (lf 1958091)) (lf 3227973)) (node (node (lf 126455515504802) (lf 15302557796) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436448781) (lf 7674566187574735667212) (lf 5436448781) (lf 5436448781)) (node (lf 8892402629997261095088) (lf 8191327247407931654200) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3424627)) (node (node (lf 7010555477762724118670) (lf 1135019264605880396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 936831191234035732) (lf 119311441748119) (lf 119311441748119)) (lf 113643491687329514818043960) (lf 112161729380396))))))
set_option maxRecDepth 524288 in
private def p26609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1ea80189e171414281804b1c8d3c2607c80f31e0f00fc02e4f058a3605340e04a4b86ce0e9c1d04a0b9496116c22c8a0a949728542318a4a9dff3c0477f4f0387920f82780c45b08aa284277fca1508c2294277ec9c30682265a331c6010cc53bee6ec87509df3122c2a185e502d612c23d4c6010f510a9605c82a49def170428b86178c02185a77ac24b03823bce36c86c98eee1b22778c29304b5389635080c89bd7067c6f547a98c2e38943d447178eee1c5a375c45f0c51198e33186ea9ddf181c0cf82fb05793bb612587578eae1ddc36c4eeb8eaa1e3c3634ee98a0216023bfc78f077e1dfa57bc18715ed293652680329dcf15343214ee58a9612e2771c46f1d013b863bb87568cfb008c3cb867d00c53b7e29f84ae8cd31e1c33480329d7700cc75d814e9dbb170428b848904c2097c0a582d3093e185c3aa878f0f413b6e0f8817e88031004203812a9db31cb434ac7970d291df63cf877d0b353b5e76b87fd05ae1faa76bc2d905b6227a335c66b00653b56397868b8f321a2a526c6730ccd292635681389457111422389e2942f020c0504a0d942e114422984551419285e5158a1708ba2932509ca4908ae284a769c45908b62822768c99b1457117c4c649eb945628cc22189ea9d9f274417f88589d833b044e846dd8f1e1b72766c5c51d971e3c3bfc77f0b353b2612586d58f3e1b52398c7870e613b1e3548ec58f2e19f2761c1330e621e1c3564ec192560bf44814ebf8ec21bc2718c5e307ea38c425746738f3219ca75ec44514493aee35a86668cd719ac04a876d0d1d387e0198e1f0e653ae639887870e391ade34087870d6d3ade28f880a9d6b08646ebc54f04090f963048dd687bb0f742d083e49d47183421e843b09fe3a8a18fc31f06360f6a759c0d51bcb0ba46f24eb1847608e47254e578c16155472b4eaf8c1617a42a886429d5b181c17e874c9c4f18347134eab8c12389a742ce850c851c9e3c787269c7f0f2c21c476389e2157c71f87628e331d3c38c4ea98df21bca36fc6df0ec31ddc3b04e2d8c0e0bf471647a98f521bac315c6030c56164c15e4ea79bfe1e6a752c56104160802751c5a70c9113de27b84f30626373a388c7ab0e2138ce2458e329d43177429f86289d3f140c2d8843e9d3b0d042574e9b865e006274cc36f079610fa74bc60f1ba60b3c6ea82391d2b08ec7264e9385da183c2e48dd70c423a4629286528d431e5c3504e8f8d5e3a3670f80329ba7183c28481af0362374a745c6ad0dcb1e1c37247658eca1e7c38946e98e961ba2744c3c107ed3a1e307830b0c8d3a162d482c89d0714e431447698ed213c2740c54d0c8139fe2f586408f3b183c3ce843a9cfb183c06e843d087614243cec5b505a1197e32f879c9cf70ea42b14e37846638da331c6630f36185a73cc1ab0a1539de725850a9ceb0cec1c54e7381aa3992738c5a30b6a0f7a735c5351cd539be20b83de9cdb06941748e6b80b6075a39bc7ab0e6d18be301862e9cd317243104e678a8a18ba6fdc60f1bf51d362f0862c8cc319843a64e658c1e08cc18282ca9cc70f341e780189cc3183c18686489cbf17cc05582909cbb151c30185e1060218aa72dc6030bba14fc31544b3891612ca72cc64b0c85395e18586429cab0c443214e538926125c0bf4e518cc61d8c2784e4f89e21e6c3d587628e731e7c39c4e4d86ea0dcc00c4e4b86e20db400c4dfd8c5237f439c4e498ebe1eba723c495092e0062722c5df08c618a2387c7770e1d390e3d886289c8337643b74e3f8f561dba71ec6030c5538ee24885c70a56129271cc4910a5e383271bc5f301560a2a71ace250f511d7e3c7875e9bbf377c2784e33868212ca718c7610eee1ca2717c05b03b138b611482bc83bf1394277856303be0e82715c19f04520b12714c3d10be611ac05584148c53180c3144e278b921872712c7ab0f351b363bb86cc9c4705f42a981809c4305f42a98e00854b0a9401986e71c3f1db43354e1d846e16dc048828a9c3704fc0b0426584fe0aa212dc25b0b46099270cc1f102f9385e34587990d55033e1e8843a819b033c00580cc9c2b01d40984e13845a0b22708c22b051537462f88dd087fb0ff420185b6896b12d4668819919ad12d60ca819719b90b1e24984b50a1507ee09f815e828b07ec163814503650c7618e8e0f86a20d4c1c54e0d8c1e06942854e0b8312065c66741cf839e0e2402e4e09832a0a82703ccff1c0b157467a4e0381da098a35ac7990d69380609f81808e0b1e5c38240e389c213942cd82bd0efe1e3c37740e181c2038c00c4dff8f561baa6fec65f0f590b0630182ff0a8e067c3178df1058137a624485c50a3637a2251c491094537ee16582cd0b4613ec3124df98be616da6fbc60d06de10fa6fac6090a620dbc31285a1087d37ce248833b095137b62e1851f05b6185a6f3c6031be51bb63018ded0cc61e6c6f386ed0cbe1eb46f9c62d0c5e161c26f86169bcf0afc2c68de69be31eb46f7c79f0dd937b630186eb0f520afc2c9862c9bd7089c15e4de9829a12826f3c2c109ca185a6f2c1a50599378e14b85fc9bc313c43d68ddf8f3e1d926eec5bb0a3a185a6edc229058537663d587a89baf17243124dd5887e16d41674dd3887e0f5c1ec80189ba3124c2a9817b097d0c7618e834e9b9f17b43244dcd88ae0d9c6e5c341073d) (q (ReplayFast.packedGroup 6 0xa32315c6071fa21da437887b10c553f462c785971f9f38f47e6cdf105793f2e2e8815f04c53f2676b88b910260b544954fc7807a01727e2c9c3145e11145134fc38e9617ea3c9c72b0f253f0640882d912513efe2ec841908a20fd26cacd951b1a11f46714fbd8cde1e227ddc59305793ee6044809e9f6f01c40378cd49f6b00ec0314bc980fa01cc5e44c19803a008400f8c1891b329142df88d89f671d2c3d7414f827a053a7d8c1c902bd3ebe2d182ce860708cc1814fad812e3eae34586969f53151c3184fa784660a2a7c2c1ab1f093e660c98e8c9f2f08cc1838f971f313e9616582cd0b5214043214fa38cee1a3a181c3031f4306ac1684f9f8baa18b27cec17b05213e6e11282749277069417482c8926724ec1d389329f3317b418386429f2f14041684f958ba216da7c9c14d0b8a127a7c8c5930c613dbe16b87828f1f3dbc3c7861e8f0b17b42aa87849f1f175c7654f8d846a05fa7c5c1a10a153e260a6824a903f147440f4f8782b6098a7c2c2e51c253dee1728f7a87ab08b41ea8e129f070dac2a483a29dc7173c7714f6d8c8a191c2d48f6c9f03173c2514f7f82b6096a7bec15b0949207e28f881e8dbf1b7c1394f7b845a0b2a3d5c5490f553de62e883e09eef06c41664f75898212e27b9c74b0bf93dc6337879a9d1f3a3c098478f89e613ec3c74f6f8b3a168c3218f6d8a020b227b5c4e70c513da62e883de9ecf174412f4f65845a097a78ec2e91e393d8e34586649ec3056c29784a89ebf037474b4f5d86de3d127adc0dd1bed3d662998f5785ea18927aac35b07c53d4e0d282c89ea313941624f4f845a16da7a6c2ed1bf53d2e0d28e129e9306c47314f478bd215443204f458a6a016c1c8471d8df21c727a1c33f07e93d06260833f096d3cde25b84bd09e6154c79b817c9e7f130479ec4170bf13cee71a86169e73050c0ae4f37827e129279ac3cb1e670cec1f14e9b845e3a6c1f142bf8c2e3a9c15f4f318e561daa797c5510bd20d541b184b69e5b0c8c7814f2b864a1bdc0194f298a56171c30e4f278b7a1272792c7970bf21c8e3918788866f14b419b84a29e471df43d64f2185260972742c52b1d093c7e2de84c50bf53c760d282ce9e370b941674f19840a081c0d481809e2f06ac1644e318a5a38c2333c6670da2085a771c15b04b93b7e1e5833b07b53b7632c867e9d3b17342514e858b8e128a73ac52d1ce939662aa86469cab14b42e68e318676128a3c3c3a70f0d38be2958eaa9c5710646e24deb8a6218726edc3d10871375620c85f89b9b067c16247158e2a285e39383f48f57066c3b4479f898a17e23ccc6011db9077e2a481de89c7122c71840e389c6038a3cbc5e31d391e3e3058e848f1b183c6ea47878a8237323c2c60b1ca91e0e3038dea8f03009450b477b89163b7a3bbc60b1dc51dd629a8e2e8edb182c72c475b85f638aa3a6c6030e991276244849c895f122c2574151803e05420a9c01f02a5053e00f814e864b0084192432780420c9a027c01b009d014600d805080a7006c02940a1804a0282052c0250149028e01280a2813f009404f4097803a025a030c02300c10196011806480c7008c03140678046019a0b7c02702dd05c6013817082db009c0b6409b803a026a194c021065105ce01381728133007404c4095803a02523a9c6071bb50d160148344868f00a41a3434380520d0a1a4c029069118b6301862c8963122c25846c58f3e1b123a7c79f0ea519be3d5866e8e471eac3ad471f8f561c8a32dc76d0cb51c063b687008d731db435c46778eda19da341c76d0d051c2e3b6871e8e131db438546ff8f0e1bfa34cc7870d311a363c3868c8df31e1c38446db8df21b6a365c6f90d951cae3a7872a8ed31ddc3b447558eee1dd23a5c78f0f191b5e3c786d68e071e3c3aa46f78dee1c0a39ac6f70e691c8637b87208e1b1bdc38646f58e961bd2368c74b0da11b063a586c08d771d2c35d46598f32196237ec7990df91a8e3cc86a28caf1e5c32b47458f2e1d1235ec7970d79166e3c2859a8ed71e0c2cd47678f02166a337c77b0b3513c63b584f08cdb1d9c27840338cde00ca333c66d0065199633380328cbb199401940118cba004232dc65b0021196632c80108de71bcc37c8f158f6a18c2733c6031ccd0af630382bc858b181c16242bf8c0e0afa161c607058537763008ddc8c63180c31844358c0a10d224fc489093d128624484a09dcf182c7734ee589263b92736c5351cd937963078de49d67183c7594eb583423ad2740c60b1d013a1e2aa8e869cff182c73f4e698c1239a2722c5451c89033e30680ce9c27183c7094145808e0512322c60b0c89190e30586428c8f182c32346418c161902324c60b0c91373e3058dce887b183421e443b8c1a10ea168c60f05a1110630684408873183421c443f8c1a10fa71fc60d1c7d188630486208293125c0a44321892a0c8225fc493097d129624884a4894f124425344bd892612f225dc493097512e624984b8896f124c25b42c98c1e0b22165c60f05950b3630782cc859f183c1674ded8c0237b2254c4910951189630486248c471824311461f8c12187a30ec6090c393a663068e989d3f183474f47658eca13c232bc65700213c4e69c855d1a653c466b28d610bee34fa787c9c910b208344094f0d8b6e024c78543d58a0a06c40d785b707a7) (ReplayFast.packedGroup 6 0x448e1828f7aa11b14ac84651218f6a18ba2bbc5270aee0d741c5511f8a2240a288ec5bb0b09446e02c9119834e012a88bc4f30c9144562a584b6a22710fc08084389bb711ac6ed511181961a843444fe381063f8a872c319072e4392887c0af1fd5443603e8a48a217148c252510986fe441e01b91069be714b46f9510780da0142882c3970685440e23a842d08c9440601d8a2aa1ff1abc09950fd8ab20ef20edc483026507460e884fb03b510862108fe10e5d43ee0ae908702c1401680281308e9343b404b446780e60e6c23a842d00c61d2423350f980f20df402850f786fe014287ac03900a143a605b90e8a1e70f2c21f50b38dd21a727f1c0af1fc642ca878c39b1fa943be01b806d00c5436e86d90eaa1db1a2c3558130a1d71aac09c50e981064312873c37b064943961f98342a1c70a0413d85b6a1b719cc37e90daa1c317b432250df879610ea86ec3f32191436e1c08325001a014286cc0290cd108f60a1823c9fd319cc7f450d787020142259c77d0eba12ca86ac02906323caa021c0b71fc9010602080430a15434e1cd8062a1a307a40304ff38d5a04c2515c39900c519ae00e866a93d7007405d866a93c30f2420a42f185e23fca0fcc1f913d6288c22489e083f328ac4f541ef83de07e428550cf810a4042858c085048e025a0e2c18b216106fe0df84e50389433600f80b5004a3e62865c0951daa107a0a9c187027a054a864c0af1fbd000e3848e8d00060d0a863c527072543160998e170129430e0108e8ca18300ec03050bd808a391a584c50521792b860698e46952f2b945708b0904922a5a85fc06f151142f684c81d8a177157456b4f578a66167c7ab50b9898e28d285bc2450172025a85ac0af2167020c04f50b184d60a8257bc4c713692b7e56f8af715dd42be124814ea15b15d426e4aa3817e02dc55150ab80ea42a601c804ea14f01fc0388a8895cb2b9454d824315292b96122824715c92b7e0c9818d15bd3aee09e8eba9fd31a2c7f450a5803a008454e4a7b804e008c53d50a3807a01aa5a7d05f0ac12b6e5a78ad915b611e456b4b4f969e2cfc23d8b40969f121423e8b4ea1431a6c05050238ed21bc41614a398a1e408a4f3ca39098628fa4f2c9e913ce13144f2509f89862702475c4c511d542767628060a00b40143544abb95762ae41238a90a12f426c84b8ad8a137120c2408b3ea133124424b8160a12f11fc56b509595de2a941238b0e865300cc37b8328959b2b3456382471525424e10c857c9d03192c740509186822cf2847c2f5211b171c3124f7d8a72175471e49458b9e3df24a1c45f08aa250a4a0c94108b225125ebc02517ae2f1a70fce1f083d422e27984fb0409422670d9083210f14bc2514bd780522fbc1aa908717ce009c5eb8283055d421e5f9802917de0d5c5fb85f70fb542163458096a10704fc0ae4deb8b9237aa7dfc3c11f7d0b2611c81af059142060be84be90bb0ebc1d5885ca0ff14b419884a8a0fb14d40ec50358b7a40d283dc36f087941e61e08434a0af192c82b50778d061a9a7cac3c91f29161679d86288b07161427985828f2f122c3cb5075852e360221bc5b5086e374c1685073895e17e419f8417081d3c9629d848b098e3c92391c48b098e17ec39187968dd7177c3754a498cd22922838c52f03ad41be1b3839ea0db13342fc4fd98346069c7ec506b9d521ed471e4df38b9a37ca834d033093d419e81985f8a0cb17e439184aea0c738f427482bca0c317ec82fc74b0ee541762f784b6a0b708cc164505989aa152c2bd50578a9a39fa82ac14d0ece3b8424f50538ed21d9a828cfb31c79413e3c585faa09b0d0472284630f62412e38b839e89c70d0427150498c1617b4823c22b0b6d411629c8513075e157a821c19d057941062608e54a07f04fc0be50238a72175426690231c793d262da90171e920b3a790c7b10f5e3b843a5849f0bf6052c790502ba0561ec281ec15b0a5e074a3a7c74f0ee13f0e7e187aea077133424f9039a06617ea718c33b1c6240de1b183dca06b133424e50338e9e1e2a818c6cb0ef140be118825ea05b0f2c7b4502b8eaa1582814c5c305ae185a813ce410c51409606e8e989efb14bc7be43d58c1e0f52811ce410abd408618980aca03f07a40b6501d815a023e048808f0b6d1a1e3868686a037401432e50198106025a1cac4f309fe0e3a1c6c39509f20e3280bc239035e0b3a80ac09720270a843748690a0230c6404a887b0649403e256816ea01b055c805c52f0949402603e8a48a00f001402842ad85060ab2802c695013d3b0e761841ea00715443245001864a1bdc33d4fff87963ff606b843a9ff70dbc71f4ff98b3a169c1ef46478aaa0c543234ff789e613fc1c8482d906610644164671885a19c243dc6f70d2521a643d845108ae21a243dc87b08a6219a6e4c55d1b913fd62f8855302f612e27f9c5331fe3172c312428f8322007c01280b31d190a1e14785a9050d3fbe3b087669fdb1a343404feb810602527f4c0970016013a7f3cfa301293f9604280948e931a0c3a44fe38d2e3f8634580949fbf020c04a86890d2a1e02359c6bd0d653f5601b8fd49fbb19cc33f4fdb9366258c22489d09f57025c7d580a09fb308c400c4fd580c63f5433f4fd78112032c05086990d493f5633980508ce300e402780cb0d4219c27e9c5b30b4a))) (q (q (ReplayFast.packedGroup 6 0x133452e4f71844e3dc4814521d8bda3a4290dc6551d5d28564fa8a150752298a90cc5f307a202ac2358410a33f11a4188512b80e244aa7c5c235233d074e299860d0342153c10c8f8b03a645647ab860d0b8e055c2db82371c99485e297854f0432485626d857ca427035c9015211834245a2907c5c7094948362f584691d01482e0729202a41317ac2db52078a4a192c30e52058296092a901c46b019d095e12b85b69d231914748864888830f4423484409d23153432a4de18a7e3782310c6211d2218928acc30f22b117fe26085fe9fa3180c7e8520185da39ca8f5c6071bde47aa8ffc5471c7947f66ec8f7ca3f7037483d4e11861e3842831c6ef20c53f467e8859b1d963aa4831c7af20c53f462768fd0a3f304ac093804500d539e62a78e78a247035489151f780b603d28d1c48b06d6468a8fac46d23cd47ce2378644a3e314c41768622a3df03746e951ed862617b43214ee78bda0c4c773518b88da0c34072918aa3d7165c3be51a985de38321ecc46d169d0f5e1b78df71d3e0f5c1ec91a90a1547a611682e50615383610c81a11cd51dd6177822d034a38343ba81552291479e1898dcea3cb0c4c2378dcea3c7048c31e81249f5b020c0578fac86170c2c78b51e18aa212da7c5c5331eae3e2a32dc65b0141474e2f5855523a5477e2e3852b095147762378648a3a711bc8e951db861a47228ecc5eb081d475e1868eb2a3ab15548e9c3150c91474618980ab08de04aa8e7c48b0a820dac3b451cd82ce3b928e5c4d51fe93e3e2458f8ea39303547bd51c7a2ca140c2db4ea5861e3a928b2c22f22c93b8e1778ee28b2f13b42cb82bc9e3708b478d51c589820c8c25151c386120b328e0c5490ed146fe1cb84aea37b13047fa51bb8a1207528dcc2e91ebd46de09f817e896314dc26385d7096146d61728f5ea367018c763cec702653eb67d6809ea363021404b51af9c2e04ca8d6c4c70bae17ea8d5c53b0ac146a60d681a900313e761878f9ca34f1d843cb465b8cb61a6a8d2c3d10b6d468e2a08e50a343005c1989170a33f08dc00c4e5fa10608d472f519d8a76465a8cdc5311fe1164e28a814d099a40ec24f85931dd9466628784cd0abd465e1d4855e9eeb40d43a7c74f0abd2d3e06b907a8d9b143c2668b4f22a907ae366875503d615840b38f74829308bc0a451958aa217a425c414983460522188c5550622373a7c3c167097127e6289850f13f1173e2e78f869f0b0c247c251938bde3b928c8c5210ed1463e0aa81d89e97016c07c42e385c63d2a73dc53b1cf5463621d843d0b6a1424167518b85a2140428486490b4e11027d0c30b1f4140ee287903aa31319bc3a8518789e613fc1c551858a7a15828c1c4c1029612928c0c34d003145fe27f84409f3b17c47ce479d8f3a142421e517d8f2617e28bdd17106ba0574252517981aa0b328bbce4b072145d6252917386ba12a28b7c0d522dd45c60ae84a886070354181516f84660c14168516d83560c2416845818a5216028b5c17b0be23fd414484c1052617ea709c1ab1c2545a62a782190a5215f40e984c10296459e28b85c1093d45962da82311c9a11028b1c36f00b614d41c9414982aa05228b0c31722bf03541168f1ca2bb143c2668ee10eaa40d41bd855ea2b713347e1cfc31ef9187e292876d0b3a187a811c607204540ae29c850f1efa133481546df82d61b7c77cc4c51df13a962a98ff502f6130475251598a9e068410c85290402386c0e951438f3613a48a151579ba20d5c7fa51558b8a13348a8507d82c241f2830d0610ac1454e28d85c5099a45448198f928f4f1b2c3d34f3b9e7638f27b7d0291d4e3dba821c22705aa410a85cc4cd2171454614b85db0bf512ce24584b29bc3180c6f0442181761082001c0290005431605b90c4a02b02e480a4f258bc63c92718c5cd1c6141ae2f0906aa0ff0bbc83f512d80da44b2878c07521e1119e01d8466a23b175488e494388ee43a24a0c943128141362a2904c9fa3139c7e84f358b9a3cd28a6c2292299451e2929146a25f02e489750b1817242c2880c073220128ae0398a2aa1a701cc86950af830e42ba89fc0b701293f560368fd4a01f06348074f1f8bae3c7a88dc5e9227d3fc61798ff0a13b0dc488d414f830e053a81ac50f2069423e295908e961313d458447978a821e5a82cc52320b13ede0398fb6979301fc5e4481f8a22207a76fc5cd1dbd1e0605787808ef717743bd47778bd61dda3b6c54d0ed91d6e303875a8d9f01c410b909d0d9d2f5e0118bd6a00717a48014f618b9e3d828a7c53107c9388609f8e20a0d70bf48358e2ca29b067417e82bca29713543294de18916378472d505b860e416a894c231225145267258eb101b20b3a865c0bb2195451e17a864b0c45451617a8622a28737fc15e507f8b9e056c3ba907f034e068c00c823104c5450626f84e51f9d44fe2379002a27b0724110513b85060ffc05644a78b9a129a89cc5310c4944161f69104a26f009405a86689f0305747c0815ea26b063424d813d02a101960068064a2670e6c0335131810a02ec04a46ff8a5215fa004c0210dfe19a40048324a25f091c04d467d8d52002c33e512d87023f52895c1e32181011e02480470a1544a611780189e9f183c7a751278aaa0c543214e0d9e3a3834892c0db01b2391a103c5251d5507fe103850103fd) (ReplayFast.packedGroup 6 0x1d2c303829b10163bc440384470ffe0cec72a8f3f07b93bc62dd87af0e960f2c79e87ff0892202213cc27902d23bc479ac44512f93bc64bd8de31dbf458c1ac8f5c9bc725441e2c44912f909e60b4816f0bb608a430383c504f2378c14d84451351378e35d82d7128b1114457427982d20f140b785db0452181c13c85d1053626741e58de28e87035c21f429b8b76145c778427982d20f1435d82d70452176c17e87af0dba09e43d88ee102de189c45888ad0912145c1e5926b107a251445a8743053525160d0864f22d10f1635d82d70b761ebc3a5816f0bb614bc1e282931efe251422388a51be60cec02d8f3d02ae0e4c1b88e62928b05bc2ed86bb05ae0f141498f7f0b761ebc3a589451e7e22b476f8f34928b251472a8f35914a112445743c58b9a16ec3d7874b0bfa17ec20b84c1128a39544528447115a0ae61e583de82d3261c4d882b902d2110c4b08e31078a26ea277c5cd210d05a60b487af0e9622e42df84ef136105a64c389b102d20f1e2e883c9084a0f7a1e2c2290bb60bf43d787ad1bde05bc30384890b7a3b2c2178f511de105a6313864f057211541f382fd04ce0aac91d88b90f5a37bc3d7874b0dba1b5c17e85db0452181c14b85bf2086360c5888ecb02320f141e38cb5018e05a215cc9b10572261c4d282fd0c4e193c13382b3062e09d491d4de39eaa40b215cd277134a189c32787ad1bde1ec417e86071bc60ae40ce90431376261c45c8f35205a25844ba835f24b5378e4c387af0b7a1d2c13a84ef8bb6265c6f188b88573261c15c8f3513750ae62ed83cb09de035c4dd86270c9e1ec40b782b8a42f35f42418cde8573181c409896112ea485c2a283a7077a27246c98cbf168a144c15c50938a52153c849523b84ce0aac91d88b8a4ef484c4d252758a7e1da2937c3ab0ac5496e8e283a7168948f61d785130ac547162a2919093fb0eac4fe44ef89de48f2837c3cb0b9a457213ac3cb205a17447aa424f874e41ba0b4c5db04f20a5c8a8827504e617f405a80a1031a1a7434b868b012a093c00f816902a145763a5926e9de3174424487b10f5e3b843a58ecb077e3da41f1841706463bc28adc33b22c540ae4a28f3f1ed13cf62e68e550676130479e83da9de312842fe814b1de11d0e7be87af0e9628e423f8fd084f3009c01282788897157c8e28382853716ec7be87b11dc214e42ed902b22b628e481a915d00fe0a6c14c90c30e86112a81bc52707760cd481b857e8a33122428c925aa4e716fc1255271885e3b2a935c19f24b648f61b2923ca4d30b6435d477f8e961dfa92dc6070a8e067c3b452558b7a08a414b814d20860b5492a86ee8eff12242de877f20c5196e2df915082d3176c13982750bfa05a405a865aa0db181c0ce85150ed141ae1d5839e9bc710646f15063a06a3f44191841707b53f462de906c946b0eac1d789d6943f0c8c1f1416f85a605bc35d8a1f146a20be41788b8946b0b4c17e82290bb6418c3a586dd0dae3f3c14b85bf22a20934125827504e606340a88691221d054609e8150943f0b4c35d816f24d120c60d0854f04320802417c2ef10251aee2ed86ba8f6b3d8c04b46bb8b76496a0b7c2f30d7605bc2df87b48d7705bc2df82d3033a41ac2a282f3114d05be16982fd0452176c831874b1fa20efc0b785c90d760a5c93746bb8d760bcc3dac2f50fd51aee169819d229a41ac75485450f6a1aec756882d92d611544b446bb85a6453475487b51d5a113c2ed82fd04523f441df8ffc82df0b4c17e82290bb6418c3a586dd0dae3f3c938829722a20934125926b0bfa09d4139818d027a106441692730f021a740a8c6c10d7605bc78f8150905b0b4c17e82290bb6418c36e9271052e09cc0b3874b22a217f493584190dae092c0a584c10a4a483c50f82f5105e20b478f91931061287e0ce814d20d6287c29f9193146949ce169819d20d614e44c1527185e622a2937ce6f0bf949b61d78a38a4d70b4c2ed82fd04523f44831874b0dba1b5c14b824d0bfa09d404183eb219549a60ce906b0a8a25d2318c54508c218c2933c54508c618c2931c54724c5496e11482fd2282185c92d925ca4cb13e427f857ca4c7151443844bb86a212ea930c4d90bde152c1a584b6a4bf015c1b88390a0e3069483852478646491a7cdc2971f3549768a08f3aa4b71e6c2748dff1c5949663d18ee122d141762a9905ca4af49043d852278a96489a7bac4cd1ee93e1e2a885e91f0d495636b824aa4a713cc7fb8359072549460a6903a86570eec195838aa49f0c048ff40118e1a004291ec2fd045210e421f844f018648f4316524d8b3a1db2925c16b0dde1b74139413786ce157c7a0839e826b04d40178136a44f148c9135249833e4892923c4cd20ce40d23c7c2ed0f1d49160d5917985da45e2921c0d505954906303819d23230d9c8c8523f88c625aa91ecdf1058912c60b584b0a4770a5c6b942b985721da291cc5d51d05397e2e384a91cbe45c291bc5390dd548d617c8f7c9dd73bac7825233829a3e4c3ab82509f9f0bfc2a3819f1f9d090624f82410bf548c606b8df4a45f1454289881aa0ab17543018489099a4152827c293209d48b602f8208a4570b0c914cdff0ea1489e26a857ca44b15241b38e5087af153c306852707ad47061b591c0942f285c3d752238a46128a910c52903a9487e851812894bb)) (q (ReplayFast.packedGroup 6 0xf5c5594b118cde3e3c24489c5137a135472a8fda87d7184432783ea956718447ed48d982d207644d99213088a269a1f5c1a105de46a41f58963137a49646ee46d58c220b6440a91a91fb50fae0d0821905de40f20ecc1510ab207740b482290bb626244e885c9249609dc4d98621102a473445d82d3033a16fc91381d9137a266420c85fd0f221e2c3b086d50496052c71d84c109aa27143cb897686db0da43b4427785e614941f2415183ba05a411486070566176c133836d11d218442dd864d11b20aac8e68e2f162235ac17b81b5117626644e5911f0f421b5c36e874b1d96092c126865b0bfa0f0c1f580bb012a134c13b81510d21236647485bb06da05a411486070bb626244cc89cb0a22236440a819d05b2185c3d187a10f363b843a58dff057a3bb44de915d04da05a44c486110c9a16ec11486070bb6099c8b983bf079e3b2c0568ab2a2e71d2c2dd86111e7a3f6a8aec5bb22a317f420c89b29ddb1d2c24490351fa23b2c1918417077e3de246cc8e902d2272c4c485d103420bbc0ad89bd1d5a0a4c46c825e9d5b17442dd85db2076052c13188d98b6a2362474c1691d5a23a477689d11e7e26f289dce3b210612e2899c5bf0b361df436d878b2265413e36b92049ddb05a48e685db0b7a3bb481d8815029a22ea756c1691d5a27444de82f321193ab690885d102d208a430385db091212642de89d1139639ec17991f7077e16d43be904f04bd23a69088169249627421b6c1690566099c1b686110c9a484447482ab239a38bc6b58ead05ee05a471791cd0b7608a42ed88bb137a272c88f85cd0a5e1e8436b874b2267092c8c185fa9d5b05a471791cd0b76176c24c8ef70f421d2c7564e2f85ae22ea474c36d24220f2446c88e906f218440b48fda91d305a44de8e3112c523660b485db0ba216ec8fb89ca86db05a40ec865313a216f42df816906da236471788e886db0bcc734921086570db419550398c0a468a73cc60f1cf1406e29691a09f2701cc8994f518bbe499a790c5eb23e527e628889f89d7f146c7c9461f8c96187a74dc09122751e3617680dd059e168c8a8878c8fc7009c80d47e18b7a3c823cac5a31d351b1e16a8ec883b305a475f86c713a1056e29782ef1ec2056c0ec85cf0666015489446c782d21b1c90885c907923aac7348f290a4a0bcc50f8f5113791b1e90885c903ba05a42ed82290ca614943108ff105a6473481c924f0d8e17ec3c588bb137a1b54125814b22e6483a363c521033a05a42928ff1239a172431082d30ab2492c1e485db045213048cc87e30fc222ec4de920f0296420c8ae824b23261b1c36d89c50382070c3ca84cb00ee199c20e85fca49f06740b491cd0ab207742ed82292332489e3f187e1244e22ea8ccc169136540e60b4924b10293d460b491cd0bb63bb4266903920693bb60b489ca9d93146c7c9814d1dd93afe75f91991ea237ac9084ebf9d9205a475f8962a4970bd4923c53307c948ee26a8e54a44f146c0a6824b0db21b6c77086c90f2a3e4c78281c30bfa134403b841d0ccd3afe0b489d102d2176c114860723363afc8e68653244e48442e483c92296205445d89bd033a12240a6915d04961bbc36992130ea619bc21789a6a297452c72a521182d22622764cec9233147de7b483e3082e491a764c16923ee3b244e846ff8a9e016c10c838d06ba1bfa764c65302d2176c114919b239a489c908923b131222ec1e48ec8a47705a48e688bb137a40cc40a522785ea3832908c16913893b266f98f3d02963b243c550338a3613147c990331e3d47de4e88ebf85a6453c4c444b19dde3afc25851e18452492c77751cd852e22ea8ccc16912c545162999144a2d317a48f0473f899a2bda39dc169137a495440a44ed8e761cfc7658ea909da0b0a8b1c2f90ed910f627c80d7087907c60f8821a9e8717a47a391e1089e3d0a472c4c7098a23921fcc029004a0fe28a8c4f90c49421e2668fd120be3ff2815cea71ddd3ff629d83ab0abd3ef601d8fd69f57474c4264f7f908a08343ff4f7d916a20f410687ea9ddf08a47774f5182d2274279fc6531e513bc62448fbd1fa13ab62fd8e7b937a13344e54e5b81063eaa3bfc19f05791aee2898e7a8857035c8fb42c58a760eac8cc427992fa11544bd416f89f20f920b4c27902d20bf42ed8e3d0a8a05bc313896505371724310427984f205a417e85db1c7a15144ba9269100109e62ed8169249e0bf472d8f7d0c4e193c14d85bb0b7a27244e1885904f226ea14dc6270c9e0bf42ed81691c7a139c9278ead1efa05bc114860705361bc43778ee11d960efc162842b0d7626944d0884d2422267235dc44f1ff90b1611485db05fa05a4756829b0c0e38f427386ef1d961d2c2a28965077e176c81582fd0bb605a471e854512ea229c16b86ba8537113c71e854509d20b14061842d12d2437c4b242798432489a0b4c27902d2172c0b786270c4109e617e87ad1bde09e411485db02de1ebc3d88ee102d20a6c2e4860707ca14ac2928ef10efe203c82188b49de3202c82188b08537200c82188a884f305a417881690a6605bc13c85b90c4909e613c81690a661ebc0b782fd0c4e08a484686230c4a1674329874b0dba176c454897f052e454478f8273098247344c0427982d214cc0b783e482d305bc2ed8229056605a435d926904f23b5c40185bb0f5e) (ReplayFast.packedGroup 6 0xd8c9424ab1a5062a941338ab1092627149418495015626641a7909112ed38be4e88e2f12592ac67f18ab0a51323a4532528794d22b2c0dc8ac6851b16942d9828d051149a62d9859f213249a412f528587c22622941c491137a124c4e284c5139d3f4e2d285b30926125c1458edb1fa50a36082828ca503110c52d49f3848e4052474c8e914a611244f95277892e125493b4e8b80f63a2a93fc4f50b3e187293ec22705ae092a93dc4f50b3e03b431252798b4a16c42d985ab0b3e041407f8f0ca4ef038474f527390b6083440a4b058aba2c12935c5a50b6607d40f98288a4d3124424b81c702bd42ee56e90bb15953bce11385c5033a05347828ef30495499e28185b1092213d424a859f06b20d6c1c883df067907665698a6d157e01d405b81d8a4bb002c89f525b898a2c9285ec08d2179496627d85010af90f562e583d4a4ab02dc0985251909a08344034d159aba34540dc8ba6a49f120c2408dba9c6f0c1471b9123056137e67c58df89b6736fc6d9839917e91e7e2eb879e9d6315147584fbb8a3e3eea924c90305f621628c5c5f3046a16da8b9c0e5231616a42da9172a36700dc8d9524586fe0e6c7ea4fd7816a3f5a916c5330c49489e22b83a7077a36da90ec16724591c363d68def0f5e1b5c3d886c91dc2146c0ce822705aa17140a68ebf1c5a0704125915104a2065c1524065806619a4386868100ca0d1290cc2d9033a0bfc8e3c5470f513ebe184924485d7035429982eb034a3ebc3124e338bd2449a2c6c58d0c2d11062f18e3287a3172c30683d108d217ac8e38440a3c317948f052159be23d42727c4890a2e393c77b46638cc60b0a250c4a10e061e8477b4fcd85e618823d4c7a9242a16347e652159c7a161c3d452119d5e05fa907c5110c2d48169258654835f08e40d782d0a3ef172c157825ea3e7395c10e51ef86660f8a719c5411c6546962ef8584a28700fc00c4dcd8c1a4692379c5590ca516662cc859105fe1bcc6e65141a28249748a186169427283450949058e7624128e6c1fb097312fc1ab84b8a3873a9c3bf51bf88a2468e22b89689217114422b890aa343114422b8a10a333133426289bea32f0c34171517f8ab219528b9d17f0c91459e26287969c6b12248b3876f1c69417e7fe905f1ba941962ec83410a8241926eac5d91ba938d629d8e34a103152c84047ab89121eaa8b3c607249141ce2eb9072a2bb130419f91689c5348641aa8e288ef713143bd515b85fe0c044764947928e05a44885065898a41926f1cde3054138d626691968ba30a4c7b945cb9c6a172c2e885a112fa11146fb897aa2a3070c03b81c09bc713440c891668b97172c2e889870ba2378a899c44712f51eae28d87aa9d1702f409c8e8b0541447e1b38518a173175491c8fb31fa138d62e885cb130d18be71a862e9f77066c6ef44e98c5e18b42748fbaa15711b48ea506f833e4702518c445146141762308e669f23180c2a283670ed21bc43d88f910579413e28d8768a07b46fc2af502b810a1d2605b87489c4b38943444fdb880a109a7ecc54508c218a2520c2d9223928f64d184cd133928de51b8a41098a28f24f3d0b913cd3e8e4c18f7992fe13344c24f658b920f8a7b0cfa3221d3a0e22c85df1d0537de06b8df69e37035c74c4eed8626487275dc31321c13ac62ea86289d5b17342524e7b830e3aea588c03700c11ed605d80850f692ace06a916c8e77054449680d502a224b439d89d105da176c84689bd0b7a2acc78d82cf239a22ec2d186250a4a14cc4e5925110292ace39d89d102a224b417684fb07ca26223c6d1ef0f1906ae0d580d5238523a6223896291b3149c8b685b31d6239e23a9c0d501e51cee0a8892d0c2226cc7ed8445134e40944c445cf81aa3c7224ec2e50ba23d920ecca4d2155056e1798e6882a305a40a881d90b76216c24e815b102a147c16c902b0c2d127617d8169131216ec11485db1c5e22ec7778f6f0dde145c071851d0e9626f41df8f3d12c5056e0a88169131207642dd82670bb61744177815b137a173c24e829304b6097c0a585b50e76459c77087911cde17e239dc98902b626f4262873b138912760ec81691312056c4de85170912173c2e8815110b60bec2dd82670452181c2ed86df138a1cec2fd87910f163b843be849d077e287a39dc98905de174426082af04b6097c81f85a91dc9173e0b4898902b60bbc2e8815110b60bec0ec861104ce0acc18b864d1cf61cec6d2829304be0d742da83631ef1056e1778f6102b6173c1998fd88e7705a44e5898903b23ab44de43eb810619aa0ecc15102d208a42ed898913a2216c2e4924b05f623a413b8621239a22ec16987830e76478437789c50dae135471d814b24e505460b482b304ce076430883eb05564734717815105ee193c6b5415182d20fac45d81d91c5e47344c485bb02a208a430385db0a521d4c4cc88d90b9a2acc89983c1134e456c4b18ddd20de1e82559c48b09c2271430b84d50f42413c25248d982d21d4c4cc83eb03b238bc8e685bb0bb626f477b87a10e9645423a9c151043214a40b481d90c22153c3a989bd0c9e48523a9c16907d622ec0ec8e2f239a3bdc3d0874b0cb63c7c26089c50dab0d2c82e43eb82d226240ec85bb0c22054411486070bb623644cc86d507d6205428f819d0c2e1e843cd8dff0ea6030c58883c1134e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c0de824501d22c5a0dec0610b6216cc2cf821514da0b8c573826104ca2c5c58481bd07c61fc2171c17315a608540308505092213d424b926905c6058c07481d685c701842d9859f04be09960b98264842b05cc0738ad282e7018458580b902e601ec03a806f15f629b4542926901d6045c85e8a9716662ab473d8e5a82e7018458580b902e604c20fac19906c22cd20b9c061161605cc5739099047e018458586ab0d1602e404d41d98f1617e20b9c6ab0d1644ba030c1f515f605cc569807b016e0764030801d0b621244249859f06c22cd40cb8e8d0e66085459883e1090228bc51684c5084508561af8060830f00dc027417383ea2bec0c381730ce6140c2d884f50b3e03a40738b1714da0e4c1f18625037601dc0278037150a045c21c81f883eb061c0b9868b0922125c0fa8a6d007e3ec40758ae7162e09240738ad3016e025c0408e4683eb01840b9867305c60854542803703ea013a10ac215030e05cc34580fd15a602dc04b80830d390b8e0c3807500da2b4c07e8a8484cb03a456941f5836a07d20c3c21502e62afc04280610d16061a10ac23f056107d61108579166d076601381f503022bca0c3c09701760d7c59840678d16010a030c1730d6a00742d885b3092e1254597806715e6009c207806115f6062410a8ad3016e0b8c594826503c62a142ba8187007a4a4c00c41878aea08540338af300c22bec0c48027003a29b40c381d88aeb018457d806715e6007401381730d6a103c0c4821515a602dc59782e3165209940f18115150909961328b2e85c7062401381e104cb0b8c333421580c22bec0b986b500ce2bcc20786730a0616c427a859f042a29b4073927b07c60e2c74f81f8842b01340c3909100a5061e2488497036a06e40af8ae680c305cc35a806715e6103c3398215150a01845368037030e2b4c02781b5250615d45734187842a2a140308a6d006e05cc35a806715e6103c0138b2f0ce6007405b929d15ce441c0c386690d5a1a0403183a70265018610a8a8502e61ad40338af3081e009c00e8491092e3ec4573818704ca072c075821b157e077401d80ed15a602dc334868100c1099624b84911f622b9c10a806715e605cc35a868b09fa14142d9859f162e098c12490af036a1afc01f8abf010a025c0578aad0436099410446bf8a0613d41c5805c842b05cc35a806715e6103c34586bf15ce085456980b70dce00f4723808110ce2c5c124809690cf140c27a81cb253d1b9e00e806715e605cc35a840f0d7e2b9c0c38027042a2b4c05b86690d5a385453646bf82e619cc24884972132057c7d8823f036a29b47f490a9015e2afc34ed0bd155908560b986b500ce2bcc573821514da15d62ba8b17037a42ba2baca6d02e61ad40338af3081e19cc0748abf212243d210ac0ed2542085458b440f965e124424b807f00e601e403e8afb150a29b456980ed1f624a8458b8ae7042b06d48574067965e394c033807f00e62bec0f98a8480cf019c0c08283155a02bc0fa8267003a3a3434d90b480cf394c0ee8491092e103c34e869b0da21a0c10a8afb03e62a14588806714da0e647d88b2d15ce0d5c0c98b34842b394c0ee84910926125c0c7819715ce2cd40af84dd036a156410a41738d2e05cc207c6e70301102e0368b1085c7124424985590aba137459a428d95a6040c5424173855e2bcc35f86ab0b4a13f4248849704ce15d413f828d0c922ac459b840b166a06340b984ad165a0b8c0b6813d15ce057c7ab864e85c72ca459b81dd03d207845428afb043e15e4597810306aa2b4c56d80b700fa04ca0b9cb29092605cc0b882ff027a2494573909905c64a0a205cb331652169427e8b3715e616c4282849109260d848568b2f06ae0d8c57d8201165a103c59881e107da0e5c433428d851a02dc0838ad2851b09fc59482670d7e00742488497214a4aac59a828d203e04f4573909902be09641718b1708162a14038806d2531102e2498495217a2afc15a8925095a2cb4205834ea55709fc5948267004e1afc9558ae7027a407e80f811d15094aae248849706c22cbc332807900fe4a665368fb115f542960c4818d15f64aa459a457584ce1a5c2ba4e7b87de0fcc598835516591b9e14182670aeb42d4556428d804e063433241f5804e009457982831559059e95381f50526059c955828d0aea2ab47d68a9c8aeb04140818b2925322a120facb37255e2b4c1499269255a09ac5948a9d15ce091c2d9859f04c202e4852818b004e1244249883d116222cc0fa8a8500de3a3473d86e7036a0a9c2ba84c516694abe1499269254e4ab654e80b903162b9c09e824702da1af437082a0a55708fc84c8ae7048e2a72954c491092642b459b52a784de09ac556810516514a960e5821ca54703b458b52a18a0613d494fc38b1f8d4a7694181b5009d4a6e0c5826f02d94a66249849703ba07a40c28af2a52f26740a688068aeb15d41104a458b66291294ac09b00523d8a949c11b012549ce03780611d8a1aa409849cba4e6272a948cf570b66124424b849505e6466c7e5833ca51f2ce45a184ad15e94a36573815315e50606249849703012ac6558928a948b44948b6490f921e05445224ed59daa108a945c905139d48a675f922920854a165a185b10b3e11fc7aa8b50a507124424b815ea12329b41bf8b2e95632ac42d8859f06ba) (ReplayFast.packedGroup 6 0x29e04b8181014e0182167c26d1fc5029e19e83510b4a13f42d885050b6616ac2cf83b714ea0b3c07692791e1a3c2c54182d10152041c0538a8d0c9210b455889411da20b8c17e890b14110b3e53a8a870cf616c428285b315020b3c07b835900ae2a247238093020a041c5418a8d056a10b41cb8934867b140c2d8911282e70d7403040978302018453b835d06b22b5c549809714d201e421c840f067a2b1c0b98ac9004e2b740c9801f0cca1a2c24a8fe5156d12560b98ac9092e125402290bd00322aa404087e304e20454568443995ae025c534807915262b7419e8ac7032613f428284f5217615fc94381d50f7603c485e83eb1551025e5498097081f02ec4754097892a125c01e801901022a4c56b8add067a2b1c207807f159605cc564813d2146077421c80970d121af48078666887308fc1588acc881f2b7419e8ac70326103c24a8497007a0064040866b1525103e0148666867b0d64248849702be140c7a2867a842b125c24a803d003216c42d9810301fa024a0c0c0610302085403086e706b20d442078439092a124419e805f0e411ef62878f748e4316942d885b30b56167c1db81071e1a024c02b8e468dcf01842d8859f0dcd1c6e5a1839916791b060578e5a85c7116c768421586a22b541cc82e2830301840c082150ccf0d4456a421580c20d6410a43b781a22b8210ac06106ba085428285b30922124c1a88b3d24ce19ec1bc80e700b603b493d8ac116360b3c33383b71436249416c88288ccf286441382d912710ede03984c3076e1c6c7628fb4842b0d4459c418180c20854171835d06b20cfc27e805f0a0a124c55086c11656199c0c0928f15ea08240f4886e8303060413382831fc62aba333cb2b154200745a184fd00be008c2828491161a066405c872115fe081485381e500ca199c261886c8e432c345508b430b661244249859f24d22ba4130824711a2233c26288d28d832a8424984970d823b6c947849306b6280c2d8859f07bd1b065a1802300be2bfc853819707d6041455743eb815e0faa342c6c10d090b8e1ac8ad6842b140c1d280730046018427a821505c6499c0738a910cf6497c7a286b48d8f092435fc8a111aa0b643f746b58922125c24a835d06b600640af8ac51586020455c80bb032619aa33dc5b1092212542cf87bc85c72adc171807314d200dc1bf805106b619ec56c872108fe0ed2171c0d105c5085628183a50b6213d424b8495018600ec21f86bf0d6a112422289d324be0064040821514551ad635f847f0b62140c061843f0922125c35a8a0f14223d5c94888251196058c0a6835b15d91ad635f847f0a06030c1d280730b66124427a8493092e110c35a83b70ab2219c1c88f45127a286450d8a071056130c4eb80ed0fe23f2c46a816315ca089c2e286c693af124424984dd15b924f693d88eb86b62b62433c4910926125419e89d913ae0d7426192848fe314142d980ed24f60b3c49e46bf8b62124424a859f0d7e0de43dec33d0dcf0d6c1ef46bf80e60ed435ac71b1d8a440234ecb57160a2d1a2baced31da110e65a083991675103e1cd839d16710a367ee804e842b41dc065406180c22a720fac089014107360588089200907162568924837b0794421411b8ae61372030c0610235059e03881e5218101860308b0b032a064457d926915cd046e08d8b2f00c22c2c05c8167155a020c0de8a6d039a025c34781c50d7201fc2078afb15e63f4c0c041cd80c22c2c2488497047e091c1228ae7162e07340b141bd82ce2ab4041811b165e018458580b900f2071404b823f037907160128061161602e400e8f6282cf046c5978061161602e400e81670d1e07140fa8a8500461994339828d15ce091c8588097157e020410a82e3892e12548a1428d82362cbc0e2801d00c22c2c05c81f5150a008c332867302ce1a3c24b8495213208fc04b8081010a006455f803f042b29b4848910683eb059c3478061161602e40fa8ae7217a2afc0428097047e42620fac1670d1e018458590b1021e2afa0e2c07300fa0a320b3c11b165e1ae40b3807f00e6103c57d8a8515e605ce0f98e5282cf00740308b0b01723a340138af3000e0184585849102ce386c57382470f79059e2d984930b3e08fc130901504ce380208dc061161602e42d984930b3e07d40b98abf010a059c11f8261012e49a43448afb1d8a046c542901504ce38048958af2823705cc55f808500c22c2c05c8167047e025c34886e90b66167c13081f5092640541338e0115e607141378b2902362ab20b3c173157e02140308b0b0172085404b868b0d56059c56982e315f60f8603d813085c701849348173157e021458580b9042a025c34886e90d1e1ae40fa8493202a0a9c13392a903022cdc59a928d0af21334475416782e62afc0428061161602e410a80970d121a8427e8493092e0b8c0b38af303023f4c0bf926b150a041c05591e70076032c5068b3285c70b8c5738173157e02140308b0b0172085404b868f0cee2bec1f08a6d037209921f0cafb05c62b9c0b98abf010a018458580b9042a025c34886e90d1e1ae41f081b725450f860308b0b0172053c5798e0904ce0602171c173157e02140308b0b0172085404b86910dd212449348e1b15f62bcc9538e0884cb00e403b804e842b018458581bd8922125c123816115cd05ce0308b0b02e6)) (q (ReplayFast.packedGroup 6 0x1d2c24f85fb02960a4c12e4b2b852e176c2fe4b29844e1fba592c4d524452c6e22c845f14a12c5e1ef8e6301a6015407b43df9eaa0f7a0dbc1b704861faa4f9c08513e52c4600d80771d192c3e05a82e2961b175422a862894eb0b5c53a4469909e2c3442c8847058a28243b7884b1bb211244128849088a211442d846910992c364238849109e14ec1d587bd0646282442585c916170f241f14b098752211a582d15b10820bf4421437da1f20df48004aff8112032a57dc95d041a2112051c26d01452bd61868f6c95e70bfc7d44a6d95e61cac38c834114d92bce22a87b31f3e399c4b94aed80820172574c20d23090db6302836c866f0d8419b4ae7890211fc67647a78f4e070a572c01b00420d9c28983a907052b863cb8e491c890dde180837695bf02cc1368ac72166382256dc91705ae229256cc08901912a8e0f28aa295af09bc7d64ad1831209bc12290148e2b178c1a0854108ba0dac1e08715073d025e05a809691432b441c088a095a32e3c1bd8b8a86ef05ac568404980920dda56ac5b1143e0182569c60b24112b462208e491ea12b3624485c5044a1df2317c62f241d2b2e2aa855102fd2b263c29210958f02cc04f40a7816a0fc41cc80a695870de49134a978a362a5a541c029150504e603a8138958318047dd4abf8c02393a55dc5bd20c92ae6302906e82e7146c0b94937805224da503c3a9140d1b1e0ce86c6956f0b547794ab1892e462a2ccc5470b312abe17d91e0955b02bc80c41758aaa05d2554c085216d15f6325857c954701bc8604aa1861a45ca195c52706552a7e2e58f4e953b172c8174a9b8b96412212ec5cb04b9098e2e5826284bf172c12f47e18b961f8254bc5bf20a92a562958e5e8dbf13fc92945938b7e164a2f2c5e50dbd1e662e587989527172c7014a918c064712547c5c51d912a3630291c0951716f481d4a898baa3f0a543c02121a92a16869847d1d8d24f61be80090cea0144002800d12792a0e03e8e8c950302bc04183f300c642824ebc47913ad29d632f8def044e40a427282bc80b30cec1e78e631c9601641c94175846a0c4c0d4817514ea082253ed2391df640d253dc2ed211929e604180af202129de23f8cf084c3172c1304a75862217b408e829094e7387473b4a3f845628fa536c54508b60f041b583f508fe0e7a534c1bb04c928fe2f98f948e1301bc20740638d061c24031800d068528be18c8326945b0c648734a1b8be602ac2094a1986823efa508c2871f1a0a2a46bc5bb0b86235a507c01d00362d82504c50f0bb2106484341378a761d5438b83a9026d09ce3a586dd0bb60a5c32d827309823e1a503c3670a760e7a501c515033608340e049d985aa0674113814d0b8a146c3d187a10f361b2436b8dff0382454493e82510586065405c833c8d6f089414b88d0829f053c35b912a926f007c7cc40a1816a02820ebc3af075224da0e8c53303a2075c0a0816093af02ec1f7841f1db21e024e9c26d216925062e5825f205e1e562da8794927b00841be8f2a92732f846a481e91a39079e28981e503ce1aec912876e926b1444485c2fb1edd23ae1238cc691ab143c71a48d18b8a3e22465c14d1a2d19ee33d8d69049230d22bec5250a9a15f2373c51b0dcd22861bf8d4c90db089c7e7467b848619ea433c2d705fe067c8e347a985b21ea2415c39d1fa920a629c856087d700941f548278a7214442c2424b852e0894125482588b63ac23f8c52309511fbe2448ecc8fc710642ec85fc8f7716d41f147218b3a169c1f1471b8c221952146c03700da0a3458846e7891239443618f048d8f3afc16a8eea8d7f17cc2e5822b1b991ad606f823b22d919ee1238c3a88d311a47fd466787ce4322282c50309ea0e4a24ac1b503ba086a21cc31906850ed61da804282371244249811a827319cc345925d00a1020603d813880c301841ad8080881f021486243b58d161aac09a4391a35e026a19ec0850cd50b8e1f8841e82e7171491940a7876a3ae420f408182e601841ac8080812f0fc470f40939dae26c2040c0970102426c4be85b11ed20ac2040c093012e0cf484d80610a06124427a84970cf62a8c1c88f4524be0d440af80a703ba103c0118439092a020435a8a90810316cc2cf826109ea018433d925f1c8e02042818f450722025c19e912501d61894875908505c5125654b80eb157510e676390c0881f16cc2cf82610b620f7c5478a8b14fa29cc53c85f7048e235a19ec07d217d029e24b84910a06018433d8f450b62167c1ef815f0b66098427a925f1c8e02041a88391012e2a8c7298a7b014e44940758625152e0b8c19e8a8f164a2bbc38d86c685c729cc54f8a9b15420e6435f40a7892e12440af8e5315be0b8c20780a6867b125c248815f1ca62b7c19e807d0cd5103e53d8aa30b62167c1ef909b221a0cf62498b3f161a4a3c2fb8a3e85c7007400f8a948127025c03085030922125c1a8867b1e8a057c04990bd014e167c2d883df213612442498215935e28bc2628a2c814f2d445878ac5167a2d0c5528aef212a00a403e801d03221ed2049c06109ea19ec92f8e470b66125c24885031e8a057c93385b1012644940758a9705c5025e0308097042a029a171c59f09ea1894248849305c622e445b88b111663b5c92d42e38b66124424b859f02be097210ac21524cd060601e804501ed) (ReplayFast.packedGroup 6 0x65c0ad82bf17fe0b7e2e5835907c50afe7b385b50b960f8c089835908ee31420adc0bd0faa1f4c524400f801e056c66e807b186a02dc11f81e082b7056c179800f047e156415f80b901361a2c355865507c233fa15fc15b05e6156432a8c6084d31b947f9426580e243020adc00f047e056c66e8c35045f01ec0fec0b703c343b404d415b9ece003c132815b016606542da85cb047e0f8c0fe835903c2007473d910f04de1a3c6678d2f150634c20f0cc1318a6120c0ca8c21182609bc745415b801e03cc00780f9047e0654007855904ca078405c809b0d221ba4153868f1cf600747b385b50b5212742e5803f07c607f413481131282044406b828d02b61914117428d8caa194c88b83e484d331c464f8a8306b232820f0cf6704563004610820b0222043c62081e117d509960078f67045616a412d8e211c0212dc0fec0f903fa03ca117c1511256247c223891683fb16d42e5803f07c60c6c894400f847e003c61a816701da03a45cb8cb300ee021401c80990d1e19dc87a90d706fe35d41ac8d7a82cf3d9c2da8260801f08fc0b3800f04ce08ac7b380e90166065473d82a118121b840448695158d003e0b3849d001e193417980ed01d208fc11781fd221e1a44374868f0cee0be417782d30166065473d82a704d20b7c3fe882f0a2216ec15f826505190b7e11f819502ce003c32682f301da03a411781fd04260faa146c0ed05e6156432a8bac83fb02cc0ca8b671812022403b801b004a0a3410681b9183a40fc0fe8bb7081619a4340428d80ee04343388c5c845f1564117910f0d221ba434786770d121a8405981951cf609b45ce828d0372343c16f8e008c9b003c7b3825b1c4216a470084b70b6a0d547b442df9cf60a9c90d864c84c3172c1ef422f988230240448ade82cf0654007823f02ce099c11582611ece04fc17780ed02be39ec117428d973a099465c422f98022d9c083810318ba2edc19c924507ba0d7c6294167801e08bc0b382f30ab219540828ca882cf0a3405c823f01361a3c00e819504b6059c81f81fd178a008c0388e8c851b0414600422f832a003c14680b9047e026c34886f50dd21a2435085591cf60a9c16f82f301da03a432686551d5e380413085a9045e190c2aa81848c9b05443268bad198a00e404280c885bf08fc2ac825b02ce380464882df1d5e19549258611a11a07ea16fc55902a20b7c308864d19510a3610585cb180231040818bb703ca059c17780ed16ce0a340dc8c1d207e07ec84583390945059e54e825b015a380436a903e801f059c0078d23186a443c3448ec5047e31f46b880ff021232cc8958be4801f059c007910f0d221ba404180b30416062c24e823f202a0a9c136826f1a5a325c69c8167221e1a4437a823f0ab234d46938cad041a0b8638d82e09a6b0bcc32a4cad8c7a34d40b38f670c7a08fc2ac831501fe1b0432a884f08d2459484684511339325e1338151120a043449086c108b234d2007cc2102ce082c0c5823f001e310413780b3047e0a843708695158e022407f8c08801f09bc059800f054131f61388fac801f1b8435e81e12536003c56f416782ce30d46008c7d02ce30042ac81051d92194c6304c7d9842082c0818bb703c62fac0828c4097d70be413581ff1081059e11f81671916348c75c81e102062f9403880fb196602148608bd59fda02620b3ce9f047e02e404d86891d8a059c5ea8c7d192e03fc0848c6722562f125eac1051a5a040c07d8beb225632e20b3c26b18fa040c07d8bd502ce32b274fc20b031608fc74f8e7b1d7335c40828c8a9d3f082c0c5823f05f239ec6458d2303c23a7c75c8ec98bda08ac1444eb99082040c0ff4e9f8ab2172c7e686511b0939ee05c9013013539de60983eb18e1396e72d86749ccf00847954e5f8c1618243274d1d88a6116c4d3437d80720c641be4d1b8c7a193a343c39922021a1c21c41c9839201720c5c18b1a36065c0c48d229a37062c68d818d1a79062e0c58199032a347213fc27f0159396e0cc866885bb46c415a86910dea0b72729cf770031276e4e383af0756276a540c3971501393e1d787fe9c933d840274cc7817219aa603cc9d19122ffc64d8b7318ca02e41c090ce976b0e74663414f983e30a460d8b65176a301c0dc814e974739241bf837b174539266d48381174d36ce5f183991aad2fbe6d9839b072e2fba723c641021a190a71ad1271d760c4c0838a1089c715042714e1d8bd21db22c6c2d9033a147c2c682bc8eb724ac3ad89029c13172c24985f1208d1ea60ce87a89c0737b43ea89d89ad30dac29d8abe84af172c12b4d498886441a68bc51f2431331e0368a80970b05040ae4b478b4616d41ed4b4187324404343834488430fc40418420967f18047b84b3b88a636fa59ccbcd199a078c66a4b37994e09b46c149499c4e24ce27c90f28feb089c3fa493192622d9403b8c28926301e403f8b6290df14f429d853710dd22160cf902290d722141d4886a8eaf23443ab8de8925f075c499894883af075c49883ab125d294e6588cbf0aba3312077c10f01dd284e010801f00362e12506ca0d0aea284c5294b358a420db23fac2250fe92cce2368ffe966313e4597c0d721e520de26084c71fea20da596c5b707b60c8c030475f89863afa1f4c5d90ebe1d2c7c784af07d217e206fc23b01be0b2a12ec5bd0e06))) (q (q (ReplayFast.packedGroup 6 0x111c4cd42dd84560aba150d181064109a657d87fe845f083442b41c5986e32345cc822f17cd06ee0598c028313114c4b9416d875e0ea44b5400f80a6003a04bc55910ba21ac430408180e22f32029c36306ba0f7201cc32d0ab208345848afa801f082c11f800f07c2014c04b8a53007202042ae8c55174e021403b80990d1e19dc15090a904b23452040c23f175a318403b808501321a3c33b90a914d206e468c82591b3500e61f080530416025c5298081047e03b401c855d032e31546c9801d010a0264347816d194602bc0c483551b62059c038821305ba2fc40848d9c831300e42ae809707c231540b68ca3004a007404080ed032e014c1058a53001e08fc7b483dd1b7616d43da826300e2083c1098bf106a206046d88e6308420ce40aa82af0fce133441b416d8072157404b83e100a6082c529808101da364c007816d020a0d541308f7b1b3a36c42d38e9b056a3c4c25e81c482db40b47b483cf0792041c0568ebb141a36fa0afc5cb04d2098a01cc039047e0f8404b8c6100a6082c529808501321a3c380815f06aa0d6c6da8a2d1b59057e1f080971b8100e611f83e1012e3184029820b14a6021404c86930e6a0f741a880391b82371c6da8ca908fe02ec1714039801e02040768f690b6a025c1e483cf07ba08fc1f08c6100a6082c529808501321a2435e80ad0daa0ce413381031e2600e47e58bf70312078c09d816c82b7466c925908d00ba004c0af4097812e014c2ac8d3501ed025e04085cb0ab203b432a919b2496423402e801304d23f2a029c08107c203a4073809700a615740cb8c55174e01dc07d83eb1945014e11f8bad18c201dc6e08d9b06fe06ec02986750d1a2ab407d8ca8812f020407380e907c2156407d80970aba056c32a86532336492c2ad908d032e1574170880b099a130c1f5882110722dcc1c0916906a2326a170c1970aba0fac170455b80e201dc07e8b5e85c32dcc0dd8c8e82b7025c2ae85590102039c07483e118722d940dd86550ca6466c925908d10161334261882110720e048b483511889025e2ac808101f6039c07483e1012e056c32a919b24960b8403f83eb04220cb6727880885c332445ba837f03761ffa0adc09701ce03a42e58ba51b2203ec03b81bb1942443c724868f006a19dc02983811b4e0f7c19683eb079e07840c48d30812f039c074820b047e24c45b38c3b18a606ec1bf80530cf21bd4170408187c2056c7038097047e02042ad855d18aa1e9c1aa8db08ab7120c6e040819c0e156c2ae808118a9156e703808118c109fe5ff8c45004a02c42ad415b84fe056a326c60b204218dc047427f84fe156432646e998a636f44a18ca08dcb24dc624427f807e156432a919b2496017204bc09701f20bcc1ee83e1047e156432a827f1c0d025e1f0820b047e025c3728e0714a601ec374807b0aba40ac62a46e9a056318213fc3510dd2157413f46e980f6318439f82a68dcb025c0adc5591a6a03ca04bc3e1047e03ac01f8f6907ba0f341e781e106a2025c2ae815b1c0e09fe62a87a71b61056e04b855d1ed20f247fc83dd06a212f41e783e1001e08fc2ac827f0e361b940ad87a718de33343748cee8f4f00740cb807b016e4a520adcae71b5d025e1f0823f012e31843d38e06812f0f843708f6907923fe41ee8351079e003c11f855904fe056c04b87a781021cfe24184811b71025e6298483012d09fe13f811305191b9604086e48e37307c6278bff18921ba61f884ad13211b966378ced19de020c1f890ca812f300462c8c21189606241f887cd012d1b8603d807f19e51b5614180ac8d2301ec6008c1d188e312c058818f150d19c62408c5a8cc747540354097804a025a2fbc80b041a21422adc0211d1d0e460dd8186845f00dc72441e1a252006409f826282b7382c73b403982920154731400f82b6003c2ae8559007217dc6be416780523a3201cc15b047e08bc0f08c3702ce03b40748b99196a01dc042803901321a3c33b90d706b235da16fc809041a213a117c15b03c230dc11f822f19bd078615f81e0810302dc04d8e1701010a9e05b8390854315741058ba71b2629a4529415b87c2056c2ad80b9047e026c34886e90d1e19dc00781970aba156415082a70caa2e9c03b8b11000a1f543ef844900a10a9e11f924b05e60f948468f6704b613cc15385a923990a862e580ed05410a9e39f82a682b7056c00783e105bd193669a80f885bf0b7c70245f79a6a059a2fac08d0159156e007855d0ab2059c17983e10caa31521f0c35f06370d641ee42df82ce0afe179917e85433d9c134c5b507bd07867b385b505bd056e11f807b017a0784134800f032e01ec0ad82ef05e60b4c2ad812f093a08fc078804d017a04c42ac86ad0d5e1b9415385f70bea195462d82bf06aa24dc6264269847e01ec05e81e102b6030c11f800f032e01ec24e82ef05e60b4c05e855b06361f143ef87b9033a09a415082a7045217d4331431b82b603ac007807b05e602f418d8130857f0f8433487c50fbe0afc3dc43e18f861f743db82bf8c2e06743d3415b80f604bc0078197057e0fac0ad80f2863702f40cb85590d5e19545888b6882b7157418d8f670b6a01ec0cb82df02b611dc08c8c5086373d9c03d8197004a08ac2da80bd05be30fc13687c11d1d0afe09780f3017a01ec11f81e1001e15747b385b500f6) (ReplayFast.packedGroup 6 0x156441786552496172431c863d06b6478c01e8fc70a6208841af83e31cc60f241bc800f071614240358201210605dc254831d06c61c0441584cf19d231bc53c8cec9457133484f482f8ab220bc51580eb229e1952515d1e306b628aa348c69124aa1aac345910f0086319a533cd4f1aaa30bc8678cae841f084c10787e694bb010c8878c64949b0d8c1af8a2d81021c02515c721141f00f4331482f905e15649028fc69043420c2778e1a8e0320ac25a88210e0120be2ac86552496478c0758f088dcb1b9460d456780f601f42b3882f190524de03d807d1ab51b5603d86d4899f01fc267482b90563042308c6110103020436a4611926e18424e9d10f01061a24862869500fa1e046a983f31ab11cfe05b873e926f24dc63783eb182124de2ae8e76810301fc0404931801224c449b486b832e063c0ca886b1a0d250e5d0855d173d24f625a8559127a02cc24d83bd19b524f60128937804219a433a838121ae003479542e185c226c20afcb7b19a631ac0af8cd4926319d480340a7874a029c1f5893116dd0646435819092630fac49e8c808f6b1ed43df492f915e0ebc452486ba112062a0c8c19103323402415cc0d0aba304a410ce770aba20aa3eac0b121da443a3dac07d0f6a31fa3dfcc230aba30d224dccd10aba337219ec55d0332305c1f58c74851f064405e807d0aba0a3c5fd8c630906091c3df833c851f064405e83eb051e159c87f4329803e126c194470981b60062380c3eb18dd1996018807d032206646888b870906436a0edc07d03b50a5614a8a0f175e2fe45b08c0f0faa304a14ac07300fa2eba09cc139052a1994645819318ed1996887868b0d56076a14ac19103320a547f18c78827300741f58139048e2f045b891090046293209cc3eb003a2db45de837f004604e433246bd874a20dc35e910f0d1e19dc380893116fa44245e54701979e44245c046bd874a20dc4108bba8d73156449783b1198a369415a8d9a8cf313ec0d481a11f0118466068ccb19ae063441544cf876601f418d8cd687c333d40fe8c548763156435c831b8d7a26ba15fc07d0e11079e05c80b7015e31b20b3cc291ab634ec4988c8282bf02cc49e415589a6133c2648a66814f30a46178b631846029c612415390ba33546698cd1181a12d45bd80b91279029e05e81991279003e00782ef0b96029c0aa8b16814f0bbc0af4079a49645fa036ce6307bd003e053831b02a601b4007823f0e02029c03c8c311aba358423f80bb01361a4c39a810b0206107c0adcd6307de321a03cc0a71ff2054c03685590212042c03c40a78e02054c036800f0b9615641aa83df0b4e042c0848103084201e669a828c80db0f842ac81530442056c029800f047e0afc07b807901f6059c03683dd06a2029a036c00f00da03ec029823f145a1a2434786931d8a19dc39a83b1220e03fc49b90ef08162c0457e81e71a8d0ec65ef8bdd17c22efc05d847f07d6134c211416796c62e4c5c78b91076228b423f80bb09a63b5203cc15302b60afc07b80fb001e15640a9822100a6056c15f80f70c22172c11f810101fe0d5433c8167145621aa036c06d00f22f720b3c94302ce1a245df8bd917b61a544e94a2b855e19541f284f70c41059e4a1893702ce356c0cc8d3a90d721ac33a868d221e321a498c19907d518462ac8b93172a03ec1d8818d03262e245c186110ca90afe0a980e905e61564110815b001e08fc498902d1ed20f741e783c906a228ac15f8107015a3bb45068d351ac50afe007823f014e28b43478677057e21aa053cc2b185211fc0534a2da21e026c05d8c849263014c2ac8d3501d2003c11f8a53186202145ea893094572de45ae8b63171e2e34042803b17aa28aa33ccc2906fe19e20b3c68f003601b449b81669287443c04d80b918fd24de344868f1d8a19dc87783a9220d0ec61d88b6282cf320c057816690d72f8c8848d5c87632d745c78b6f00e60faa1d6c3b307620eb44ea415b87c2054c076886b02b6057a435c55902a608840738053001e08fc32a8a531862021404c86891d8a24c41ee8d5d17c60d44435493186aa35745f1886ba202355a42ec85d00ea01f45c7485d96f601e466a4839854e20aa41bc83710ba20e237ac6f50439217603c807316b520e65bf806d179920de03a807d00de2d7a417cfe31a7609b46a3416782ce354a415c3eb18d52086011801d16d631c463691090172396a3ead109004a02cc72d47d398522d8c6068bb1185a0dfc878473f817a02c45fe46f5862a04aa0a9c153001e08fc2ac82210e7e0d7c6ae8cd9186202dc04d84830de91ee603e87b5890643a239fcd350e7d1e9e24184771ab11cfe32a919b1e111c6e6028c291762119c616470980de2fc236acfb717922f7235ec4c714b91ae64ed84cd1469159e6148483181909665ac90f71785029e6148b6306fe029a0a9cf6907920f3c029800f047e1af42b3870119b235846188d65016e120404d89af0d1e3c4426686b904b20abc681826702a6347c36a8fad190d1c062ac82208deb1a3480446bd8ab234d42b340a7985630a44988bfb1762029c6134679985a2d8c5d8882b184d159e1ee83351e1115961a88d5689bf159c26f85648ab7120c6ae44c3960a4a2a210cd571862321c86e8d62865b33646ae848317c63364618870919610c8617082e3889211144aa42e192ae)) (q (ReplayFast.packedGroup 6 0x167978079000a001c1b186390c6a18f40858101011e003c2ac865506be08841ad81e702ca06448a783e51bf6422c107828f03060c741354191801e05942e4819105a603b4176838d067a0a2c78c81ff030612960b3826b84d612921d8c26b11fa23dc47a871511e10eb676b8610851b144425a8f6f0f4a248448e891f0cc21144243427f89f246ea123c975132e270c38a89a48487229c1d588ae836f144428789ba829f156410e8185125e025c29e866500721b3413f4007800a156432a924b011e003c1b1835f04420d6c79781e702ca001c0a7831d116e091c0db8d90829f156432a914f001e17240c883b1075a053c49741b79a2635ec0db8d5a841f0ec449780391a02350c1218d3c829f19ec60e83eb18f1001e797828d001e0d6c2e481e70322492c0b2835505a603b407482ed071a1c848ea818303fe301c0b384a504d60424003814f041e0faa252c89d1136224c447889511aa20ea0b3c04902cd07fe4978559030a0ec4437809702a6199436681fe851b0c44189828e848f156447284cd11c507fe6808c2f195e27cc69e418593b626ba047c363011d054e10687f7101a12c43fe408f8ab2001408381050caa17241378153011e19240b0c5a71ea9023e2e4860b0c66023c21280ac82a715640028107020a1954925822101f6172480181030c4e003c13385ed0622373c05584f7051a0d7c0b084a501da1b7c0a980490309001e6a68d5317ba35640038b8e82a70ec40ff892f00721c6c1238d00800b001400782b0800f0e748964005801e00140a9840502c20d8c003449b816e126a0ffc3b1012e35c469e81e517c906166898c531af6356c65e818f13e50516222844913dd00260ff83b1012e00e449c4007801e00140a981130c6a18e4202835b1832129c305855906aa19548b4835f0b92492c254826f01e203cc0c8808f0c3604740568aed04ce0de40a286d5000e061402486911979001e0038009093702f43df4007816e001c1d587c71d1d05164158145093612b42ae8cc913e632aa256ccd70dc219a2142c0b7017a30ca0b0c36306b620840b0801520420a120b0d0fb0b9a0582142c015028602b42f6828884b33bf44ba415384b2054a032c027105633cc59c8cdb19da2f3435e8081199a007405c84ad00c906160248c5282a700140a9835b0ab20a141e4818507c50a16137864d030b172432a415386b6156480181530dca13720a3c285028e0612348d2551c2e010a18ec691063a30e41238d0a82cf35ec689824718a5054e1ad87210c92155427f84f3067a09bc2539003000a182c2ac86550b92492c1f1808f04420f24056835f05122b2c1c5801300ba059c0a980490dd1072e07881cb01e5001e05b90c5000e4432374c03919e51b8660688eb19a11af66788bcd073a33b2348c31d048a090c60d466986360eac46784cd11a5199651a89a88c2325841d789b08bef21c443e888d0e2a220a2b3c567012d12d62e1920e863b341461982491acd009e014802700462f4a13fc8a111dd00160028259801e156412c86552496059212cc35b0ab20d8c742865483cf0d8c7424145809233ca08ac44311dd001600782b1000902ce12c8144814f079c5fc80b3181d00161b1835f096a156432a835b0b920012024ca2b15ee26e2002c27f00920e3408a8259001e03c408b80a710d60c7412c8a13000a04c225ac55909531954925822080930124254800f05560c448fc44a9801e012418982aa8323156426e81908317060c0c542958d7a0a520c8c86b02aa064469e431d89520c720c8c86b032112a605880bd18fe157464543cd92862e2a002c6ab0d5a19cc0028668858f0e04498425980f621720a2c85d00fe01dc5bf4005804a008c002825880930d7c3dd80490ab2400c26e827f22fe492c110835b071a051408a41678ab2137409c4145a496156480184dd0e4219242aa8139828a0b7c2fb8a2b02bd045608a81390aba33a45bf8c6f00ee24f20afc48308ee36f2024c27f22fe057c1b1804882bf0bb407c4145871a22843d38956827312d442e815f19a1045666b8ceb170231c4370893c809345fc92585c90c6e18ec3dd827f0c16003c2ac80f915aa03c4169861b01861bd41ad83e3079a0f241e5811523aa0c4c1af838d106e0124380919522d205141638365014e0b7c92885f709521224287853d041a1ff43f587f51109029e39f8167014e19943da40498c160e34526873f106e0d3c024850b028a04e434880390dd104e60c586110e7e20dc3e987a71072274c18d813919411bd608a86f4905f21144b088ef122e242c45245678ace0ea44788975114e24d448c47bba2fe0d8c71d46e586c6129a348c07b02621abc0cb855d0dca1aac34586ad003a443c86c8c9c8acf21144b088ef122e24d445244cf85be4944254820d08861ffa254c4431089002609886ad1d1e00240118bb284df167c56a426b84d635b464a826f1a5509ae2548c8904d631ea254c26d04e2348219ec5a30f750c7605880bd19110a3e2f68a1084ff156432a924b04fe03ac8a78f0884ff003c158835f0ab220bc32a924b06b617248f18fc707c60f24110803d1cc6133c39f853106f218e431e800f071614240358201210605dc254831d06c6159c3488155051e1574098827f0d561a2c52e428f82ce1ed4147833c8d231cfc3488a668acf159c18d8936899f) (ReplayFast.packedGroup 6 0x1564022812d059f11bc32941c58ab2195402281d506be043408292030de617ac8ea835506b60bd41c684cf0389075602280f082db0d6c742414f82da057c5244129824610140944045884a03ac1af804506b60e345d189508273352c643826d1a7d019664386c1186101160328045022e1bcc2f5866280cb03a403285590caa194c18a835f0222046407582f506c60d548b4835b145a3a1409c412b86b613f2032c0650806102409540658ab20194068c6190ca90196200835f0ab2034407580d51a6a194c305846f23aa4744801812b0c920edc1ff84f31fee2b4c1b1835b0946051c0ea818b079a053c013808100ca05b474742a58ab2001432942958a6a09fc1c942859a3a0a12147c6a924a90a16416897684af00ec57f41dba28a016c0fc41d780fa4312053c0a714a619ec2ae82570086048434581d70d56076a12bc0810c39091e6df8dc91ac5075e62a8d9d1afa0b3c65141c5871a1af427b41bd8e9e127a0c2c5cd1e6505b624d8284824b117c4cd40f9885a032a048ce4d21e500fe00e82a48073409c2b140078c3600e43238039000e186c01f8091024a044407c8559254a03ca092d0e11cb217d490f40f986be001c01f861b0072024421383630aba19ec1ad87210c8a283c088808101f1024600380390c363aec08286450b3a02442134007800e109a059c07300fe2f8a003c61b000e37ac01c8ffb007e191c2ac835500b608741b88420800f109c30d80390c8e00fc85185590c3600e400380b31d76049401f800f05563c1c0759247061a191c1af821f02d9001e01f80390c36001c32390a2800f186c01c8f4706be0d5401f812f1d76191c20b8559043e03b40c182af01ce39a40078af521be04b417c800682db02042b383e118aa35f41228d92800f001c2b3842118aa328c69986691af9049e03a8050807f0d7c01f835b071903e63488a52807f109c01f812701f102ce75d86470c8a167405941278c3600e409380ff0c8a05862ce8160824f00fc07b40b3816617d48fc40b38122049a01fc00f0072186c1ad87210c8213fc71f8ebb030a17d4279816d0ab23aac06983bd0c3600e41aa8647082e156410f806b23f202cc01f418581e205b601c861b06b61c8432280ff0c3600e41ad8417001e3aec3238f470e42437c322864105f20c342798eab025e0b4c0034155816e02c4601408f974635f462a8db11b5202e4808403f861a0bdc0da82d31d7615641de82f91e8e001c366816d17de120c4ea40078ace001a01cc363037a186c08c835f084e190c213861b037a0464757835f08da00e401f80eb1e0e39a4068800f011e0ac402483de811f0c1c0ab831c807306f408b8039037a044c30d811902020d7c757842706c61b7c72a91ed001e0aa441b808f063605541f584830529023e6d28ca918c20b3c6c24039884e003c2ac835f037a044c30d8417023211b408b8eaf06c600e492582b104423ca4147826b030600241d84039837a04042ac835f022e20dc30d81191d5e11b4213800f03ae044c20b82b1051e023c0da822105ee09ac01c408f8ab207143668185048e0a5c047420f8892110c441407980f2221a01cc03903060ec20eac50109e6075412b823c812f083c4b04039812e0eb401c8d4083af03540de409783ae17dc04b46cd97e22e9c01b86cc84d73abc3c2826a8dd3261c370c44512f51b5605780b9191906f60de842686e315641b8432d8ab20dc419641bd837a186c6f5800f0dc2043418686d501e51b860de835f0c36190e1ad91870e42190a05ec0b1017a323236ac0f100b60bda040c6d5010106f60de84268d731a8c06543df9b82366c6308d85048a091a190c80905b622ba0dec3df01e60d6c79783630ab20d7c00783df0c3639a4158846d020e042c0868fa5051e06f411084ef0d7201246e041bd9f4a09ac1908bf1197e364c6ce8d5d056a06f2147c785051d1876529867b0d2215762ae8c3087bf109c2ac861b07be18740e582208c3b1ba42aa821e87bf109c37085c907be1b842e4861b0c3a13cc32186e90a6625241af91270242133c19646e986b61c8472346e18dc21b962ce83df8b4e0f7a2aecc610aba3152370c61b224e1b8407890a30ab20ef4236861b06c6294c33d83210daa1a4462a46e18ab2186c1de9127001e391c08680ed09e614042a8836306b60ac471a8e9d067a2e8c4fc82d1105d1a761b1869c87d7328c1f58c548d9b328c62a8e49174d0c8619086108d7b05b44a783ab12ad19ee7038cd88cd3020c568437185be3c3c2229250812302b404883de80970dc4025466589ea140c1c5464d8592037c72946358bb2175c4c8463392a225f42248986879b008400d83cc8c37001421344fd86be0e3212bc4f30a0213f412b81d48bef0bec04744f79ab230a45ee8b8f1aa62ed4641431d9cc60c720ecc5bf0efa0762053c73f014d119e6558cf3179e119c67d44b1833e35a211ac23514e512b60ce9022894f129c40844a98a1e16f48348fd0894f1fdc0a887fc845f08bc4084005801e0ac4002431d8b9a47bc00c43078b9a402a146c2db0ffd09ae2aa8f18848f091c46483af11bd091e0ff83af088e236a107c443134907fe46488bf088a23020c8c3071f4d023e47783af11f1001e00388a7116622ac38a88ac800f001c1468246800f17dc25a87a50cc2001c03cc87f088e2182003c869090d))))) (q (q (q (ReplayFast.packedGroup 6 0x89c0ec46d18b86144429c86d080b314d402c42418e9616fc28784cd04821fba368c4630b0909ce11282728a5b14b436844ed89da10d236fca450d6a0c2473c81af1c991b4619d85cd22e11b362668ebe8b63365c64983ef1b3104de289813689db181c27645a58b4a16c2358c4c10296442a34ecef71d6e185a33dc60d07963822334c5c3167d0e2e27c838a8cc7179c1148eca8b03153c10c858085bf0b7c4d6425585fe09543c14649941a3662323c92113660bfc42744f989f213fc2bd45b38d7a25c41d3895c886f10dc21f4049809226dc8cc89c68b63167c2d985b11659186e30d84490c8b288420c8a428c37186c4ef4643932e247416b88aa809706b4025464188fe3672317c22b04bd17de2fb86508c3b021488891b08c3710644f445dd8bba266422b89768c33459412f46158f5e1d2c3d88ee1099a1f842da90628b1b13343f044a18a2e17042504563833243620e8d08d05e207421edc68d01290cde2d383da82df05bc8794203866e0ef20bbc177040503d646384c51189026e07a809a8a33167c2d885b30b561694596897c81eb03d42cf84f50c4a14642d885b30b56169459686e88a3349dc07ac0f5013725f404d914f248e3c220cbc4890c0e089c8c48de881eb1d4c04d80f5032d13f63038b28832f065c48f891b229e085e2218916832f423414d85190a62189431185f70b72172c4c489790ab211642c6856303ba11c467b84fd0af215cc6af8dc300f6065c10b86d10d62495462b456388b2177c4bd83c112fe122430388a91092089c7918af28a332544252c44312f503d607a892d094a40b44c444a58a32205445d82d513120f948a7852509491466923898881eb48c407a442b8b1a25e207ac0f50b96188207ac0f5085617dc27c80d721e6246a215c52507ca246a07ac42b01ea17dc2528b3111520b5440144a5877a129207ac52507ca200c07a82d5115103d629286230c1212942b180d701e910ae846922d248e0bc429985f7085625e448d85a10a3239144b245198f62254430a915901ae10fc1b2897f0a32212230ac98502a223ca2fbc6530c45163620c89848aff37bc32f858c8ad3035c5a790df0c6513f62bf84fc8137026c06b80f28ac715a42b144a5894a12042418d8c8bbb116c22c89668adb493c67c847f19e913f62b68a7719ed13de27e84f68aff11cc23b847519dd15b624084831b6d159e22389568ac715b4576455d81aa03d204dc7530135142e45682db100d13de67e84811b891296671847f19c1026e04d84f7094913f6239847719f112964cb89d11636193c4e68419094913de04d8445134e193c22289a31316106422c84a588e2371204dc64f094a13dc6cb864f19ce02fc11f81350d561a2c04d8c3c89ef0b8449089b105b23d2c40444cf9362248416b88ae894b26bc3278a0d08e22d4c6cc89b10c2a26344cd83c10b76263449088af0bb22cfa1dbc3b71295128e47c81511241126e4e388ff052e22d2233c94d02a22452225d28b123e23dc0b489a2876f0edc532442180c20e041bd8a6e880b28a422189e8850f02ac187828688071ec47708401943e37a21ffd0431be23e7a171c65523e5025e1718096841f083c42f844510c90ff6293925f0f290fae1b1835f0afd0f8652c894714b50f7e1b1835f0b050f364788297114d0ede0b48912876317cc70843ad9d524482196c30904390c7617f884686370c3479042cfa086201a152cea112b50a8e30185dd1e463a8212acdf115e508862a28521033a410c7c88ea90b1e3c52004c5590012095417a822084ab109412a921303f109b61368c3684ab04ac004855900b60882123c24719ea11dc6df424788ea120c67e41f783da07dc285423d88fa04ca0f5d27f24ee07e20f3c06f0265076e03e8a8483ab14e431740a7816e029a0e2c605239d028e05880a283231454574418b8a223ff20b6c5ed0321059e2368aa082bf144c225414f8a7a07aa096cde3054503462de8ef0814f01d48d940818a6a1dd2032c5092291002621280650012020407e920301da0ac41af835b05e60342032c0a700120f9c1b182b106be08fc2e582550d3a0abc33d80ab00ca053c03d812c814f00242ac80a70ca902062128080829f0f9c20283fd028f2a9c3608ab4825b19ec2ae824708ee0a9a040c009010203b4158835f06b60bcc90980d1871a07e2040c0090ab20d7c068808101d6484c0ed812905620abc179830f065903461af800901e20d6c1c680d703f2029e17982b08103194c8e882ae808b21d443b844510e500262128008804f26cc4b584611335002600480ed004e01141af83630cf6294c9018081048e11dc2168a228103101405340278ab2195415280d100121bcc2f58a0f0de617ac06891d50c4e011400480ed06be478c8e8840706c645a41ad81e70316060c013804908ce02040af87e4810302040a7846681a315641674009884a0022054c46f1cfd023e2f591dc80130d7c004804506b60d8c529855d06aa02141c686bd011d00260ea83630ab20344022835f0012042c08481030de617ac8ea90030c9201ac2798ff700260d6c251865506c63d3417982f502c628440bf86bd094900260ea855906be397c0688045240607140968107015610241ff80a91e1616dc32991d5200619240a38ff703f2400c1b18f4d05e60bd40b68009047a059c454412d838a) (q (ReplayFast.packedGroup 6 0x15142ea8eb10f621ebc3d6874b0cbe1a743d4883514c206742458a911e7a27d23d4ceb10f5a197c3d7874b0baa37743d28f3d103516ce1e485ef0566024c2a285d50c9e0bdc7588b270f621eb43aa865f0d3a17342dc84210f5239541de85b31b251ea62608f391be615143d4881f0b091ea64fa8a630a26467234ec6070d3a294441a8a5f06d60674244904e8e4311bc4d946158a82122c1b586070a3e0674256842f20a516e626a8ee52106442a2c4c3c90309119e23783e7056608fc2c4861508cd16260b488f908de0f9c05585190c9e2ad411f85b8876f11bc1f382b30b7616fc2c48a33076e237c30ac0ab0a32193c0a345b98d822a9a2c4c5bd0b7e16242dc846f089e0acc304897d0792185446688e111ba21942a28ab124961fcc29688c10e27495c75846158c121464286c2b309451366037807d07410e8e28689530bbe189c4af89510b92492c3ff89570c42116420c82d305e60bb445289170b7e0ffc113825505f2211430a895d0a9e0e8c4ad84d91fe90e8e29f82a31d420f043d8895501ae253c87983650a120e8a30ac6270ab242e43298f2912b10f0e11382d50bbe13340a686c70b262a5c0b984a9032a084c1e1450d92be254c2ef88ef0c4e054448b878d12aa117c4a8862712be054448b82ed0b92492c1f2908d0ffe1434292895912ba1f8430a9153114912ce2a584d52275038e1a0848b0c0e0f041b5877d0966414c389872101c50df62eb837c8ec7122426687628f4b147c30b46eb8bbe1bac22f83c1142d1e5629d8e508eeb02d47ef473f923e0b6440346bf8a3e1e92332cfad18bd193616b88ac8c571cfc48f422185aa08822dbc2ff109916ae2ed8f9a8b4b0f248ec459fa3fa1dba030c06110f915e60308aec83ef01840fb423580c208d228cc061147d14160308ad28a07018435f44f580c237e226ec0611b99011e0308046892f018454f404180c201020f7c06103dd124e03090e2892301847ca443780c22a6a210c0610b6d10162eb87b482b3172c0ac87f087870f0c4f543b1909a0c0447b43ad939a240c0a8892a85930b2432643938be641ca0f0c1e102910df624584c703b10dee7fa892484df1dd4402421588b238aa107c5470c5507e62a383ac83d710dc3ce41978b8a065a0ddc2930375063e05583b082ef154c0bb4163817e3b0a08dc2310f2901e6107807881d3147c3d440778bc629b2030c1eb00c20c8c28184f50b3e01dc08d81630c4a49ec074839304de13741aa835f168629c459e837d1589058e03b835f24ee0184191866504de07e208dc36300ef07ac03083230a0616ac24884f5092e169493b811b06f6108410a8f5724fe3fc493d857902c60e4c26e897d16a22bbc5818a71080a107403b818f058d085608d92770b5616940f580610646140c24884f5092607e47e283790a0a039c7078519042a224c442451980c22d445528ac5167a02ec86744218b56169403083230cca1374210437b8b5616940f580610646140c27a888d08420dec93d839307790dee32a837a8843046c5a885ab0b4a2d0c23f897c86f7046c2d585a5111d046e2d585a503d60184191850309ea0dec93f927b02360e4c210895086f749dc2d585a500c20c8c0fc83610cc907ae030832303d60dec1af866486f70dec13784dd8922124c26e437b84de07ac1b18add06f60d7c5a1437b80c20dec24189e283d7146424985ab0b4a12440f58215212e0eec4464893898a3af451d4885948628c493b8a288a33124c2d585a5092207ac26ec2151126110c26e9277144a131451344dda4ee10120f5c1eb0b56169456e888512f907ae03083230922124c26e81eb077619920f5c5ab0b4a146408d81ea9127124424989e4911f2d5c446c4910926279c2488493146d0b8604b82e08a33425c28c488589022d42441c42701350ae61e58f55057121f62e585a90456407238ac715127d21de92692068e3b0d1438e83b890eb365c23f8d928c8319046d047098012001a326c7090c9921ce1e489e108230d5420848718baa41442fe41bb8daa06ea42fc85f114921be4e688b9052e240a1e6c3cd10c11a1e6ae8d5717c635443438cb090d713ec774432983260ca21e6d28b08b60f32430c9af10c222ba434c5d50bc22402209c3c9082521762f98a10905f365442e882e845f08bc4e34395923225cc0a888f0850b0cc41ca4027850a009a432c9af11c222640b488a290c30a5c47c46bd92520a5c47645b38b661af44d6485f92be0a5c47743cd879a25ca42ec47b08f2338241dc42719f120e60a6851b038519262388648906f0c5c6d146df81ca1b7a417cd8f090a33923bfd15d1ba91d9624587650f0d0eb617f83ad0efd20b61d389fc90573a84722896e863f0d5418f47a78f4e2742410c5bf16551fd692889a08fcb05344de41bd8a1e06f23f0c95d2472257a3e9c8a9130a0a5c47945438a8621123e3c20d109115d62ba846108be259a3dfc2b10515150e4b1830111dd0db6245854306d91eee45688f7052e268a18fc31f069d1ed629d84c720791e9e42c8301120511062a083a386821c5c3b083a3243a11023d2c51d0ffd1dd6106884a8ea70bf447844a9899a12a2151c48b054518ae0cf82ff0c5505de0d481768e9f16ec2fc473f85fa23da390c1e91f051c6e6f98f3d02ae016238aca4302d22432380c5d523fd1bd613986ee83b3) (ReplayFast.packedGroup 6 0x38bc4ba845b0a8a190c7a887b10e2e447c12789bb04b2193c82c41d7874e073e0bb8960830705dc495417f8a760d9c1d483a082ef05dc56d8449099d05de76f8fc882b704fc45686e9117104fe45c8445099d038e0cf80e282770b4c14d4139937222c414b88fa826b0ca46bb4131a386185a064c6551d0d02c63258e268097015c025409f8b3a0cda005c1311ac2027c66c800b1aba1214064400b816204c46b0800b190e0fc41c740b1826a1a7c39a81311ac2027c66c800b190e02c4240841e826b002c19a8c86826304c404f8cd906be156a098c2850193002c6438c310106027c0eb8cd88017002c618406787da058a005c00b17c604746b1809f19b2019c06481311ac211ec09a4131813e0cc466c40c980ce027c92a8cd880cf1aac0058be3021e32c404f806719b1002e09d8cb1013e336403781db013e336409d8cb10262321c0898d6318620324355868b0d523b1492e800b21a60a12098c09f19b202c403781310d521a5404e8c3101061d2485a823f04ce0aa409c400b827632c404f800a8167099c1898249016504ee04f8cd900de0a9a064c09f19b201bc92a40b381623ee204fc0c9190e056c6b1810d1a96027c68f827101661a0434c90b5186102ce0648c8702b6358c0858101196204346a581cf013e347c09d8d6117c607a486080b3050904ee5f181e9016a0fc42d98d570d361a0c86080b306a6357204fc1cf07ce0324643815b1ac60404658808902162f8c012817f013e005c09d8177027e340c1a7801f1aae0fc41cd8d60813f05fc0ee81cf0192321c0ad8d63020232c4044810b17c604340c18d61016a0fc46ab835306ae0d446ae8d651aa202cc01090c10d021a6489b809f0326099c7118d030cf208120c1c15b1ac60434085817f04d6073c1f3810119622f8c01d80c9190e02241af83551aba355c88084710cfe10a435c417f82b6358c0858be3020232c40c18d61076205fc255835f06b60d5415643b1830635840648c8702b6358c0808cb10112042c5f18025027604fc681801f06aa355c1cdc03b06be0d6c6ae8d5122020c6476e42ad9aae35746a883191681060e0ad8d63020232c40648c87011204346a580b5055a1a6c04f826702fa060c0d78eaf09850ab60e783e70192321c1f88d5706ae359405a815b1ac604046588089021a042c5f183531aba02cc8668d03027e40fc1338ac9013e092634b86a308e210a412b41cf82b6358c0648c87020232c404481cf055a35820e7c15b1ac60404085839a82b70324643815b1ac2073c658835f06aa35746ab835b07e6354487286f90e8e09221cdc35f06b60d5434343358f0230c20e7cc3101fa2f8c0e78d5d0166056c6b080c9190e2a041aa8d56839f073c0adc0c9190e0fbc0ad8cb101120ab605082ad0d2d056e07e8be30192321c618808313ae056c6ae400b80163362156c68b226230c2153c691186109268818d571b660e5c0858d6283b7044419a8c8682b730c41af835906a635846a88d5701760c641ce83ed06863f8438340c9820a040c5f18c311a96056c07d81071962358c042803b03b6351415a80c90d4a1a9c3468683155234fc124839b073a0e3c6ae42499f6a00bc8d8823f0551076e658803b010a03b45ca9245085a357406586a50d1a44c40e7c35f1ac1056e08380ab1ac643842ee898d247e26ca075c3b1134d028e7f391088017358424080bf186203ac5f1806f21d243140518c870016357408981db1ac503ae08b810f1ac6321c1f787748147358406a80a3186203ac6a280d309020a9c11f82491a06073c31184ce8147358424080bf172a01d409986a90d563b14339815b0a6a2e546b080bf090201d409986ab0ce61aa434a8113022e04646438be31a960ab401b8d3f21ae028c6a883f10ac90ab65ca8d61017e120403a81330d561a2c156823f0d3a044c6438aad18611a760ad8d61017e120403a81330d5619cc3548ec50a6b358c29a8be3006e43bc86b839d0aca354229ac6ad0e62043c6438b0f071f0d4c6ab415b9ac202fc240807502661aac3398d5d2212058c5f18117021e056a156cd4b1ac202fc2408b9500ea04cc355868b0d523b14618913f21d2002c643810f17c643441568d1e866b1f54618433180fa0a161af8d5c83ef07dc174869c84070cd41c641f783ee036611d80d91e3907de17480651cda14d430782031bca07dc390420380b60ba40d2907d00ca38e473685350c1e036c14280191c1a07dc1988f17071e168c101428581b2036c10f80190ad60a12390c2e900ca016c0d2907d1c7239b410f856b1e891ba645786e908922292374cf1b1151053e0cd820d029d1a7606a90168bef1ba44be45e3856a2b622d9c08904e2027a286c1e524e514161e485c90a091396186878e89c317dc8a2446785aa21b2071c5e301c5024e23789b3012611bc235897d12d60edc457850d133617241e4844f05663ac43d887ad1bde492c404819d0806410c4d486470b123ca44ab86530a42472c0e289aa876f17247e6409392fa25ac39085d508ce0f241db846b08de113c15980931d621ebc3d68def0cbe193c26785b309c213942c083612125139615984cf1d621eb432f89b1241e26b2270c607110e20fc43f9029044e0b5c27284e124e20b0a2d9ceb10f5a197c3d7874b0baa095446f8ddd1dee230479e88dc81270f2415980930b66))) (q (q (ReplayFast.packedGroup 6 0x103c01ecb2700f601d40378d4517362fa401e90a3070a0e240f7411181f2339c04c84771b3103e607d8cb701f2365c04c8d9902062fa401d8cb7187a0214898842d222103e604c80fb020630f45f48cb7010a32dc1aa8d8b0076366407c835f0d4e364c341910081df02646cc839d016f0d546c54099820e044c079406b816e30f201ec03d00d63f1c1b09093077901fe7e381b5007a072468690a306c207740f98d9b06b20d4c6948d891b1604f489a86b3201d019e1ae8d9a805b042c5f4402b86320c92011c409092100760118b1506b2008c58a8067163a2a640118b15003a2aac015801d15561e0434f873508fe03ba015c3f10131008e0168a990dee1a4c00e8aab00563faa00eca9900fe03ec55e801d162a0084247848d010a040c53f80230076195c37d802c80ff007458a8021091e12345678a9900fe2c8408e811314fe2af4011806f0076021432b828e80ff01fc23b8ace80ff01fc55e810f14fe007458a8acf005600b437e86ab03cd01fe00e8b15159e2a64016887b0085007600e8af906b22c7403f802b06b605c407d810f0222044c5678a7f16262c8441781e51d8e3e4a0b8c35b163e007457c8359163a01fc0158abd02e22c84083811d023e2b3c53f8b13090a3b1c551417181320d6458e835b163e11e4015848d220a0fb4382872d083d00761ac801c81df00ac20f40a780fa058a033c35b163d007658e848d09160d741a88b2306b62c6400e8acf01f62af45a08568803b2a6458f8b1d090a01f4014802b091a122c00e80a714d6019c53f8399068a1c7438285590cba064c89e8ae280cf2c7c58e848500fa04740338b20814f2c7c58e8485025e013405380ef14fd029e1cc80a681330d4458c403180fa08f2016c48d09120c9a015c02b159e02dc54c402b805603ec0b8402b8aca2af454c80af15560214016802b091e1234018823f020629fc01d86570d1202622b4c10314fd00c6155803102e32aac0578a988063099c0178031091e122c07d810502062af45898a7f007615a457881710d0a43422b4c2830acb2c1c05c8a988ab714e429d89768a6b11244ae4533801e25f2270c5f1046e10820c8ca0320620642209c4d91d1d0d367818351082508262a9817b1ba20cc4104834d00d23e2a254c53720c111a603e839700050b26266814d0379037e06f82c88433016c4188e1b04310fbe06a88d8843308640d0922085cf18141b5879483d319440f442cd85a603da109c21305da39940e7830d2515084e17680c10c4e0a6a060c0c113060bb40d58849059a2624176897d03a214944bd8547130a200c586819b0c4a1ec42e3897f0912146c10942cd81820bb44c1830d0c3d03060e880c114f625fa060c0c112f909762ac821d001608463e38802818303044bd8989100625944c285bd0ab212647d1850f0c0a0eac29d836b0ec606f40cd814d08d247a445440c1818208444bd4213951a2592108c5390c4e15644c28653161a13343d88755208a47c44a840c18a1e25ec4c285d50b7a133406088290ee61c0c24f821111520534401421185ce08b412e40c1930a175428787c90f96200c108820d042611a406088a905ce08b4709858d2469030626685d5029a3afc54584a90ea203046ec92371c3d06c60d880db05990f561ea8b3312350f564908443123d0eb62e58fcc871f0abc21b82b0869f0f0422f82a2866f055c8ba42eb8156217213cc1a3231d074e1d189f683a314cc7f882eb03a209e40e941d1a496246c847924b12fa074c0e8897b12fe26144548edf12ca254450482c511aa25e43b988490e96467c8aa88f283a3423c925897d03a625fc4c2833712a207444b28a0923a625e219bd24b05eb110c4be41d183a615640e842f188aa11844ea42798ab20d3a0e9c1d3249625f20e9c337228e492c13c8989249626140e9844f05e23d6406b838e85e3074c22d896883a7074c925896483a717540e985470c521ecc330914724960bd417880d7242637d42158883073604bc1d3848685e3492c4bd41d3a49625ec1d6924b05ea3d64178859d0b42074c424427984f20cda1d8c54705fe2c3449442798a663fc4214924b228e262413c8965130a17547ec87af075a480448d860505ea22a4113908f12fe45643f78849085e16621d6c2eb228e492c1d4c8f3123605444c243a192360bfc424439b8746258a1c7c5a10875074610f81d086af11b4751434f85ea14cc2704337a496260a0e8c05b05ea074219ac64b0f090cc60558f9c829305241e9432990d60d8492c42bf88b237547d98ea0855b0c14759425585aa0952154c33300310a9e86485aa850b0b941ea427198b61b04652426b829e1bc212cc515029d00e629c803884af151438942498b3a168c2e587be840b14ec93741e9843a272c00541db8c96081a0ebc30d039f03547a64183898a3c7c149879882b716fc2de800f11cd04c67b7815b026105de02a9118824308bc059c21d0015027e45588f5052e265204dc4cf016605dc2b4898702ee0b4c235812106be026c1ac810d020e027c5a387bf075902ce0bb80b302432ccc4c340b382ee38bc7e481831eba10a44ba845b03ae035c0e78651197e36fc15a846b1b3a047c090810d19462fc467a80b304ae0afc18b86a703ba1a0c86041cf9f9205dc0c181db1d9e073a0edc64f0b01073e0bb8fc903063d740e788592426) (ReplayFast.packedGroup 6 0x3e3c3f78981239625fa020c9af12fa010403e806313362484292820704ee0f9432588af05a626cc25185bf044e17547e7884f00fe024c1e480ab0be6104420a407f931a0d3c8ab89aa80c724841e5806312d626cc25192130e86074413b8f1b131a074c1b28509101222bc2318e4504421ec4088864680fb01f43c6899a80fb10a4021c0d5042501064be89af0082193c03e80d512fa26bc020864f00fa26c4021884f00fe2364170407f81ca24cc36f4043936617542dd854700fe23e472e87ad0cbe010c4cd80e5204a255c6ee82d31d2d010e4d985bb0baa151c03f88f9136639742dd844712ae10a43d7874b0f621d842ea860112d60dac09283c91e7a26a477c87ab008626aa092c96b004e26cc72e87ad0a8e2634238837716a626ac56080438a96010c404407f860a38dc119898d12760354739916f10120b4c284851f21e604942c2407d936626c4251807d13360f2c909874312d626341b285091c8a118c3d881111bee01fc28e8956822326344b5854f061e455c22089aa80ff0f2c49089b3109e191c0cf8867115e19ec4d5874306ca378203ec9b10ace10a449084a3136617544d885bb00fa48ec72a89ab098214fc013896b0c522b843d887af131a1d843a5809307920e4a03ec4a3136226cc490807f109e0c3c2ea89a9124226c42dd807d10120b643d280030f420bdc3a5822b22d6060c4d5407f8baa16ec30085471a2e0bfc0cf880923fe1ebc3d6874b0e3625ac4d4836b0912145c6ef4041935e26c42dd897d0c161534599899b024e248403f898d0eee474c2f591e5109e23e40cf82fb0bb608a4170896b06d6152402088af099e04c453a8abf0a3e1e2c4d4871b101101062938491027a046c4d480d300820b3455f407f92d626bc2ec897d1666266c1e08127124226c42dd836b088e255c0888133109e0c5403f88af099e089c0a0923b1caa26ac2b986150dfe20220a0c9a900fa380c404407f827a46a44d4880909120b640ce87a5157e1e842a0807f1356455c47c41339362111c4ab845d06d60f0449086010a92067c099813d1352122428b8abf151a414c15b873d20f104f6293833b1caa06140ac857324be398a099c921033e15244d8844712ae11741b588af099e089c0718abf135648ec4d441279666266c4d8860101aa0c348eb91db035e2024457896b088e37b41b589570f460fbc296884f0f5626a2088c207136216ec599899b0c0a1ddc4c685d907823b9c47c896b045204444d4923b1caa26ac260848b1fde1e5a088c5bb0c0a17641e084890a2e1df43b3875d1572459c4278e331355043e2e5811b084103e60a08f8081df096c16e8262817f149c1ad8363071502de94488e925022802058c715148d02be2bd8529043502b62618836814f39541b08e7480a3454402881c28147420c25c4099882e286a046c8251c820b12041c2f71f92000a040c4f706be091a03fc6070cc501f68d4821880f709bc4c9407584620ff2012c5cd004901ce2df824a80d70c3c10440678b7a1e7a031c525016101862d78060808702040fb403d8e060902018c60703b100b644b82db0ff5009619c84db2445008659b8da2801b09b460140038042003401e8003006216c4016803d1b2e000c649803107e2362c010807306a6364a010c03d004221d401283531b15009601e8d970006324c1f88030804300c401e8d970006324c61e8083015e00941f88d8b012a1a3c02190c30041010e0018c93187a020c05780950d261cd401e8d9708463f8c1338299055e35aa01ec003192600f46cc8c3d21920fcc05b403d86be364c0018c93187a020c0578043007a03f40738be901462e6a021c35f1b2630f465b804319ce01f4348404386be364c65b8003192630f404180af012a3f8c3448ec50d42042c0868be91b0e00ec02182fb15b1010e03990c0807b0d7c6c98003192630f43dc8ce6806330f400190c9192500ae37e802a80430d446c44003804230f407c8ce70006365c05f8111011a029c5f481e70cfa4312010c0f9001b003467340038222000c07c8ce7004217d461e83b5196d008608880f919ce0d6c1aa835f06c636246c58d931b360084014807d006201ac5244031833206346b582831a51003603e803d1b25000e04c8d9901f2339c0188d9708f625f41ee800306a2362a001c0f919ce00c46cb80bf0132366423d83e7011a107c396872f0e0a19cc21c83431b1200340218d9300c6000c4d7406399ce0de41c381271735000e0218d9307ce00c46cb808d01f2339c05f80991b3211ec20f872d0e0a10e46c483490e66018c001807b00ea01bc6a28b9b00fe2fa2031c4cb00cd010e1f3808d0062365c07c8ce7017e02646cc847b083e1cb4382834908723624399870b00fa11a41dc84c900cd00c607c8ce700d603e467380991b3202b46c9847d00fa101c6c583e700c603e467380991b32043c0188cb70d561a2c0218c3c80c7023407c8ce717d2018c35781e6815b03e467380ef007a03e467380991b3211dc2038d8b07ce02b2077c0f900d6339a056c08d01f2339c04c8d9902661aa4357874508ca10b465b810f00c62fa2053c10f01f203ca046c0f901e6029c04c808d01ae192475d80ac814f04441f380f919ce03bc6cb813d014e364a09ec0f919ce00f40b140ef987a03e467380991b32101c0778d8b17d20e5c0878d93196e)) (q (ReplayFast.packedGroup 6 0x100c42882471e7a214c422848b0a7e2cd204cc01b0f5e1d2c3d88051006a07442ea85bf047e1ff4421891b0a8e067c2e480990be60f242018923048e3cf449289170a420db204cc03512360a6c16981d10ffa1f1400d87af0e961ec43648ee10baa16fc48e824108321bac2218dd5124604542fe406380361eb46f787af0e961ec43648ee1006a07442ea80010b7e044403180990f8a1ff4421891d123609042a3819f08321bac2218dd50536248c2fe82d3022b053428d84d11bd20a7c8a883191ccd02666f781d101310446167891e80c7006c3d68def03a217540318099a0860444401813b10d9018e00d87af0e9600d40e885d50b7e1ff448d85c90792100c4918f3d042d014601a84a30036018c0288417006a128c00d800108960ea42e4841904de3c0c19183c905360b4c0e884a70baa16fc3d887af1dc21d2c6f481c90a563cf40e9811480a300d4251801b0002112c22a83a903a2129c2ea86030b7e08fc0288099052e1af40df87b10f5e1eb43a585f9098207343a9836b049e1224245813911fa110c794914b10bd093e0ce92411bbe217c28d8e55027107362a28394837f00d400d80630945026600d8035094617542df85fd0f123764031c825072901462ea85bf1f3e0ffc3d786bd1ee500d600080428053175429f8ea10f621ebc3b0874b095e17e419f809880370744000823f0b7e18244d3928b102a48044968227033a0b5400d899900520de403189bd1312053428d85c907923d94191832f1bd21d5c27a87510eb20a7c01a8dff0d961b6c02882c304a219d406283da80c74a2c30485c713120f24558852c8053258c4d980010886269a00dc9770002269c1e089b308a2176420c83e703a220549459201125a0b5411386050e7616fc238844312c614c400d876b0b361cac36d8e89143226247f189c51d56452c3f28250803712242458b4d137a2714213914b1e51000603181d12426035c3c68001125a4a2c40a89770c0e067400d89630a4200a42a4854110b6455c4e2402986ce26649458609005210fc1ba83731f1626242e484210be21d944e240298796262200dcf1b1311000690980630bba1e340e885bf0c0617541278001123a259c40282270a8a3ac40ce82550f62212c8ab899109160a8c8c883bf1bee254a000c24f0baa018c30192130bba1e3406b81d1047e16fc304841904fe37dc21f843b07360d941ba83731f16006c16980010b2a06fc2e484210be220ac3d887af0e9617f414e829f00522464400896f033a148493a4029a426177441587b30cc21ec438b8df7073615143c387d7005106fe4b2880304ae246a00dc6210536220c2ce810d020e1efa000c0d704fe10fc1b292131bee0e6c0318419049e099c2ea85dd0f1a07442df82830a8a3ac41d387b10f5e1ecc38786c90e2e1c9c3a5866114960fdc2fe8487053a0a7c26c8029039a007c00d800115ca1f0c3db82c10d9e06fa13fc0630832093c2ea92130bba1e342df85a1077e16d42d383cb0c420b4c1418eb104fe17443d742839232089c43682a3108e455c4b7427f8baa16fc75887af0f5a1c9c1fb809d05160be448d822723d5093e2ea8063242617743c685bf072a151475887b10f5e1ecc38b874b0cc209bc20c85fd10420a7414f87c100520f2c1d44029a426177406b8df7087e0e6c1b283a7049e00a4209848684df24740a888f480c725f474980d71292018c32940058e120014734426d968e1412125c4431315059690684270c9608fc0e888031e5225fc0b288ca8413175c10442478b8e3ca42dc8652848324746ea8443098239541cd423d9d260302109c30d05da03548bc82cb0a0216a473041f18b7e419c75f4087810e010c48f4087847a06d44d1899d252e021c12087bb0bda084c0f886c72452458c3fa41f1933a268c2608a3d098a26844cf857d0eda07c47724241933a0b541138ab7151e082c2608a3d0afa2682109c51b13360cd40f789a11d7e1c0c3b98ffd12d1021e28d8489134616fc3e882d5033a089c30382b30896269c10985d503de3afc3638a8f02e61d443ac8195053e19bc365808722a219aa0f7c4c1098a07ba11ec1d1100d08c66c1842d196908b64918929113e0b243fe422183a2201210cc5390b3e157a109c5d505aa089c7e7884c842308743fa800a8413131c25440d38b221cdc21a406981a6012e034804a83e70bb449441ef9fea267a0f3c989130a25e445487cb1006246c1e1897e83b310f47f841d38e961b5c32d918300e50726491815111f5067e0cd819f0ff907160e888110336067442b8faf1251070e00c83d3054101ee03d800a837b17cc26e41999342064e00788ac807b122401e866c831b08b48fb41838422260a0b8c2ef043505661578eed0c9d022e29c82d5044e16fc0a68593099a056454b81bd053a05cc04583b3198d058e1b4819d044e12242df85d50c0612b482987690866390a0acc2270d9a067416a922a828307143d88ea0827b0b5400e906c80c3018412f4133a2be07da098cf4500b609fa093c85b024b211c2a28e3d0baa215a088cdef14ea410c42c81d10fcd0396038839081270ccc02a801880d701ac1988dd1035206b411b918080fb10a44c2891b00fa17da03fd07f12fd01f62ea84550a4a0744401819d1fe222a416a8255109201f4412896480fb089c2df86050f5e1eb46f782c3085e) (ReplayFast.packedGroup 6 0x7e00089850002084c49481d11022076c4e38515003e27042f490030aa2475417c885704d6410a00fc9af03a225cc0ed89c7075614ec40885150022268c1b581890c0a0714245801f09e2265438c8dca803f076c01489c6803700044c2401181ae437c4c24001847e16fc0008011003607440eb89211232249c29d83ab045a246c1ea8e31122d006e000864b0022006c103891a8037192c2724011800208fc2df8227006a06d40ce82d50036004432580411dce00f403185d90832007c01885e91c3a12cc7a382f908da0af404386ef07821c9c3a584fd1e8604e42ff4063840e25e201ec20712c900c61038980803f004402084190002192c29282270c0e16fc0358eab002200040b2897a8023006c0008035033a089c30385bf00c61454008801f006225f44b589ab166614ec24584c713360fa41b5866c8063000401a819d0036018c28a8011003e001c2df8419007a00c404c8b3312c9026623684191e4a2b0c1ec895a807b000401a819d0036018c28a8011003e106431a82270c0e0f0422180d106fa256c4da8e31130100c64b48f25133d007e4c689671322131c7fe89790ede2ccc81c898a802300d40318515003600040da82d5033a089c30385bf047e12ac2a885e90062007c4c687cd0f9e259c4c5853b0756114c1b582c9131e44ec2608ffd0ee21dbc6f78ddf0e220b0c246848f073e031c0628011068d007e000803500c600c42f485510a2a06d40ce8607047e176400f896b133614ec1b583c1007a26a426b913a806317a42a8851505aa0674113846d23ea42ac80182f9057a1bc4377814f04e6210200fc01f000217a42a880350a2a06d42df823f12d2021c89d84c120bd007e20c85d9000217a42a884ab0036001c01a8515036a0b5411386070b7e08fc22883c100620344275848d091e139c27680c7018a02647df83f9067e45a425f84c1210637545758791003e1d5432c8ffd0e0e0d1204cc7290e3e1c5c3c485f9098212dc89d833f20d625b2031c01b000200d40da82270c0e08fc2df8971132626b42ec841900c611b44d0806b137e15442f48031091226dc89d84c122fa12244db89ad1f7e0cfc25f9083130637cc045c44312b900c61e084190bb2089c30385bf0ed61cac7df833f22d21304018406b878217642458f311431018e4d68001006a25c400d899308ae08fc16a819d044e16fc03589bf0682018c4c188550b920c4418f82ab093635e2035c2270aa2400c8f382f911fe1bd415e40638a92038c4d08b331305006e0008035047e17ac23791d320ae018c035801b05260a5c045849b062602ac508408b852611bc8e9802911e60c4c175406ba0ae25f401489ac8037000401a846f20ae018c8e9806b00362122035c001006a11bc82b80630bd60f9c0da82d5056608fc2df806b0116026405580a3137e40cc4db8a9506a227844c140a38b7e00d416a800108de415c031808f09e6067411385150b26083477a8209136a052c2e39174813306d447f88fd0a2a054c104408ba0ae2abc4c08029137d01ae16a819d044e0acc2df82f906260af437886ef0eaa1b5c36e824d054e06d447f88f10a2a054c1024063a3a617ac16a819d044e154488d91e505f20af437886ef04e6210412c88fe803700048e992130bd611bc740801b000a222c440903308862224718886280a305d48bd4035806a07444044035800216fc11f803503a22004402880308322ccc40381db101e3c945048443101a202c3ff85510bd2028c6f94035800217ac2378e8103a2203c4018029800a006e13683510b4900060e8801b0baa00042df823f006a0144031809900521ff448f845512361724045806b1246455c4928ea10f5e1d2c2fc85fd048213041498e3b21060a1a035c06b03e1022e20b8419123a17cc055834c80d71304262837a8053006c04c806300a207442ea80010b7e089c045880708aa200c088880b091200a4402841907820d3c01891bd101900a61e4806b101a1314014411183a2022c04c8001100e200c113805100c60c3c11f8499022a0efc1e08805152a110c092408b803602640288035022204ec03e87cb0ca6260c0458f2912fd04ee088800112f5044604c805100c60c3c0e8801b000216fc11f8111010e455c4cf8339152a3a144c584c1057d04462e48227003602640288063022204541df83c108860f8c092c1250b92182419d832f131e01a427a41258672256208ac0990036115403180510baa16fc1518443022a1e24092813b12b601ac1d1413b8676455c4da41258b92006c0288063061e17542df8b0b067a0e6c8b58e31136904563018dd91ed619ba088c2d5033a089c2ea86030b7e12240a6851b022219bc0cb87510d861b4c75f883922a22344268829f058d044616a819d044e0efc08886ef085e0b0a088c7030801026601a81d1003600044be88091336248402082d50ca626b46f58f290a7248bc4ab81631351018e01a81d10036175403188091242119c427406380c600d400d85d50002044404c891f0762210a088d1ff02490266031801b104a0c72031c03503a21eb46f7806310122484323904280c700d400d800100c602642db891e8133018c00d87af0e9607442ea85bf01320bfc3f38849033a04444258443078237541d184fd0982395442841118b9207443f387af0e961ec4028801b0baa16fc11f85f30792)))) (q (q (q (ReplayFast.packedGroup 6 0x20b210bc0010f4d084e0008644841f000430d420980022852103c0011f91081600082e2812f000404b420180020b82022c001008901e60008078816f000405b41ff80020dc20dbc001036d07e600081fe83e7000430841f180021d6a0f3c0011a35076e000924883b3000477641d78002498a0e8c0011d21073e0008f0e839b000478041c980023bfa0e2c00114150706000864e837f000432a419f800219420ccc00114bd065e00089ba832b00043ee41918002204a0c4c00112c105ce00087de82df00044814165800224420b1c00110b1054e00089fe829f000452c414d8002295a0a0c001138504ee000892a827300044fa4125800225d208ac00113a1044600089c881c7000417b40db800222e2068c00113b9031e00089f0818b000448440c180022322051c00113f502660008a54811700044c340839ba606bc0f58e9505a101de11d801880c700047af809a80a300045058a4e80931994653403f800226c201ec001134900d600089cc80630004760401f8002020a00dc001132d004600086328013036c78e400592a6205c3f4881d0ff20ddc41140018002002400d85eb000a07442378e81101d00060008011000a00f2008c011001e01444be401b800a00fc1104011800a074400d8806801300140e8800110060edc3f5400580020014454919b12a225f400d84a4800b0004004803f0036172403180350332145400788ab116e00440028f030646229c121853b003e1ef40ce88b114f600c200fc001114e14ec1b58243003e18143b188b10676012201ac063003600d44d689a12336022a031c5c904ee481c0084009807e189c0048099000201dc03185c905360bcc455889f116e054444885f3015610941a64063803625ec031898280ef189c03b40998c4e25f41db801e801300fc04c801b0012466c007809592f60bd44a840098002028c3138095115622a445884550b920a6c45b80091e5a29f2051c5590c4e3cfa04cc97d001e007a04ac01b000222b2043c1ab01d501ee10e807a80fb10642ec87290f221dfc1fa4077803608f2021c0851c4a025201fc03f003e25f40078277135900fe0008043007e22a2031c01b0182262403e83a8808700fc0218051a336110c4a84043a336006c2528954807f000400d803f033209dc456403f800200fc021801103b622d402888b700c638c445840639412229a028c0010093110c4524043a336003c13b808a807f0f9c313803f2336012201fc001114e00fc17c8043039e227a021c001114e00fc0e887eb0c4e0f9c0ce82fd05fe224441e80430093110c1cd4043800207443f588a70bbe189c2288deb1fb21ebc39380430a3622c48a588b7143222ca021c001114e05048ab88b2807f15141b5800103a21fac2ef86270c0a17241f380770c62110c45987b10f5a0e8c6f791391bd60b4c176914b113e22c42cb819d209d00d600088b480530c347a9401ba4260004014801b1156003c4bc4029803600a490989928063000444f401b83a2006c01486270ca60f9c3c680d7075a3ca44a481e7130500a690980350796006c3138031005237dc1cd40318002006c313803e805300c401a852507ca0b4c00080290036189c1d3836703a209dc45588b70fd641340a88521116622441079157107900fe1d688a6807b07443f54035800222a400d8627075900c600d862700021e341d6889e8053035c4be816f05e6007e00088ae8037006c00882f301ae05bc4c4401b9666000423681d91151004645d800183a2000440889af003600c416a819d003e26e42e39207138e1454014814b002207043658779040a25ca008c23f03a200a484180010036007c4dc85c7240e004479486390c7a082c1178b85040100a6000801b003e26e400889af005226146f9844312bd007e0008985000200d44d181d11022146c2e2848900620674303801f044a006c00881db138e11bc4b9899506d614ec1e085e720a500d600d846d002100c6000892903e61e344d189af0886257c8a78984803f006c0008901003e24a40f9905b09f60f944c2401f8002240400d801f0b8e481c01884c11d0a000400d803d002100c600089c700220744408819d05aa00c401a88570322052c8ef803d935e11b44d1844312be0cec4c2403583a2000440889c70a2a171c2959157138214dc2b087710d8a07040a591748063074400085c70a5608fc028822e803f000400d81d1102226bc4dc851b003e130475f92290e060be43b98877138e3ff44b9401f83a2000440889b9029a146c0ce82d5044e1f6c00f8ebf0d8e05cc5478759032a1b2c8a8803e803f074400088111372067416a82270c0e006c48080110fb6007c82182c305f221dc4e380491fea215c117853d0dce10c4014c46d1345007e0a6851b0b8a067416a82270de21bbc36486d71e0a45444688251032a00fa00dc0010022113c00f89c1003624a411381d110220b544e781d1102207e40188856803f00044e78011089e074440887d90fb6122c0e2801b1252261475087b10e1a26e400f89cf03a220444b98471152216244af401f838a07444088f1b12e62a444af401b8f1a010a008c1d1000220444d781c50022268c0c4801f139e006c749829b12520b4c11381f910ae00a44e08031a2ae240417e914d1be21d32014c1d1000220443ec87db091614fc75087b10e1a26e47188b3512bd) (ReplayFast.packedGroup 6 0x25404c85cd09de41c480680928147053c0a98443135d00260fb80090b7616fc0604009834a45bc08881f712a2052c0ad84cd098207dc4ac80d90b9a028c277900d00120aa2051c5cd029614e40fb85a9046608bc06380c1018a0a5c0ad84c1098e028c09c8f37039a2c34068833f0f620dac110904a845f07dc4aa81f7088a255a0adca8905f23aca0a5c02903ee258a001c059116207dc0a58171027e000a0a5c50f116e133402c815b00b60b4c11e8f27093e0c8c0a5838d052a0e9410584df0ee2197c117423d85a6143c38187a1045f185c06d40b381660c0c117423982e2003c12e422f84da022a0dfc22f06c206fa11ac5df08be170c4134111848e1f4c11e8f1b10c2112442f406385a6018a014c559005103862ac80e0815f02bc08841d383a60442059c55901650106020811083d315640f4422f8b020442110c559044108b688a8110843f13e4088421da4760442108d0c7022108366eb81108413156410442058ab20cb203ac075022107fe592811083f7499408841eda4b204420f5d2610221079e2ac8ac2839f420408841bfa12604420ded193022106b6195811083530f5c088419da35204420c1c577022105de26a811082e315640df41678ae204420b2c56b0221049e2a6811080f7149c08840798ab2087203bc3bb022101ce2e1825680d701ac02080d502c61114224884d10923a64422406b80d64724035807302b22132039c02910b604440b1883d01aa01ac6f287e71bda1e6c6ec9237109638dc42085e11fb2211a035c02902220be40b181270f5a197c035883d096a37b416987e703ee3d7c03c406b801e2122022c23900ed00a6022802902ce01e40df8170808b00a408881bf02e201ac0228255043a07fc0ce406b837e05c47af8f5b05d20592014c1bf23ae00a4088831b000e077403981770016083416f8f7d00d601ec15590750fed00a60ee8029092e465c0b2c1770166002c16f844504220f2c0c1402d805a05920d3c52f066d04fe04d813e82b716ec0ad41a38b4608d20bbc029040904460bb8110833f11bc0ec41858bd60742088c9a11306044478d8535135905de4d6844502210386070819f039d055e26084e281bb03740f540599be6055c02c818482eb11441e085d905220a2404e829307ee1e4c3f141718052395a0a4c42b12f905167e08034809f00dc2058495009d02be05783ef040103fe01f818901f3110c01e40ef941a11c46c140bf8e76273a057c0d50612020a036c449088608ba012c9af028a053c221815280030d7c1588001055e140c212823a80030ac4213800104ea009405f8200804b0ac421382750562109c0078111135a11144d04001800206fc0e0854d011e0ac41578427071e0964797822b0bda479c01283cf020e042c148806d0ade02bc1778eb5236e03ba057c21b03f605d45499177040101b62a6903704010006157800106260c3c0e0824f01da0ac40b882ef06be0d6c09583df0459000603681e7000101b6158810d020a03e403682af047e099c213804904ea2832036c0f900da03fc082810d0562172c1698109055e09ec140827d061e06f41aa836310e60d7c25e84150b5a0524057800b07be090c7358094815f02bc10f414989fe155c2c1821b02ee052207cc10d01f101b6086806d01f33aec157406d856203e403681ed043503e628385cb034e06840d1916109260524731842680db0ac4194800b09f60b4c08680ff00da45941b1835b01f2098a036c243035206b411d85cb00d908b60058ba304d106760df800a82430674116407b837e01ec20c812084db003c00f41498b96124c13e814884d7183c24e8519055d090602d82790482398a12ccb3301ae0f4421342578b7622da12ac00f03ed04fe09f88ac84a316f426282be845b0bf490a8e2c844b29d43d682d709d23a9c6f341cf8166084410e81cf001507862238f5f134501ce2ac807283a7135412840e1837e01aa064c321007d01ae06a8f96805300a42f685e90ba601ac4d780c90b76476c43089ab008225ac0f089ac819301ac01f409f888a142a039c1bf024101ae03585a70dca112422289511eb625ea035c0d500e618fc2d482cb00d600d2039c30d00e6153401485ed0b5224ec73e80d523b608b47d082d1055608f401a84fb083235fc10d83ea80e70c3475981bf019202ca035c5e9028217b40b7802905ca036c2df822502ce00f4092860500d500a62f685e90bd6174c2d4859d01c223d44c889950b7600a440281d310960c2c16987a50f421b5c3a582e5013e22ac81991ad0bf601cc4c786b11325074e07085eb005220144ca85bb0bd226442f688f50b3a077403d825505a61e943d187a10ec23be44c7852303a60b9445542558bd600a407082550b5218dc9214255900a000c16d91db115500a62d482e9005103862f5801a80f706fc03d409181c2024211bc0e1046e0242128c54b0a4617349118ead207e12ea127c1c10005093656d8188848f218411e84450f75090e0598211039f111416f40b3839e02ca120c04701ed04c629d8ee10eaa127c2af91ab02960e94105813083c314ec3914015810a38948d84013802600540f0415981ae020a000c00102b102c600080b083d300040f4415b8002056a04dc001013504fe000813e847b0004437423b800217da064c001019108be00083e0845b00048d042218002)) (q (ReplayFast.packedGroup 6 0x6dc032403380660f9c04580350982131c01c406b806a0454019803f00ce1ebc3a583e70116003c06d85bf02de044432d91ad098200e601c8140806700fc00d80350116003c06d85bf022a116474187af0e9600cc6ea4067904a049201cc01b007239540cb8035024a00fc0468115069645a201cc1250a7617bc0b88035000a07cc2898367007e43f46e08b45169200e408a845b104a1ec438b8755018a1da40ef855302c500e62608067007100ce2608033000e019e72a8197099a00d2019c1250a76130400780db032a05cc2ef80350b7e48e426684d30f621ebc3d681970e1e1c5c3aa86d70e961ce42e68e55000a07cc2898367140e05fc35d807100ce17f43f1841b21b200cc74686750e821bdc3478a2f070611340c380e520f206e4898825280cf00d4266819702e2036c0ca829f0222158c0598675036a14bc0c3815e80cb3ff40924007822a00fc07f8039000e11b45998213003600140f38124807300e404784ff1bb6080201cd0fd03e600fc054812508de13fc31d8ddb167600f2002c005005701fc100400592c600ac03c80af031200e418280650f5a197c10080671ebe482c16982e91dee00440028ded1149001603c86271016074c0024067840246d40154065805600e418282f900f202bc03587011cba241a01cc02b01aa01e4057862700ca020c2a1844f1c6e1e7401c406580ce01940158079015e47fc0354065805617842ef806511dd019e0c4802b01aa3dec3d6865f00ce00ac6f28f7b031203643d287fe8107062401580d51bca3dec06c8079015e01ac2a386270a86229435f8e370b8646944a940798056189c379820101aa020c8dc8309040a3dfc00540678b862292032ce3712a500e64a9845f12a900ae48b802b05fe00e40c4895f12ae21142dd806500ce0a4c03c895308b21f8c3c48dd922ae0a9203cc0650072140c10040658312189c48b895f0b76175401581c10072024c00f806505fe21144ab818908b2209c0df40678312245c17f8845007208ac0c7895308b2455c4ad853f04a2256477186bf14821ffa032c9531c520802015c189122e00e403c822504ce024404f88c1116e23147cf87b10f5e3b843b0874b00ce107403288c30a2e03d43bd8f1f025a3c9c01586e280cb027c48b803900ca254c2f9818900f208944a885cd049a22dc2ea818900e645040fc822309b9019e032895312a2027c0c48917007201e41128091118a14fc07487ed116e3e7c3d7874b0baa01cc46080670bf2230c26085cd201a13bc19985f30312111445f823709b9027e03289530072140c04a80390312245c03c822500ca254c313809e8123062448b803900f2089403289530c4e2544048809f8a3207040558146812301944a989510792062448b803900f2089431388c1116e3e7c3d887ad0eaa15fc3f688bd013e1bcc0c583ab147243f42608b4b118607e427785cd034e0ccc2708090813f01940f5895280f301944a9807905e2484c4f6407980ca254c01c84551c522552032c06500f211644ea407992a2062448b822500ca22f401c8189122e177c31687ad0afe255c3d7874b12be16ec3f1844500f101964ab89510312111448b8545007203a47a887af0e9601944af85bb0fc601e6149862f05de09d440c40658312111403289170a8a03a423182251ea21eb432f87af0e961fb445f88b700e637542608189044a189c03181c1049e1bb477b80c3118643cc18381c703f501960c48f510f5a197c2888951001e0934067403991de245c0b4895e805b00e402e82071ce603541558111202e07045eb8be71ebe05f410080c9040e3d7c04f80d5202e01ac69281e300160574684807901be35cc739837900ca060c0778d85037a02f4016816b029902f6118810d023e485c66f80bd06b201bc09a40df83ca086c00540d9914a0a340c4403981be036407e805d0382081c739810b02120aac088918d046203ac01c40df81b2081c851855c81b306ac103405d840e0354103830d0362037c07b8207005206b402e40d180fe08ea00bcb6921922dda009c0170025033e0398616818f172c1f140c5826e04e41d5853b0e2e1d541cf8f411ff9030679a897a815305c405440a3888a268a04cc2e50319024e16b813e80ff11b459980d720f6004202ac0f10396017201cc07f0072061402a407f807201541ab81d903a201fc2d38d9f01263da415581111add024e4be86e1042501560e08da2807300e40678185004d00e601c835700aa46fc03f897d1ff2074203fc42702c2074202ac03906ae26344b38453131500e650690df20f626240e28039078a254a01cc45912f9006604a807f100500268af91d7013201cc00c8055007200241568eb3012604442e782f90a8e21c420b8e70813306948b7801900aa00e400482e90222036c2df80af01aa085c0eb85cf1e9221c42d18e6e812702bc0354055806a46e40fb895f088e268a01cc08b237244cc0fb8950803306944e7916f1209002600c81f700120ba40f0895e801300241748019088e11247af899a80130ba47af8008803300640148114803307dc0c481f72372028c289809312fa3acc17c801903e6086200cc5d501b20ba426084cd03321734277900d066600640e4820900aa00e4105907081273acc1d7851305d207dc8dc80a30baa14e406c82f91c7a49b410c87b109821d5491e820b0886) (ReplayFast.packedGroup 6 0x56408381010216001c11f84290006006413a84270062001c0e0801b197632646d08c43007602d430e40318062130c0d4803880673684320802b80ee083a014ce970135006e00381c117d9001e003801980060102009c0690235001e015801300fe006c00384451315001e00d80070012034402c8003024e01fc00c91d323ca00a4222899d115a213447b8517121500a6222891e8037001c02d800901a20164009801b032e00648e9813b01b6089c009803502c600cc088816f03b617940a082730dde07c401e8782800f034400980030c16001c092801b0bd600fc0cb91d302c600a42e5849116160d6403a403d81860b32014c07f007a0dac30281910f561b6400d80350052036c35b819f02dd00661e380d0800f004c03f80190b7611144c589691f56000c03f803f133a201c28f819b0a9201148ed88ad000e033c94b8abf0f4612841b286c9064620e40268210808b01fc403851f0fa20344305891f0e7e185c3cd89d91bfe22b4777851911ed00fe2c480d0803301fc051401380fe004c0518034802700fc0098019000a011426084190bb20344001807f007a26743a7821d0f22267c8d38968808b034403f8e551339006601f807f089200f2009c03f00fe00f401c803f00fe00f428b85bd08321764023899f003213043a7878b0cbe185c0098006803300fc03f8419008e267c02291688027000c8ed80d10bd201ec093807f0c160b4c39f805b033a09040098019086e073a023c07f157625a2022c03f008e034403f803d0a2e16f420c85d9067e01143a787910f161e24770865f0e3e3c9c30b83f50646001c1df80c6808b00fc023807f098a01148ca899e808f01fc8d14045867e034401f807f007a145c2de84190bb201142fe878b0f12197c38f861707ea001c1df8260808b0344001807b007e01fc01e85170b7a049c3058293008a1c9432f861705a6001c8ed89410e7e011c0c0909c800f00f4003864d0012247a022c293067e00fc001807f098a267c2f480d10832176430583f507f60efc04e801900ae016c022810f02210116001807f098a267c2f4807b024e182c18981ef02f205b414581b3034500fe22283c108a210640688003008a17b4092803f032e173402581410886138c8208004809705dc0ff8351045900fe0018045024a0dac18985ed0782114430284190bb2034403f84890b7a2aec0a0807d007e1df407c8223000a05d40bd81630f56064402d801c808b106402281410096065c55d8124809701140a083c108a210640688443000a39540ab8124808b03440018045032e173419c81fe808b17a40b783c10c0a176400184890b7a00fc3be8acd0452036c8ed813a807f10642ec87250f163efc2fc833f098208b2019c003024e479400d402985a6017200ec077040500661a880770719003e08882ab19be12046c040078a1600f2001c0070066003c014801900c6000c1b790251ebe47ec06e88d705a6113c17c830903aa07a2001c00f0032018c06a8029000600cc0038511134e201c29c801d11ee178428588ad0b8637b42c28f3b0f460be40758ee1035e012c55986b51c96168c022901b133a1d7c6f4899f0646070c2ba401d801e006418180e08033003c0998032801f00cc00e8edf007e09b4401801d000e003c01f826d0a7200cc00c851105b22d3c227911d1309003e019801d1dbe003c01f826d131100fe00786f2803b05c40078003134e14e400c80070a22268c225803f047e0b5c4339029003e447442687a303421d843aa8ea5003900fe0018193047500764cf840512d1003e003851100320074001803f032640a43d18033001e1f444b4853b00ca201c07189d9027a26741b280a680cb001c00181930b8600cc2888059133a28f4098403f803a0304003401d87b200ca00cc91b0006247c78d80328007000c00c8921003a01940b8803f089e035471b8111055608c201fc01d1c6e01940038073006607dc01f85390032144443480c90b09019600480639f0a08e201fc029003a38dc945401d805200644d980190a6600cc0fb8007003226340648235115d006622280068007001c222896b007e018c15980070a2214ec1b58003036a038c00e906d0f4640a4457400380ca00fc0318033000e000c404805913520064258884e80330064019805913521224003851123a626341e0806711f2179c33440678aaa05c48f640038066000c3f540659e6a001a01fc007085200fa031c00708520acc049803f801e030200cc007088a25ac003803f00c606d42ad851106d6118403280670032483c0ea88270f360aec2c782e68033001c21485c10b862514007801880cf019c2c585871bfa10d2033d20f104e034c3cd4065800e00fc032851100c606d415984290066024c309800f20fe00647bc813080cb11841b5873d0f461ec47ec905d0b22161c21a82b5241d018e003844505661bcc136897c806700cc100403f800e11144d940338022484c0038033131a00e62248004806700cc002800708922ccc4d94033801e018c2ef8007000a112445786d112d5001e0198627000e0f6411d80330c4e00a40038171006a003c13680db00b216fc0cb81b7099a00e40b791550f2204c409240398066189c014800702e209b402c8197033e006c01a803f14120492019c171006a0454045803f00ce1ec43aa806b016600cc822800500b2))) (q (q (ReplayFast.packedGroup 5 0x2ddc3608b68802b00340078105020603ec014823f002a00460068027169e3ffc0084015800e07045d58cc31b462fd4076803b18be093c15a8015017202ec6c180011b8900a6003800f01f600340e080291756002607680088053001c00780fb001a00640148b4f2406001422480508053001c07d8105001a070450680ab079a0aac5cc82311ae603b44d380870c55009e0038026803f001c0068619004d006e0888d82802f04bc007c007001a07040408018801b001c0068471001e1094006823a801f001c006847107ce006c00b81c100324324338400d800e006c00b800d0382000c00c842901ae11ac00f84270856001c07982d31982316c044913f21923f8c34482670d42003c06682ef02a2243c41981211409007e06b80288037001c00681c10006305400d80d708d6007c014cb2f00a600d200fc019084e15b40158cf88037001c00b866708e1002612780290012001c0e0801f00b60802004c1ab001200b200bc0070382005c00d81131805006e00380170382300c00381c1001a305400380030382003408e811f006219c400c4017800e00340e080030032006c0178017023a047c5e8803109022fca00bc0070382003400b402f8226045c5e3401b800e00340e0801b01aa035c08c811318e632640aa806f005e2ddc01b850d0016385435486ab1d8a19cc027402f800e070400c809703fa016c11f801e8037001c02f800d0382000c00c801b024600bc018856d06b20f74019847112f602ac2068445001e0a140584033800e00640e0856d06c2001c90981590c1a00640e0856d06b20f7402f80030072002c0f6820d00660e840f288788073000c0e5816502ce01dc2bc403586ea0dbc02a81fa8063001c09181291fb611c41b1835f043e2cba017c00d01e1006e003800d0382047c00bcc730032120c2408ca306be3292006c007020e042c08681c1003611c41f38017001a32648648c42802f2f1c8648bb8801b001c0e08101020e0f9c018803b001a300c00b8ca50002323436a802f049e03b42128034805f091415a8014802f001c042803b0382006405d91310d121a3c02186a10cee0ad40658d49049e03b45bb400d800e0704080810707ce00c401d8019011200bc12780ed001a005c7eb80a10d2e19cc3ba8d4916d1005e8648c5a801b0f9c0838001011200648648017001a30dc56381bb0d2e3ef43398d48806b04ac04a403198d24324605402f800e00ec2f180890d4a1a9c34c868303ea029401790c1060202fa00dc107021a006c003921304920ae42138267038205246528fe318b5006e003810d02b20704001801b003e044415581bf098635ca00dd213021a) (ReplayFast.packedGroup 3 0x3ffc20c842717510006003800f07ce0064004800b0bba0002005d1230131000600381c1002a039c0068cc3001203b4127800f07ce006400580011b8a11fc20c8dbf028a0d6402d83dd041d002e0038c5f047e360c317825b04be2aa403081430d12329c0248ec515ae008469b8109062e38645fa81dd04ca002a004c007001200560078017000e0f9c00681c1003233f422b8459141a28747ff84191075003e0078007001a070400c8015003e2eac239847517520d7c5d3401f800e00260738008802b001c00a800d038208fc00f8ca70d82317a00fc007047e00540e08019004e03b40738473003e00041384027847e)) (q (ReplayFast.packedGroup 2 0x1c004800d1ffe004400081c10032001405b824b004a0dfc10a835f1b7d00260038011001a070400c8009000e0f9c0058c5f2192329c1e48fff16aa09ac7b48023001e004c0368004801f001c056400b8556006a004c3e70156329c8648c5e8003001c00681c10032003c1f380011756115c22c8a0d143a) (ReplayFast.packedGroup 1 0x1c0e0800d00020044001800507020dfc6d583591b7d000e0068b4f047600040268003003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26609 : (runProg 6 (evenMask 217) (s26609,get4 s26609 0) p26609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h74 h78 h79 h96 h100 h103 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z705 79)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1177,Z5707,Z1177,Z1177⟩,⟨Z2220,(R Z7051 u74 74),Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z387,Z5288,Z387,Z387⟩,⟨Z1374,Z6062,Z1374,Z1374⟩,⟨(R u46 Z2467 46),Z7230,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3385⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1571,Z6471,Z1571,Z1571⟩,⟨(R u117 Z2745 117),Z7510,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3637⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5612 u32 32) u42 42) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u46 Z1942 46),Z6791,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2909,(R Z7726 u64 64),Z2909,Z2909⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5135 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5759 u42 42),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7105 u74 74),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z515 u15 15),(R Z5329 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1415 u32 32),(R Z6146 u74 74),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2585,Z7281,Z2585,Z2585⟩,Z3441⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1706,Z6557,Z1706,Z1706⟩,⟨(R u53 Z2763 53),Z7582,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3696⟩,⟨⟨(R u117 Z1053 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,Z6861,Z2001,Z2001⟩,⟨(R u121 Z2933 121),(R Z7790 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5209 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1290,(R (R Z5783 u42 42) u124 124),Z1290,Z1290⟩,⟨Z2347,(R Z7143 u74 74),Z2347,Z2347⟩,Z3258⟩,⟨⟨(R u4 Z566 4),(R Z5356 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z6266,Z1471,Z1471⟩,⟨Z2666,(R Z7391 u64 64),Z2666,Z2666⟩,Z3505⟩,⟨⟨(R u65 Z843 65),Z5551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6662,Z1782,Z1782⟩,⟨(R u53 Z2818 53),Z7643,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3745⟩,⟨⟨Z1098,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z6906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z7842 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z5251 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1338 u74 74),(R Z5845 u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2415,(R (R Z7172 u64 64) u74 74),Z2415,Z2415⟩,Z3337⟩,⟨⟨(R u79 Z638 79),(R Z5402 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6358,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u53 Z2722 53),Z7447,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3581⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5596 u32 32) u96 96),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z6733 u74 74),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R Z2881 u64 64),(R Z7681 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3789⟩,⟨⟨Z1134,(R Z5664 u42 42),Z1134,Z1134⟩,⟨(R Z2186 u74 74),Z6980,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u57 Z3012 57),(R (R Z4465 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1181,(R Z5717 u103 103),Z1181,Z1181⟩,⟨Z2225,(R Z7066 u74 74),Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z398 1),Z5299,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z6078,Z1389,Z1389⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7242,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨(R u79 Z739 79),Z5452,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1593 79),Z6494,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2751 117),(R Z7521 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3645⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5616 u32 32) u42 42) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z6806,Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R Z7747 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5143 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5765 u42 42) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z7112 u74 74),Z2295,Z2295⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6174,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2611,(R Z7292 u64 64),Z2611,Z2611⟩,Z3469⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1738 u36 36) u42 42),Z6570,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u117 Z2783 117),(R Z7596 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3721⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2033,(R Z6877 u64 64),Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R Z7807 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,Z5795,Z1305,Z1305⟩,⟨(R u46 Z2362 46),(R Z7152 u74 74),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3263⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5361,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1495,Z6298,Z1495,Z1495⟩,⟨Z2673,Z7409,Z2673,Z2673⟩,Z3531⟩,⟨⟨Z859,(R Z5568 u112 112),Z859,Z859⟩,⟨(R Z1790 u36 36),(R Z6671 u64 64),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u53 Z2822 53),Z7658,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3754⟩,⟨⟨Z1114,(R (R Z5648 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z6934,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2978 121),(R Z7852 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R (R Z4429 u32 32) u42 42) u96 96)⟩⟩,⟨⟨⟨(R u79 Z321 79),(R Z5260 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1344,Z5970,Z1344,Z1344⟩,⟨Z2439,(R Z7187 u64 64),Z2439,Z2439⟩,Z3353⟩,⟨⟨(R u78 Z681 78),Z5407,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1534 78),Z6378,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2729 53),Z7462,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3586⟩,⟨⟨Z928,(R (R (R Z5600 u32 32) u96 96) u103 103),Z928,Z928⟩,⟨(R u53 Z1879 53),(R (R Z6747 u64 64) u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2893,Z7695,Z2893,Z2893⟩,Z3806⟩,⟨⟨Z1146,(R (R Z5669 u42 42) u124 124),Z1146,Z1146⟩,⟨Z2191,(R Z7000 u64 64),Z2191,Z2191⟩,(R u121 Z3036 121),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1195,(R Z5730 u103 103),Z1195,Z1195⟩,⟨Z2238,(R Z7076 u74 74),Z2238,Z2238⟩,Z3158⟩,⟨⟨(R u65 Z428 65),(R (R Z5314 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z6106 u74 74),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7255,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩,⟨⟨(R u79 Z743 79),Z5486,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1597,(R Z6529 u64 64),Z1597,Z1597⟩,⟨(R u53 Z2755 53),Z7544,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3680⟩,⟨⟨(R u4 Z984 4),(R (R Z5620 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1974 u110 110),Z6824,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),Z7757,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5152 u42 42),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5771 u42 42) u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2304 46),(R (R Z7117 u64 64) u74 74),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3237⟩,⟨⟨(R u4 Z551 4),(R (R Z5346 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z6226,(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2635,(R Z7342 u64 64),Z2635,Z2635⟩,Z3473⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5525 u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1744,Z6610,Z1744,Z1744⟩,⟨(R u117 Z2787 117),Z7621,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3727⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R Z6889 u74 74),Z2046,Z2046⟩,⟨(R u121 Z2942 121),(R Z7822 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3884⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5241 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1313,(R Z5821 u112 112),Z1313,Z1313⟩,⟨Z2402,(R Z7160 u74 74),Z2402,Z2402⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5368 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,⟨Z2681,Z7423,Z2681,Z2681⟩,Z3550⟩,⟨⟨Z887,(R (R (R Z5588 u32 32) u42 42) u96 96),Z887,Z887⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6682,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u117 Z2843 117),(R Z7666 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3775⟩,⟨⟨Z1123,(R (R Z5652 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2121 121),(R Z6945 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2982 121),(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z5266 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1358,Z6022,Z1358,Z1358⟩,⟨(R (R Z2448 u103 103) u112 112),Z7200,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3372⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R (R Z5432 u32 32) u96 96) u103 103),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1544,Z6409,Z1544,Z1544⟩,⟨(R u53 Z2736 53),Z7476,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3594⟩,⟨⟨Z941,(R (R (R Z5604 u32 32) u96 96) u103 103),Z941,Z941⟩,⟨(R u117 Z1907 117),Z6753,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2901,Z7703,Z2901,Z2901⟩,Z3827⟩,⟨⟨Z1160,Z5685,Z1160,Z1160⟩,⟨Z2198,(R Z7026 u64 64),Z2198,Z2198⟩,(R u121 Z3040 121),(R Z5078 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5130,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1212,(R Z5741 u103 103),Z1212,Z1212⟩,⟨Z2248,(R Z7087 u74 74),Z2248,Z2248⟩,Z3197⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5320 u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1403,(R Z6129 u74 74),Z1403,Z1403⟩,⟨Z2560,(R Z7264 u64 64),Z2560,Z2560⟩,Z3425⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u1 Z1663 1),Z6541,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2759 53),(R Z7566 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3686⟩,⟨⟨(R u4 Z990 4),(R (R Z5624 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z6838 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z7767 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5184 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),(R (R Z5776 u42 42) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u110 110),(R Z7131 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3245⟩,⟨⟨(R u4 Z560 4),(R (R Z5350 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1455,Z6238,Z1455,Z1455⟩,⟨Z2661,Z7368,Z2661,Z2661⟩,Z3493⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5536 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u100 Z1752 100),Z6630,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u53 Z2808 53),(R Z7632 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3735⟩,⟨⟨Z1088,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R (R Z6900 u64 64) u74 74),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2946,Z7835,Z2946,Z2946⟩,(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z5245 u32 32) u96 96),Z264,Z264⟩,⟨Z1325,(R Z5835 u124 124),Z1325,Z1325⟩,⟨Z2407,(R Z7165 u74 74),Z2407,Z2407⟩,Z3319⟩,⟨⟨(R u78 Z631 78),(R Z5381 u42 42),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1509,Z6330,Z1509,Z1509⟩,⟨(R u100 Z2698 100),(R Z7433 u64 64),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3568⟩,⟨⟨Z899,(R (R Z5592 u32 32) u96 96),Z899,Z899⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6714,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2859,Z7675,Z2859,Z2859⟩,Z3783⟩,⟨⟨Z1127,(R Z5658 u103 103),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6971,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3002 57),(R (R (R Z4457 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z5276 u42 42),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1367,Z6046,Z1367,Z1367⟩,⟨Z2459,Z7213,Z2459,Z2459⟩,Z3378⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z5436 u32 32) u96 96) u112 112),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1553,Z6453,Z1553,Z1553⟩,⟨(R u117 Z2740 117),(R Z7482 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3620⟩,⟨⟨Z958,(R (R (R Z5608 u32 32) u42 42) u96 96),Z958,Z958⟩,⟨Z1924,Z6767,Z1924,Z1924⟩,⟨Z2905,Z7715,Z2905,Z2905⟩,Z3832⟩,⟨⟨Z1165,Z5696,Z1165,Z1165⟩,⟨Z2213,(R Z7038 u74 74),Z2213,Z2213⟩,(R Z3073 u64 64),Z5090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5117 u32 32) u42 42) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1178,(R (R Z5712 u42 42) u103 103),Z1178,Z1178⟩,⟨Z2221,(R (R Z7052 u64 64) u74 74),Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z389 1),Z5290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z6066,Z1375,Z1375⟩,⟨(R u46 Z2469 46),Z7232,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3386⟩,⟨⟨(R u79 Z736 79),(R (R Z5441 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1590,Z6486,Z1590,Z1590⟩,⟨(R u117 Z2747 117),(R Z7511 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3641⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5613 u32 32) u42 42) u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1947,Z6794,Z1947,Z1947⟩,⟨Z2910,(R Z7731 u64 64),Z2910,Z2910⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5137,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,(R (R Z5761 u42 42) u112 112),Z1235,Z1235⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7107 u74 74),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z518 u15 15),(R Z5333 u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1417 u32 32),(R Z6150 u74 74),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2607,(R Z7282 u64 64),Z2607,Z2607⟩,Z3443⟩,⟨⟨(R u79 Z752 79),(R (R Z5515 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z6561,Z1712,Z1712⟩,⟨(R u117 Z2780 117),Z7586,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3716⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,(R Z6862 u64 64),Z2003,Z2003⟩,⟨(R u121 Z2934 121),(R Z7795 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5222 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z5786 u42 42) u124 124),Z1299,Z1299⟩,⟨(R u46 Z2350 46),(R (R Z7144 u64 64) u74 74),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3259⟩,⟨⟨Z599,Z5357,Z599,Z599⟩,⟨Z1472,Z6274,Z1472,Z1472⟩,⟨Z2667,(R Z7396 u64 64),Z2667,Z2667⟩,Z3527⟩,⟨⟨(R u65 Z845 65),(R Z5552 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),Z6666,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u53 Z2819 53),Z7650,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3746⟩,⟨⟨Z1101,(R (R Z5645 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u57 Z2099 57),Z6911,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2953 57),Z7846,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5254,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1339 u74 74),(R Z5848 u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2418,Z7176,Z2418,Z2418⟩,Z3341⟩,⟨⟨(R u79 Z640 79),Z5403,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1531,Z6361,Z1531,Z1531⟩,⟨(R u53 Z2723 53),Z7448,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3582⟩,⟨⟨(R Z915 u66 66),(R (R Z5597 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z6736 u74 74),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R Z2883 u64 64),(R Z7686 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3801⟩,⟨⟨Z1135,(R (R Z5665 u42 42) u112 112),Z1135,Z1135⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6981 u64 64),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R u57 Z3013 57),(R (R Z4467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5121 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R Z5723 u103 103),Z1182,Z1182⟩,⟨Z2233,(R (R Z7067 u64 64) u74 74),Z2233,Z2233⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z405 1),Z5303,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7246,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨(R u79 Z740 79),(R Z5456 u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1594,Z6502,Z1594,Z1594⟩,⟨(R u117 Z2752 117),Z7525,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3647⟩,⟨⟨(R u4 Z978 4),(R (R Z5617 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1971 u110 110),Z6821,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7753 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5146 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1265 121),(R Z5766 u42 42),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),(R Z7113 u74 74),(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z538 79),(R (R Z5343 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6193,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2613,Z7305,Z2613,Z2613⟩,Z3470⟩,⟨⟨(R u79 Z756 79),(R (R Z5519 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u100 Z1739 100),Z6578,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2784 117),Z7599,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3722⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2038,(R Z6882 u64 64),Z2038,Z2038⟩,⟨(R u121 Z2939 121),(R Z7816 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3881⟩⟩,⟨⟨⟨Z225,(R (R Z5238 u32 32) u96 96),Z225,Z225⟩,⟨Z1310,(R Z5800 u112 112),Z1310,Z1310⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z7156 u74 74),(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3292⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5365 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1496,Z6302,Z1496,Z1496⟩,⟨Z2675,Z7411,Z2675,Z2675⟩,Z3534⟩,⟨⟨Z864,(R Z5570 u112 112),Z864,Z864⟩,⟨(R u100 Z1799 100),(R Z6672 u64 64),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2833 117),(R Z7659 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3756⟩,⟨⟨Z1116,(R (R Z5649 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z6935,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2979 121),(R (R (R Z4431 u32 32) u42 42) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u103 103),(R (R Z5261 u103 103) u112 112),(R (R (R Z330 u67 67) u72 72) u103 103),(R (R (R Z330 u67 67) u72 72) u103 103)⟩,⟨Z1346,Z5989,Z1346,Z1346⟩,⟨(R u79 Z2440 79),Z7190,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3355⟩,⟨⟨(R u78 Z686 78),Z5408,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,Z6381,Z1535,Z1535⟩,⟨(R u53 Z2731 53),Z7466,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3589⟩,⟨⟨Z935,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z935,Z935⟩,⟨(R u53 Z1885 53),Z6749,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2895,(R Z7696 u64 64),Z2895,Z2895⟩,Z3808⟩,⟨⟨Z1151,(R Z5670 u42 42),Z1151,Z1151⟩,⟨Z2193,Z7007,Z2193,Z2193⟩,(R u121 Z3037 121),(R (R Z5075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5125 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z5731 u103 103),Z1198,Z1198⟩,⟨Z2239,(R Z7080 u74 74),Z2239,Z2239⟩,(R u46 Z3177 46)⟩,⟨⟨(R Z436 u74 74),Z5315,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1394,(R Z6110 u74 74),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R u79 Z744 79),(R Z5492 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1598 79),Z6533,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2756 53),Z7555,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3682⟩,⟨⟨(R u4 Z986 4),(R (R Z5621 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1975 u110 110),Z6827,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7758 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3863⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R (R Z5154 u42 42) u124 124),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u121 Z1274 121),(R (R Z5772 u42 42) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,(R Z7122 u74 74),Z2308,Z2308⟩,Z3242⟩,⟨⟨(R u4 Z554 4),(R (R Z5347 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z6229 u64 64),Z1447,Z1447⟩,⟨Z2639,Z7351,Z2639,Z2639⟩,Z3488⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5528,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1746,Z6618,Z1746,Z1746⟩,⟨(R u117 Z2788 117),(R Z7622 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3729⟩,⟨⟨Z1070,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1070,Z1070⟩,⟨Z2050,(R Z6893 u74 74),Z2050,Z2050⟩,⟨(R u121 Z2943 121),(R Z7831 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3885⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5242 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1314,(R Z5822 u112 112),Z1314,Z1314⟩,⟨Z2403,(R Z7161 u74 74),Z2403,Z2403⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5370 u103 103) u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨Z2684,Z7426,Z2684,Z2684⟩,Z3563⟩,⟨⟨Z888,(R (R Z5589 u32 32) u96 96),Z888,Z888⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z6705 u64 64),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u117 Z2845 117),Z7667,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3776⟩,⟨⟨Z1124,(R Z5655 u103 103),Z1124,Z1124⟩,⟨(R u121 Z2123 121),Z6964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z5269 u42 42),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1363,(R Z6030 u74 74),Z1363,Z1363⟩,⟨(R u46 Z2455 46),(R Z7201 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3373⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R (R Z5433 u32 32) u42 42) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u78 Z1545 78),Z6418,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2737 117),Z7477,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3596⟩,⟨⟨Z942,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z942,Z942⟩,⟨(R u117 Z1914 117),Z6758,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2902,(R Z7704 u64 64),Z2902,Z2902⟩,Z3828⟩,⟨⟨Z1161,Z5686,Z1161,Z1161⟩,⟨Z2207,(R Z7030 u64 64),Z2207,Z2207⟩,(R u121 Z3041 121),(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5131 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5745 u103 103),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2252,(R Z7089 u74 74),Z2252,Z2252⟩,Z3199⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5321,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1404,(R Z6130 u74 74),Z1404,Z1404⟩,⟨Z2576,Z7266,Z2576,Z2576⟩,Z3427⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1689 65),Z6542,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2760 53),Z7567,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3689⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R Z6847 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2929 57),(R Z7768 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5193,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R Z5777 u42 42),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u110 110),(R Z7135 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3246⟩,⟨⟨(R u4 Z561 4),(R (R Z5351 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1461,Z6250,Z1461,Z1461⟩,⟨Z2662,(R Z7369 u64 64),Z2662,Z2662⟩,Z3495⟩,⟨⟨Z811,(R Z5538 u103 103),Z811,Z811⟩,⟨Z1755,Z6642,Z1755,Z1755⟩,⟨(R u53 Z2809 53),Z7637,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3737⟩,⟨⟨Z1090,(R (R Z5641 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u100 Z2068 100),Z6902,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2947 57),(R Z7836 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4175⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5246 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1335 u74 74),Z5837,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2409,(R (R Z7166 u64 64) u74 74),Z2409,Z2409⟩,Z3323⟩,⟨⟨(R u78 Z633 78),(R Z5390 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,Z6338,Z1518,Z1518⟩,⟨(R u100 Z2704 100),Z7438,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3570⟩,⟨⟨Z908,(R (R Z5593 u32 32) u96 96),Z908,Z908⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6716,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2872,Z7676,Z2872,Z2872⟩,Z3784⟩,⟨⟨Z1128,(R (R Z5660 u103 103) u124 124),Z1128,Z1128⟩,⟨(R Z2183 u110 110),Z6973,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z3003 57),(R (R (R Z4459 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5277,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,Z6050,Z1368,Z1368⟩,⟨Z2461,Z7221,Z2461,Z2461⟩,Z3380⟩,⟨⟨(R u79 Z732 79),(R (R Z5437 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1564,Z6462,Z1564,Z1564⟩,⟨(R u117 Z2741 117),Z7486,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3632⟩,⟨⟨Z961,(R (R (R Z5609 u32 32) u42 42) u96 96),Z961,Z961⟩,⟨(R u46 Z1935 46),Z6781,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2906,Z7721,Z2906,Z2906⟩,Z3833⟩,⟨⟨Z1166,Z5700,Z1166,Z1166⟩,⟨Z2214,(R Z7041 u74 74),Z2214,Z2214⟩,(R Z3074 u64 64),Z5094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5118 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1179,(R (R (R Z5714 u42 42) u103 103) u124 124),Z1179,Z1179⟩,⟨Z2222,(R Z7056 u74 74),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z392 1),(R Z5294 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,Z6070,Z1381,Z1381⟩,⟨Z2472,Z7233,Z2472,Z2472⟩,Z3388⟩,⟨⟨(R u79 Z737 79),(R (R Z5442 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1591 79),(R Z6490 u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u117 Z2748 117),Z7516,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3642⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,Z6798,Z1954,Z1954⟩,⟨Z2911,(R Z7732 u64 64),Z2911,Z2911⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5140 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5762 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2270 100),(R Z7110 u74 74),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z519 u15 15),(R (R Z5340 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1419 u32 32),(R Z6162 u74 74),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2608,(R Z7286 u64 64),Z2608,Z2608⟩,Z3445⟩,⟨⟨(R u79 Z753 79),(R (R Z5516 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6562,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u117 Z2781 117),(R Z7587 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3718⟩,⟨⟨(R u117 Z1058 117),(R (R Z5630 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,Z6872,Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R Z7796 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5235 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,(R (R Z5787 u42 42) u124 124),Z1300,Z1300⟩,⟨(R u46 Z2351 46),(R Z7146 u74 74),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3260⟩,⟨⟨Z618,Z5358,Z618,Z618⟩,⟨Z1473,Z6286,Z1473,Z1473⟩,⟨Z2668,(R Z7397 u64 64),Z2668,Z2668⟩,Z3528⟩,⟨⟨(R u65 Z849 65),(R Z5559 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R Z6669 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u53 Z2820 53),(R Z7651 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3750⟩,⟨⟨Z1102,(R (R Z5646 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u57 Z2100 57),Z6915,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R Z7847 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨Z304,Z5256,Z304,Z304⟩,⟨(R Z1340 u74 74),(R Z5852 u112 112),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2423 u15 15),Z7182,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3351⟩,⟨⟨(R u79 Z641 79),Z5404,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1532 78),Z6362,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2725 53),Z7450,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3583⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1871,(R Z6742 u74 74),Z1871,Z1871⟩,⟨(R Z2884 u64 64),(R Z7687 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3803⟩,⟨⟨Z1137,(R Z5666 u42 42),Z1137,Z1137⟩,⟨(R (R Z2188 u74 74) u110 110),Z6990,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R u57 Z3014 57),(R (R Z4561 u42 42) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5122 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1186,(R Z5724 u103 103),Z1186,Z1186⟩,⟨Z2234,(R Z7070 u74 74),Z2234,Z2234⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z424 65),Z5305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z6090,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩,⟨⟨(R u79 Z741 79),(R Z5471 u42 42),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1595 79),Z6510,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2753,(R Z7530 u64 64),Z2753,Z2753⟩,Z3651⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u110 110),Z6822,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2918 57),Z7754,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5148 u42 42),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 Z1268 121),(R (R Z5768 u42 42) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2299 46),(R Z7115 u74 74),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5344 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6202,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2623,Z7330,Z2623,Z2623⟩,Z3471⟩,⟨⟨(R u79 Z757 79),(R (R Z5520 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1740 100),Z6602,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u117 Z2785 117),Z7603,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3725⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R Z6883 u64 64),Z2040,Z2040⟩,⟨(R u121 Z2940 121),(R Z7817 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3882⟩⟩,⟨⟨⟨Z228,(R (R Z5239 u32 32) u96 96),Z228,Z228⟩,⟨Z1311,(R Z5801 u112 112),Z1311,Z1311⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),(R (R Z7157 u64 64) u74 74),(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5366 u103 103) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1497,Z6306,Z1497,Z1497⟩,⟨Z2677,Z7417,Z2677,Z2677⟩,Z3540⟩,⟨⟨Z882,(R Z5571 u112 112),Z882,Z882⟩,⟨Z1805,Z6677,Z1805,Z1805⟩,⟨(R u117 Z2834 117),Z7661,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3762⟩,⟨⟨Z1119,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨(R u121 Z2117 121),Z6940,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2980 121),(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z5262 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨(R u79 Z2443 79),Z7191,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3357⟩,⟨⟨(R u78 Z692 78),(R (R Z5418 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),Z6382,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2732 53),Z7468,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3591⟩,⟨⟨Z938,(R (R (R Z5602 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨(R u117 Z1903 117),Z6750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2899,Z7699,Z2899,Z2899⟩,Z3823⟩,⟨⟨Z1157,(R Z5680 u112 112),Z1157,Z1157⟩,⟨Z2194,(R Z7008 u64 64),Z2194,Z2194⟩,(R u121 Z3038 121),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5126 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1206 u32 32),(R (R Z5736 u103 103) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2241,(R (R Z7081 u64 64) u74 74),Z2241,Z2241⟩,(R u46 Z3178 46)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5316 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1396,(R Z6114 u74 74),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7259,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨(R u79 Z745 79),(R Z5493 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1599 79),Z6537,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2757 53),(R Z7556 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3683⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1976 u110 110),(R Z6828 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),Z7760,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3864⟩⟩,⟨⟨⟨Z175,(R Z5176 u112 112),Z175,Z175⟩,⟨(R u121 Z1276 121),(R Z5774 u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2321,(R Z7126 u74 74),Z2321,Z2321⟩,Z3243⟩,⟨⟨(R u4 Z555 4),(R (R Z5348 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z6232 u64 64),Z1450,Z1450⟩,⟨Z2658,(R Z7352 u64 64),Z2658,Z2658⟩,Z3489⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5534 u103 103),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u100 Z1749 100),Z6622,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u117 Z2789 117),Z7630,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3732⟩,⟨⟨Z1076,(R (R Z5638 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z2052 u36 36),(R Z6895 u74 74),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2944 121),(R Z7832 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5243 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1315,Z5826,Z1315,Z1315⟩,⟨Z2404,(R (R Z7162 u64 64) u74 74),Z2404,Z2404⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5371 u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1505,Z6322,Z1505,Z1505⟩,⟨Z2693,Z7428,Z2693,Z2693⟩,Z3564⟩,⟨⟨Z895,(R (R Z5590 u32 32) u96 96),Z895,Z895⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z6708 u64 64),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u117 Z2847 117),Z7671,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3778⟩,⟨⟨Z1125,(R (R Z5656 u103 103) u112 112),Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z6969,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5270 u42 42) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1364,Z6038,Z1364,Z1364⟩,⟨(R u46 Z2456 46),Z7203,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3375⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5434 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u78 Z1546 78),Z6426,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u117 Z2738 117),(R Z7478 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3603⟩,⟨⟨Z954,(R (R (R Z5606 u32 32) u96 96) u103 103),Z954,Z954⟩,⟨(R u117 Z1917 117),Z6762,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2903,Z7710,Z2903,Z2903⟩,Z3829⟩,⟨⟨Z1163,(R Z5691 u112 112),Z1163,Z1163⟩,⟨Z2210,(R Z7035 u64 64),Z2210,Z2210⟩,Z3067,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5133,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z5751 u103 103) u124 124),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2261,(R Z7093 u74 74),Z2261,Z2261⟩,(R Z3205 u110 110)⟩,⟨⟨Z493,(R Z5324 u124 124),Z493,Z493⟩,⟨Z1409,(R Z6138 u74 74),Z1409,Z1409⟩,⟨Z2581,Z7272,Z2581,Z2581⟩,Z3428⟩,⟨⟨(R u79 Z749 79),(R (R Z5512 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1698 65),Z6545,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),Z7576,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3691⟩,⟨⟨(R u53 Z1032 53),(R (R Z5626 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,Z6854,Z1995,Z1995⟩,⟨(R u121 Z2930 121),(R Z7786 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5195 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1282,(R Z5779 u42 42),Z1282,Z1282⟩,⟨(R Z2345 u110 110),(R (R Z7136 u64 64) u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3247⟩,⟨⟨(R u4 Z563 4),(R Z5352 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z6253,Z1469,Z1469⟩,⟨Z2663,Z7386,Z2663,Z2663⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R Z5540 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u66 66),Z6646,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u53 Z2810 53),Z7641,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3738⟩,⟨⟨Z1093,(R (R Z5642 u32 32) u96 96),Z1093,Z1093⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6903,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u57 Z2948 57),Z7840,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R Z5247 u103 103),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1336,(R Z5838 u112 112),Z1336,Z1336⟩,⟨Z2412,(R Z7170 u74 74),Z2412,Z2412⟩,Z3327⟩,⟨⟨(R u78 Z635 78),(R Z5397 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6342,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2714 u84 84) u124 124),Z7442,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3575⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5594 u32 32) u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6719,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2878,(R Z7677 u64 64),Z2878,Z2878⟩,Z3786⟩,⟨⟨Z1129,(R Z5661 u103 103),Z1129,Z1129⟩,⟨(R (R Z2184 u74 74) u110 110),Z6976,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u57 Z3010 57),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5283,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,Z6058,Z1372,Z1372⟩,⟨Z2463,Z7225,Z2463,Z2463⟩,Z3382⟩,⟨⟨(R u79 Z733 79),(R (R Z5438 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1566,Z6469,Z1566,Z1566⟩,⟨(R u117 Z2742 117),(R Z7487 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3633⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u112 112),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1937,Z6782,Z1937,Z1937⟩,⟨Z2907,(R Z7722 u64 64),Z2907,Z2907⟩,Z3835⟩,⟨⟨Z1172,Z5703,Z1172,Z1172⟩,⟨Z2216,(R Z7042 u74 74),Z2216,Z2216⟩,(R Z3075 u64 64),(R (R Z5102 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5119 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1180,(R (R Z5715 u42 42) u103 103),Z1180,Z1180⟩,⟨Z2224,(R Z7062 u74 74),Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z396 1),(R Z5296 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,Z6074,Z1388,Z1388⟩,⟨(R Z2479 u64 64),(R Z7237 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3390⟩,⟨⟨(R u79 Z738 79),(R Z5451 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1592,Z6493,Z1592,Z1592⟩,⟨(R u117 Z2750 117),Z7520,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3644⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5615 u32 32) u42 42) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z6804,Z1963,Z1963⟩,⟨(R u57 Z2914 57),(R Z7740 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5142 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5763 u42 42),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z7111 u74 74),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R u79 Z531 79),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1420 u32 32),(R (R Z6168 u64 64) u74 74),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2610,(R Z7291 u64 64),Z2610,Z2610⟩,Z3446⟩,⟨⟨(R u79 Z754 79),(R (R Z5517 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6568 u64 64),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u117 Z2782 117),Z7595,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3719⟩,⟨⟨(R u117 Z1059 117),(R (R Z5631 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2032,(R Z6873 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2937 121),Z7806,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R Z5788 u42 42),Z1302,Z1302⟩,⟨(R u46 Z2356 46),(R Z7150 u74 74),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3261⟩,⟨⟨Z619,(R Z5360 u124 124),Z619,Z619⟩,⟨Z1487,Z6294,Z1487,Z1487⟩,⟨Z2671,Z7399,Z2671,Z2671⟩,Z3530⟩,⟨⟨(R u65 Z851 65),Z5564,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u36 36),(R Z6670 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u53 Z2821 53),Z7654,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3753⟩,⟨⟨Z1113,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1113,Z1113⟩,⟨(R u57 Z2102 57),(R Z6916 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2977 121),(R Z7848 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R (R Z4427 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z306 u15 15),(R Z5259 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1341,(R Z5854 u124 124),Z1341,Z1341⟩,⟨(R Z2425 u15 15),Z7186,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3352⟩,⟨⟨(R u78 Z680 78),Z5406,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,Z6370,Z1533,Z1533⟩,⟨(R u53 Z2726 53),(R Z7452 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3585⟩,⟨⟨Z917,(R (R (R Z5599 u32 32) u96 96) u103 103),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z6746 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2885 u64 64),Z7691,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3805⟩,⟨⟨Z1143,(R Z5667 u42 42),Z1143,Z1143⟩,⟨Z2189,(R Z6991 u64 64),Z2189,Z2189⟩,(R u57 Z3015 57),(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5123 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1192,(R Z5726 u103 103),Z1192,Z1192⟩,⟨Z2236,(R Z7071 u74 74),Z2236,Z2236⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z427 65),Z5313,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z6094,Z1392,Z1392⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7251,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩,⟨⟨(R u79 Z742 79),(R Z5472 u42 42),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1596 79),Z6526,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u53 Z2754 53),Z7537,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3675⟩,⟨⟨(R u4 Z982 4),(R (R Z5619 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z6823,Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z7756,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5151 u42 42),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),(R (R Z5769 u42 42) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2302 46),(R Z7116 u74 74),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z6210,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2634,Z7341,Z2634,Z2634⟩,Z3472⟩,⟨⟨Z758,(R Z5521 u103 103),Z758,Z758⟩,⟨Z1743,Z6606,Z1743,Z1743⟩,⟨(R u117 Z2786 117),Z7616,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3726⟩,⟨⟨(R u117 Z1067 117),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,(R Z6886 u74 74),Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z7818,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3883⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1312,Z5816,Z1312,Z1312⟩,⟨Z2401,(R Z7158 u74 74),Z2401,Z2401⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5367 u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1498,Z6309,Z1498,Z1498⟩,⟨Z2679,Z7421,Z2679,Z2679⟩,Z3545⟩,⟨⟨Z885,(R (R (R Z5587 u32 32) u96 96) u103 103),Z885,Z885⟩,⟨(R (R Z1817 u67 67) u103 103),Z6678,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u117 Z2836 117),Z7665,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3763⟩,⟨⟨Z1121,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6944,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2981 121),(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z5263 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨(R u79 Z2446 79),Z7196,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3359⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z5431 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u78 Z1543 78),Z6394,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2735 53),Z7474,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3593⟩,⟨⟨Z940,(R (R (R Z5603 u32 32) u96 96) u103 103),Z940,Z940⟩,⟨(R u117 Z1905 117),Z6752,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2900,Z7702,Z2900,Z2900⟩,Z3826⟩,⟨⟨Z1158,(R Z5684 u124 124),Z1158,Z1158⟩,⟨Z2196,(R Z7021 u64 64),Z2196,Z2196⟩,(R u121 Z3039 121),(R Z5077 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5127 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1207 u32 32),(R (R Z5737 u103 103) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,(R Z7083 u74 74),Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z464 u42 42),Z5319,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1398,(R Z6126 u74 74),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7263,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨(R u79 Z746 79),(R (R Z5509 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1601 u96 96),Z6538,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2758 53),(R Z7560 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3684⟩,⟨⟨(R u4 Z989 4),(R (R Z5623 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z6837,Z1982,Z1982⟩,⟨(R u57 Z2927 57),(R Z7762 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5178,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1277 121),(R Z5775 u42 42),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R (R Z7127 u64 64) u74 74),Z2334,Z2334⟩,Z3244⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1453,Z6234,Z1453,Z1453⟩,⟨Z2660,(R Z7361 u64 64),Z2660,Z2660⟩,Z3491⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5535 u103 103) u112 112),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u100 Z1750 100),(R Z6626 u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u53 Z2807 53),(R Z7631 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3733⟩,⟨⟨Z1087,(R (R Z5639 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z2053 u36 36),(R Z6899 u74 74),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2945 121),Z7834,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1319,Z5830,Z1319,Z1319⟩,⟨Z2406,(R Z7164 u74 74),Z2406,Z2406⟩,Z3317⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5379 u42 42) u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1507,Z6326,Z1507,Z1507⟩,⟨(R u100 Z2695 100),Z7432,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3566⟩,⟨⟨Z897,(R (R (R Z5591 u32 32) u96 96) u112 112),Z897,Z897⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z6710 u64 64),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R Z2857 u103 103),(R Z7672 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3780⟩,⟨⟨Z1126,(R Z5657 u103 103),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z6970 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3001 57),(R (R Z4449 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z5275 u42 42),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1365,Z6042,Z1365,Z1365⟩,⟨(R u46 Z2458 46),Z7204,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3376⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z5435 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1548 u96 96),Z6442,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u117 Z2739 117),Z7480,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3613⟩,⟨⟨Z956,(R (R (R Z5607 u32 32) u96 96) u103 103),Z956,Z956⟩,⟨(R Z1919 u103 103),(R Z6763 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2904,(R Z7711 u64 64),Z2904,Z2904⟩,Z3830⟩,⟨⟨Z1164,(R Z5692 u112 112),Z1164,Z1164⟩,⟨Z2212,(R Z7036 u64 64),Z2212,Z2212⟩,Z3072,(R (R Z5089 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5134,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z5755 u42 42),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7101 u74 74),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3206⟩,⟨⟨(R Z514 u15 15),(R (R Z5327 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1410,(R Z6142 u74 74),Z1410,Z1410⟩,⟨Z2582,Z7276,Z2582,Z2582⟩,Z3430⟩,⟨⟨(R u79 Z750 79),(R (R Z5513 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1700 65),Z6549,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2762 53),(R Z7577 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3692⟩,⟨⟨(R u53 Z1038 53),(R (R Z5627 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z6857,Z1998,Z1998⟩,⟨(R u121 Z2932 121),Z7788,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5201 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R (R Z5780 u42 42) u124 124),Z1288,Z1288⟩,⟨(R Z2346 u110 110),(R Z7139 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3256⟩,⟨⟨(R u4 Z564 4),Z5355,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z6262,Z1470,Z1470⟩,⟨Z2665,(R Z7387 u64 64),Z2665,Z2665⟩,Z3500⟩,⟨⟨(R u65 Z840 65),(R Z5549 u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,⟨(R u53 Z2817 53),(R Z7642 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3741⟩,⟨⟨Z1097,(R (R Z5643 u32 32) u96 96),Z1097,Z1097⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R Z7841 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨Z281,Z5250,Z281,Z281⟩,⟨(R Z1337 u74 74),(R Z5841 u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2413,(R (R Z7171 u64 64) u74 74),Z2413,Z2413⟩,Z3331⟩,⟨⟨(R u79 Z637 79),(R Z5401 u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6350,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u53 Z2721 53),(R Z7443 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3577⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6725,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R Z2880 u64 64),Z7679,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3787⟩,⟨⟨Z1132,(R Z5663 u42 42),Z1132,Z1132⟩,⟨(R (R Z2185 u74 74) u110 110),Z6977,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R u57 Z3011 57),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z5285 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z6061,Z1373,Z1373⟩,⟨(R u46 Z2465 46),Z7227,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3384⟩,⟨⟨(R u79 Z734 79),(R (R Z5439 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1568,Z6470,Z1568,Z1568⟩,⟨(R u117 Z2744 117),(R Z7488 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3635⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5611 u32 32) u42 42) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u46 Z1939 46),Z6787,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2908,Z7724,Z2908,Z2908⟩,Z3837⟩,⟨⟨Z1176,(R Z5705 u124 124),Z1176,Z1176⟩,⟨Z2219,(R Z7047 u74 74),Z2219,Z2219⟩,Z3076,(R (R Z5115 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26609 ok26609)
