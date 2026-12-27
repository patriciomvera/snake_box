import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1384613) (lf 102266795671606) (lf 1384613) (lf 1384613)) (node (lf 8707800064226900869260) (lf 8855473103149164445786) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 972867685371576356) (lf 892971) (lf 892971))) (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262308438036) (lf 1022439171270885398) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1085498367919587504) (lf 8191327260602071187536) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 1035923580867362862) (lf 1220629) (lf 1220629)) (node (lf 2039991) (lf 8043600170231632674868) (lf 2039991) (lf 2039991)) (node (lf 1126021967331868826) (lf 15235334214) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1693419988264583272)) (node (node (lf 158336117121048) (lf 1026943869403299936) (lf 158336117121048) (lf 158336117121048)) (node (lf 47834057990211) (lf 1135030263882711098) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139018789) (lf 6493947549655459119124) (lf 57731139018789) (lf 57731139018789)) (lf 3227927))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 126456320278586) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 9372063007504822370404) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 122056931524646) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 11543814188) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 8043699245025388494892) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 124805307924512) (lf 135804250415303) (lf 135804250415303)) (lf 2056439)) (node (node (lf 819738705199775878) (lf 963870384741597238) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126004372998078618) (lf 138550545334324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 15235530846) (lf 52232909938767) (lf 52232909938767)) (lf 2056379)) (node (node (lf 12013838499) (lf 138553901228134) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1135026966555738188) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 127553281785876) (lf 57731273252903) (lf 57731273252903)) (lf 3260709))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 15033172046) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 1022431474018287628) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 972885277557686332) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 15301910628) (lf 2214731789) (lf 2214731789)) (node (lf 33538661834773) (lf 9371927868729675431980) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288983) (lf 1022425978204897318) (lf 6510288983) (lf 6510288983)) (lf 7852564533)) (node (node (lf 1253525) (lf 138550948438074) (lf 1253525) (lf 1253525)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 9395732492) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 8412490009117514285188) (lf 11543363628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 1008923970718318670) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 96767358402586) (lf 66528037642343) (lf 66528037642343)) (lf 3522869))) (node (node (node (lf 1187973) (lf 3506539) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 136354072559706) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 122058542137406) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 819749699107340332) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1135007173332877358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008925627905540248) (lf 118753900298300) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8523800631)) (node (node (lf 14698373275) (lf 138552156414028) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 9371927874227233570870) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 90169483231246) (lf 123709622460577) (lf 123709622460577)) (lf 3326217)) (node (node (lf 127005875364007) (lf 119858445107246) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140421) (lf 139654889193550) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803301) (lf 936836689597956128) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 1908905) (lf 119858981978166) (lf 1908905) (lf 1908905)) (node (lf 52232238784583) (lf 9372063002007264231514) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 107763145932836) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 1022435873004388378) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 122059750096976) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147925139) (lf 138550143131694) (lf 12147925139) (lf 12147925139)) (node (lf 16711590057) (lf 8043618184630142189620) (lf 16711590057) (lf 16711590057)) (node (lf 6510321755) (lf 1044959922079203408) (lf 6510321755) (lf 6510321755)) (lf 16712130777)) (node (node (lf 1319065) (lf 1035953267681312868) (lf 1319065) (lf 1319065)) (node (lf 118210990497987) (lf 1144052856300486714) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076771388835266596) (lf 90169885884436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1135043461646319728) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056363) (lf 104465416306736) (lf 2056363) (lf 2056363))) (node (node (lf 7527046280383705464964) (lf 12214902838) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 963864884029276204) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 10738229280) (lf 122609976631447) (lf 122609976631447)) (lf 2056419)) (node (node (lf 1253401) (lf 1116992772072472630) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 9371909858729212428340) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913153249393756520526) (lf 78074720927756) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 16980590828)) (node (node (lf 1351717) (lf 1144046255673950320) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 8855464088253328293964) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 7674593214670058078230) (lf 128108608413863) (lf 128108608413863)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 16643981390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823225868432) (lf 1044959917515800588) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980484301) (lf 13288128572) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 16107217008) (lf 5436088337) (lf 5436088337)) (node (lf 11363716799950764785684) (lf 1135032461966475308) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967257) (lf 15235072038) (lf 8120967257) (lf 8120967257)) (lf 16712114357)) (node (node (lf 1777817) (lf 963882479503720524) (lf 1777817) (lf 1777817)) (node (lf 140200551833775) (lf 918834384776822838) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 9395994636) (lf 53332690018385) (lf 53332690018385)) (lf 3195139)) (node (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1026940568519524430) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227497) (lf 127553684439066) (lf 62129454227497) (lf 62129454227497)) (lf 3473719))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 131956428636256) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973368901) (lf 891794096724164628) (lf 5973368901) (lf 5973368901)) (node (lf 17114718439) (lf 8560226106682844512324) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570224147) (lf 1080958477495304236) (lf 5570224147) (lf 5570224147)) (node (lf 12282388631) (lf 8043699246124900122670) (lf 12282388631) (lf 12282388631)) (node (lf 1117015867454455960) (lf 1859644) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 17114800375)) (node (node (lf 10805797005) (lf 126452897726542) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 1135033562149208118) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 96766553096206) (lf 123709957996704) (lf 123709957996704)) (lf 3260685)) (node (node (lf 8486322024707362447494) (lf 136351119769646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 59929625468941) (lf 9371954913417183887446) (lf 59929625468941) (lf 59929625468941)) (node (lf 136904835899561) (lf 8191327234213792120864) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 16912924726) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 1135032465456136288) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958125) (lf 96768163708966) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 9371756731943835041836) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 124805307662368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 122060286967896) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 1026919680013271092) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 8265060178308352278580) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927564) (lf 1022439175700070488) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1121531563521933528)) (node (node (lf 1843361) (lf 1117018060839911524) (lf 1843361) (lf 1843361)) (node (lf 1035937878814244998) (lf 8412679180088710447180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134705543946405) (lf 81370034962452) (lf 134705543946405) (lf 134705543946405)) (lf 3211553))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 123158993305676) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461298487312) (lf 1022399588180606988) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194637) (lf 118759067680816) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 13691314252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 8043744281021662281772) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1022435873675477028) (lf 135804116066455) (lf 135804116066455)) (lf 1859763)) (node (node (lf 2214797333) (lf 918836587491065914) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 8855446060660679245876) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 87970325725196) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902529086)) (node (node (lf 88255274414891845003001860) (lf 1144050653250650119) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 8855473095452583051340) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 104463671476246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440943))) (node (node (node (lf 204817) (lf 3408231) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 123159664394326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1022413881966198798) (lf 1728595) (lf 1728595)) (node (lf 8523751535) (lf 122052099670076) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 2064389) (lf 11879456911) (lf 11879456911)) (node (lf 12148170901) (lf 9371981911925203976236) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509769) (lf 96763667775536) (lf 123709622509769) (lf 123709622509769)) (lf 1135043461982748852)) (node (node (lf 1270046982567772170) (lf 1026932871938015239) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819243169) (lf 9371864823832450269238) (lf 12819243169) (lf 12819243169)) (node (lf 53332555800609) (lf 7305586271203111387150) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 16912842796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1144034160575987790) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205353373736) (lf 7674638256163890004000) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3391859) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 126459138850916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5570600981) (lf 1044959918052671508) (lf 5570600981) (lf 5570600981)) (node (lf 62129454063665) (lf 127556503011396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 138550008930348) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 9150566940944269787182) (lf 16577388695) (lf 16577388695)) (node (lf 51133398212635) (lf 124807723843652) (lf 51133398212635) (lf 51133398212635)) (lf 17114783959)) (node (node (lf 87971266199692) (lf 16912539726) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 8412634134196832010298) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 107761669537806) (lf 843875) (lf 843875)) (lf 3244303)) (node (node (lf 7046766631) (lf 112162266251316) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 9372026971011221946454) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 122056528871456) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1135033565236215908) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 7969885243834116915238) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 1022431475360464928) (lf 119311441748119) (lf 119311441748119)) (lf 2056437)) (node (node (lf 10256777044238889312262) (lf 138550545801268) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665754) (lf 9371864822732938641460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 124809468690524) (lf 69825498701915) (lf 69825498701915)) (lf 1007675)) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 107762072190996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359011))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 59927477723149) (lf 16913104972) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178579145) (lf 1022413881831981068) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315497005) (lf 936853181466918972) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 14362402902) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 8412697176895033917484) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 16845668388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121131109)) (node (node (lf 10805780631) (lf 1035930177802911802) (lf 10805780631) (lf 10805780631)) (node (lf 12819325103) (lf 1135032462503346228) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621479638) (lf 7969786150348663422988) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204310257855)) (node (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 9372026965513663807564) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 10067083286) (lf 1908841) (lf 1908841)) (lf 3309873))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 139652339056726) (lf 34637904994343) (lf 34637904994343)) (node (lf 679955) (lf 15234875406) (lf 679955) (lf 679955)) (node (lf 7449927759) (lf 7969885257028256448574) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 17046741118) (lf 14026940557) (lf 14026940557)) (node (lf 1098977826827436180) (lf 1144052855360962604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043033) (lf 15235153968) (lf 136903762043033) (lf 136903762043033)) (lf 8121147479)) (node (node (lf 12550627475) (lf 1117004865827602437) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 6493974567954688507918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211529)) (node (node (lf 127005875314855) (lf 102266258800686) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 1144039658134208590) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803303) (lf 10737909792) (lf 136905372803303) (lf 136905372803303)) (lf 3178813))) (node (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (node (lf 6241689621) (lf 1022425977131155478) (lf 6241689621) (lf 6241689621)) (node (lf 132507191877809) (lf 13288308806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 14161207443) (lf 14161207443)) (node (lf 1499317) (lf 8855473078959908634670) (lf 1499317) (lf 1499317)) (node (lf 104576584825607806998102042) (lf 1022435875957178438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16577650871)) (node (node (lf 10738630796) (lf 1117010364258517078) (lf 10738630796) (lf 10738630796)) (node (lf 1026930679425286276) (lf 1080966172667134010) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 9530212366) (lf 1892579) (lf 1892579)) (lf 3277077)) (node (node (lf 11879653543) (lf 131953475846196) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 8855464095949909688410) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 7969786163542802956324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490125))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 112162400469046) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027697804) (lf 1135033564565127258) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909411) (lf 90166127984676) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 16913399920) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1044959918186889238) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 118761215164496) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3556941843) (lf 1080959577006932014) (lf 3556941843) (lf 3556941843)) (node (lf 1482921) (lf 8855256909476329340980) (lf 1482921) (lf 1482921)) (node (lf 1126021967331803290) (lf 16845946950) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1693419988264583256)) (node (node (lf 158336117121040) (lf 1035951068658057312) (lf 158336117121040) (lf 158336117121040)) (node (lf 56630687948871) (lf 9371954898024021098554) (lf 56630687948871) (lf 56630687948871)) (node (lf 64328745918533) (lf 7674566191972782178324) (lf 64328745918533) (lf 64328745918533)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 131953878499386) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 1144052859119059044) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859787) (lf 127554489745446) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 11678048302) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 8855355984270085161004) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 999887084851019808) (lf 119311441649815) (lf 119311441649815)) (lf 2023651)) (node (node (lf 963853893275631750) (lf 1026920779524898870) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998013082) (lf 1144013269854961716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451415) (lf 16846143582) (lf 69825364451415) (lf 69825364451415)) (lf 139105000128748)) (node (node (lf 11476983971) (lf 138553901244518) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8855446073854818779212) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 7674566193072293806102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 15301640270) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 1022435872064864268) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484325) (lf 107758314094652) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 1135030262943186988) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 1022435873809694758) (lf 8120901719) (lf 8120901719)) (lf 958517)) (node (node (lf 14563877013) (lf 138550948454458) (lf 14563877013) (lf 14563877013)) (node (lf 105015911309487) (lf 1144052855897833524) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051161) (lf 104463000387596) (lf 53332690051161) (lf 53332690051161)) (lf 1148555359906676926)) (node (node (lf 8412526037914533249156) (lf 117659287601196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 138552827101262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 10335256602) (lf 62129454243913) (lf 62129454243913)) (lf 3359031))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 16913219674) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1022408384810631188) (lf 14698569923) (lf 14698569923)) (node (lf 16175194343) (lf 127556100358206) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 837764097616855084) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 9371765740242601426990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570648) (lf 124809065988156) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 7986798679)) (node (node (lf 120409073868947) (lf 1144026463994478597) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 1135030263614275638) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 7674593210272011567118) (lf 123709958062288) (lf 123709958062288)) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 125356003328046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 8265123247394833252438) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 8191291205416773091360) (lf 132506789388489) (lf 132506789388489)) (lf 3490115)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 123157516910646) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1144052858447970394) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 114360215797796) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 17047715966) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1022407286104293408) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 127557308317776) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 138550143148078) (lf 12147957909) (lf 12147957909)) (node (lf 2039977) (lf 1135009372758818868) (lf 2039977) (lf 2039977)) (node (lf 53332555817037) (lf 13959454800) (lf 53332555817037) (lf 53332555817037)) (lf 16712114409)) (node (node (lf 15100813465) (lf 1080989263820882020) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 1026932871938031692) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 96766955749396) (lf 130307766132933) (lf 130307766132933)) (lf 3244315))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 13690847308) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487368) (lf 137999447515168) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1663147) (lf 107763951239216) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 12214919222) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 981879282807193644) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 15235022880) (lf 118211661586583) (lf 118211661586583)) (lf 2056403)) (node (node (lf 1677910037) (lf 138550680002614) (lf 1677910037) (lf 1677910037)) (node (lf 173726931255340) (lf 8412697181293080428596) (lf 173726931255340) (lf 173726931255340)) (node (lf 12913288357932668993614) (lf 6493920523659648335884) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 139105000128748)) (node (node (lf 55528894341157) (lf 1144046255808168048) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 9150611993433217990732) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 96767089967126) (lf 131407143297191) (lf 131407143297191)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 2064462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653840) (lf 15234859020) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16980484269) (lf 13959299132) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 9371972904725949218860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901705) (lf 16845684774) (lf 8120901705) (lf 8120901705)) (lf 16980549861)) (node (node (lf 1269787) (lf 1008918475777507404) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 8412634131997808754742) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018337) (lf 127552744914956) (lf 53332690018337) (lf 53332690018337)) (lf 3227907)) (node (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107553867) (lf 1080983764853276750) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 7674584212968361459744) (lf 66527500738633) (lf 66527500738633)) (lf 3522871))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 136354475212896) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973368853) (lf 1022425976996937748) (lf 5973368853) (lf 5973368853)) (node (lf 16040911023) (lf 114362363281476) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 1116987273641295877) (lf 3422773267) (lf 3422773267)) (node (lf 12819292327) (lf 1035923578652573742) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 1007676) (lf 1794139) (lf 1794139)) (lf 16712130791)) (node (node (lf 10403094669) (lf 136348368306254) (lf 10403094669) (lf 10403094669)) (node (lf 6778560579) (lf 1144052856032051254) (lf 6778560579) (lf 6778560579)) (node (lf 1013431976446263456) (lf 936826793187835918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293453)) (node (node (lf 1384489) (lf 16912859182) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 8486529212276024311894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 118757993938976) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 3959775267) (lf 139650191573046) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 8855473106447699329120) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 855775192826740774) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849681) (lf 7527091331768779194412) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038389123694614) (lf 1022421579755667488) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 14898937948) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 1080962875541815348) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 8412634130898297126964) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1044959922616074328) (lf 1826911) (lf 1826911)) (lf 2056315)) (node (node (lf 15100813465) (lf 138553766739973) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8486466156383682871372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 999880487445430292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244321))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 59927477755949) (lf 125358016593996) (lf 59927477755949) (lf 59927477755949)) (node (lf 101553901350691461298454544) (lf 1022401787203895308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 11811913776) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 1089614) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550856883) (lf 8412679162496524402732) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 124805576359972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1728691)) (node (node (lf 5972893717) (lf 102263507501114) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 1135030263480057908) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 7969732107153134878732) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902398014)) (node (node (lf 99517413499043) (lf 139654889250942) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 9150621000632472748108) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 7969885235038023893014) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457327))) (node (node (node (lf 335889) (lf 3424615) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 131955757547606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 712787) (lf 1022435872199081998) (lf 712787) (lf 712787)) (node (lf 7584211023) (lf 753724) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 2064517) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 1135039059036340268) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 124806381666352) (lf 136904298930391) (lf 136904298930391)) (lf 2023543)) (node (node (lf 1270064574753816586) (lf 1026932874287022156) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1450145) (lf 981884780365332534) (lf 1450145) (lf 1450145)) (node (lf 53332555735073) (lf 7674521152677973508110) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 139649520484396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 138553498271822) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404901) (lf 96767761055776) (lf 132506789404901) (lf 132506789404901)) (lf 3473723))) (node (node (node (lf 1646761) (lf 3424627) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 131956697071716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6241853509) (lf 15234924564) (lf 6241853509) (lf 6241853509)) (node (lf 13577312605488510992464) (lf 8560226107782356140102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 1144008872278605868) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9371927869829187059758) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 15235317828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17114783927)) (node (node (lf 10738679956) (lf 1026938371845161046) (lf 10738679956) (lf 10738679956)) (node (lf 125907840344261) (lf 8855355991966666555450) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 108861181181966) (lf 811075) (lf 811075)) (lf 3260687)) (node (node (lf 7046766629) (lf 117659824472116) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 1144052858179534934) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 127554087092256) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 119859250413626) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 1135039062794436708) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958115) (lf 108862791794726) (lf 1958115) (lf 1958115))) (node (node (lf 9887797121270128132100) (lf 1105925) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686377) (lf 1135009372221947948) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 972865487086747680) (lf 122610110881991) (lf 122610110881991)) (lf 2007267)) (node (node (lf 10256777044238822162438) (lf 1144013270325116980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178115550791936065562) (lf 981883680853704756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 127558583386204) (lf 53332690001999) (lf 53332690001999)) (lf 2072827)) (node (node (lf 87650737709102135901454371) (lf 1080990363466727526) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 8412697194487219961932) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 114359142055956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 139651667968076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353741) (lf 124803965485068) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177957) (lf 972881979022753852) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 14630821978) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 8855419034664868462636) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1022413883576811558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 991349)) (node (node (lf 1253527) (lf 1080966174076698682) (lf 1253527) (lf 1253527)) (node (lf 17114325179) (lf 9371972909123995729972) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940122) (lf 96766418878476) (lf 139653010940122) (lf 139653010940122)) (lf 140203773386943)) (node (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 9372062994310682837068) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 122055857782806) (lf 62129454243941) (lf 62129454243941)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 123159932829786) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 16845488142) (lf 6107619411) (lf 6107619411)) (node (lf 7449927727) (lf 108864402407486) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 7527082325669036064814) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 11812167728) (lf 136904298930377) (lf 136904298930377)) (lf 8121147447)) (node (node (lf 14698111123) (lf 1117004866700378188) (lf 14698111123) (lf 14698111123)) (node (lf 97322144410151951708749891) (lf 8412697182392592056374) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179345) (lf 7674566188674247294990) (lf 123710025179345) (lf 123710025179345)) (lf 3227913)) (node (node (lf 100617059360931) (lf 112161863598126) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 138553900974158) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 104464342564896) (lf 132506789404873) (lf 132506789404873)) (lf 3195197))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365801) (lf 131956831289446) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852498965) (lf 1022431474689376278) (lf 7852498965) (lf 7852498965)) (node (lf 132507057660081) (lf 122059079008326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 918829990421299246) (lf 12013756563) (lf 12013756563)) (node (lf 16711606453) (lf 1135039059170557998) (lf 16711606453) (lf 16711606453)) (node (lf 122610245066907) (lf 124807858061382) (lf 122610245066907) (lf 122610245066907)) (lf 2039929)) (node (node (lf 1318945) (lf 138552827502678) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 8412679170193105797178) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 122055320911886) (lf 1859779) (lf 1859779)) (lf 3293461)) (node (node (lf 1384615) (lf 136351522422836) (lf 1384615) (lf 1384615)) (node (lf 130305886822541) (lf 9150612001129799385178) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 96768029491236) (lf 893027) (lf 893027)) (lf 3440975))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 1450153) (lf 12214452278) (lf 1450153) (lf 1450153)) (node (lf 1062962225558880396) (lf 1135039062123348058) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909387) (lf 11006345252) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 15234940950) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 999913472794525776) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3556974613) (lf 1080959577141149742) (lf 3556974613) (lf 3556974613)) (node (lf 1482905) (lf 1135007173735530548) (lf 1482905) (lf 1482905)) (node (lf 1126020317460381850) (lf 1022435876628267088) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 13872496543863466164312)) (node (node (lf 1297089471455625232) (lf 1144037459110920199) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1135032462905999418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 738671706776043540) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 1135039062928654438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859755) (lf 972874282441343024) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 12080685108) (lf 13758505101) (lf 13758505101)) (node (lf 3557187619) (lf 1135019267826745388) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415255) (lf 1022439171941974048) (lf 135804250415255) (lf 135804250415255)) (lf 2023635)) (node (node (lf 7896026202252887867526) (lf 1035927978779656246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 15571116136) (lf 69825364451407) (lf 69825364451407)) (lf 139105000128748)) (node (node (lf 12013854883) (lf 138554572144647) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 1135030265090670668) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 7674584207470803320854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 1171591) (lf 3391845) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 15435874382) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653896) (lf 124803965747212) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 15906676941) (lf 999906875724562492) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 15435874309) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 9371954890327439704108) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 124805710577702) (lf 66526963769431) (lf 66526963769431)) (lf 16980582645)) (node (node (lf 1319065) (lf 1144016568860000314) (lf 1319065) (lf 1319065)) (node (lf 140200551866551) (lf 8264979114614571089974) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690051153) (lf 107761535320076) (lf 53332690051153) (lf 53332690051153)) (lf 9408965512754617893054)) (node (node (lf 8412526040113556504708) (lf 119858310889516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1144031961552699470) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 114359544709146) (lf 66528037642341) (lf 66528037642341)) (lf 3408183))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 139652607492186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 1022413882368851988) (lf 14698569875) (lf 14698569875)) (node (lf 17114734831) (lf 7674737355146901635140) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 918828890909671468) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 8264979110216524578862) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 15234465852) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 7986798647)) (node (node (lf 981886983751221386) (lf 1144026464464650316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 9371954895824997842998) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 91268994875406) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 126455514972206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 1135026967226826838) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388457) (lf 114359947362336) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 3020251171) (lf 125356540198966) (lf 3020251171) (lf 3020251171)) (node (lf 61029271347279) (lf 8486529217773582450784) (lf 61029271347279) (lf 61029271347279)) (node (lf 1007659) (lf 11006607396) (lf 1007659) (lf 1007659))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849705) (lf 9371729710346070769708) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834326425623) (lf 1022408385615937568) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 999917870841036888) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 918833288956182580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2039961) (lf 918833285265195060) (lf 2039961) (lf 2039961)) (node (lf 6241869901) (lf 15235416144) (lf 6241869901) (lf 6241869901)) (lf 16712114393)) (node (node (lf 1319057) (lf 1080989263955099748) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 1117004865827618892) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 882786895388966932) (lf 134705812644005) (lf 134705812644005)) (lf 3277083))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 117661435084876) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553310987325458780586000) (lf 1022395190134030348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224444023323630321834) (lf 108863462883376) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 12483338298) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550840499) (lf 138550008463404) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022408385884373028) (lf 122609976533143) (lf 122609976533143)) (lf 2056371)) (node (node (lf 2214797335) (lf 138550680018998) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 666609714691473420) (lf 123710025195735) (lf 123710025195735)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 138555109204088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 1135032464113958988) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 10066821142) (lf 135805189808295) (lf 135805189808295)) (lf 3457325))) (node (node (node (lf 139271) (lf 3539301) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 17046683726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898621072) (lf 1022398488803180558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906480301) (lf 118753430536252) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 16644087928) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 8855473077860397006892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901657) (lf 138000520937520) (lf 8120901657) (lf 8120901657)) (lf 16980549813)) (node (node (lf 50031738707987) (lf 1026932871938015237) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564849) (lf 8855355989767643299894) (lf 1564849) (lf 1564849)) (node (lf 53332689952801) (lf 7674512145478718750734) (lf 53332689952801) (lf 53332689952801)) (lf 3260675)) (node (node (lf 56628540203047) (lf 131952938975276) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 1117012562409111630) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642313) (lf 90170691190816) (lf 66528037642313) (lf 66528037642313)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 16913268832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241804357) (lf 1022435872601735188) (lf 6241804357) (lf 6241804357)) (node (lf 17114718383) (lf 118760409858116) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1116987274514333740) (lf 10134659219) (lf 10134659219)) (node (lf 12819292311) (lf 138550142681134) (lf 12819292311) (lf 12819292311)) (node (lf 52233044189211) (lf 2056252) (lf 52233044189211) (lf 52233044189211)) (lf 16712130775)) (node (node (lf 10805747853) (lf 16912523342) (lf 10805747853) (lf 10805747853)) (node (lf 6778626117) (lf 918836583800078394) (lf 6778626117) (lf 6778626117)) (node (lf 123709555343520) (lf 9529950222) (lf 123709555343520) (lf 123709555343520)) (lf 3162383)) (node (node (lf 2751782949) (lf 100067638165556) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 1135032464785047638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 999887084515459104) (lf 136905372803241) (lf 136905372803241)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 112162668904506) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 1135033564967780448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 11140562982) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 1135007173198659628) (lf 11879686313) (lf 11879686313)) (node (lf 122610110882003) (lf 1022424878290599968) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 15570108508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 1116991671687872517) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 32439015923739) (lf 8855355988668131672116) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 14496325720) (lf 53332690034775) (lf 53332690034775)) (lf 1040507)) (node (node (lf 15100813457) (lf 138553767010404) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575462789254) (lf 8855401037858544992332) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003074085041039229092) (lf 9932603412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277089))) (node (node (node (lf 1220741) (lf 3244383) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 131955086458956) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901350691461164236816) (lf 1022407284762116108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 122057602613296) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667176464518) (lf 1105998) (lf 95667176464518) (lf 95667176464518)) (node (lf 12282388643) (lf 8855401020266358947884) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 1044959919126413348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9224480056518695862450)) (node (node (lf 5972959257) (lf 963872583764852794) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 8855464075059188760628) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621479638) (lf 90169349013516) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544365527102)) (node (node (lf 125905692565667) (lf 139654889193479) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 9371981929517390020684) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 108861718052886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569))) (node (node (node (lf 598033) (lf 3457383) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 124804099964942) (lf 745555) (lf 745555)) (node (lf 7584210991) (lf 14898937916) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 2064391) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 9372026947921477763116) (lf 12148056213) (lf 12148056213)) (node (lf 123709622509721) (lf 1044959919931719728) (lf 123709622509721) (lf 123709622509721)) (lf 8523817079)) (node (node (lf 1270064576834265106) (lf 1035940073541779532) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12752126112) (lf 1080963973643878454) (lf 12752126112) (lf 12752126112)) (node (lf 53332287299617) (lf 82472901722126) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 98967723868206) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980235) (lf 1144037459110920270) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 855771894291857440) (lf 136904835916005) (lf 136904835916005)) (lf 3506491))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 136354743648356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241853461) (lf 720658410395402262) (lf 6241853461) (lf 6241853461)) (node (lf 13577312605488510992432) (lf 114362497499206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 810743599364210734) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 9371954891426951331886) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 16845930564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577781975)) (node (node (lf 10738679948) (lf 1035945571099918422) (lf 10738679948) (lf 10738679948)) (node (lf 918844288368394372) (lf 9371864826031473524794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 114358739402766) (lf 811043) (lf 811043)) (lf 3195157)) (node (node (lf 7046832169) (lf 119858847760436) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1135030266030194778) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 7674593222366639472676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 123157785346106) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 9372026978707803340900) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056431) (lf 114360350015526) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270329483268) (lf 136348502523909) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 9371783753541599313964) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 1022435873407041568) (lf 135804653084887) (lf 135804653084887)) (lf 2007251)) (node (node (lf 118209782161559) (lf 1144013270459334708) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 1008905279020580916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 811100) (lf 69825498701911) (lf 69825498701911)) (lf 2089211)) (node (node (lf 11208532131) (lf 1117019160351539302) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 8855419052257054507084) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 118757188632596) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 14362001486) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556881) (lf 1022421578413490188) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980517101) (lf 1044939574134423612) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 14630838362) (lf 3288473615) (lf 3288473615)) (node (lf 6863008549520194945170) (lf 9150566939844758159404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1130507971215212582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061)) (node (node (lf 14563877015) (lf 1116994970222804997) (lf 14563877015) (lf 14563877015)) (node (lf 12819292335) (lf 8855473082258443518004) (lf 12819292335) (lf 12819292335)) (node (lf 139653010940118) (lf 972854491232043020) (lf 139653010940118) (lf 139653010940118)) (lf 1148555360443678942)) (node (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 1144052857508446284) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 127553416003606) (lf 66527500755045) (lf 66527500755045)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3441003) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 125358956118106) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1022399588717477908) (lf 14698602707) (lf 14698602707)) (node (lf 8523735119) (lf 114361960628286) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 783720902088310828) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 8855247898978539700270) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 16845766704) (lf 136904298930329) (lf 136904298930329)) (lf 8523800679)) (node (node (lf 12550627467) (lf 1117004866834595916) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 8855419040162426601526) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 87970459942926) (lf 123710025179297) (lf 123710025179297)) (lf 3260681)) (node (node (lf 127005338427555) (lf 11677581358) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 138554572144718) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 108862389141536) (lf 132506789404841) (lf 132506789404841)) (lf 3244349))) (node (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 26941189365777) (lf 136354877866086) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262711205956) (lf 1022435872735952918) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 132506789224625) (lf 127556637229126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 95666571952174) (lf 14161240211) (lf 14161240211)) (node (lf 1499305) (lf 1144052855495180334) (lf 1499305) (lf 1499305)) (node (lf 122610245001371) (lf 1022439174492110918) (lf 122610245001371) (lf 122610245001371)) (lf 66528440295513)) (node (node (lf 158331889188880) (lf 1117012562409111557) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026932878649892996) (lf 8412697184591615311930) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 127552879132686) (lf 1859747) (lf 1859747)) (lf 3162391)) (node (node (lf 15637749927) (lf 16912908340) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697860) (lf 1135032465053483098) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007725) (lf 855774093315112996) (lf 1007725) (lf 1007725)) (lf 3457359))))) (node (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 117659958689846) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027648652) (lf 9372026973210245202010) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909355) (lf 104464611000356) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526737) (lf 16913465464) (lf 97318524526737) (lf 97318524526737)) (node (lf 65427317923927) (lf 1022425977399590938) (lf 65427317923927) (lf 65427317923927)) (node (lf 1085498367650955440) (lf 13959397456) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182836929063844724740) (lf 1116988374025961518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2039989) (lf 7527109350565335220276) (lf 2039989) (lf 2039989)) (node (lf 9224371956382669815962) (lf 124808529150032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16712130793)) (node (node (lf 1297089471455625232) (lf 1035953267547095140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 9372026955618059157562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 7231862348601457147924) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 16912957498) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1135043460975231078) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056395) (lf 11811651632) (lf 2056395) (lf 2056395))) (node (node (lf 13758734477) (lf 12080701492) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 1044959918857977888) (lf 122609976631495) (lf 122609976631495)) (lf 2023603)) (node (node (lf 963870386017198214) (lf 1080963975053443126) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227823600260169882) (lf 1135024765921837108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 16846225512) (lf 69825364418639) (lf 69825364418639)) (lf 16980590836)) (node (node (lf 8338730055520019054755) (lf 138554572333168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 8486529206778466173004) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 90170020102166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 16107044942) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 1022439170599796748) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676909) (lf 13153894460) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950764785700) (lf 8855464070661142249516) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510288969) (lf 1044959919260631078) (lf 6510288969) (lf 6510288969)) (lf 16712114405)) (node (node (lf 14563942553) (lf 112159246368844) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 1135009372893036598) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690051105) (lf 114358605185036) (lf 53332690051105) (lf 53332690051105)) (lf 3162371)) (node (node (lf 8412526040113757855876) (lf 123156845821996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302231115) (lf 1008926169741606990) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 118757591285786) (lf 62129454227529) (lf 62129454227529)) (lf 3424567))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 125359358771296) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380672499858) (lf 124804502355988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194287) (lf 8560181070686570725444) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 1026915281966759980) (lf 3422740499) (lf 3422740499)) (node (lf 12282388647) (lf 1135009372356165678) (lf 12282388647) (lf 12282388647)) (node (lf 9150593986187843141784) (lf 811068) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 7986667575)) (node (node (lf 10805797013) (lf 1144026463994478599) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 9371972910223507357750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062240) (lf 7674638246268285353998) (lf 123709958062240) (lf 123709958062240)) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 131953073193006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458639373) (lf 9371927891819419615318) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 972865486616985632) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 131953610063926) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 8855464099248444571744) (lf 52232238784527) (lf 52232238784527)) (node (lf 109412288176133264657432618) (lf 127554355527716) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 7527082324569524437036) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 1022413883174158368) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 14496268376) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1008905281503756340) (lf 1237015) (lf 1237015)) (node (lf 1116992775226982552) (lf 7896125296833490157620) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 6510321741) (lf 124809066020952) (lf 6510321741) (lf 6510321741)) (lf 16712016089)) (node (node (lf 15100813457) (lf 1117018059967332357) (lf 15100813457) (lf 15100813457)) (node (lf 963880284776317062) (lf 138552155947084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474179749) (lf 972858889278554132) (lf 128108474179749) (lf 128108474179749)) (lf 3178785))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 1022398488668962828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 12483354682) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170915) (lf 1144008871808450604) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 137999715631140) (lf 135804653068439) (lf 135804653068439)) (lf 1859795)) (node (node (lf 5972893719) (lf 1144014369836744758) (lf 5972893719) (lf 5972893719)) (node (lf 34638576148527) (lf 1135026964945125428) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 81373255860236) (lf 140202833862875) (lf 140202833862875)) (lf 14093884496544902529118)) (node (node (lf 88255274378863047984037892) (lf 1144050653720461432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 9371972922318135263308) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 7674701301061115166742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522861))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 1062946280693907596) (lf 119861129461846) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8855446076609772716176) (lf 1022405085873045518) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211047) (lf 14496235580) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 16644104312) (lf 10805715087) (lf 10805715087)) (node (lf 12148170917) (lf 1135033561478119468) (lf 12148170917) (lf 12148170917)) (node (lf 103972048137830297584074776) (lf 1022435874480783408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16443547829)) (node (node (lf 50031738707979) (lf 1026932874152804428) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 1135019268497834038) (lf 1564833) (lf 1564833)) (node (lf 53332555800657) (lf 81373390077966) (lf 53332555800657) (lf 53332555800657)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 136350985551916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521035) (lf 138553095569486) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642281) (lf 7674593220167616217120) (lf 66528037642281) (lf 66528037642281)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241804309) (lf 124804502618132) (lf 6241804309) (lf 6241804309)) (node (lf 1974385) (lf 13154091076) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 138550008913964) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 8855419035764380090414) (lf 12282290327) (lf 12282290327)) (node (lf 51133398278171) (lf 12751495230) (lf 51133398278171) (lf 51133398278171)) (lf 17114783975)) (node (node (lf 87971266199692) (lf 16912072711) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926681079912863791333380) (lf 8043699252721969889338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 104463134605326) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 3288670247) (lf 102266661453876) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939107644646129676) (lf 9371972927815693402198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 10738171936) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 12482887738) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1144052858850623584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 104464745218086) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 1022425977802244128) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 127558247841886) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 1116991672560844852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 9150503893848021368884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 15235481688) (lf 53332690034767) (lf 53332690034767)) (lf 1007707)) (node (node (lf 1335331) (lf 138553767026788) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1135024767532449868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8707908163813707907236) (lf 104463537258516) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326241))) (node (node (node (lf 1351813) (lf 3277151) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 136353133035596) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556937) (lf 1022408384273760268) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 127555160834096) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 15235055652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007157)) (node (node (lf 10268893333) (lf 1026922978548154426) (lf 10268893333) (lf 10268893333)) (node (lf 12819325111) (lf 9150611980239078457396) (lf 12819325111) (lf 12819325111)) (node (lf 123160269373654) (lf 747674507984289804) (lf 123160269373654) (lf 123160269373654)) (lf 115457101795695841518534718)) (node (node (lf 125906229436579) (lf 139654889267326) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1135039061183823948) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 114359276273686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260721))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994347) (lf 16913186902) (lf 34637904994347) (lf 34637904994347)) (node (lf 680003) (lf 1044959917650018318) (lf 680003) (lf 680003)) (node (lf 8523735143) (lf 15570108476) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 2064519) (lf 11879456909) (lf 11879456909)) (node (lf 16443154581) (lf 9372062976718496792620) (lf 16443154581) (lf 16443154581)) (node (lf 136903762043081) (lf 11811971120) (lf 136903762043081) (lf 136903762043081)) (lf 8121147495)) (node (node (lf 1270064576834265098) (lf 1080976069681348684) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1597507) (lf 138550679552054) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 84671925010446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 127005338443943) (lf 100067235512366) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504387) (lf 138553766740046) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659625) (lf 936836688792485920) (lf 128108608659625) (lf 128108608659625)) (lf 3522875))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 16913301604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973254165) (lf 1022405086409916438) (lf 5973254165) (lf 5973254165)) (node (lf 13577312605488510795824) (lf 118760544075846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 819750798618968110) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9371972905825460846638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 1022431477910601798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16577781943)) (node (node (lf 10335977612) (lf 1080981567373705302) (lf 10335977612) (lf 10335977612)) (node (lf 8412634141899923931268) (lf 981886979388588090) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 118756785979406) (lf 1876195) (lf 1876195)) (lf 3227925)) (node (node (lf 11342766245) (lf 125356405981236) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9371954915616207143002) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 91270471270436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 125356808634426) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434569) (lf 1135043460841013348) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958091) (lf 11140825126) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 16912539653) (lf 13758472331) (lf 13758472331)) (node (lf 8855234388183685070992) (lf 7896125292435443646508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 87967574753312) (lf 122610110881943) (lf 122610110881943)) (lf 2007219)) (node (node (lf 118209782145171) (lf 100064484245558) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998078634) (lf 1080962874132250676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701903) (lf 1859676) (lf 69825498701903) (lf 69825498701903)) (lf 2056411)) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 9150566957436944203852) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127207) (lf 9932865556) (lf 65427989127207) (lf 65427989127207)) (lf 3227941))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 14630469710) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1022425976460066828) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 12751192124) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 15033491552) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 1135026964408254508) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (lf 958565)) (node (node (lf 10805780629) (lf 1116994971095728186) (lf 10805780629) (lf 10805780629)) (node (lf 17114325175) (lf 1135033562014990388) (lf 17114325175) (lf 17114325175)) (node (lf 139652943790294) (lf 1044912086343712780) (lf 139652943790294) (lf 139652943790294)) (lf 1148555360443678910)) (node (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 981902372551442510) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 87971265249306) (lf 57731273498697) (lf 57731273498697)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 131956025983066) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 118760007204926) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 810742499852582956) (lf 14027202705) (lf 14027202705)) (node (lf 65425170161703) (lf 8264961095818015064110) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454570696) (lf 124808529051708) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8523800663)) (node (node (lf 14698111115) (lf 138552156397644) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 1135026965079343158) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 7674584203072756809742) (lf 123710025113761) (lf 123710025113761)) (lf 3293449)) (node (node (lf 127005875298467) (lf 117659421818926) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458688525) (lf 138555109081166) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915977) (lf 7969930276531855818784) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 2885902347) (lf 3408249) (lf 2885902347) (lf 2885902347)) (node (lf 62125695688749) (lf 16913317990) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262711205908) (lf 124804636835862) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1085498367919587536) (lf 972891874896052304) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 1026916381478387758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499289) (lf 7527091336166825705524) (lf 1499289) (lf 1499289)) (node (lf 1126021967331868874) (lf 1044959921408114758) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 13872496543863466164312)) (node (node (lf 1297089471455625232) (lf 138553095921754) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (lf 3211543)) (node (node (lf 11879653541) (lf 139650057355316) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 9371972930014716657754) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893003) (lf 882795691481989156) (lf 893003) (lf 893003)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p25239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc3e587cf16862cfc36e844a8f9f0ca40d58cae8f971c8458581ab1971112e666820f0e3a1c4c22582e30f8a1f2c44587e10f9e226418b83291686195c39b444b8e3e1c743898b5f16d62d8c5a786570e6e142c1e4844a999b0a8c1538b0495372a6c5678a9515b21b8415386570e6e0b8c44987c791061f1a29ac71f0e3a1aac350853499971b04439c88310e61a5229ac4b917c214d240fc87b103d32f63c78c23910e1db2608c17f103e302e43d879297c31c7c38e8bad18162f842908bf296731aa41f68ac918220c3459c4bfd8dba195c25c84b70a260dfc39b8f250b452ce62f685d90d42308c2dc856f0e3e1c4c3558b3905263e7c03a8ee7065a011c4d184b90cae1b745d68bfd12f52ce62ec8c230e420c041a68f971db6250c4d1890b125a0ccc59c4c238e3a26dc1868f9698231c3c3544bfd8e6e3e6c4b84bc391121d925d6cbad0a462f0a5d6cbe50a4e2f3a5c2c14701b7036c03a4ae186662b82354c3ed15921aa4350861d0d0219fc691820501be2eb403a8eef009616c45c289a2975b00dc01c8d271972160467a4b859a4e332c2d08d029673073465e43ed95921aa430e8699061a0fb42f086810cfe164c2ca820501be00e403a8019040a0c1c14c81be87db2b2430e83ed040a17b43404ac98d42187434c85eb0cfe26561de871087db0c347d2830d0c3a1a1434085d908321c7c38e87130c521c846118bfd170a26544cb8c1900ea0c1c32b80d9088610fc59c824f18222f5c5d68ac9038e14641e5850b0c72083c1948caf07da08bc6664fa5932a265c7cb4d238d421a640a487108a6b14d46914fa380ae06bc7d0c79d0eb13e7e314861d1dde01d402282768f3f21ec3cf4f9d81a601d27cdc89510aa3dfa7ccc14900e92f0e2928bc29f2f0a7414d80749f2b0a247c9c66704e53e467c085050c5a1194231821d1f1f08640144f8d85760ae47a04f4d8e3a19b47a647d78fae1f844174f8b8e3a1bbc334873e9ee31c6419887528ea31d4441248599ee21cfa40bc883102d112e22588589f1305241028f8781be01d27c2c7e10fad215643688549e331c641988f188e4b19d413c826e863f1c84392869f063d3e0e0b08f5a9e3f15c478f4f818c461abc2824f7f8706168a7bec0d101653dee31e87249e8b12b417b485b877601d242cc82710b62162750c7211d3e0c9475082b905763d12760c7210e4e1ca434f8ec09ef31e3c3c3c8870f0d3dde3ca875d8eba015a74fc7210c5608941138e9e9eeb06442b34f738c7e19fa7b8c6a7063d3dbe328872e9edb05141874f6b8cce1a127b4c85f0c1d3d9e332873c9ecb199c1374f638e4e1a7427f4f618de21cf27a1c7210d660ae415d8f430a0d3d763908f5d0a013d7e39081610a0614043158f5d8d660c9a7adc72104420ce41914f59844218b27aac64d1ea93d5e10d8f55814e093a7a9c88f10491cd638a87349ea3197439a483f8cca1d0a3a9c6e10e65138e3a9883e89bf1944370872e8977137c03884e2896b12ec35284b48e63197c38a86e1066a1cc27a7c7150dba195c39845a78ae2169a7a6c3470e7d3d2e1a4873e9e9307f40fb85949e2715e42be81e490b313cc347860e87db0fb478987f50d1e1d563aa88590c1d20b63a9882c9e8f222c4134f4587b23d0e1eb80289e830f541e880289e7f1cbc79ec44b104d3cee325824a9e4b3c944494f398af615f40144f378dbe149c39747f790da1fda79ac6490e513cce44688649e6319347784f2f88aa14342794f2d8ca23cae38a87309e5308841394f278aee191c7784f259106214a791c20b04fe0982790c6210c3a0c7a78fc3830b4d3c3e39b8f0f04c13c76307882b10da217a78dc0a704a13c6615383169e2f0844153831c9e2b114c248472f8e2a1cba789c4f307da3c46412888f0fe91ece43687b29e1f1ecc43688949e1b078c33581e69e1703b4086475d90c61d72784c35d07213c1e01b81f7033a070a782c8890f21055e22e850082ab055c002815481e703040be40f181e603c435a4f03855a0c7a780c1210df2048a74dc6f71d353bfe1d884489dfb125424e86b49df703f427d84669df300d40a080749def06740e04ef580960d8c1c74ef3875e0ec41fe4ef18e42086c3164ee9842e3ba2777c04903f601d2776c3d30c593bae1d8844c9dd319ac1384ee780960ed403a4ee59be619c46f24ee3869a374a770c34f06a638a23cec8890f393b760248edc9dbf07dc024819d03cd3b760f3801100e93b6e02481f903d11fae44387ea9db31c743748ed49daf10dc03a4ed58cda0d0439f4ed38e36190c36587249da31c6c36287269d9f0c2c18680749d9b0efc03a4ecb90e6220c3e84ec980d21382430c7f90c1e1d4c43047cd911e1f32763c715054e1b8418e8eb30e613b1675a85568ea3223c41d444b8ea22242222c44500da112a74ece9d0a0d3b0e390821b06453ab62b786c10c6e3ab2760c619063d3afe15682d89d7b15dc2c94ebb8df21ad275cc71f07a61412395c71b0c920f4c395869d0a093ade1dc87109d6b223441d4eb391223ac644587ce9d5f0a8c18b4ead83561622755c41b0aad3aa6390831e9d4f13243814ea586ba0ebc3638378911b223c4464ea38ea6225a750c5050d660c9274fc5051d3b118c23280289d3715e433581e10b6d3a6637987448be3146c1e38383082917be2f780730be1) (q (ReplayFast.packedGroup 6 0x21ec3d3478190f61e023bbc87b0eed1f8643d87ec8f831f843e047af8fc21eba1adc84106b5206e420881a9023210440847f990821fe242bc86d1ed1211e436886a9073220c44047bd91061ef2406c88310191fa644188468fbf1f7c3f448238fbe208a3f9c7df0fe520ce41c88568f7320e43dc47a990721ea23d1c8390f451d2644487489063222441847e591121f923edc8890fb51e2644487888e8f221c3a347e3910e20ca3d2c8870f491a5643c86948f3321dc34a476190ea1a523afc86f0d29183e42e860e86b71f8c1ad419b8f32066a02bc76100ad1d5e3af80568e9f1d5c02b400b8e9e002a3a6c74d00151d2e3a5800a8e931d2400548279122222c41384f89ea31c547a843178e320c5a18ec71906390c6638c831886371c6418d47378e2a1cda27cc71709f113ce38b84f289eb1c5c27a44f78e2e13da2c3c56f0b0d16262b7858886c7012c1b1408f808a023a657c57b195d1d960238764978f1c745e347fb8e3a1fea7bec0451ef91c4e2bc87129eaf19347ab4bbf8c7e2efa1f6c71b07d93e5610b8f94907f1c7441f4f7b8e363dea7b3c71d1ecd3d8638e8f609e03011c7804f0d80923c327a4c5771e913c2e01a8f0a9e13012c7844f3b84363cea79ac71b1e693cde32e8f3682af1c7c0ab4f038e423c0a77bc1f71ded3b5638e8ed483c701240f141e5809207920f3c04903cd0e4e0258392872f012c1cb439180960e421c7c04b071d0e5602583948e831c743a0473f8e3a1cfa3a1c71d0e851cf638e873c8e8b1c743a24e998e3a3a620f4c04903d1070601b81c08a071c7c28145018e3e1402193c721064d141e38f850689ff1c7c27f45058e3e1412393c71b0e4d069e2be81a686cf15ec1b345b78af216da091c047024504960238124824f011c09340b5808a02d2058c045016102ce02280b2815300cc054410d806a0432090c047024116562bb85948b3315dc2cc45b58af216d22d9c5790b6516c62bc85b08b5f15e42d741bf806e06fa0e3c037038d070e01b81c2838b00dc0e2437780720dda1bac03906e90dee01c837a86f300e41bc437d80720df2190c72106410c8e3908322864b1c8419245978aee165a2cdc5770b351ca638d87288e471c6c3914f05808a3c12605c0371815112e31d844a9f031c7c7c04f1380923c4a752c0391d493eae118822d1a693ea61c18e7c8e8f1d1c0054fa79c4619c470e4fa5872615ec1b286b49f43189411382250d6a117c23080289f3f376472585551c9d3e6e0bc8173010a02a2751c6570b49105e38a865d082e1cdc3ffcea30ffd3c16069808e9d97085c06980d904e23b7c126436386c60e4275bc69b0d461c42047c08f01653abe022804904e12e862bc81e11741385e525852714ad349e36385e10e21348e31b81ab047533d667a8d03809612d25facd6f04b6385a2c9c6c71d6e164a5e9cbf517a533d637684b5096e0d941c84bf58a3e14645e74bd397a614945fa4cb9828a15b2657c3b307720d9a0a2c4db0289302e02e801903852fa6023804905ed2f9e446884297c715c432d86e5039a16925f0c7bb058d2f562bc8ba0978f1ba43fd4bc18dd23d323d6c86d0f592efe01980390876101a5d2c2111d5d2e862ec86eb0e252dae0e4827904c12d8e2ec8b5f8cc61a023fec86d0ff92d3e01a803302f12cfe38c8211065e0c5a59cc29904a5268601a80371d7d25fe1638849909221b43df496d8c421a1242fcecb0d29214e2c08d24907707b4663475980ae1d6404e482586da38223fdc6650e7d1c4e33185b08d532094447883b0aad18a637684d30e21189e33382910d01112e2bb844a8c3b214c44187fa88971b1c2f0859287db112c019803700721aa41f686290c4e187433e824d080a17642b7871f0e3a1c4c390895f0c6a25fc4d98941134223bc1e4820f0cae183c42f886d105625b42928f2e965f21b4424461d889600cc01c86a90bb20fb438f871d0e26189c30e87210d0a10042b7897f136625044d0895f0dba195c14c82910c6a0f244778909041e0ccc307885f10da225439b852512d91db601e88870eda02ba404c79503091d6e43d875b00ad1e5e404817f0fbe1e5a585c0571f4206b257ec13b00e92b9e40e877d910e1df20a2c4dd00e9036e0a280da90e3222c438869495c305fc567cc0b0f011dd644487748eb32f0c3ac41878f26061a564c0e30229145656485150a2e14645e24ac995922f542908be89593148c2928bc095372f1c2938be292332f9c28d8bd08f9f147428f8bbe8f971f2c284850d17491f2e5fa850f17411d9609e81208d5705f4350cf050ec914d622180748897187459c86851592112c1808535065a18a430e86a104e6034c76746a18e3a1c8435086ab17120cd457346ab86620cbc57e46a18e3a1c845a38ae116d514d6196871d0d5a1a843908047009226dc4a182f7066224b2225c6a90e1e187459c86850bb217b42dc83ed0afe2b243148307061a0c0422585351d9e00640e1824a8a6b1874342862901b2093a225c57f038e112c390894311e21f3c48c444b8afe071c2b7871d0e261aac3508075088610fc29a83951536112c0878acf0f962d0c5fe8b3e959f2b3c5fe8ad895371c7c38e8a9b0f962afc56c852515591f2e3e787ca95371c7c38e8b43165e149459045358d561a8429a810f0896144c2598be088971c7438987211536) (ReplayFast.packedGroup 6 0x1d7a867c7fd082943363e3810f05c5432e15586b4a193194431884250ce5431e1078316a18b16e413c8674a18706740f150b7a16e2252860c52d0965219e4208866a17f41ac44950bd8b8a161c85c8700a17717142c250b9908221fa85bc8470ce942d622e8eb8a053191c8144f218e423c82859cf330ce542c612f81cea15f03e407b86b4a15b19ac1375085827a4212203c6110c3e10021ffc4070c2e0ffa3cbc0c90f2e10b2855c13b03f60bbc18750a98efa044a853c02b018a1d3a852c58b07ea0dda851c6190c56100a850c2d50219427e367859a8f4b1fcc3c2479b8cd21d122e1c041005e06642e181d10f4a1e6c3a785c7035d427606f844ea13701a4273509981b211327d1c6110c3e100a2e1c02f0b8616ec7d1509780e601ac226476d80fa1db284ac3a10eb5424e37b866b03c216c2848c6170c56092a847c64b20750fe61f983f90c5917a61be837509c2139400d85e90289423642a8760a0df0334837508b8b1e0de2844c0fb0d69421e2c681c2a10b128c091508385e20ba435a47a385e61ad23b5c7a30ed54206256838ea0ff001404c477b8f461dea83dc07920f51dbe5e1876ea0bb041c82e8114a0f702bc83d876ea0fb03940a981150f021e2a83dcbc3013141e60a987870ec541de04180cd01651a2e345869120eb3cac7598316a0e707fc0e1507185b208040e0485b8072216a837c083015141b622e84b6a0d720e4380506990be21da6e8c7031b0f1d7c43e4d59817a02ec6e84cc380fa02ba419c0c9017e3562218c02d006200bc6c3442b88560154218475799f2330c2d08d128ba31d5c41985d097c30ebc5f050679072224a0d6c1990359419612181c0a0c7114c3af504d85664132830c139024d417e06780b4a0bb1dd43bf505b8cbe1cda82cc6cd055a1c8c82bc619064941561509026a0a707cc3ae505185660cdc190504f8c6a40da826c34304420c9a825c3c907dd412636a8732a01b0d1c806504785660d0c7e0504583c20bda821c0f50245410615082e29117197c445503f85660cdc754503d83561b042c3501386764044809872290f31bcc3368878a0771b343915039842e093a139c21704e5403e060809c868b0d1415986f3201d13d622a84f4a06f0db42c44fa1837a0b6258fcb1508362c7a790c2ad1f423c0a3a1c7410e861a9c79050358c8a40ce3678ebc9e931b1c7a450318c1213ca817c6e90e8140b60418028a00b19b48024af98cbe2be280fc339203d40ae09b8120a05306f42ca50278ae21b944395025855a0c825fec66117f9408e1138322a04316e42d8501f84423c0a80ec0a70c9a085c142824e9eef3ddc0be501b80e601bc27450198c56093a80bc13d024d40560fd81e8a027184430c8858a0231a5c34f900f9e421cfa806c66d04422162805c6030e5d4026034844ea00f04e4090500586821d12801c06909d1400632283789fff0f4c7f54ffd82c23ae27fdc64b0e453fe610d8ea89fef0ab435a4ff590721c0a7f9c3d309fd3d263758f489fe30d841ba4fef8dde19a439e4fed86723f027f5c64d014e100a7f4c6c310e53f9e44684f30c0a1cba7f2c37f09213f862dc837f0b5d3d262ea85af0b6a18443358f491fc2078a750c1611d413f8e06982729fc306742ca4fdf86ba0e3a407c7f7101d3f7633486ef07663f6e1e085ae9fb3136c2ef87109faf0d047c54ddd9bca37742058d5c8fbf07f40f140578fbe015a7eac8870dfe204c43e45938bce164a7e9c1910ad90dce32283731d793ee63218fb89e370db478d4fd1811602c27e7c0f51f9b04ec0904fcb8d8a3d8a7e4c2090be53f1e10d83249f8b124440b88288f731ee43ab4fc383e21d6a7e0c2211d513efe2de8ee38c6a3b8a78dc50d1e3621727dec8911e8e21727ddc77d0e9d3ee63658ebc9f6f022c7be4fb5811602ca147c6e90e790a2e147828b00e93ece3368f609f630a8c18e4faf8b0a3eb623e881110953e463788ed48be3106c2f84f7f81a602d27b4c4c90a12155a7b1c6490e453d2e10385f29e5f1154791c3cb09e50a5614b829500e93c6e23e880d10513c5e07a81209e1f1aec26486fe9df714b422e84fe9dc70db42c24ecb898a1bfa763c21106393a8e10385f69d3b034405a4bfd8416215a5f0c35d07252e9626186fe90bb0f2442e4b398d822f82564c71517f91d660158758911f1c7c7c8488b8e2a3c3a143c2871d95222638f8e9c8b2715dc2c948878dc63dfa441c71f1ec5216638e885891030cc476345f18cb217c243dc5711d4521e638e8f4a90ef1c645d24875807e2b22437c6411671036e10280da90db1954791486b8c9a3c6a431c32f1e2d1d4e38a875290bb1c5c797484f892a3bea422c34f1dc516162b78584820f00b408345a38ae2168a0d7c02f035d06c601781b0835b00bc0d6436f80620dba04dc02b0135025e0158096813300ac04c409d8056027208bc03f022d045601f8114823700fc08d4119807e0462089c03f022502b601e80ac815f00f405741d1808207420e9c04103a5073e02081ce83ab01040ea438780860e1a1c2c04307091cce38a87328b4b15c42d24841911621123afc88f0ebd066e447819a9027223c4274807911e204a3e1c88f0f851d36431874c8f43218c3d0476990c61da23dbc8630f6d1dce43187728fdf218c40347ed90c61fba3a5c87b0e951f9e43d87e68f4f))) (q (q (ReplayFast.packedGroup 6 0xe8c3ae46a18d4202628d5c3b300e9457603e915ca2cf04b48b351a98e121c3407851a3804a468a8d3c5a103a946961ed8374a2b3051c274425387824562124c2490c32094a8d1c4a3071d045e08b91a18f4a0e1a8acc14722b1467e2c785f4a33b0524387830ea337079c78685aea3330eec1bc519787620e3a8cac1bf05e6070a8c9c1490e1e46461e084e49827304c0be518f819e02ca8c6c35d075e0dd28c5c3f7088d46261dc84e0a30f21e43368f8b0b5209ba8c2c0c507c602628c1c0c523030f9404c516f80f60262401c80510061f845e1916f22ff0e741c2517d89da296a8bdc12d15c204528bcc20900e945de03c80b9015d45d62f0863b0d0145ce1d9838ea2e303b40914ee784063b9a46dc6f30e81236646d88d900e945be0038098a12b010c84a516d83420af200ac00d002a01d28b5c39d081210b28b4c3e70131459e01f8f7685eb0ef417a485190e221442d342cf859e070a16bc10d05a20b5c35a4089810e02243165165893e456a8b1c3bd027a127c27051618b1e0dda845c3bb2115457e12f80aca25307dc894515d881602ba8adc13d2085456601980d500e9455e83e815300a245563c6876901311dae245811487e703641f980890151026e04d876b03591ea609e849f0245074e3d481d2a2a70de4012810ca2a3009c011837900e204328a7c02f025e00fc1d69052822704b40728ae10225453625480f90245452e07a87649d9301b4764514983da06640d85147841208042ca5145818e061a8a1c44d088e18fc2024fdf875e3f7a766c0df1d9931ae03e80ac98c7318c2d08c6aa283122c64148419082214289fc08b1e711aa622a86a8a27b192c89dc69b0e4544ce1f180c5013932d609580e302252ece2dd8bb2907744cc41d8cb4a2730b140d64cc7819a331a89bc0370066094289ac5770afa41ca899c1f303e232b2585c199161544c606080c91881335616a8c0e998f020c0584cbb997633540f78cc6997707d40f88cbaa25f05241d984e8a15302e43ae46a18d4205fa609d0a90f1d303e2bb857d19f930366078c0d0b8a304a607c5bd0b82303a896c7cd0f7532562c08c94a25704b408a511b808600fc63c50ab8d461abc2bc857b072212e2840d0810aaa154c68750819a0e154468250298aee15f410181c29f5f18d41b68fae9f4b15dc2bd83789e0f345c6868555195535de783826e9a23036422349958d461a6c1df899499fb08040e14a9b8e5a145454d4c8199fa34442458c8098b70a2434047a3877e19f42d6c0df089916ae0af815b005112c632886d51e550d963679028800700fc0018d5485e7191c75e4267827a128c0924003808235941778002809f04f4251804d87661392001c003008635cc027804d1ae23a940c286cf04cd01361798d4f008635cc02684a308ee35da17ac0dd088d0bce00182d71e1506161ae8378809f010c6b9804d094635dc1d78d7108e635e2026c04d00e2049a026c04d1aee010c6b9804f024a04dc6a784771fbe35c2027c003004a03b46a7818504ce1b3c1bc804e84cf01048558d64830b010c6b98ea5009f11dc6b8404d808635cc001813d07661c342724003808235940218d7318b63164001813d09460ecc1778125004a42bc2d68392800701046b280431ae6011c62d8c59030a01cc00182f505e607640268fa48007316462d80431ae6000c6ae8139009e000c8308d5c830b316462d80431ae601046b280031aba04e41778185024a008c85785ad03cd06160208d6505de04e40218d7318b63164027c4b1215e0482026c4ab09621ad2001c0411aca010c6b98c5b18b216ac25584b10d6a42bc17981a50006079c03787a28007010c6b98c5918b612c425586b51aee099c0208d6500060134027836521560afc1688d4f030a1e443ba81068b5701046b280431ae616ac2d6836505de316462d80411aca04ec8558125056203e435a45ab80823594177813b024a008c2d4c1fb03cd0d962d485ad0e21099e0208d65008635cc62d8c590a8215542a58d751af60ec484084ad1dea0e54012802706ca16a42d585ad0d6a0bcc092806f00d2078c77584470c7e1a04133911a8f473c043d181209e1704dc7855129833a06fa893c2b9044a3aa23efc5b70fbe16ba892c59b04063af2891c64506e2166a890c64d04a142ee35c90baa23f037406f8354a23b035c06f8400a23719ec33c862ca2330f4c2814f438d663d0a444c62b044a089c444511788b613e241fc33b107d44561a98686a1b30db486c51138dc23caa888c201038d443e37a8f20a21b198c2ec867ea2171dcc3c651098c7a40ea883c87d0e051a267cb86878d12184434351058c7e10ec33f48878ae2221a881c6c51ef5440609c81229d3f1acc27d8e9f064d1aa63548f22a1ff1d447b450fd85421b9c3af45c383e6170a87dd0e50ce53f5632985710b823f5287cc13b024d43de19d902e9e87141c1ec8f428967117425941878eb6061a87ac3c7082943ce2e286fea1e33e1444c8f2aa1df14b40ab50eda172161a875c52d1fe51ed60618283012e2f0c3da50e9a1721bfa235cf2b0c0e0c5a164c7bd107221cc164846b0e05439e38090e5907221a218ac60b062a21c2871c3eb083219fa870c5d30cc619fa86fc6651ec1437642b8760a1b72cbc41550d98b0a0fac86bc7f910954356297873ca1a7080c0e350d18542) (ReplayFast.packedGroup 6 0xdba94dc3ab030d44963639124a5330ab419252978dd616ba825c36d20954a0e9418480a52b1bfc23490baa527012402585b685931b6c15082c8a5230734436528f8c9e170436b85a4a51b191c2cb528b82c243ba944ccbd02fd1a8603d80c10d414a1e016803109014a162e086d70e0149a62b89268a09712048259283820202540b74b6b8dee2daa940c6370b0949fe05390a31ea949f686b904aa4f711f44088798a4f3117435a504b8a1a412a93bc2b700512e9635d8ba4a4871aec92152678d76499a936c65324d949d61b690baa4e70de41ff52718c9240ea5d2c6d9174949be31785c50ce549b620e867290cf194c2e2862f06da107485d88670ce549ae04a810102ed20be4179254a46316c491885b6a4d31b8c43950218cea072481051218fd2183a085c0a702164482933c5710dae48ca932c6690dde16c2931c0ef021920be38c8829105e21cc7c2860b06390b2635d82c8a4c30ee41ba52558a1a4952085c18b021630a278ec50d07923c72890c64d0c423e8c890913703723b5a92fc6170c56094291ad23502c9497601b803304913a660b280ef02f10d2633683491d31427e84f859507760dd27d0c6cf1f413bb631f8eeca4a31434928525b8dea1c4a92cc0d701513c7678e92549e8705ac12846398c72215a614c0a702f122264448f43064930966148c1b0b7a3092613c5c5184d495e53f8a11039a27aa928c6bf06da494492ac45524a942f631790bca4ab0f2427b52538ebe210a928d0db0b11493e308924d8c3e0ff2925c3b906f1492632a8674a48f175437585b0a48b05e406b8f9a836f06dc014435f86be0dd22ccc6c70baa3d242ca8599075e0d743228374a4871b642618702a483050c086523f80960e34014523d83f6079291dc07309c93f6e272804d1fb5204e4098864a47304f409150ad83c242b2822c6f720893d767ae862b0a0548de1378f7d04ed200e1f28802a46b008423352338e2e115443840a18d76028240dc8891e860c9a249c6e70ae20e0c428879905ba206c24951258b3644940df5231876a17e2917c299245b1904342522b84220a9c0e6826185c209843d987c896d7198c3418b6b0e2548a670382371a85489e59788470b0e08b433a50c58cd609bc86285b09f6714c47d95225843e076c0d35223825a0b8a910d21d0b5614042818465243f0f64014521d88c60f5c27f521b87a6029c3268404a4330ab47e34ed7887a3b5a084c3d707b216ac014810902e5485e85f84b0a42b18f43fd86970e4542de328862f0962171485b52138dd21cfa908c5bd17c51c96335909303c216e4392520f842e1904316520d8d82171490050eb88ba43aa839c64d224241cc127520b8e521c9c30886970e7d482629788838e52185c44150e7a1ce19d2903c6370d82171490090b9207914d62208534a40b16ec5f150c785460ca486352038e9a1e340a952018db61c02428c57110a117a61dc85e8959315c45644803818a200a04dc1ed01350b5e0a082d69f1f1b847c7517b81ca45ea8d3c1f1234d1836096817e862b183418a468b8c061a2a78dc6bf1e350c5e1538316a227194488947b7876e1eda84dc2052135457605f915c8ed704bc3b5513983da44e283dc0b920f53f663758fd8833715d40cd51fb877213921adc57306b547ae09e91faa33f080c8cf519d840647aa1fac3bf07e942961df90a4a10f080c843409387aa024a167c201059d45c609b9170a2c7156c8b1516184124672891c3bb22c10bd62b082f4835b07b40d650bb8c5e42ea850c1412141221e32c8886a1c318ec870506583fe41926acc0bf1ab120ce065883290f71b7443d4875825621d2431c71910c5213e1b0884ea18707dc8614003807a000a0c2c3af030943c61dc8fa48f371bbc3cd436387620d8a1f6c61507d93c261d78f089def00dc77b4f8f866243c478c4317841e0cc418b42af85620aba7c6cf411f1a0564192488f814e15dc1e9888f080a18b40ad815f06e23e3a81cc2892071087636781bd10d6448c10e821900520ac408482d890b30cec42c51ff878213a27a2ce9b03c23d127ccc2051f3147f610385f8a3f7129409251f990e21f1417051b586ea46d41bc51f7877a13928fac3b10729467e1dd919ea3e701cc036824320ca007c05451f180e601c40f18023024940ce0df9033038147be3638594a3db034c7da51eb8b1e070a8f4c0d11fa1479e12d8c6aa3cb006c1bc51e38c22188412547b7807203641fb807500360dda2c5c7b70f290fd61fa858b06f9478606980b0a37703648dd4ecd840e3b328efc0dd089d47761fb918c855f0abc01451db804e07028ecc63f0c59058e0b18028a3af1bc43fd4ff78e423fda778cfc71de205740ac8f38a3ab0f1c1f551d387620e428e8ca59149a1484532509b8402092213ac06d213509b613a862104d9098e32a8262a39f175484951cd8e4e1b1436689faa3973c0c36686190e454726281850508ba14f28e3c2b3066e3fe28e2d0010805470e0678fb49fab117429984fe81431b8c2618fd48127028410e8092a3833c048a686b4a37f12b40914803a2d6102440142ed82760bb409051bd8eba208426751bb87ee02a2844c0fd211146e61f291b780f246da8d3c25f234d46de05c8098a36b19142ca4241848218b28d9c35922fd46c6204917ea35f15142768528839f06640e751ad8062)) (q (ReplayFast.packedGroup 6 0x4265318a67021223c45f1872d05b60d2c130836515060a644e8426185b61cb45f1834b04f2083c1e28a8305362f8c19882a70db61bec0c88305169e235c4f585350cbe0984915856d039229fc8c9804d0b650f161078331054e1c5436d86bb0ca212c43198cef112a224c439885708a20f1439948f191e2299a1b2c331054e1c5436d86bb23c612c490b89d119de224c2dc887306ca114c5f64be391e20a14148827906621b6c35d8a830ca212c44e88895112618cc42388390cee10640c8856d097e1c0a478c8f115060c141818191169e2bec46b853495f71a1c576d1930ad9264e2b391f70ad123c619883188213042453143f3832243ac296845d0a0e159c92c84d102f2235c77c41b781be15a20d9d0eb0a5a06442b3856909a21122084ca67036e04244c983f30a5a06440d9856705320a6c14e84d109aa23c4477807495a71974576499387e608a4875852d08ba0cc439682db0322141c1a592591c7e48a444fc2d502f10fce39682db03220d2c1aa410994ce06dc0c883f302123bea1f9c52d032206cc77d85670ad2199c148862b07e613442218eaf06063be40bc47dd81de49023ecc43b0d0d16ce33185b28bb715c48468be28717176c37a8663071616ba3a3c43b0ad10c6625888931072490c52b42158ade0db493d41d18cba291a0dbc33109622244758889310721f1c44a8847054e478c32882bf21d614b422e87150db61aec0c8850721de3bec90e814b02b6185c440831910c6180430582150426083c19592a110e61f743ec85c10b9e116422b87a703a20b9401f8747113e06dc4c941b3832243bc77d8bdd029619744408211041e2bec56981098c2e18ac89b861f050a424475781b302114a8637f8673097e4a8298fc6f5096d4c7609b812496f319745bc4b3196624ae2929c6bb0ade494a0dbc6cf036d4086319827f204221b298bcf3514d9210690888411f7d4b1635d92c4993f005c98b41838ae615d40c18c9ea6231e3c0c0522f8c821a028cec63f053248bc8ce8680a5e3198c978522f8c820a64340922f077e4c4285dc6bb06da42ea986c64b0e51299e9868a6914da3b4c39486491482299c4338a30a6371a7430b850485930ca416452e3a5c6223a913c5c5244d467614c80a71eaa486c437821923394c663de82c6a47f48fc2db531780b6043298ac2051df14c4e14c8f56a6230c141818f9700ea10fc342530582c24b441915253a4a649d2979c14d029e060a345d2f3096111ae1e98f630d3a13fa164c331054e1b5438c846b0d160b22399c331054e13fc282851302964c1439951e3a3c612c281bc299206d4c3e4498736a61b4bec5364fe1878e19cc7f0841483071d343ca8181830201440c1530b8ae24c2a249c6590925431610f90c4a617170495852f18c764bc2984cf712062224c3018872a60f1154919887311221f447b884ed063943a623690bb8b8a43a485d46398e32083c1e386389f7f1aec7df53059d660c72947c1cd251d1e6636a8f6e88ff1e6425f881108fd40c638b872f112640c444852b18d76114c95853038af217bc6925301866612c2424c1ab207a2124166512d8546083c0d5831b225a0b327b5c2911ed541d6199865f042241d297fc5c50daa1aec85f52fd84fe42da94ac873105213ca8f1c5c50ade1b5438a86bb112a224c5978839252a21ca81bc635206e3b8c0d485b923c61a0297dc63d0e514be618d92f78f9a210a97ac33f24154bce4488eb1218d4bc62e98680a5df19841e38754a5db188412752eb8c763af2974c64104994b9e1b88366899b1aec2668702a43f487490f84fe8a0f057c1ec850683b7076c91b487b8b7a21ea972c641049d4b8e3108f54a5c3058482852df8db2130c2298817107212447f08ba499c31aec22984c30db2338443952dd842e0a1485652db8c5e215a96cc17302f202140b24b1d8de60cfc3fd4b11963a2c4296ac1611f8d49de15a92769fab3f5430f92b89663187c96a4b1d9662107458e52d78de21ad20dbc59b036d4b4e393869d0d3e4b4a96ac45d0a66141a969c161064a4b463158504a59f00dc01a82d8a59b0b243e852cb9f7a1cca79fcf3f10b92f9e2588be724e9438e31a836d0792199431e8f670a2621744158b2f0fee3b8c2dc90e29b3f367c74784771cdd169e0e685a6a5931494797503190e63d1c81852678e2a499a963c65f1e551c4e37b8712a58b171485d84730dfd4b0e79e8f2288d71f4423552678d161a544398f8508d7224c2354f4f9e9e499c448468b8c161a2a52dca6f14b6149452052c19c9e391c23b8d94a41f199c90752bf877213a27acc71d0cda3d6295ec3d31fa94aee2898feea57314cc7b052b78de61cfa778c2ad04363bc443581b31f193eee1db837c959b3eec08a4ac7958e16f456650ff8842145c87f92aaa56b497c2024347868e3f02868c6db21a14aae28492aaa56719a42d752b18db2361c5d252af87720df2956c66110c321848ea509f8a1e132435d92750b8a4ab4597868d110a1bfa417c455105d166e01c80370b3506de0db909ea55b1aec1b68fad24e91d463a8885ca557145c7974f1b88aa3c6a139c21704e648dc83b92a9833a0932953c3d308054a960a0810c88c3047c23080fea37b0eb48de52a388a649a2950c4190ac94a7e26986ed20d9489615a922503b6067c30f9236a18b0774862529d8b02) (ReplayFast.packedGroup 6 0x1bbc7f792b30a263f924d2c6bb0db60a9c38c89a48fa31c6415386db0fa21aec4d2cd1d1ba11f4632185db0db60a9c261880f134a295c35d87190e523b4c325920b1a3a0cb443987d10d1e431c4f949a59d5e295a407cf3514ad0fbe40783ee8c87190c97d89a494b310ec7e9480b8bb602ac52c464392a2176c055864308a62fcc5f88b991da62fbc4338bc48c87254405586db054e269438c8ed30e52202c32586431ca5254679a89a48c870ca44a8459b8c86166a2edc5db1faa2ab25e5cf550c42467255cc36d15712e6e92e871f25c52ab655689a4971711cc6cc4b3f80d2111a595c5bd1f7e42e47874aada5f62ab2565c06d200521861e388609573106c8ea4aad934a2ae453384c901561b6c7698aad149a29e431785c517c643945174ab98bb63bec30b872913492ad60348448955b02ac5424aa98c9e17045544a2f8ca61084339482f8c9e19ca303c6432075176e41786070bb64bec5314607945e20bc2ed86db054e1c643038aad14ce1324287894d14c63b4c79a8b9a929b1aec874894c8c0f30149058ed30e4e1ca419686cd0c96181a559c07d20f928be5598a67105e176c55a8a631566299c41785db0db63b4c79a8a5d099242ec5174ab58de21c646028ed31e6a3b545fc8b9d17962bbc2b7863506da106c1e3821125592ace41785db155b14c47b086110e52298a3fac3690b723ee22edc6bb08aa176c3fa8a670992142486f8513155a1824279882910720852556c6db0d761324153923310fe085244cca7f0b822a0a2edc6db054e1c642ed8a67155a226443f8f472556292a556cf351da61114556856f1a162e2c5394aad8992115435d923310e621fc41492ab148e2f8c5214aa9a1f63c3a2edc6db0d76115437882a70e3214c48028f611fde18443948a8314fe27ac2e085da905f20bc4d24a9f854e2cfa4d2c0ab1515254656a8acb24a62a9a4a6c56f1b0e2f8a417d2fb01563b4c5268f35150a29e44338a3a90173abc7698b411676494c79a8b188feb14c486f47db81c64172347caa9156a2acc4338a9e8c73194c210926e8c0f2fe455d8b2b1659162e10c81e2865719043338c5a863b108433b41d1884a18c433b41838ca219ca055c6bb03a20cc436d80ab1e56197452540ab81561b6c0c188928593106c87a42158db61c0a0d7c58b02f9060e41c8ea68157299c05581830ca20cc42588891054e1b6c35d92330c1622040a6814f0322224c3e3821503a223440d74215808200fc17241af8aea15cc3a48791030232a20c1c1d115061aec36d8331054e02ac22a92671e9e299c0c1857f03a21c6410a819105920c6429283cb112622443de87c7107221cc7a38575195213e40c0814b0f2205cc3ce87db02020cac90082cb05c207c40d742c9955a0a649788bda842b299c0558331054e3d3c0c181d1042a28e421d90e114fd085605583310db6143431c81d11495060e05581d106621b6c15387190d76299c22a821514ee15bc91986950ebe22447c2880b1e563dc43038513063a4c1c0c142158322115438c83c90a1a20bc347814b17ae15bc1b686350ebe1fd4405928307dd060e943814b029e05340c88a390e8e26940c140ab83a20c4405541d183a20b247698ab90662085425888911d62074436d82a70d76299c8f192331e6a06444a8894d0c1615cc2ba8ca925e60c7255cc331042a12c444881d10db60a9c39386b70a1a347491942159da6074416482149547187c20242c98db61aec6704215842a3cd439392fb0e521b343258b1505922a8a10ac1d106621b6c1538719042a2ae2757c6cd0e4d2cae35c82a70356431c19493190fa1085635c8a670a1a4b2c22a81910a26085425f856695734bec53941d19d5e074419882a723c63b4c39487270c961b3455c868b16553abe0e892fb0e521c9c32586cd15760b245964eab8d7a4802677c719041e18cc42b4ce1854e1c64284851908aa4c22399cea714cd074639981d1066212c4449883914ce226636d86bb1d4d074639992fb14ce07440a588990c2e141434e87269133132435d86db0e461a74280851311323dc20e8c4c90d760cc436d81d10c0e2fb679588999fea224a0e8c331054e0c747c2889903a12f8e35c90f283a30cc40e88f2a971710842128b8a961b10945864afb8d72489a399c3310db60a9c38c8ed311064bec39487270a2614b430b864b0d3a1adc7b887331126182c107887308a62ad48f18ab28c73197418c868f0c722252569c63f08760f041dc924d220911fe7de8736830705cc0c18567020211fa347c3190a4a4b0a31cc68f0c7123c610b8667051209ba313c2e10392069a20bc51f1d550fce28f84210aad06de10781b68633197429287368367197429387368213197c56940ab94ce04240d98319032202ac16d86fb05360a641878063029205042b6843b248902ae37d819115f6106421d83650ab60d5419882a70e5a1c5436d82db0d760d2c70b89fd14ae292c51c84530cba0f1c20b87370156224c3e38ce124d20b841948a7f03923ba44e8431986620c645414365932605242b341b394c6299c1b281b305320a6c14e83f2836706440d941b78ca23e3a0d9c52d036e06ca1b2ca6703220d92228c6170c3e1a021b2ca6714c604241b243c58dea19ac2d8436585b61cb41aa834b0df609840d9852d1df6159c30b91610c4d09860358069061d)))) (q (q (ReplayFast.packedGroup 6 0x13a2815c05b00be1382771c65d1dc53f9602d805f09c93d7e33486ef25253b9e01b8ee684cf0ecc8d18266965707ec0f14a538dae2caa4d5ca231ebe294c94589aa94d3011c02584bc935726ac534851f148d294e7af8a231356294c2938a469357144c4d589a91fc93d7e511833b1446144c7af42398472025a811c12f20f94046076902a9fd3012c8d54fe781ae037c8514fe582c222224a6c50f12993dce102829e9edb02c47e890229e7b3acc18d4f1f87620e4a32cc6e30cb13bde19491cc9d971b7439b4ea788aa3fa25eec56f25b52efe04f84048beb15e42bb85f4971f07ec7b6491984120c3a32cc6591e3d216633288588f631c7c93c46cd81020ab4967910e8d93145448c45b79dee16dc86f85b081031b348bc86c90d9a1ec40408a26940f28642ed8a0696ef176c5084a1b9436176c5044b0b80822c2a5a9c6651ee525be32692b48103404404048738db23b2a433c6412071020604086cd15151a365878b2f110a13242878f0f0d1a3eba406c3d307f91b3e19f879a89eb16e41bf880a83bf077c92d442b8a3e285a040c80d010103ae513833313d5020604086c90daa1c54367856f0d9a1adc51c863509ea197443383c71e562a0c44a80eb165e215c8ea9037041e2742040c0810a261a747f9842a901b1b2436682f9142202ac19a91d4900b2d4c0558b7688570204215852509eb1b34525442b8d9a298a11dc23d018608ea1e6cf531fcd0aa679e904e8217132453340eb965e15bc31a9037078e2ff44e840818216485c8f188911e8e13d422a84f3079a1adc367856f0d921b5438a889310e603ac0408f2f10ba20349438bbf1d4e299c3668bdd055219bc4b78b8f0e9610ec402842b1d0d2f76085921723c622447a38f2f0d9a0be45ab4bbf8d921b345df921702161b2436786b711223d1c7978bdd0b8a40825eec6cd17b92efe3cc8a82821746743668a2702161434900410b8d9e1b247f286cd15061b3451c9217244e1b247538a67177e467436a86cf0ade1b3446b810b13a218dc52583cb0e2a413c44a8bfd23a9489e8ce86cd144d485e8ce86cd2402289a7f2cfe50f3148063668a630d3a05849689298a1831a7434b90c0a2c306448b08354a3cf1b543cc906717c53a9e36486d51d4e478e8ce86c90daa1b34397865f23ab289c80f89ea9d4f224c41c86c90d6e3a9a8cec6c901561b348bcc2f91421458617c834aa06f190481b5105829649aa430c36d10c143ee19d87faa1eb10ec2b6448188aa0db428684809e330db493e8b2690bf1c54153885f1e3143ce0c88568a1d316ec53e50e58ca21cd2131c27f04c5438606f8448a09711548254b958cce2e52085c64d0215437e1da82030bf142fe86181b924613bc6822804f1d35042e0858ef08e8b0cec78186210e8942e6336873ea123176c506508d8bb6288282ec49f0975413e32e85250e5d404619d90108d9f1b3c3668a769fcb22544498b2f10723f9281ec9eb04fe2742364c6c90d9a2a1a810c6d5217e1e6260fc5c10b76307a801c5e10d0d3dbe33286e91edd3fd697f87989fcb1b549624fbf8f3210947624fbd90ba436c5934fb987660e4a7b8c29925c93dbe31d85e122ea349c2c98f890cfd3d862058db69e9f41dc6b64f23867e236a776c3bf22f13ba628e86df1edd3b8e36a872e9b0f0a8436188709a3b146479f4b0b83da2c2a685c079015933868d4810c98b7049c09086ed215d3016362872297e702ec3068cbd18d52fc67188d8b08ee38aa193c2bb064d2fbe587836d24f92f2e3a6878d02a12f1622d85211e451a3e31f868e973315dc9814b97874e4a725cac71f1dd92e4605e91e683671b7c0d94b29867a4b72593c6bf209d2c96296929e961f1afc7714ab98c6e40f2167c1a1059d2ad635c90be93e701ac2fc497f8c6e40f40d5897e92a318fc340494d8c6a2ae2407c3bd088d1cf639486110e4e1a5c39e480b8dde4aca403c29917950f1621d840307fe3e8c1e891992209075e0eb83c48d1f10ec3424643829605ba2edc2db0e320a9c36d85db0f62190c26184530d761bec4074643900e190c2ed86db054e1c643478a670992143c5cb92fb1da62e544a68b908d1f176c32188070df6202c0c8868f178a2ad2347c5db0c861ec440380ab12a2202c38c92fb1da61ca4905864b065a1a3c19490c719ce4b324a8cb29161e14342878b2514ce4824593480fa48621fc4388d15029248ec1874807901e130c22989510bb61aec36d82a70e32490c43f887d10e2201c2b88d1523263cd44f98a7e901f176c4074ab186522b623d8c6430f62299c2878ab11d5e28e2558c7b114ce132437d85db09761aec36d82a70e3249c468a8ab108a621c443f92429563176c52b4aad8a12298a3d8cab10bb61bec55686431d5e1ec4576ca630a1a28e255acbe50a1a2e5a3d8c5db156206443d8866508762bb488247b18df6176c3218ab1032226945a785130db63abc52b82a70e32130c46b8a8314964c2c4a6865314fe29dc33486ef1f164b7c10e8ed5065a1ec443489d1204227aa558c0ab1d5e2a2a3e8c0711569190e2ed86fb0c8612ec53384c91d1d190e3e8845308aa190c2ed8b990df606445588be5178b14bc1b24ab18e524824729864b164a0ca45584b998bb6190c3e8845308aa1bec7578be5155b14bc4d2c19106c91f464d287d10bb6130c97d8a5693e7) (q (ReplayFast.packedGroup 6 0x341a08bc37b022e11cc63741d3806615f42bd902c822f11dc1bd40539896030c1cb8053199e0dec2398cd280a728841cb89871e3e312c05c8083016e0dec1b485770af22f2402982db17120d4c63b8c4f193a329c646927d192e0b742458c9317d609ac64a8fd119aa05ba029cc4b0172020c0298f1306a6313a029ca2117920e5c4c38f1f0106014402a805306f62e4c1a98c9d191a49f464b835909160e1c08b87f10012074a5c9c08306a631da4c3c6a30d5e261c25c4a2197ae312a1cbcc4b018a34341cb8c4b018602e405b83bd1442051c5c98c51008a11348ac8c2f001a02ca617c61b0c26443c3404b9386a628860418caa872f312c06180b9018a020c1bd83690c46184c2bc839714422f5c2b08f1f0ab631dc6278c8f192e32846528bc91e26123c1f3927d080a2e4a5ebc0c51a19288668686a30d5e156c65f84bc872f312c06286a30d5e0e5c25c8cbf1a190e5e62580c30172020c1cb8a21185e2f5c1bd8579193a314c667855f17923c4c63c8d0f0eae0f9c5c94c2f86f60da4616c6230c2610125ebc37b08e6347a510cc4b018a34141bd84731a0d261e1d890aa872f15e42bd8396810701541bd80c101762f5c0419131185a2f247898c49186e32fc61f83590b42288461891ed186603944c38c2f070e1e948954c2f997e30fc241848f0916311c621855b077a050c2704987810603045108c3100aa44c405d8c2d17ae3c4c61b8bc9189232fc61f85a1130e0dec1ac8045016e30bc61a848b18860ef47cc4c35a34221d2510c0c101062f5c8988bc9189202ec6168f13186e32fc61f85a1130e011489f8a20930f0dec2bb8579006e30d44c34a21810603045eb80bb185a3c4c61b91311792312465f8c3f0b4218943588579186630ec1928a21062630f41358f7e986b160461a40838176020c62c4cc180923e623edc2c50fb532fe2bc857b23a5020e0418f7d17ad2f261df8bc899130d641c24bd797ae41dc9504c87873a1d7263ec3a10eb90dee67990f106f530362bb857d1976419441d4b21981a2c8488d485b8412216a175c61b0c4a15e42be81fb03ca079c77782eb01be3f8a62fc5770af217142e089889873011c96248498d8221221bdccf30aee15ec8cc8cf318be0dea5ebc0c7018230e21bdc37b02f615b41bd90810c36184c5eb4c0d808601046604b1b963633ea5ebceb714d619fc6068d2495574a246354a9b88161e5a3b6cd13228233fa1bdc37b0eda32aa400c2091df11db667990f119e62aac3b68c591002064406780b51f6a1a8c7c08ed50a7520060c886130c3619fc75b8d2518fa4b6a3b6cc5f19e50dee1bd8cf31f4a0edc2bc8f091a02102c686442f9a12102c67f442d8a3e296a1bdccf30af210b41bd8f09192d0dee67985770af60dec1db8a9b06ee0f6c65f907b187d0dee6798aab191215dc2bc8cbf19fe20041bd83db02d244ec6438bd717b60eac05f85bb0eda10ba644c5791e1233da216ccf3085a343462fc3b71f492f3e276848f20f92f262bb85790cfa3d2a590c2ef24f510b62168caa955715dc2bd9198885b10b45558cf29637343c2458c7e9557106440086230d6215dc2be869b227605b46728c6f06f63fac83885770afa071458d8cb2885b1064679842d195620040b4816d18be2aac7d24b1b858a2c82555c3b908ea3222400c6230aee184c2bd9216885b10b42a786af0c46052c28285770afa20045e48bcf227a4a0c5558b1b038a06ac8788cb090031424216437b8aee15ec1bd442d8aee15ec21683db06f510b61ce80bf085a2004611915c997f15e47844c819a4a48ec686476d8eda200254dc5770af60edc65f47cf8f9e2a6a63ecd0d1a42152468b4c79990231f4242848918f131f667c848f18f94bfe09c9042a5e71dbc04b52e58efa4c42971c50d14c54b7e35186af25bb011c02584b8a5a3188c309869b25a1305660a850918054b6e6068a6aa5a305b420287230f9540b6022902c982704b40728c1296871df45a152cd94fa29541c18a48981b15dc2bc8c0ca58b03b479c52c381da1ea2306c5470c193c7e2bc857b1e3d4ad608584ce9e2707e41348f12a56702e468552ad819205fa0d6c237035906be06381af05054a8605d80c718a14a7e180927aa53b16f42dd8a80a45701140248276971315e42be81f903cd2d0e3c7817c95632e245588b42995b1b9432d832f245531c60e68cac98c7318c63852838aee15ec938837aa4fb325c64685a1194d33266648d24a4f715e42be85a8999333242d08d00a4f334946798581196d49be64a8ca6a44f30749138b40a4d72ae497b90c6a4d30f04934468d8d7e1a328f1c20923c549a610385f4a4cf323c1168c90a4b70f042fa4cbf87ee0dda656ccad0b0232fa64acc9519152efe3118613177d49362be857b2499494e151875ea277184c89d4cd9996e33641178c4aa49b16ac7c0523b8ce23362918c1ff0381489e0d58ad499e332cc2c08cf0a42f100c1bd513f81ea44fa2f9c3c10be548061de844ca3c70efc2fa4f2181024b3c79051cd8a621d028d5c0c1234704c40be4f9d877a3e72698cdcd1a6208bc6e9519d94ce29aa8bccdef1d0e153474951079bde3a3c2aa8e869d07154c2a88e82879b1b5428c85090d76042c1e691069d7749dc75d510f8bd617b403a50df9aea104c73a4d7b9d1239ec2058d7aa07311747f950378dda) (ReplayFast.packedGroup 6 0x23260798ed1135e247c2cd899900c20194033910924e217e422789a912ca171446648c1929a3c449554881839a1962412c63d0cca1a023f8c0f306da2592321c50d21c50f4e14c925c81e7234c98687f10c86234c07988dd104a0f4c47688810d8a00e439188c11c8d220646488d30fe20f4c47686c511ba03cc321882511d218bc44088a50cbe00d40198039058a1c8c6978d990c920c042c088e511de0f8c85948c991a61fc41e988ed0d8a23740798643104a00dc01c8e090e462306324836d11c90f4e46e80f30c86220445288d3104a06ac1e948a5922609fc46f488181e6190c030800f00ca0a7c01980371102237c450cdfb1a7608dc713488180c203cc0078065053e00d401b8dfb1b160b14713482580c2003c032829f0b3600dc4c588e7122209fc6fd88a11c4d1fc63f888d30b361b5446e865f104a220446048a1806a00cc11b82c51a55220635c862f1261209607988c88fe303cc464827924ba237413f88a08c87234c07988dd0cbe423c3f888250c861b5444089271246238435c862f0b8a09fc873488181e6237419a80ab1276238c97e89368c8700d446988250fe203cc847830711ba197c0198a8111da24a449f820b04fe0cd44408ee10c8503ce07988f700660b0c452822f1a81229647b80f307a724bc161c033006e3eaa079c8f7006e00e416188d3114a0ca40798903126e0b141e940f391ee0b0c45288d32206442446e800f00c60184019800d006e019418782db066e48a448182c51bf634d41a98dcd026203cc3c7877d196a369c1778df704be02c46b04903806a00cc01b8d89046e34ba452c8d322122292161c2c311a523e61519074858723e447b8035006e00e42cd91031ef6339c7028d951c8e1adc16181ab11f70db448642c38e2a24444c882c30daa11dc2388dd091f3442446e88f70416197c3f8882512563e3c4a048f7806600dc43788a091bb2374040800f006a00dc3f88ebf11ee23e40558307120d2376007890911ba4bec48148dd801e23d400789090b3623fc31786510d8200cc01b88fb11ba092413c8921120e1b54498c5c521cd24863628ffa91f7003c484859b11fe00dc01c81ab1c120db479a88fa91df003c46e873111c1209604089a08fb70a8445646758b72060a1e9cf35104a24c2007c00f11a50d2644a88470305003e768800e8027194433a400f91de004c49087db11ca19241a483d3006a00cc007800d02ca05da477c013124200cc01b895f11de085c32682850499004e00988d290bf1b8442f43d38c9200cc01c83d30809004e49080130b363cd44a7434984420ce418f401392660d24009890d9e6a2432009c6b900261b5431b859b006601940339109126a17e432885c5217a439c116822f1a7d24d6884901f0fe2249c2ed893a86930afc0318065061e24cc009806300c2019403383491fea4bec79a89569267256c9388917035649c448b892f065224fc7b1869f1fd924be01a8037007237fc6c284791c05249619c8fc10d3e1c9a490c063006a00e4033891f233a13a42878d9e923f00d40198b88919b00cc01c8d4b1ce20f8c7454417882e3ad477148bb8a3e3b8a456c56f1995004e0098ed913663b44009c06500c601840338b93002624bc1a48945115a00d4019817900c600e403388bb123e390c7288477119a393248fc0630072019c23a84791c8a3904466c55d09d122ee0318035006600e40338d8d1a5a36446c983e708e625946c783ff0ab613a2456c7f11176246c19488f291531bc4836401397262334009887900c6019c5338fb309ca22b42ed80350072248426183939cda367423c8d9e802721e4031801300ce150427483931152120c1c789330bb6247c49a8fd7124924d626489349267019c0098483071e132449983411f1624e449ac3831ced22a64548f91126922a643c85db11510e4e43c892900c60184007801300ca019c1a08ed51f161bc476e899d072604944bc84c112d60e0c70c8db305ba39625ebc3831e2924de49b859b1281248e491859b12552e4e823901f00ca018c1874b89832205e2497c92f135e176c4a248b980f202e49798d0a916f1afc7d748b3872212f21cbc635035649421a4c39700ea144c1a488b911b222cc29388b708ba144c46984ff0c2e1ca2510c6f901020aac3d8498786da3ab245dc28524b922e62898349072e01d445d88d90a4a22ca2cdc6cb0b351fc604082ab259d1f6e10b864b226d0e5e2898349072e23623bdc049008a18ac30f8276872f0e5c45c852711690e5e02580470a261be425e845d116a149445e4283805600f4854426b84b60a0a0ebcf0903ae3f7a115c33f2399074e115875481ff18d486c405381060dec02980ff18ee05b463f847918b903fe02980ff010605b465540ff80a6020c1bd80ff02d2318423c8ca081ff045c02980330106014405b837b06d21abc35885770afa03fc0e9826b18c2313c07180bf017a326464783bd20ca2f246608c8b24de323464882c5020e1dec8a4426b8d5e1ac407f811700a600cc02880b70c4615dc2be8147227614141cb80bf017a09ac2b083bd09c2120c3f89065179233044c38c6f19ca1f6c659498786f60da42bc8c150f962efc79c804b18c611e41bd47f186f6334c23c8c64872f0dec0e98c4d08f2315208bc37b022e31b423c8d0e84d71abc311850506f60da430983fd15da))) (q (q (ReplayFast.packedGroup 6 0x2214579920d16c12bce48e901325f6301c82389cb15e52b8e8098a8925f6404c54290511eb618dc80985c515721fa45978869110a3aac4e58ae2923b247415f894f25c23b4402e805b061d24768098161129e416448e4b0b8a1e3efa1a1c66b04420d0c0f0904d246e022c13b4af980e24022417c631084a20ba4cfd293133d0eee35f86c3166d0de632b865115f10d861dd836106f1162e10b858a95fb0fdc1ba4afb8056030c3ae4ae7825e0e7c24592b48c0b04bc2678ae707a5105e28f84168c0718143019294955703940a94aa9809206744ad4a4f8aee1b1c35a47538c8e47ba39ac14323111c4e05c9289256513ce199905a82131b84084882d0a321c54284845509e6181430487371b0e2242084c519112e1cd432e8519112e439452388970a321cd43898a4f25f6225c28c865d0ea60422389c71325f6146444b86cf0ea62da2389c519112e3d4452792fb0a32225c3678bdb17421c4a527d2fb0a32225c82487350cba2f7a362c6c50bb22d8c88692930e2201961de8064821304245d08b568e27042439a46cf8cae3b2a2eec513149e1b3c28b8a448113022405441d983b217743894a6f877e113a527c5170a322932505d21904360ab47d08647037a3d0a382c6b921da1c124e5c27f2491270606f87a306e611324c7c0a724be3faa4bec33b178d256637684d31a4d24f606c844892430edc22449158fa215921f7c02b006214341e4863107de2702475c6e90e21231606b829e82c723140b188d0913b03c492041b3866a06ca0b1ced102c63cd44ac41639da23b4c4c7889d005a24844be8eaf261a2454475894f25f624f494e8ef702c52486769898f005600bc49041638546058a4e1d0d71d59270622a9286936703940a842eba2720b143d08779020d003600682ea935f003461c49a9801a3e724d0c00d24992676006910e933300347f44991801a3aea4c5c00d1edd1a260068688900f0034403497f801a48fa444c00d111125e6006927692d7003490f4965801a49124afc00d1dad256e00692208a6b003429a4957801a3e3210ec00d04390abe00682ae911f0034447494f801a3a822d5c00d0b5525160068ecc9283003474f45e9801a17a2145c00d051524fe0068f9a852b003414a493b801a32e20a2c00d0289036e00680da927300347cb4937801a3d0249ac00d1ddd00a6006802880eb003403a41b3839a06ca499cd41045e381232cc71d25ad06ce32c8f25036524c612182f9225124be00683bd1f0d0f362a083cc925718dc57d46438d7e190a40dc043103524a638b8ea68c1b03043064927855a3c82424c02f16151b262a086c882c718dc42440918122058a22fd0f108bd192e20e864a84571bc4115442d8e5a10b2240c6bf0901248e31a8bee924318d478c49078652241a48fc63524a1041e095810692370e6c64441cf83da073a454c5331151245e37891cc88c30adc230491381023fda16cc08105b11b4604086d09223020484346998d321a6c34e869705ad09ce00f82728daf1b5c554490f8c8a2e6a1e2c63f0789243638b8f1c92131b044bf49078d8244b2481c6bd21a11bde37b8f4491ff0d748cb4207801a0f041038b84820f038c08348fb85de3f3240dc0c9190d1ee600681611d3e206a135c1ef0f7209aa47bc6970d3a12e247ac04b008e117437684b891e7153c6f148ef939627041c189c291db217486d8b0e82c70034112816291d3127c80b48e798224ad2472c10b14d6130452a413b827645348418121024e12bc85748e38bba2d7a470c00d1d9d023678280b501661134223808d0cce476246fc42d14b6145c53247ed801a3bb21c2c48f22f502be05d8aaa800f1dcc3f680af000e0e1246ec143021a020485083b909ca464c38491b506c20b5a22fc143077213a4270870d0e121c3c8d482d72142117c8da48d3828e157427484e10e1246a424a82d6919b01b403585f68c3b187420a45278a4e293a464c237013522961d183ab1ccd1fc68e78f488f6b194c42387fd083a3f82325c3c70ca6105231dca6f14160cc450e459b805e414a158c08105620b621e9c12f02290b0e110826e81e70924127819f038502c60068ed71fd5019e0068f9880cb00347c440638cd6473c92391290b31018631d85e123dd00e6006804715f900de006924506a900d639f86110c420942019cd7d1cc6097c7114011a18e003e0d587cd167100364698011060e01840089103001e019436287230c960a7c00688f511be22941e9401181e6004404092cf20761a9c30887f10e7d0046006891f0b36018c01c80671222243c48b84e9099223ec736400d81e6166c007806300c2003400880370072019403382bf1da200cc7028e47061e2c7419f85f91f1638fc72b81e50b02385405888ff04be35b2019c0351da20afc079859b001e018c0308033001a004401b806500ce0b141878d350de62c7419f85f91f161cfc7038e0f03ca18443108df7226e02c40f8829f1ac237ec12e807905861ed201aced1057e03cc2cd8063006a00cc01b803900ca019c6cc8d891a5e365411b830f0de62c7419f85f90e7e368430886210b0244dc47347f1869e2d3a1e9c033006e2282079c0f307a63cd44b243d381e6232448d8ed1135e166c4cc803700720f6c46689a907a623cc0d587f11c1123361ed891f0b36018403280670cde17142fc844f1199) (ReplayFast.packedGroup 6 0x238444e83b902e60d3c927873e8f17021c29b8eb907fe4a9c23183b92001170e3388e628b1718445514277906630d205ac58b21860932043c66f016a2be425d806f191214bc2ae817302ea050c83b84e51fba0f041dc844f199e170c2f4829f1a0a496443c866d003e021c13b45e984864a322e1caed19f1113e757930d185e043205aced1016a14bc2ae855b02e605d43878ccf040a3b4466780d7028a0c1c64f41e383c63e2a0becc4902fa04b47bb80bb1a9a2e6c6b1417d9b5e36a46bf8d531b4a097c09880bb0b8502d676485e91db21e2c57a80b509d619bc22784271bca37146db8d75187604b4072807d194a05f257ac66f1d92113c76887cb18c117a61a98ed916ae3f743e7878b07823b240a3899917d619bc2278cc109d602d42f4478b8602405a2f4c00315ea109c7178db71cea35d473580e500fa00c41ac81530f161e343a58773032e2e440f28e1c88472bb47068def1b72387c01781ed1012108c73783ab0bd23a52211caed084638346f78db91c3e07b409681869a570ee4690c14909c133065ab8ed107823302687cd0106a9342e7258e2f1cea382c55fc22d11dd142e2858abe9a0b0d0414f4d0181ae019a67cca711d2933ce5c98a3899a3154c0c344e780be016c2734ccb9996362a667caed197d2be61de855b15f2139a665cda10ce2366a630cc611d0d33063e58cbf9d0e38cc3388e94997338cc6c584791c55113e1de844e994b3de40a945f38cde15e42bb85f3190132767728dd2992f02140544c93a1e232321eac3ff00420f548e24b89934213f45c442d381e20b4c0e086b5004e119a648c03f030d078e19f81e2991b184c31183fc98db03b498e4427884e31b420e8a409713057c27d8b890d6930c601f8c30983f229460f818680df01cc0374c8980da01a42724c87878217dc037c06f09c9304609e8c1083c73f744059265071e009c0f14429883e10a45204c7d82920c3a128c6130c4a094263cc6172031319630892ec974f17142e08ba6848f0ecc1ca41a1834245b45274241848e0902613c9fb144a0ca44e7426b826209aa60fc3a70742399260ccc1f184e3062173c01f18c906960fd82e7034931de739839b1cd130c60218c3098db109c5184b0d8cde2c442108b0c94e331b453a85c114e131b62e290e898cb008c0b24c638a16298a630ca6d084a28e2404c0c9007e04b48d6880898b3032494d48a5819205fc3c987950eb6206c4524c53806203246294833818e20ca61ac833019630d262acda31b06375c6e582eb1b9d07168ca8027071d06860d081c50afa1ad2629c3a3030d0af615e816498a3057401441f9809207e403a4c4f9c5a31362418fde989307cc0f88df4988f186c39f4c3b819230ea068c04501a1005600a80a8988706342264a2b94563a2c1d08e7494570eac1ce8e7c884f10942108a2a8847109c2118a2a987f04b438940cd808a033403a4c3da00a331a61dc0bb1ae920ce6ac88331acd30861db8c209873062c0c78074986f154c7174b4f969e1cda610c0d9184130d605e8d5a9867012c1d78074986300f46a84c2f803a02a2610c015237530560218c7c982303d40924c0981b2113a5ffc64717ef1b1c75e4bef8766128c09e84e697d7051c8c448df8a32147c4028bcc885b150421688df14992f7e062874f0eb6308c3b39177083602625edc24324b12f1609e8998975f09a45d0c1f903c50f3622a83cc8e070b8c097870292130a8c19489089737357c1758d6a97272e4c5cd8d4907c235125cdc3e307ca39ba5c9ce6b1a8e0f9c7434b8986ce0aba5c2cd69081638b2499cd7b081e10246b948a191423eac49946038c0640c222dc45b1f8a2f123fac0d71ee519ce31888470fee0fac3fa86728d8b1bac3624937926e3cc25c1c2170aee191c3164b698a1646da5b3c12f0916133a4d4c0451351181607283a9021618125b2c58f23b6448a5b0c0d9076e462a5afc0df0cfa0efc2244b5981c644aa3d1c7a309aa25125abc14709c10af600f82bc834b06940f34b519b760b747104b4f8dc21b7436f8b58968b15546e240d181a201d215ec01d057907f602481fd00e92176289885c838f0c2c0e34aeb9d8a43920d0c1a1038910b62a0842c938725341b689c28c9f1954329864f15d50046194801084ef079c13b4b3980da01cc14f4af59b8237143388dc8845f08bc69e4ae5943a28542128a2295bf1864308922a8d931b245c18b65065e2bd2364c6c915ca0cd45a246c986660cc456f40118546004228ac5150d9110b62168519147d2cde1cd91668f9f01cc03784e08d931f3c3648bf6964f224c36745d18b020e9c2e84af7832a064c470899d08824452571c4430882238232dd0cf1055169e32d85a68c933abc32447338d761cca324c649202627fa48ec6b920d51d463a88f688c933b4c768930d0c91240e22a83c906da2c9c7de8829109615243fc83ea90530db47d68b268c93192480989d28c934bec48e90130c922ffc60e8c211e6a2ebc3f4814b1d820ce419b92550a1a2bdc5b3882904fe0a8436d8929069a33423f4c7270e521a7c82b4649a02606ac571814b0fd2240c3948649123e2eea481cae302961fa448192fb20262a12481c90315e70cdc76049038b8a2ae44218717035615bc80987290c921154481891f16a11fa631b92fb123a404c6038c090b8a2ae43f48b2f10d2)) (q (ReplayFast.packedGroup 6 0x143c26484169783043449f4ba7974e441a5b3cb6717812fd634e86a50e212f6e5fa8bdb0a96153473f4bf59bce37b42a48de09757267438848f3975623ca5f9c43f087201d259fc071167d17460f985d097b73a142aa8e8c978337bc747854b1d252ece0fa875c974f3a0c6f5854f1bc923ce5d388f31bd12e6e2878a3896cf2d9c5cd4bab8a86151c2a28dde974f15442a98e80904f036404443198796209c18c4b9b9be215447484acf8bd62b3a5b3c5430a8e37aa544ca230156283a509ca891452176c50949d793ae176c4ec4b658c2e187c3424b5b944e02ac5084b5986f60f9c1f08c408c070dec1b480a71859146628c850908aa180a046c0d301192bf6332922c95f339ec74b85a11c412bd60a192be95d30f041de868692970dec1d3839b19fd0a4e4c0836d12950a36146829300e91aa628486a889e73acc2794acf8bc247944ce4abf999226221e8c3d108051dbe8db876f256522ce2d888b287a30f449394aad8176304a555d179155637942a38e88955715142a98df095470cd44ec425d97ea096412e8d6495430d641cd838695372b3c5ac4a5b8a9a05fa522c875022a03946c049cb8fd60e1a354c5170d51264e1a0853a92ff226454349578f1e1e443be8bc320fe0452499c0e52255244e68f89a10f9523be05d817e91bb43c446e489d873e2d9a362c63d0d89223e31989ca8a4f1494293420384062d92427c3b715f920ce1e892e68e8718d482541bd837a42fa323c647111d18b637a897e8be718ac4ab442d885a296a2e1caad14d913f62e18e5c89f735f46a58033117110c63e58d1e8853080c0d344279fe2463425e4423877a310a1eac77d0f1e468a1b9c07d15550d962a992ac810f2e9c04342d381562d6a009cf2d1e66004a137c6110c3209ba13acaa104fe2ba20f4c62f0c662722043cbb3175500de01b808704ea12ec0a1899304ea07a2147c3f7124109d601b828f0e3a021c30d8143060e33820b1c0ef02c5021e01b808706e60b4c13a866f07aa0d9490043d5806e15a425d43738cde0dcc04380d9077a11247e588d711c10dce7688a4b006e021c7f782470dd230f418442d3806e0b4c1a8902f03d10b4e0f48087006e19bc14782d30c22187c1b9819117d60ff21b9c087006e0a3c33782d3032205a430f850319810c2649990df1af50b4e1de8561213109d613a80d90ad10ac619d8742810f05e404381e9832212ea0f1c3bd21c1068606180c51c5d05f61a88178810f05e401b834f205d00de043803702d605f401b814303c613948fb81a083c705f4043803701de050c08681e30e6a13841de83fe83c71ba4297855b09b60ffc1ea8c93109e244c0b2417d806e021c0778143021a05f427283c11fba3abc25d8c891f6a14bc026866f15f2078a0bec037010e03bc0a18163860e043201bc17d20ee464c0be8037010e19bc0b1852f0aba07a41698fe500de32241848d05053e343c43c900d18fa0ee496c82e7206a0704158430985a600dc0f483db02c6156c2ae8541193a09dc665802d02620d5439c873b061205247ed430982fe1e54001824714561d7441981f5050223bc73e42d383d2029c0be41e9810e05f4042803703d2322405441e982c614bc2ad930d199e0d340b1855b0a5e00dc7c582472416078e5768d791d2a3a1c73c840b259a170452241a187720ffa0bec2d302c712ec01bc0870e3a1ba40d0852f0ab6136c1b98085006e059400b870f0e1a0c2201bc373034215743378bc1006e30a43fa833b06a900de3878bc103420dcc83b8087010a137426d855b0aba14bc2a086fb22ca3b441a2830b0676343c1aa81e303d200dc01d804b00b22f6c0b18229084605f21b9c1a105a715740bc426b86f6061c629839b19ed06860d0866f1d924802122c0bb018234a20d0c70f0341090627d9234834309042f9833f06763b243e78ed906e6331c169808722ca19bc29b84fb1ffe056c68287cf1db2078c1238c3103d23b2481586e90e3a327413b870d060e23840d083b91a1610c465f8ccb026210a465c81ef1f4d09062f9833f0e763b243e7902b1db20dcc6638087010a0b4c8b2871d1a56325c114853709f613f40ad89a103c6091c12081e918620d9c2188029043218b41228c9d04ee23841cc84271aea332c717826b1c3917ce3e7902b1db20dcc66382d30dd2021c8b28f8b0e7e0c040f482470be6493c1dc8d0e8be73b240428d2b192e0d541148bdb0862109c0be44298aa610a40c3437385a605e2184d0891a0232020becc55186228ac0be8e8a85a7021c0b482d317d60ffa169c08702d23b445f58cf2810f021c2f9852f0aba156c54d814306e61ce439d83092322050c38e866f00de32240268fdb09ca324c1dc83ff014e3cd46828abf0da229c444e82d315452afe3228597206a06fc0119240954738dc72b8e0f157e39f2233c8a5030e307c63b43098e3a324c0ba80a50e1a46a416b889d08ce0c2400d814486e717cc54d81430ab615740438aa306e641dc8fd83fe86e719bc7c58c8722e2050c2a0835500de322427283b907fe493c39f869706e629c4053829f04aa35f46e48df317e636f2551c55b0aba19bc909866d1f46029c3fa8354953717cc2ae8172906735a47178a9b1c591e2e45188c7039a22aa2f9c66f1d92480425d86e91d921f3c81580870e3a19bc76c878b014e0a7c2f9870d060e) (ReplayFast.packedGroup 6 0xef406f800d00ca26641bd83690aee15e493c8abe84970c1c34d86130e4600e4125837b06d2323464f891284970054387837b06d200e466a80310af215f42bd854109a63ee4590824b05f616a4636883b1956014c62e84668497005426d803902c6490464f80ef1a0205d201cc3070c2600540b182050e1e05241bd803106d2188c89a824b223a32344cc83bd001a2c844a5803910760934655424b82c625940b191350c261a6c00a8723040a1c3c0a486fb06f615dc12880d713322c844a5824b077a00340328039107632ac029826b213a0a4c33789610ba109ae2a08bc8849700540b18205226a094406b86130e1e186c33f929f06020a1441d8cab0496020c0a4899916420dec018854109b609ac01c8a4c849b014c5268f7684973494686824d161a092a126cce918e60b1465b4163860e00540b1837b06d232341de8c2d01b2093464f88e0849b005438786130c361a040b1837b06d2323461683bd21320054387814902c60dec1b48c8d077a003465d85790af615042698fb91642252c65587cb18e5092e1bd83690aee15e459a8b3d160631c456e4163802a186c309816318ce1a0466a894904960ef4604824c84972524312861302c61a6c6338cd50496186c34087230d6232045db8f81064a2e8c68f88530a16499c6454ba386f608c45d18ce507c2337a5dbccd502d609324a4c16318ce00540a1837b006215e42bd854109a6136c7dc894b164225240068cbb1956020c0c3812d060231b46424949802a058c63384d30d3615e42bd8fb916421504309861b0d021c8c1bd803112923204180929f202232ec655826b025a31fc63d83e1176d058e00a8c670c26186c3408163077a24f40bc416398ce058c1838c0e82c7320430d86130d0a1a6c391857702c6306a633c70f002931760968c849793014c1bd8031030e2936098812d18b917461bd8031196631bc2e88d1a90a7154c68647cb86f600c40418131030d09363128613049a0dec1b4857719b1058e1bd8853196d005608b814102c605d43098117180a005406c81410d461a6c38888d70fd908c61838230802b045c66a8141002a0dec1b485770c2615e42be857b149a03bc93182bf05f616a46468f07180a05ac14989a100521f2c03b8d07196631146728cc507c62322526c01506f60da43098c8d1f0210c66028430932b346c2a88d1292e726544704127895a049a4a4c0831932032c6474015802a25240a08162929305e42b686a30d361c444ca85770af23f245e48613087600543128c3504960c1c814447786f615dc4a4836d12e500562b6847702ea1a8c34d871104122f2466a81410c4a184c125801488ef0c1c23b401581b21a8c2bb85790d361c444ca8fc90876005223bc56d181e1a8c31286b10c261a6c3888bc922760c9423b824b188511de1bd8ce308ee319a524cd191a0e15346504a0594922934502498389762b0a4bac5a112e9260653589810b7a260a66cd27919b227222fac05f00ba17d22aace5d0aaa397a67ccb5b1515293650b80ab149933de14e86210c3224e42f1867f076e4baa0e1cc65049231e479381c2968b2d146e34cf39ca6393c2a78e4a99c301c4039830e937726f44e989bb0156273a623cef3072119663788c470cb1333e50a80ab1405332e4eb8a13066a0ccc5004bed8daa2fb2619c1f1182917e610485f900e20c3a612c25d1c52384412f8d6892db18644b64bd78a9238c20d1c1a325512c7e016875a96230614752914718652c2626c84d700e92c065888541161a2c7a079c64d01e521ce0d5863704791b8e3718bd690a32c242ed8b008d8b198c36244f589ea21ca10ac6bd0429204e2e0881285cb073419a86570ae20a8436f8c2510e221443e2848f05c9309632f83350542409c9874403887618fc2014c199fce428c21d829e921317144844b8d912e3b8a430cb8d01562d2210fc56f10c1077610f81dc97f7306461242d385a62fea664c71905461b0c8344cc18daa4b1a65fc6c70e21124e22982a10d86124a409d28f1026223a17bd23d05ed32f62e28ab8993b0f641eb877b0051325e7278dad091239523dac6310f69324e333829122e921de64383fc8513199c144922c89e70ccc27988768ba304c42e84c878c2e187c33f44fd89fa38a2609c07d017e304c1b9841b22a909064a0850481fb03f41204c7786ba448a5c1c201037d01a6038806893af275c4f44b45968a36fa2f2cb83042e35da2f1c5e50bc601d2630c19f246131561db8ff098a70edc1af4c4980f601f46944c43970227f24b0c50f12c129be6329175043119f606f867d14dd310638587070d6930f630c86210d05304e05c8be186e6442c6614b8193a20ca45134ac398262a145614b3384363dc2167c721050a3fb41248c7918ca2e0c1674ac3982629b2552c5c515692a16768919c889b32f46614063830a018c5f0423196662b0c1948b8080d301a4226422f846238041178e2493e73a3c6dc848b1cf1142e2858aa490df0ccc763421985321904437824f213608640e149c1938211121a4c34921c901b603689f294ab29545424a898102432a52aca89150108c61188d39046e37e2118c231045a34ca503ca0714a930d606c8c9698630edc1d8836683bb07741384c2f85fe0bf403a4c138a7a2d9a380c6b90e012d6e5ad8a8697b7347c68b8551195523ce4798bda882f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c62f98f27043621ac7ab81ff014e02c40c5858b02ea0dc435f43c589a61bb41e286290d3a4b741fe8ae30d0d0ff626983c5040a1bb4314869d25ba0c3429a8930878b0f142f585ed09a630e4571856c878b16e44ac84d3036620ec47a8513116222f447688c2836729641e281b3087618fc26e83fd101a029456743fd878a06cc2f683fd014a05121fec3fd078a06cc2f685eb09ba0334269843b0a7e22d4025830887fb1ba433287fb069a1a3a1e2c1b30bc20f120d9c1b306a61f620d9c7d90876321c201863f07fa19fc3338b53085e3f2c2b684d3126e017400d80192496018412181bf05f625ec48589b712e2268c0d9892c926f1f6421d856d09ba136c49c493186a615b2350c3e50d41015602a817e833b3b7c0ce8f0d252d093618989b2807b01e401e80c1005609340c349138cd63c22481cba7233915367258e550a9a3762469cb3921c121867b386971ef5142e285876490a7134c01b483b808e340a414c63124d9201697d8a35145a209c2618ed11da61b7c402889310722f8c51948279da228da402c7991dd2144c4d28a668fe3171436a91cb065a2ad425847cba0ce3c3a3d8c51302963cf477146a988421aa212ec25d1c5102fe05f840b000d191e2e18eb90105149e26884d5127100e61c180388a47474432391d10a4e148c51e476da11a29f2358c6e10cbe1ac210fc661043d1d5e2bd8f051f291d0e1bf87f08e07176c51146bf82b2314235ac6db20811ac619a847e8d5f2bfc2ed8b168d47285450185db146d1a6e2e289228723289c5bb8a8683b321845b6411d88ba110437c84b3096e0e4408e81d88c8f149c51f42d385a62df2312c34d1d51188e2928a4a801b00346204621801a2e5230dc00d104d184e0068a888c07003449b4089801a022209dc00d02750236006808c8beb003446945ef801a28822e8c00d1321168600687b08b03003462d457d801a3d622bdc00d241d0b5e00682d68af300348d44577801a4702285c00d215d0fe600683f881e3003407844e7801a3bf2264c00d0d6907660ec853488ef0c0c1828534855314941548f2e88cf286c530445b950e116c525882d0a4a2e3222dd2c9149510c61f18a80885f18fc88644238c32188433f441b8422082c4de436986d22a2a1f8ca09066a27821f1cc0716ba02ac5bf437b900a2f421b4ca4b14ae27ac50881b314fd09061208f5c864b132458540878a12021a15ec71f0c8d077633581dc84d70fc4629423f847e3182128c71f1711093601e8bde84971afc3a141638db61c0a08bc13511cd021e35f890281072e6c536405381f60af201cc52108b5005635f8828801b003400a805f00b6020c2748038802b014c08b8147010600340b18015010e093200ac24b22760052125c053022e020c211408780a6045c0a38083010d045e08b89a11a3e020c029837b06d24b42043c00d23fd020e0c88053801a0dec1b485770af215f4041805d0092012c2fa805324fa329c4c48c95038244f44d14053810600342fa805b00ba017c125837b06d215dc30985790afa014c4c080870aa20944301903309d200342fa804b00920dec2bb857919621d5c2c0898884a3020c0298087001a15e412585771302143c21840878106092c0068477010e120c2734053801a020c2fa804b1296011c029805b00b2012401d805f04960dec01883690c46346c641826b025a450c606818709d22652043c00d0bea012c4a5804700a6012401d837b006231fc6628cfb1a3604b40f883590b42272c3a740839342020c12586130d361c8c2e140839942020c128824b001a0dec1b484bb1596406c2418325233a052403a8999077a33ec6838a4900860d6482e8c7f025a0f8c646808687c7010c1bd8d1b074e00c42bc857d08360f8c48d8c450fd61d3c0fa81f3181a334c659893103cd021e68d8ca10106186c30980870d06119c66a842e88cf0dec1d3803106d233c4659836f03e6015a217c57723e605e2192c00d24b50946125800d17b64672125c00d0d461abc125832504a2156c233425186f615dc34d8251087610bc1b68f7b132d094623b800d0bea012c024837b0d46186c128850b18be11cc3ab899e8a170dec2398d1288ef4b7c00685f50096012402385791a36331467d8b1b12e90c96006824b0bea186c309867f0649119e5348fe4886300342bb857912ba25542de8952885f012c00685f525be11dc024857912ba25542618756864b092c1bd8369191a011c029800d0bea012c024803b0a8200c468f826b010e2d641f08c0d193231ec0968c1e84d70114025837b06d2323400685f51a12315c1f0842f128d092e89d824b002a00e468f826b0c26186c032868084d7188c30985790af609ac623826b0ab61a8c006837b06d21abc23c8c73028647dc25e8bbf135d09ae1de837b04d60f9c49e8c4a84d700340438b988497092c00a4087801a15e42bb808717524a745d84015802a186c309867f001a09ac5cc401580720034934801485270f8421a426b801a15dc2bc8bfa80730dec01c8d1e84a34b7c00685f50096011c2bb857912ee26344cd929d0ed9093630d86130cfd092e00691e282c70ef42744015801a186c2bb86130af21a142f7400d8c26301446b800d002a03744b94015802a26841bd8369191a184c218403988e6345a00ac191001b058c00a81490e1e081401c8cd50496) (q (ReplayFast.packedGroup 6 0x31478b82ef1dc2457c70841138492319463c85e4816305548084021816200847188135075d008605880211b5633740c88dd30262362c0768113016206446e980211b5604c46c580ed025204940aac2f91e15044e25280bf89320b5a058c0211b5602c471880bf1b82459471a81911ba61504719856923da35a4477878f0fc6308c3f58795017603d409e9043210a120c7168413000e45dc48d8529074234ec71584eb1c6e0fdc57683f50e51034e3c48154817f02c471880211b5602fc2a081911ba6044c0b88d690296337406941718176113447741139c6602c471880bf0ab638d4276814b0322374c0108dab0a8233740698d6900fa23bc209878f1c5a1e1c84280e102a5034e09e80d320ee02cc00e92390eca3c040b88499036902fe0c88dd3016238c471980211b56150471785690d42127c69d80bf027a048c83b802522e62e1205fc1911ba638cc71783650f1e308c2a086a11a76032466182f08163024c6c584bf017e0084057cdab012645c46c54095877e07f2049c4751c6500860c880208117120c2458e2d1fbe0d7a03bc1671b1500867198dd3004201dc2ad808b1c6238ac101809505d101de03b856c81170084719855b08e638c2010cdd3025a00fc71985411c6a159c2b48021012635a4069808b1c5600c423c8d8b028605ac4d48d3b03d6030430683e7030e1e441d3839b178638dc716900f1dce2282045c4010a82022c0c08a9b1b15022e0498d69011604b4719814302d626a469d81eb005603043068795015e38b460a82091c6d02be78491e1030a175c0eb4093825a38cc05d80930f1e1e446118bc3015e34ec03c91b722ee45a41ed84131c56463471640af9c6604b4049878f0efa05ac6c588751972123c8ee8e2c80ef374c0968e3319b6335c717856901920d943c787910f2a1df45e1877500ee37040578d69237234ec0b58d8b1c4e00b4237810710ea32d465c82c109061b9c8c98d870f8a0d5419683fd05c102be0968e3306ca1e543f78791106203242a0837120ee34ec1f28957086a120c01b853f09d6144203bcdd3025a38cc71785690a2615040a586a100ee34ec27884ef05e203248bd81130dce120c072812d06ca1e443f2878f0f0e308c25f8cdb19ae457403e80af198638b424881510cc208441d98fdf071e206440a82a71c560d5c42b887107c20e8c2c1836e80ef374c0968e33004238bc1b2878f0f0e15046e086a11a760dcc17840219b8203946e98e330ab638d427680211a76183403d8ca4804338cc6e0855b1c6a13b46e982ab004244643a38a5f006e148a010cdd31b8238cc2ad8e350556036409680b10152008403b9173179e38b2058c5411ba637041de855b1c6a24f415580d9080e02c41c28e2d13323f7c0a18cb88163374c66e80bb016235a2203c6410ab638d46e08dd30a82238c12390771c5a35a405d83848557150424192e5126508e61f28137a0f2026205fce33090638c42398e2b026e36ac05f8e350ace158c25a816723ba370469d81a189da01ec81140bf826e36ac7188e330906080c717856d075208e40b38e2d1b8203941e9877f0f062f0c05f8d69231e41dc03b8d3b0342460209bccdd01da04dc78580811eea40441558576875f06446e942399c6611d46c5823906bf11cc7154239875e157c71783a9095a36ac097803f0096120c0b38dc101ca0f4c3be816d187234ec0f590a6840714b4241855f1ba638cc11c8d3b04060ba623a8d8a8473157c6e981350a8238cc06082e902fe37043c891ed178635a48db83db25c63b4c7dd42038a8233740b590771b8235a405d917b080e36aa04ac3b71c66025469d83f702d63f7c716848b145a14347f8835f1f7614147698be4812b38cc2a8813519b6335c04a80c105d205fc6e0878f0f221e4c8f68c230efa2f0c40f8d691c4e01e438991b722ee08e404b866104160f6c1ef822911423f7c1018e2d1c6e22743b586fd0d76039c07490dc85d338cc09a8551018205fc2398e2b0f1e1df423a8d8b05d236ac072917b0ed6313a203d01101da04dc8b884a9095e101a2c5ce330aa211cc715858b1b560ba680891710df212a4174458b826a34ec060817f0f26207c5738e2d189a04d469d80c102fe1e4c40f8ae71c5a1e445e1878f0efa045c4ab83d3075a0f6c0028e3718ee162a217ce331c62154409a817b1c6a159c2178dab0912294423a84b51b1605ac69d80c10c1a045c3c7879112ae0eb41d2877d17860f6c71b8e2b225631dc002858b9142025a217ce331c6215440bd856719ba03d42018d8b02d640448b881371a761be424180c1022e0e7c71684ab080f184c08644039c6611d471844018906123c47f8e2c87fb38dc0f88fdf182a38b21b8c3a9073a0e8c7188e2d1c56126c7ef4351818202ec69d82f1a0ee35a2174ccdd057740440dac6131e15062e66e8135025a04c47188dab1b1605f680880ed22e20bc4174869909321322058ccc71e0a15ec83740938a8e23ba038c093016201c48938f57014e05f2038cf57043621ac0da80a7031604348a8807107fe2ccc2d640b1831606449528c2881273d5c053864d0316086c83985f30162024c989829702ba00a41b8840105761a74775883285770dc432689c10801024e7ab818b050a4c4c053821b20e602c43018ec306a205bc0868069080e0dc40148e9d0125062e15d81591f8d) (ReplayFast.packedGroup 6 0x35740248d65008e355400c805d1a9e04ac0478d61015e02740df8c0b045202c4045409d808e35540248d651a9e023c6b080771aba006400d805d00be0afc08387790ed202940e0837704520f6c04e80b18186027a052cd4f008e355415f81070ef201246b2808f1ac204ac03b8d5d009635cc001858f1afa07c41d08afb013f0d4c010408f846e0baa03bc17b013e01dc64f81788117012c6b980491aca000c2c78d7d03e20e843ac83db011501de04f80771ac2017400c81bf009235940538243004207bc063808f008e3554096804b1ae6000c016808b1ae20e6c7bb408b8036017c1ba4077813e011c6aa812d009635cc0248d6500b6017401781ed011635c40528c9f1a9e0bac03b82290ef2308440d8d74814b01246b2809f008e3554694823705d6023a045c08b1a9e327c04fc0491aca011c6aa805b00ba027c6a780a5048a031c61d8021016635841758229016102ce02d805d048602c661080ae814b0afc0238d55013e353c0838779005a04b40258d730092359400d8c331afa02946b0908b015f022c6b840a5857e011c6aa809f1a9e041c3bc87a1005a04b40258d730092359402d805d000607b40cc81ad0362206c3ae8d290afe35d41cd87b71ae1027e15f80471aaa04b40258d730092359400d805f05aa358404f80a51a5208dc0d688490f3e0e6c3b38d71234a0272052c09f0092359416a8d6103da00bc0238d55025a012c6b9801b000635e40528d75109e2cdc6b840a5873a334204fc0c70042011c0248d651aaa0be41a68d6f05ba22aa047cc9f1a9d022e23c8d7880ef0b14083406980823f0a010c0211b16023c2014021811e38c40348dd3016236ac0b681671a7638cc6e0807b004238d424484ed2045008601080691ba6022c717816d1a76059c6e0807b1c4e38cc03b808f1c6202c46d5809f20460f4c275877f17861e241268e29014a2da46b489931efd02960348dd30042022c7178167016236ac0b68077011e38c404f83d30f0a208c06e8e3314a22b9c7168eeb094e4bec323409f80d2374c06e80b11b560084241848b1c5a0ec47ef8ef52285022e0348dd302ce3704719808f1c6202c46d580210a9e022c302408f9c6601a46e98021028e023c77080b11b5603741de89351c220b7404f84e901270c04455408f9c4e024c0348dd3016236ac0478d3b02d205b46e08d8b1dc20c4c052848300d2374c0108beb197102960958a450efe1424069408f812638bc2a28e3507ca029424d808f1ad22e1483d408f812638bc2a28e35092a01a46e98021019e023c82f8fb51f22141429d40a59c5e0f940348dd30126151471a8021069e029482f918f0a7a088c00f9186814b00846b4907b170a14f47c582468127008445f80931c5e02940348dd3028e03741de80750402426c45089c6813f01a46e981470042027a052c0691ba605b40594093804222fc0348dd3028e024c51883e507c234ec71580d50772027e47084e88127008498b4069804233740bd80931c62029469d80691c5e38cc61b83e5146205e422f83fe80d3024c71883bd1c6602bc2a38e3519ba00840468d690202362c0528d3b00f2027c6e091651b56030466d8cd7025202643b787670eee1e042378107196a21d423d82a10dce120c34a84e10a6e12ec7c2806902c2218c8818a26825338cc0528d3b012638c401083db07ce020c7158ed3255d04060528d3b00f203040c581010d560262057c0931c620ef40528d3b0182062c0108cdd02fe1e445e180af1b1604048db8128820338cc0528d3b012638c401083db07ce38ac57a8ed1010502be052817b020205e2052d077014a027c6e0816b015e02ce0598cb8815f35a40498e311c5e103c5c28e3509363f7c65c40a5813e37040b58e33004232e40598c371481027e0a5817b02ea024c7188021013e3b4c9868eaf1e6a4abc65c92411da2007456580a8813f41dc6b4807d000638cc1a8814b012638c40c580210b86020c32384eb216a027c2328463247240ac0148dab032e03945598be106e61e348b98e2d070223443a64093812602bc01080a5030e3702052c185015e12fc010814b1c66162c2a888bf14d63b442398e2b0106191c05283fb0d4a2fd41b085931001061e0b5858a830b008408540af9c6a06142418489015d061625f8e350a9600840c28a5080ab1e143be88230f1e015495a41859c6a0084719842f02ae45f46e04121968621d2059c02116c101de0588dab01ca038c03b8dc0816302cc71780dd016204e40908f17030a011c6174121816202cc71781851b82389c7708313069e02cc71780dd0162362c09c804700ea30bc1818201024237ec07b82c5064227ba0c2c3bd076e2fc2094c08d1ad1024e0498d8a816702cc0bd8844816702cc7148e270252370409c802119ba048483080f701f20c840c284c90cb204ec252863b17ae38d20c2c1390242008c71483130162362c04081551bf60b144f741558102080467e86c7061d02ce0948dc11c4e38a418980b11b16106409c804719ba0be482882ef06020634617815508c227bc1628dfb030a061c059813a830f008450e8e3511b610ac51440b38f5246fc05941859c2238a46b4826d04be2762059c185003e02ca0c2c91119fa16441e141559b8238a41898021143a289450c84c5097638c2094d1c31ad204e40b48d3b1c6646e43b18c2300f2))) (q (q (ReplayFast.packedGroup 6 0x22dc421884b1ea6204492a848100f6040c07f84c3090a121c1ad875f05460a945e589b51da226c207fc50d13fe1b041e480ff0832054422a88b7097e23b4289820d04ea042a106c45511da143445b86c1079203fc21283a9161e212c4088257083a133c40e87e30a55054651d845513fe1b042b7871707920db42868635124623b458788b701fe210c42583a90a923d4c40892550902095c03d8103063e261410688210f1a4ad4243925302a10c7e4ff850d08aa1b0447688b7079203fc20c84bf0a26158a106c0c500561fbc3b48433012e1034204875506b608343a642758322159212bc4550a1a0db4240813308f907a631e867e83a7115410782a3120e0c6c3e987d5165e20b4756847909ed06a67688ed303523abc53a81a90c923b4479a930d04ea074c55e892515e2082c5cf836d0ade3b4c0f4871513f63ab442192ef1799074e76981e90c9219440e986491da2273c12b820b13d2407c7ad89fb02960e5a12bc3c90ade1c5448687550296210c82c898713f5074e79a8826835309d43248ed3261a07a432886d50d760d7c2e290e70c9209d47698f35261a07a41af87f10ade06a4328871504f20c7c12b89b913aa276c65e83c90d36074c42142578ade194438a827f137e2f9c1e4927504ae448218fced10672088480f9047063e0d545c7826e86bf19240d48f351da61b54519850d0552290a0d4c2751da6249457981a914b909d698686491da21ca479a92fb1da61c9c75786110c322a0434b869f1d821fa481f86d51fda0cb40a58a0f06be2e745778b2d17f22aec15089871082210c60087c30b6e189c13a435f946a495441688971982279a022c5c5008a43220d4c64907e206a213acb2b0bf216c20d4c4b1112a2cbc85b82790c5e1ae42e2858703523cec79a927504e90d4626b84d90e1e012488f8200865f27bc05589ec863b145425d88e51d210c2609d84b885e33a640ba42eb882e290a174c6f90c250b863e8856c838b1b1c1808fd90c5216647a4830b231a071216ec25b0d0d088e29886f10075087606d8e9b067a3bc48568497071a1a7c356822304390b562988fee823304b4570811881e3451462c8676817f03c49524017802e02fa057c017015d026e00b809a80e3005c03842c1802e149a08ec01702390af600b84768567005c67b42af802e2c22155c0170bc5090600b8240854f005c98a4295802e2eaa146c01717e50a2e00b828c84a3005c1284277802e1e8a12dc01715c5094e00b8af6849b005c42d4091802e0242123c0170f71091600b892e840f005c1034065802e0192121c0170fd908de00b899c843b005c2e84203802e1b32100c0170d1107f600b898a83db005c40341e1802e22220ebc01712f1073600b896a8383005c4af41bf802e256a0dac0170a6906b600b821c80cf005c0334199802e0af20c5c01704a5061600b894e82f7005c2d54145802e2512094c0171281036e00b828a8127005c14a4075802e24ea02fc0170289017600b80da80b7005c49c4059802e3be2014c0170051012e00b80748093005c4704047802e249a022c91d10d100ee19d874080333b1439740178032235c0c8801680670d348eb401991ae006402c805f1e6a111a00cc17b0032232a00bc05b00b2005c7578f35261a2f0200cc8b50066012428980450032016c02c804b00ba017c0c2804711b200ec0c3825f05ba228c45580931d360be446788c7114e1af42e090208077016c02e805900be00cc46c80490a260cb47a88895108e226c0238185008a0064025803b069e0d346ee802104ee04b40f7825b035e3ddc319841f0cea28aa019c8b502f600cc7af804b008a00640c2818706820cfc3c54049916a012c02283088067232c0c5832d00663d7c024804500ba017c09485f7118e06644674129865a1ba40948f5f118e22d445581cd0309062e196803311461dec56f857c80673d7c025804500ba017c0c581ad0df617dc01989051202170400c8e7d1d16102c47e403380ba3d7c02f81ad0df617dc02288cb0066006412f8184835b062c45188af065e024c46740339ebe00cc2e0896880670cb40248045006506662e0803283170cb47af804b00ba017c56f90b90d2e1bc437485f70e46269c4d1897112f626b42e08fa8808f011400c804b008e3d846da41879cba102c72d4185808a006402580491c36102c70e417ba5f6235a094c2b317d1047e3cc86d50f95003600689188203194c18e40f38dca169a069c64517ed031e0ba87dd02f1030e81e8a82817f020415784c881671b0c95140b18a5e140c280861f0d4a4352057cfff24360edc05390970b5a243c07940a58aaa376a04fc50b094a405a04ec533006d026e37c872503c23a6c33590c504460e343168979023e4112047d19d1da229b2045c0f5200d01de2b6856909ce464a00dc0ed024a47ac05f40199ada01dc6ae801b02d2355c04d80771aba006c00c8169115e0d3c812401980ee357400d81691aae05b46a780491aca011c6aa801900ba022c1758d61037e4c34047894301370c4c1a78d6e811f0d3c761408b80ee357400c822917063584116809e8037022c64f8d2900ee35740458d79003635c41f381671aae31240248d65057e0b544648d60803701dc6ae808b02ce355c6248d290092359400d805f011e0afc16a8d6106ea08dc1ed809a811f327c045cd2900ee) (ReplayFast.packedGroup 6 0x5fc8bd89571b8605ac6a04001800e00042418e55000636b42478e491bb204b405d817f0f2a0014012c143000636b401f8ced009a464c72b801b8b363814004c579214100168c98e57074e0eac72388ff1c9500060018dad1bb204b405d817f0f222f0c3c7877d000e050c676917b023244ac6e180e100020014004816b1ca615a46a0916912ae391c1ed9261021a315490e82bf11ba0f6c8c68e49255e3b4c2bf9261004e1e443ce8793000612f426986f5043e006c84a81b11cae467c702401b85b607ac0e581e71c29001e2b38003192e393c6ec8e55000636b409680d100aa392c1e98933000a370c0b58e531a821834060879112ae045c5e183db07ce0eb411c80971c8e395c891867d1141000e0128dd900063954076800701aa00946ec80bd1c9e04f4027919d1d921f3c2708bc507320ee41de83c11c92391c7258e57008600c406480691822049400d8dc3004622940b881f503e235b47138baf1c29013e05e8e4f01ee099c02782fb1e163654091835d01f1048e003917281ef00940018e4901ee15a2066c0cd0782395a034c0251bb20bec7858d95026205fc034879281ef00946ec80bb017a393c09e800723ee048c72b83a101ee04c400d820d1b29048e003919281ef02f47278007004a37640bf879301ee31b4608812281ef04f400391f7232601a672b82fb1e163654016806905de385205ec025000612fc2b38007233a09d41068c6c800f00946ec80031caa03b404780251bb202f46ca81310006001c2b584a31c92392c2a08483073a03540128dd9000639540e287970f1e0f6c3f591b322fe391c1ab9260817b001c0018025017a15aa003c0250006159c2418ced094639240be8123004a3764676817d1b2a04c409e80bb0a8203540bf91ed02f21e546b680d9000e0e841218e56803704f40128dd919da04c400d8d9481ab035401280f70006159a06ac0d50266049c0018e55094639242098d6d20ee47b40bb4133824e03dc01280031caa392c2b5840909463922093c0f7004a000c2b380d5004a456c0b94123804a05ca07bc0251bb2000c72a808f01db151c72940d18192034206ac0251bb2000c72a8ced01aa152c0be8e4e81ab33b48b880031caa035472580ed1ada104c72484ab001903b6012907723da05d206ad171090600946ec80031caa106406484091c92128c727856b01a304d41d488e6804b06440128e4f0006395472982a50a863c2c80882fb233902b60b68d40804b064409c8ced015a129424c80d1004a03dc07680d51b2a03e672384791ca50346068900681ab0ee49258a4f09d1034605680031caa03440b48f2302ae10b2068ce531a8202f405684a31c92120c0018e5502ee034481c82f51c96151440140d1815a128c72480031caa023c8e185451ada392c209907b077a0f6c63192fb23bd02f6676817c815b04e409180f90006395497f90171e46140428a400da2e240441748f0a8007034409c8ced001a38541a780031c7d003609d80810d3e1a5c8a682ef03f623ec093800d0046466a001c2571ada09646e1807d01a202f40018ced0276020434f8139229a097c0f780ad0ee2035416d88e9202200347278d951cae04cc1d68b1e81ab095c6b682591b8601f412f80d1017a02b43b887a719da04ec09c81cf1a8205b46ca8e5301aa395c23a91a71c9e39242ae870d17dd02f605e826881ab0354104824d03164b020f7c0d103de09a61a98e26839f097c04088b9256608a43b887a7039e38148888b830b1a065c72b81f121610966068916502ce0a9212bc0d104ae440400e918e81a33764068826904b2393a134d2c322ca05ca068c0d11c92095c1348fdf22e24b02134c0d11c92095c09e9173004a048a068c2bb22ca370c9618d951bb204c4016813d04ae02ec0bf878f0f2a308c8b191931c96395c8ae881b186607d46b681eb1c2a389c068826905de47c215dc25722e20a9213ac2751b290a961528d9484af095c6ca849f054b393c13ac4751ca509662a88e5284af12bc2548ced057502ee06080bb1e9e3502125cfdf1c9108f667680c50172392c0468d6c847711cc7294239873e0e94724835d1c8d087e2868c02841b0bec78541e9877a15845ab41d38ed61e940e941d5a06e13820e9c48b154107160648a5a8337175418381c482a3117418484b2820701ec062823881ff052c8284099802a3cd4545401595164c3407f89ff0d8215bc38b810308aa00544b38963154e2dd431b81ab05460ca410781d3041a348c11d823d03ea07a40a88099020a1d9c16689070f4e1efc3dd814d165e1f343af8589218e0dac3a5819b05be09640ea420d86520a8c0d586c1041907a61078329054606ac31b86c10eb61d9c0f4823d041b4c643d541d58b3e07520f4c1510131074e2e585bf0b8e2eec5da8bb90d8a2ef20a8c32900f60f3c0e9401588aa27fc1e4863506da14340a881e90356261c7de80151096144c25f87f907d610642b141e995b2040c54e80ff0a1a1c5c0f48ed115ad07a631a85b90b8a16f42ed8ad515a22a5c331909303d22a3455784190422087a0a8c151158a230455741518c6a06ac0a880871509040e4ff8a3b0c92040c56c8151835618d40438c168207274c51d819113fe06ac2868987123e212c0a587f91022092a07fca3b02a227fc360856f0e2e0f2422a83ef06da143449188ed161e)) (q (ReplayFast.packedGroup 6 0x1bb41578049061a0a5400d867b0cf20a341d8861b11ee3c2c0bc401b8dda0a7414d82af061a0a5434f8291060201241c58edb0bd62fd41a68d2705320c1c0e383c509063b441a984231d52069c013802b168a02947cf8ab100360c4c551402b8df61b241188e391baa38ec6fe8e131c7a04d4064802f03e601048de40279f9e12e425b838902f614ea012cc430a9a023a00dca95168e0ca45824009a5a606a2003c207028a158a002c0a70492263c4b783b7012500060018e4f000209d2001c0031b5a00046ca812b19d6339c0028541000e376405d800902fe1e3c3c8877d0eea21d465a81070906114c36182a121fa1eec8c982c703e6395a004c005000e376405d8541000636b40008d950256002400d8e4b0ab63954729817f08f21e3c723877d10ea120c24788ff1c91006e00280071bb202ec2a080031b5a00046ca812b0756395c0bf878f0efa21d42419192801300140038dd9017615040018dad00023654095802d1921001e0c880058002365400283b901f100160028e4b000636b40008d9501c604ac003814716ae13a424181150f06000c6d680011b2a04ac016803f00ba1c3c0108e5701960eac5d940079bb200046ca80051c9603240018dad01c604ac690848307aa0452002c005000205cc1de814701ba01242744005800a05a46a080070906000c6d680011b2a038c09582f507b604543bf8bc3236e47b46b64005800e120c0008d951bb200240028d4107ee03e2004c0070906000c6d680011b2a038c09581150efa1e3c6ec83bd1a2246ac6a04007877a3482002c0031b5a00046ca80e322561df43c791aa8003000401280031b5a039400380050036391a002c0051c96002400080031b5a009c727876b0495009e2b08734803700040028e4b001208ec00d4007800a392c0048001000e006e0f48e4e800f394c3bf8789000e35b400d80031b5a03940028e4b000233b41db816d1a8201ec729815309da39542af808c800f000400380b90159001e03e80031b5a04bc3c187730efe039400080051c96037409f803f18d609540038e27028a395c8a78e0503fe012c1db83b11c8e3924018835903a630cc3a4859d1c2a065c0f24007800636b409787730002001472580dd027e2e4470a80951cae0eb40fa82830159001600280031b5a009c6e180e50012000472980070aba05b439a8d411c8e01ec8c287630f0e023c2848152800f394c0018dad004e370c07280011caa13b40b681031a8100160028e4f075235040628e5307ca106467980271b8645bc3b3881f000636b4727812f0002064495a8473000e391a004c0091c8e00ac11d8e4e80570024723802b076639241ac83c11cae0ef472584d709a20e6400081671b86120c0018dad02da46747298d41172601ec8c285090ece304c3f087e71ada0e1c1b7929d20be0a44574402b8002059c6e180091c8e120c0018dad19da394c0b68d4107ce00ac2fa8e54805701ec07284ed22ad00262418001000636b400481671b860394729802b0a8215842ae8e4b1caa010c2508e49081246bc41a88370fc21e043f791b1022a0d5c028926107b645aa021c0010012059c6e183b91ca600ac2ae8e5509da000c6d685611c960394213816d07b6350403d80c5026d00ae676845f001300040568003001239547278483000236b40b38dc30342394a013c167000100960b38dc2801300146a0802b000636b4727812f0906000409f803f02ce370c07280090a82131c67980dd076e012c11e81eb0e9e1df41e94009800636b400081671b8603940028d411c9e04bc241813f07a61dfc3c28bc31046002430292b514ce2b9c72583ad047229ac72480dd1cae4294588400980f6157c72591831ca500160b68001800636b46ec80011c9e00146e180090a8202ec8bd8483091639247298fdf003711cc72340099bb200040028dc31ca6000c6d68e4f025a15442398e47000e015449940079c9e000c6d684830916092a002c0011c9e37640028e530aa2023a002cdd9017615040008e4f000636b40968ceb19ce394c2b691ed1ada05fc3c787910f261fac611877d1786207c0b58d41236e30fc03c917707b60f9c1f483df0cc2025c723820b076e46341ba860f1c920d5c11c848b113a1dac08c83870d7603a407390268003001c6ec80bb0a82000c6d680051b8645ec24191931bb2050c00380010ab6392c0048e47077202ec2a080031b5a45ec24184e5025a05fc3ca803f19da395c1d5801a800b0024723800719da03bc46e80010ab6392c729816b1a820f946ec80bb0a82120c00240099bb2001c05d8541000636b4012848322f6370c0b58008804b0004003855b1c96394c1f083a31bb202ec2a08143000636b4096800902fe1e5c40487910f2a07ac3f287ef004a0a4c724835908160dbc6b685c90199002600080070ab6392c7298dd9017615046a081750746000c6d6812d02fe20243c8879517861fbc89991b9052635b41408fb71c4d001e013919d028600040018dad1bb204b401f8ced1ca6001c72580c900861254270873507320ecc1e08e471c92395c018835907c2002470281f300ae2e5a021c027233a33b42bc870905ad001e013919d0286000467683bd09c207540034027828600046ec8ced1ca6154c72583bd09c207542748007892a15e416b40019bb239540768001011d00160018dad025a) (ReplayFast.packedGroup 6 0x295403780ab12122832037ca01240e287a02cc0cb002a0024533872d1da2105c50240458daa042c85d82ea803300240658a67221201bc00c804501960054055841716a9011600c806f0196005405586d51da6283408590ba803301bc00a808101961b5402c8ed30e46185c00c83250a26147427f845d008a2dea00cc05900de49c400a910901961b544d5810b0a1e006202cc01522121cb40658059079a0f8a02cc06f24e2442403d850f00b101ee00a865101961b5468e406fa4e244240378b73002a3b440658ed316e201ec0ec406fa4e2005488480cb01562d347698a0d00f62d2202cc0cb002a1cb4768843116de109402c889511be1e6202cc631002a194439680cb1da2211c0c185c505a619cc1e3837a80332b9400c865116f1010600a865f01961b5419982111e5622443958eb102963ec200ac0410c9228a40208eaf1da602b41ed801500b2083c38c80411d5e3b4c056806f0c62032c39487270c2e1a74282814b01322cec5919275078e194c421856f0ea9026610782a30652034418d8bd90fa60f1c32980cc80b34c3402086491d5e3b4c06586bb00de02b47688a9d1522272402c8719054615bc84f9275233a210c441852d156e1b64831406f9d5e0104056864901961aec97d8b871da62d049868ad50652083c1518c1d244e261c421884d0f9a1ebc3e0831b10e64414166405993920264560404180b2032405683db01963b4438d930d1da60104884863d0cca218490a834d0e72209434290d30c36042c32189c9045e2b2c407404181aa02b406480591da63b448ce930d0196010403784250c62427c3a886d70bb6177450640418a1a042c539804125763c6a020c10b08aa29cc02088b713f206ac56340d585f2192406580d50e06283a06ac2f91da20164056919d019601bc84f8ed3212101be7688059015a46740658ed30c92427c50f40599d5e482c05683db067e3b44986819125f61cf42988ce104c224fc224805900de15b2064c6491da20324904920b067e119a064c0ad07b63b448ce80c925f6482c7ea844509760d3c5d340c981923b448ce80dd1d5e032c36d92f5261a02b431a864910a2427c08585db15322dfc0d592150e0a0d3406a40dda5ea032405680cb25f6427c50740c98c92032c76980c90bb6287a06ac5b91049032676992f5141902b632480ad1e6a03549868ed3162603245b840d58196181c93882f91696176c5b840ad8c9202b479a8a14815b192406a80ad1e6a3b4458e86a2815b3cd451a80cb0b8a032c79a85db261a482c757832d067e02b49358a9281ab4bec98680cb1e6a3abc5538bb912122c62068c2a3197a083c19492f8819b0ca46738cee81973abc7688009261a309c00040c9817a2722060c0370acd02f6194800080ef01dc183804f017901de0488307055a013c34380810e42052403b91fe81230a741838091009e0ab4153862508460f0405ec56d12050246156808105b2189418282b3047d013e15e80c1017a024402740c5860a0c0c02540c1857a02f4048853f060e0c72048c0bd067643ec42c883f204a0c0c88f86a50c560c1415e804b1862024429b40bd817a1bc487d40bd860a02047bd8307017a0c0c146919d14962a1c5458417147102f618181b48177365c1628e06817308dc34340a9a24e070a02ed07704d900e610b824f0c2a044a016c16103c1007e31f83b9078221da00bc1430536091400f801b0976016c1e08353190e00cc25d919d1556050c24e84950a7632bc38f91c902be005c931401f85820a6c0a18245053a266402d83c1190e108c1dc84bf05220a6400d835304f215a456992fb003e03bc931834d1e060be485082d101fa32bc016852f0ff61b4c7c589d7140e284402e803908cd00b678185130a7e05ec01681a70da6072466589d71426106c445401f8286016c56982c10536091414e89990782321c21184bf05220a6405d80a9003e0074086929905f22e842d983530ad20a4400d8279069a275c50380b90a5e1fec02e84670da6284401cc76d195a00e450b40b9817201f450240bb86a605d205cc53f0482332a043c0871b3d02b69868ed300122c1c37d86af162a2c4c2e28a8f015a2b6c447827f10d221940108839111a2ce45d2930123fa28b458c90e11d1608ac58040ad8002171443c8b190daa1944380892b1109025e1298096802b299400a8a78812f096c2b6408da3d205d2043c475171501f60c38d6e80f722ec799863880f30e0c30e888080eb1ba465f4057832606541a982ab0d0d01565d3856d011d01463fb894c804f2c747688a110cca006c7688ed903fa25f45e3832d00aa009c02b85b9245e0c1c0284027861a19944be801b1da20c1c6218afd245e009c034c0d904850176576852f0105015e53b8a39144e27ac58792f7153d015600d86650c7e1a1421f89510bd60122028ca7713fa289c00889d08037006c1a68bc6809f058429e81e0809b1c7c0a84027860e009a021c1f70339010631a8086807f091c98240318d760eea017c2b7004603d417b402d81020942015c71505c9009e14c8a6e804b1c5c28c401b85360a741a9802700ea0a7402485eb004e108c643830d069a006c8938ea906461a7c35386b301f60a54657815d0051006e013830700360a6476883530a7a0092013c30d00360a6c1a981b5048a2b0a00dc3ed05360a6414e8353060e)))) (q (q (ReplayFast.packedGroup 6 0x20a407c40bd89a6025435d80d10ca203b425f833317d902c6334802e806714dc019853a811b085c05e4087998e0232042c03b00f302ac87d407380420d34014406ba1fe03ba020c1291ff900be014873f0dd204fc0964029805e42e401488790cda484c096402f805e00d65e38665256e1fec014812c805f03440c8802f122e00dc2b3803502e900be0c8802e806b245c01b8fd30abe036401789171f1647d42af803702e600d48b880a70a5e035408e89f2806b3dcc040402f922e00dc2b684190ace03042978f8b0c9e052c017803b05ce00d40208179051e021a020c06b01be0794612403593be27944f0804113b900be01d8917006e15b40178437087a0a9c1aa402f922e00dc2b3852f05ce05ac7c58917006e15b403981e50fa20304017911f06aa090c4908f73045213ec01a82f311d629c201ac69702aa00d2017c917006e159c2978f8b0de60d1417c82ff00f200bc0b2808524c605e203cc917006e15b403c82fd05fe070418082db01823e2c04088d321c22d7c0ba83b70bd229c46be8dbd1b922ab46f94079922e00dc2b383450de614bc7c5917102e645c401792d880ab3f3c1938fcc8077034405580f9016203bc1e58f4d01ee1984111833b032200ec1a280fb006e3e2c28980f500aa03a420c807881570cec014c1450d4e0d1c09f81910d4e3aa4353813b027e1bcc37786e90de21a9434b86190c56089c1128355040a056401480ab02722ce43fa8ea3072a227c60c859506fa0d9a055c20518fa0984670856d053e10ec05541458d4e0c820a1d0f91b6104fe37886a706760c840b08537056104f6068809501d2038440980f682770cec7fc413986763c0c027896d06a601da09bc0a31ee104d615e8f6a80f714bc791807a8133016419e8098808b011402c413381b20ef402440ab854e0a6449f4009801202aa098c0091c2d030e00480c2825f00241b4412d80120e42095c00908b5049e0048c42824b00245ad40eb801203aa091c0092079047e004897e81070024041411d80122bb208cc0091701045e00492e2822b00248ea411380122262086c00917a5042e0048ccc820f00245d641038012235207ec00911a103ee0048a5681f3002452540f7801227aa07ac009142103be0048a6281db002451340e9801229fa073c00913f903960048a3881c300244e840dd801229da06bc0090da101a6433832b00d20a2206ac0090a62295a068c0091505033600480591df64874022800708a21b4408e844309aa0aaa065c00919f10326004925681833dfc82f856c8163058405840bd8cce0a241fc8866816b199c11b828b0d0102b600485c280db0024545404b898a1b6440c888509ea1242018c62b0c3e0f641eb81db03ae327423284c8803b10841a440158e2a2234805875e801300247578015003a012c01880cb03221b542b68569018e144c05680d706aa0cb49654031803a3f4c7698eaf1da200c400a801d097e06442b48f35100a127424d80cb0e524bec0638611015a035c03683550b5e0cb41308bed067a0de2056cf35261a02b449f4087810e0e4a025d30d003a012c76980cb03223abc2b68569097e144c0d4801525f629748f38b7f165a02f455d401da61a012c0d480c10abe3abc97d8f35019230d41788179003a02d2064cf3525f603042af817302ea03643e8844e81833abc9868f350322159c0638c3501b205cc056c143089d001e2b4856316ca321c0a3800680974bec79a930d009501ce039806b0891012e7688eaf0322220c025852d02b602d40bc893f186a02b205ad26324820b82056cc890ad9012e393931b0e510116877852d00960112055ca630c462a2a04cc52d08ba3bec0df8507244902560658a868117218c3eb9116810306441aa407b80de14bc060404b8d660ad407d81cc800b1934053817502ee06241a9818d000a49fc63c8405076e012c0dc81bb22a5016629690ef00b214b40df928b00de2c948798fd514aa11042218efb0c3e18ac30b852d243a117404084d5036a022c03d86a711c6474c25e408b8c3e18ac03d8451012a10a203dc27703f207fc45986a7034d01be29690f300de19bc29690eb00f6063c2b08eff096901ee77d8f050a5a01bc135861f0c56185c90e81bf25162c9433790eb0a8201ec26881e3127a112495c802100d6022c4eb8ccb069609fc12e80b51375022e337825504e2077455481a3119a165c4dd8a711a62352c6be8c3f1b790206296921d08ba4c7c25a91d30ac501ee296845d263e12d48e9856480df19bc29690eb21de022c8a589151e2d0166045914b0acd011637c85a080830f2c1c185210cb6445a00cc6eb0b69002600480cb002a2a141e680451ef601047578a8500320054065930d1ec63b4c02c404580823abc54280190d96011498680cb002a4bec02cc6d5146a27e45118a73139a1a3452982a3065216e453d90752126279a022c69d00823abc0658015261a4bec4fc8a23139a297c194820f05461cac7f987b1148d010602280cb02163abc00a8a8500321cb4768930d1da601647b1869d0d3e01bc4e48a5d143e27dc345846b00820cb428989e3023e29c437b853c80df1b548f38be30a2622147f98b2f13ea32f44e24059a61a27c450a89bf121228ca022ca85002a032c76980448033016400480190196005466780cb002a0cbc3968ed11ec64c3497d86cb1376) (q (ReplayFast.packedGroup 6 0x394367889511261ff43e3864b05c60e0c087803b01f5007600e830101ea0c1c07382a1000a01b401380e90dba023c08480ef006e03ec37687110d8e037401d810f1f9e0b8c85a87c901ca014407c403b803a1bb438886c701ba2fd4011802701d2001403688f715920ec42dd80d100361a1a01bc7150a3a02cc593401d8046001403685b90bd6179c1df80d101ba18bc7e9801c8047008c017c30101e9008e16d800500da009c07486570dba15c418380e70542008c2dc87070e1600bc01b8895112621542d1837f009a24a40774037861a0014036802701d2195c36e8f2d0e6e034428983ed0b0233d2017c5b9000a01b401380e90cae03ec0178131169d00be44a8855110e03e2011c30701ce0a84002806d004e03a436e871500461b1c38886ed01f600bc0688f2d0166224a011c30701ce0a84002806d004e03a432b86dd0e2a0374360802301f600bc0688f2d0b76225444988550f8e41542d1848d05c500be024830d004e03a4002806d012e0804047843f0a3a0394014c0f90d9e1ffc2f8402381ba2fd418380e705420124186802701d2001403686ed0e2200a4068801b012e080404780d9087e039407c8023138603b459980e080531b7479685bb11264334564402385b60c1c07380dd00220384376830d004e03a406e800500da028c0c6821904920d5406881550b76008c1768ac8804f001403686eb060e039c013871106021b1c07a80dd0dc200bc076833100220384014845308aa03ec077805901f2023c32e851f0e6e22543fb894d01ca07b4057402f804e0c0407a800500da1bac388869f005e03ec229803b005100be01780e1004e0c045fa800500da03e432e8043263e012c01b851f00120164047404b81ea0014036832d066a015411080f68087009c01780e1060203d437587110d3e00140368513006e00ee19a8fed01ed00de18380e70dd6009c38886c701ba06ac18080f50542001403686e10d6e00a439b889511262cbc3de8ead08e20b2a017c6eb004e1c4434f8ff9065a00a422a92d501dd00a637580270e221b1c06e856f060e039c18080f50542001403686e10d6e1c543ed91f9112607247968bd501a1009e18380e7000a01b438a85b90bb2175406880dd0ade18bc18080f50dc20a840138f2d112622b4494845301de03ec037801d811e007407c4027804e0c0407a85df000a01b4196833501ee19ac186804901b63ca40678354804f0c04013401d8a3e0072013c30701ce03b415185d501ba1b042ec80d10c5e16e4002806d0e2a03d437083311e5a22544498897165e22b4271858508a61154234846d01f603bc037808f07e603e2002c02701a200140478043012a03e403580290076211c01780f7004e034401b888f01c2471c07682f901ce0a8c07c8005011e28bc2fe85fb10520394021809525624af407d4037804e0344002808f01f2108401b80dd008600a419f803b108e1ff401780f70caa16e408f880b0cd21e6c1bf8513082a0b242ff83cb01ca04040778199018500de0218095000a00dc0474043860200a601d88550f66009c068802f01ee195407a8029008603a406486e5251e169407980950b720dfc87b902f01da0cb407c9015042209942098af8808700a47f740378076211c01380d10c7203e2014c029016203d4002808f0076215401380d1005e03dc32a80e901921b9494792050b4a025406e85b900ea12fc04e80f90d5203ba014c0f5000a00ec42a802701a200bc07b86550e3a0cec1a68021018600a407480c90dca4a3c90285a501e6025406e85b90ce20dfc363830700ea2ffc3a980431c3a00dc09984e7013a117c1a7805302dd00a6013802f069a0084061873b0e72144c002808f0076034401480ef01f21ed407280a7015e092418381bc8053009c01780210186144c07c803b0ffa009c068802f01ee195421087b50796039420a80a71eaa0dfc124819f0fbd001601d8855005e03dc01380d100520214039833f01da030c07a804b0dde19a416a8fef01f2435407d851301de1ed41e580e50116052c002404b81ea009c068802f01ee195407480c90dca4a3c90285a5012a03742dc885300e900ee025808f004e00ec076802910561f4c01780f700e60cfc06180f510c6052c00280e50322009c068807b01de00a419f807910a621742b34079804e00ec096404b804e0344025842101f1012e442804b0a2601e41a280f50156009c19d90f70e8a1e6c04a811f01bd01e602587d300f203bc28b80f881bf3aac07340798a2601e406f80fb0a3603e206fc02701a211747f980e50c620cfc817879b012a1b5c074407981da00bc07b80f510c6052c07c851b166203ea025c04b01da150441e882b01be155c25f84c101f601e4050c0a101dd037e0c280ac8097012c077882b01434aac07c404b907a012c2ab84bf098203ec03cc8a90a663c8c7e78b30809703e402587190a82206401380d101064af407d80370982114c37180e90cd20c1c909833f01ce345407a810b0d861b9c3b0404b81f2025401380d100f2039495e80fb0d760284229804b01d101e62a083db010500be43c802e804f01e40138b1d025900be1a0866d005d03562e981de817b134c09680bd01830be407340bd817a03dc26980950d7604b407680d10daa135426884bf0546087408980e90dfe15c4442887f2466211c07790eb01ca) (ReplayFast.packedGroup 6 0x8c02d83b1004e14f4019845d0e3e02240bc800d09721be418780910249009e032801b002646741a98b6680472cfc009c29b0046019400981b480470a64148835312ca15b4043801680270a641a981410025000609380008043001403640078df613ac04a80ef00420164296802301ba06fc77d8045000e033406a836305824302011c57f01ae0112010c0fb01f200140368f37112620e4921401da502038200cc077009e015a008c00514160be4065400f8022003c07080f7004209ec13e8001045a03d40028003019603dc0368335012a1b5479588930f7a1f1c41c801903221cca00cc003012a03f4081807701ce1af415086b51d5608541658163075a038c9218acc8023003c07b800500da03d419a800301960a6c1a9807701ce0d340084013a1ea2592008d127061e2e0c0a080bb0001003e07b800500da03d419a80030196038410580950daa0344061813d1e5a18cc0108013112a224c1a985cf0b9a1ecc423883904c619dc20c800f01ce0c0c462834d1bb6080c6a180fb0286044401e400f842a12fc2b6808f069a0292001c00500da0074008832d0032023c01182bf004e038400780d10c66000c0938301067203d40619113112a211c08080f8801f009c070802300320044196800500da0c0407a86e1001e03dc32f820b00561cdc44a8029111607245ea80c8805700141a5806d0a2600b40864029804e03840088023001e03dc105800500da197c180834b00360cb438a8029046600ac06e856f10ae03e41e5818501dd00ae42a87b3000a01b407b865f01ea1c5497880e9019215c4079826501f2104442b402990aa1ecc01380e10022008c00780f704160014036865f060203d400d82bf00320cb438a8ce70052037497890030896018407480c916c244a4079826501f234dc208823517f900a667387ad165e009c07080110046003c07b820b000a01b432f801d00362ba438a8ab90c6e3ab443985b910ae1a1c1ee80e5087e0122007c30101ea0a84070800500da0ce464980ed023203740078316804f0074013830100362ba43208b630052136401582890cce0a1c05a402b80320074014802b0022009c180800509b2006c574834b04362ccc6888137017100ae00c808f00220cb4013830101ea008c002806d021207b40774029804e006c3208b6301d20fb41808019011e004400280fb00520394046812e80530014036832d0a3a00a2013c019003a008c01380d1002212fc01782bf011e0cb4002806d05b604241a580ef00e20584072808303c210942898aea804f007400c800501a208a4011808f00220cb425f806d04aa0cf414280f500421b841509113112a224c44b88470f8e138c80e80e5219210940fa80830ab2488c0d740198046007426d8019057e064402480a3018d008e18380e68033006400e84d30022001401180270ade15c406e80e903360c0406983070696018c7a44027803203b400e84d301f6114c002806d0dbe00441968027067a0bec07b80e7024e3322013c0e1003203b4107801d09a603ec229800500da03d418380e7024e1b0c42f40238e1e007200cc0e1003a134c07d800500da1b7c008832d097e0c0419c80f501ee197c0c280ef020e11fc39b80e5112a224c0d987b3102e0344948886d1e2a03a40e4837f0e1e0062008c01d060e039c387800500da008c07b865f006e0044180802701f603d4370802b011e147439b8895108e00e413c801b01a239840e885390082039201cc0270056004415f8023006e007401c80d109fa0084061830b026602a201ccae91a4100ae015801b05b900ae01180f700220c0407a800500da0074361802701f6114c01580e90dd6136c26e82bf0e4202041a980930e1a02fc3fa81788047007401c84dd004500e60088037004e03ec002806d011e14747308f830a7100de008830101ea0c44002806d066a0454073801d004e12fc150800500da0cd407b80fb0dc21c5407c81311e6e224c2298493102e22b424880e90e860372013c00500da004418080f50dc21c8400e84830dda0d4402384d309ae0344073808f00920a84361870f0e1a02fc05b911f004a027c0778027066a3e0c07b40279b2e13f46d8810506a604846ed4011803a001403680ed060203d43708331060e0c2c186870f01ce004407b802706a2135c15780d111f2049c049911f09f9009e013808f01da0c0407a800500da0cc407d851d0a7a3982013c01101ee0c1c073801d061603b418080f5000a01b4269819100be009c093829706a9009e370813109e5008e0c884db01b60d52008c30701ce03b418080f500460384093801080470074387830d060e03b4002806d060203d41988069050a00e4068813309f90046002806d066206dc00880d11926037200ec01d065a009c002806d060203d4198833501da03dc1108023008600da011c301003a001403680f5066203b4025833501ee008c19680270076010e89385a880773fb418683070dda1a7c35982b90e2212e41da8fc901b609bc02e82c3059e244c8924023803a009c002806d01f6008c047851d060243e407a8331066a03b407b8fed034a2d440c28538806f006c7b24023803a009c0748301060e039c0c880f501f6001403687150ace144c24980f8803b0c0407a830701ce0a84011800500da009c07486dd003a025c0c88fd301a2159c21b851301f2))) (q (q (ReplayFast.packedGroup 5 0x224401086d5020603f4005807f062a084c00b400d8296224c00980070c12003407280330bde003c077400d878e03e2005c14b0042000c021800b001a03bc08b812a801b004c0108003012a03e420b90ef011d002e0a5801301ca42d42b886910aea15cc00180950d760c44009848300421b5400382db000a040c07e80ef029e0534012800b0e92023c3f987910efe014408d8009025606040c88c9b194631d461584cb08ea12a400684ad070e31a2021c89500421c5400d8bdd01ba052c449885719de18c407080e5035a00ce00980210006025436a80e7054624a4014d0b501dd006e010865d01f1004e0098893107203ec00192430129006606080158546046418d40138042004c07d400f879603e2003c007000604b2003c311004203d4370800701ca003c0018095002a224c41c801b01ce006408a401b9d561ccc2dc801a803303d400380e5001e005444a88550006025401680010096006406e921101d200cc0144019801e008407a800701ca005444988390006025437080190e65005601086e10e6203dc110804301f2413c077400f800602540108651062203d4370801501ce407c08a8335258e2a9406e8a0b001d0056010818501de115407a80530006025436182a10a8219443708005020603f407c8009209e0054810889310ca21f42e685cf032224a426685fb01e232a2029c02101ea0614086808f09be22447a380a0800f06140038f5b01de03d4002802101ee0024358400781ea001c0b0802101de1944370800500123cfa003c053000e023c0108003012a105c07c4007800e000c04a405387b6008407a86e101de047415480f88047008c0684007800e034200cc01901a1014633780bc80030004068404f96d60342026c13501a1012e02780d080934ba4068401b80360342023c75701a1011661e80d08087188406840419f26034201fc66f023d00f61c580d0807723c406840398af6034201bc5d301a100d633380d08067198c068402f8c820342016c63f01a100ae21d80d080531a1406840278d060342011c0010101007e2928318803700043ec401788aa116422b920280273cdc07c400180260a6400d829d06a6007c8ce8023002e2d9c0628033030a0002011c353003e006c8ce8013053a005c033401f803e004c1a9843b058215b200fc013053a0d4c00f843b0ada2b4c033401f803e006c1a98982803f0d3401a40178872007c5d34013869a009c011801b00264674010872d05320a4414e83531eda259401f80170a7623ca013c0230036004c8ce802105220d341a980eb014a44bc74e807d01f1008e00d801300421cb414c829b053a0d4c33d867900ca) (ReplayFast.packedGroup 4 0x4c0038b29013618cc070401581de008400180950daa115400a4011801a03bc005831111223ac40108003012a1b54008801781ee03ac4378693002b007c07c4011802a002c18888911d62001c00c8007067a0034077889510aa224c0108003012a1b54594803b01d207242b88010802b0034077889510aa224c0108003012a1b54003860b0422083c07b80e1067a2ca401d80e90392004643d80dd0022003e07382a312510036005831111223ac400380130df200842f780e7054621bc07b833d001e000400680e1041e0052006c2170019003e4488eb10042002c00380130bde039c151886f01ee000c1888895108e0264047800f002a407459480e501d200fc417400f800e0cf400d801300060084300820f0136038401f901d21920392006c71f007200d4020802f008e009c83b827300622444024400b8026052c00680e50052002c00680e5005a000c04a86bb02960c44448889300421b5400284eb08aa0c5409580ad0056003c0748571006601340009160801f00b444a87b3000e008400b909301d6003a00bc013007a00b400180950d76224c41c8895165e008436a85b9006e1bfc06e83d108e6029c00e400f8036001c849804f01ed00360a58003012a008407c8417011e0034286812a801b004c87780ee8017003400180950d76)) (q (ReplayFast.packedGroup 3 0x1e0108003012a000404788bb01f10006006800b01da001c19b8023001e0034000800b01da001c04780110b72011481f4011912620e40108003012a1b54787400f801603b40038003012a008419b800d112e138c20c92e1004603bc0868f69011d0036003800b01da224c41c8003012a00341a180e905f24a1435e80e6801b002c07688911e8e2254423801b0026001c00291c701c2048c319867701f2107421080e5011e43ac077800908aa0f2c07f84f88017224475880210006025436a831100160034077801700220034077800b1126225442380070042000c04a86d5002a0cb400c80e90ae20be400740198036) (ReplayFast.packedGroup 1 0x2c00380210006025436a801b00021cbc009800525160022005c0070042000c04a86d500360004795872f0026001407580990011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25239 : (runProg 6 (evenMask 217) (s25239,get4 s25239 0) p25239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h79 h92 h94 h96 h103 h106 h110 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z4952 u15 15) u79 79),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1973,Z5828,Z1973,Z1973⟩,⟨(R u53 Z2725 53),(R Z7526 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3860,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1195,(R (R Z5051 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u42 Z2161 42),Z6222,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R Z2907 u128 128),Z7834,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z440,Z4236,Z440,Z440⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5319,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2344 u110 110),(R (R Z6650 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4652,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1776,(R Z5570 u62 62),Z1776,Z1776⟩,⟨Z2576,Z7056,Z2576,Z2576⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2038,Z5861,Z2038,Z2038⟩,⟨(R u117 Z2745 117),(R (R Z7631 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,(R (R Z4050 u15 15) u79 79),Z264,Z264⟩,⟨(R u57 Z1239 57),Z5130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R Z6334 u110 110),Z2223,Z2223⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z540 u79 79),Z4334,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1496 u94 94),(R (R Z5371 u62 62) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,(R (R Z6706 u64 64) u128 128),Z2412,Z2412⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z845 65),(R Z4702 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5685 u62 62),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R (R Z7172 u64 64) u128 128),Z2623,Z2623⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1108,Z1108⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨(R u117 Z2783 117),(R Z7743 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4098 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1294,Z5171,Z1294,Z1294⟩,⟨(R u42 Z2243 42),Z6422,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4414 u62 62),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u96 Z1588 96),Z5414,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2454,Z2454⟩,(R Z3260 u128 128)⟩,⟨⟨Z913,(R (R (R Z4910 u15 15) u79 79) u103 103),Z913,Z913⟩,⟨(R u68 Z1864 68),(R Z5718 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R (R Z7342 u64 64) u128 128),Z2671,Z2671⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R (R Z5033 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2822 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5220 u62 62),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2290 u106 106),(R Z6549 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z635 78),(R Z4508 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),Z5487,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R (R Z6958 u64 64) u128 128),Z2498,Z2498⟩,Z3359⟩,⟨⟨Z961,(R (R Z4929 u15 15) u79 79),Z961,Z961⟩,⟨Z1935,(R (R Z5752 u62 62) u103 103),Z1935,Z1935⟩,⟨Z2703,(R Z7475 u110 110),Z2703,Z2703⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z4958 u15 15) u79 79),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1982,Z5836,Z1982,Z1982⟩,⟨(R u53 Z2731 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1212,(R (R Z5055 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2196,Z6274,Z2196,Z2196⟩,⟨(R Z2911 u128 128),(R (R Z7841 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4246 u62 62),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u92 Z1435 92),Z5332,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u42 Z2349 42),Z6666,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u92 Z3088 92)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4676,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1793,(R Z5586 u62 62),Z1793,Z1793⟩,⟨Z2585,(R (R Z7094 u64 64) u128 128),Z2585,Z2585⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z4978 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2047,(R Z5869 u62 62),Z2047,Z2047⟩,⟨(R u117 Z2750 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z277,(R (R Z4062 u15 15) u79 79),Z277,Z277⟩,⟨(R u57 Z1250 57),(R Z5139 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,(R (R Z6345 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2939 121)⟩,⟨⟨Z546,Z4358,Z546,Z546⟩,⟨Z1505,Z5389,Z1505,Z1505⟩,⟨(R Z2423 u15 15),(R (R Z6730 u64 64) u128 128),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨Z864,Z4718,Z864,Z864⟩,⟨(R u4 Z1836 4),Z5694,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z7221,Z2649,Z2649⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z5009 u15 15) u79 79) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u103 103),Z6022,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2787 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4106 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u28 28),(R Z5181 u62 62),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u42 Z2254 42),(R (R Z6446 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4480,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1597,(R Z5443 u103 103),Z1597,Z1597⟩,⟨Z2459,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2459,Z2459⟩,Z3319⟩,⟨⟨Z917,(R (R Z4915 u15 15) u79 79),Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z5726 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2679,(R (R Z7397 u64 64) u128 128),Z2679,Z2679⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R (R Z5038 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u42 Z2138 42),Z6141,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2843 117),Z7806,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4174,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1370 92),Z5250,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2294 u106 106),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z680 78),(R Z4536 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,(R Z5501 u62 62),Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3376⟩,⟨⟨Z968,(R (R Z4934 u15 15) u79 79),Z968,Z968⟩,⟨Z1944,Z5801,Z1944,Z1944⟩,⟨Z2707,Z7480,Z2707,Z2707⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4964 u15 15) u62 62) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,(R Z5841 u62 62),Z1990,Z1990⟩,⟨(R u117 Z2737 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),Z5087,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2210,(R Z6310 u94 94),Z2210,Z2210⟩,⟨(R u57 Z2927 57),(R (R Z7847 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨Z1447,Z5356,Z1447,Z1447⟩,⟨(R (R Z2372 u14 14) u62 62),Z6678,(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4682,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1814 u103 103),Z5674,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2606,(R (R Z7133 u94 94) u110 110),Z2606,Z2606⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3743,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R Z4995 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨(R u53 Z2756 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4076 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z5157,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z557 4),Z4374,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1566,Z5399,Z1566,Z1566⟩,⟨Z2433,(R (R Z6792 u64 64) u128 128),Z2433,Z2433⟩,(R Z3233 u64 64)⟩,⟨⟨Z888,Z4727,Z888,Z888⟩,⟨(R u68 Z1851 68),Z5698,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R (R Z7264 u64 64) u128 128),Z2661,Z2661⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),(R (R Z5022 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u53 Z2808 53),(R (R Z7763 u94 94) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4113 u15 15) u62 62) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u92 Z1317 92),Z5186,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2273,(R Z6477 u110 110),Z2273,Z2273⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4491,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1640 96),Z5453,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2467,Z6910,Z2467,Z2467⟩,Z3331⟩,⟨⟨Z940,(R (R (R Z4919 u15 15) u62 62) u79 79),Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z5731 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2692,Z7428,Z2692,Z2692⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R (R Z5042 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u42 Z2145 42),Z6162,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2878,(R (R Z7817 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4184 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1377 92),Z5289,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2304,(R Z6614 u110 110),Z2304,Z2304⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4548 u62 62) u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩,⟨⟨(R u4 Z980 4),(R (R Z4940 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,Z5813,Z1951,Z1951⟩,⟨Z2714,(R (R Z7487 u64 64) u128 128),Z2714,Z2714⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,(R Z5855 u62 62),Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z7613,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1223 96),Z5107,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,Z6326,Z2219,Z2219⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z518 u15 15),(R Z4308 u62 62),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨Z2404,(R Z6690 u110 110),Z2404,Z2404⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨Z2610,(R (R Z7151 u64 64) u128 128),Z2610,Z2610⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1096,(R (R (R Z5000 u15 15) u62 62) u79 79),Z1096,Z1096⟩,⟨Z2068,Z5982,Z2068,Z2068⟩,⟨(R u53 Z2763 53),(R Z7735 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4088 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5166,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R (R Z6400 u64 64) u128 128),Z2239,Z2239⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z577 68),Z4402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1581 96),(R Z5406 u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2450 u79 79),Z6824,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3256⟩,⟨⟨Z901,(R (R Z4904 u15 15) u79 79),Z901,Z901⟩,⟨(R u68 Z1859 68),Z5704,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2666,Z2666⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R (R Z5028 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6098 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u53 Z2818 53),Z7777,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4118 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u94 94),(R Z5192 u62 62),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2278,(R (R Z6490 u64 64) u128 128),Z2278,Z2278⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z631 78),Z4501,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),Z6934,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3352⟩,⟨⟨Z952,(R (R Z4923 u15 15) u79 79),Z952,Z952⟩,⟨(R u117 Z1917 117),(R Z5742 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2697,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2697,Z2697⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5046 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u42 Z2154 42),Z6206,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2895,(R (R (R Z7829 u64 64) u110 110) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z5303,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2321,Z6634,Z2321,Z2321⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4610,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1762 u106 106),(R Z5538 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩,⟨⟨(R u68 Z1002 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z5824,Z1966,Z1966⟩,⟨Z2718,Z7507,Z2718,Z2718⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z4954 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1974 u110 110),(R Z5830 u62 62),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2726 53),(R (R Z7527 u94 94) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5052 u15 15) u62 62) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨Z2908,(R (R Z7836 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u42 Z450 42),Z4238,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5323,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨(R Z2345 u110 110),(R (R Z6652 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4656,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1782,Z5571,Z1782,Z1782⟩,⟨Z2577,Z7076,Z2577,Z2577⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z4975 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R Z5862 u62 62),Z2040,Z2040⟩,⟨(R u117 Z2747 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4056 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),Z5134,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6337,Z2224,Z2224⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z541 u79 79),Z4346,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1497 u94 94),(R Z5372 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2413,(R (R Z6708 u64 64) u128 128),Z2413,Z2413⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z4704 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5689,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z7196,Z2634,Z2634⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R (R (R Z5006 u15 15) u79 79) u103 103),Z1114,Z1114⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨(R u117 Z2784 117),(R (R Z7744 u94 94) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4100 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1296,(R Z5176 u62 62),Z1296,Z1296⟩,⟨(R u42 Z2245 42),Z6430,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4416 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1590,(R Z5417 u62 62),Z1590,Z1590⟩,⟨Z2455,(R (R Z6855 u64 64) u128 128),Z2455,Z2455⟩,(R Z3261 u128 128)⟩,⟨⟨Z914,(R (R Z4912 u15 15) u79 79),Z914,Z914⟩,⟨Z1865,(R (R Z5723 u62 62) u103 103),Z1865,Z1865⟩,⟨Z2672,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2672,Z2672⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1153,Z1153⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2833 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4134,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5221,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2291 u106 106),(R Z6550 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z644,Z4509,Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z5492 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6965,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3372⟩,⟨⟨Z964,(R (R Z4931 u15 15) u79 79),Z964,Z964⟩,⟨Z1937,Z5789,Z1937,Z1937⟩,⟨Z2704,Z7476,Z2704,Z2704⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R (R Z4959 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z5837 u62 62),Z1984,Z1984⟩,⟨(R u53 Z2732 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5056 u15 15) u62 62) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,Z6294,Z2198,Z2198⟩,⟨(R u57 Z2920 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4248 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5338 u62 62),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2350,(R (R Z6669 u64 64) u128 128),Z2350,Z2350⟩,(R u92 Z3093 92)⟩,⟨⟨(R u78 Z797 78),Z4678,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1799,(R Z5657 u103 103),Z1799,Z1799⟩,⟨Z2598,(R (R Z7117 u64 64) u128 128),Z2598,Z2598⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1079,Z1079⟩,⟨Z2051,Z5894,Z2051,Z2051⟩,⟨(R u117 Z2751 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R (R Z4064 u15 15) u79 79),Z281,Z281⟩,⟨(R u121 Z1265 121),(R Z5140 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R (R Z6346 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z548 4),(R Z4362 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5391,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R Z2426 u15 15),Z6736,(R Z2426 u15 15),(R Z2426 u15 15)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z882,Z4720,Z882,Z882⟩,⟨(R u4 Z1837 4),Z5695,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,(R (R Z7237 u64 64) u128 128),Z2658,Z2658⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2080 u103 103),(R (R Z6026 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2788 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4108 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1312 u28 28),Z5182,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u42 Z2256 42),(R (R Z6448 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z2977 121)⟩,⟨⟨Z599,Z4488,Z599,Z599⟩,⟨(R Z1605 u79 79),Z5448,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2461,(R (R Z6883 u64 64) u128 128),Z2461,Z2461⟩,Z3321⟩,⟨⟨Z926,(R (R Z4916 u15 15) u79 79),Z926,Z926⟩,⟨(R u53 Z1885 53),(R Z5728 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z7405,Z2680,Z2680⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R (R Z5039 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u42 Z2140 42),Z6142,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u117 Z2845 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4177,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u92 Z1372 92),(R Z5263 u103 103),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2295,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2295,Z2295⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z683 78),(R Z4542 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u42 Z1720 42),(R Z5508 u62 62),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2505 u128 128),(R Z6995 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3378⟩,⟨⟨Z970,(R (R (R Z4935 u15 15) u62 62) u79 79),Z970,Z970⟩,⟨Z1945,Z5802,Z1945,Z1945⟩,⟨Z2709,(R (R Z7482 u64 64) u128 128),Z2709,Z2709⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),(R (R Z4965 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,Z5843,Z1995,Z1995⟩,⟨(R u117 Z2738 117),(R Z7588 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3883,Z225,Z225⟩,⟨Z1218,Z5090,Z1218,Z1218⟩,⟨Z2215,Z6314,Z2215,Z2215⟩,⟨(R u57 Z2928 57),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4298,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1450,Z5357,Z1450,Z1450⟩,⟨Z2401,Z6682,Z2401,Z2401⟩,Z3105⟩,⟨⟨(R u96 Z803 96),(R Z4685 u62 62),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨Z2607,(R Z7134 u94 94),Z2607,Z2607⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1091,(R (R Z4996 u15 15) u79 79),Z1091,Z1091⟩,⟨Z2055,Z5966,Z2055,Z2055⟩,⟨(R u53 Z2757 53),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1274 121),Z5159,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,(R Z6386 u110 110),Z2236,Z2236⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z561 4),(R Z4378 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,(R Z5401 u62 62),Z1568,Z1568⟩,⟨Z2439,Z6801,Z2439,Z2439⟩,(R Z3234 u64 64)⟩,⟨⟨Z895,(R Z4730 u62 62),Z895,Z895⟩,⟨(R u68 Z1853 68),Z5699,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,Z7273,Z2662,Z2662⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),(R (R Z5025 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6082,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2809 53),(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z5188 u62 62),Z1322,Z1322⟩,⟨Z2274,(R Z6478 u110 110),Z2274,Z2274⟩,Z2999⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4492,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5456 u103 103),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2469,Z6911,Z2469,Z2469⟩,Z3337⟩,⟨⟨Z941,(R (R Z4920 u15 15) u79 79),Z941,Z941⟩,⟨(R u117 Z1905 117),(R (R Z5736 u62 62) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2693,(R (R Z7433 u64 64) u128 128),Z2693,Z2693⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R (R Z5043 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u42 Z2147 42),(R (R Z6166 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2880 u64 64),Z7821,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4186,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5291,Z1381,Z1381⟩,⟨Z2316,(R (R Z6626 u64 64) u128 128),Z2316,Z2316⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4600,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1750,Z5528,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3386⟩,⟨⟨(R u4 Z986 4),(R (R Z4943 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R Z5816 u62 62),Z1954,Z1954⟩,⟨Z2715,(R (R Z7488 u64 64) u128 128),Z2715,Z2715⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R (R Z4971 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2032,(R Z5858 u62 62),Z2032,Z2032⟩,⟨(R u117 Z2742 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z3898 u15 15) u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1226 96),(R Z5113 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z6329,Z2220,Z2220⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z519 u15 15),Z4310,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1472,(R Z5365 u103 103),Z1472,Z1472⟩,⟨Z2406,(R Z6694 u110 110),Z2406,Z2406⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z833,Z4696,Z833,Z833⟩,⟨(R u4 Z1822 4),Z5681,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R (R Z7162 u64 64) u128 128),Z2611,Z2611⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1098,(R (R Z5001 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2070,(R Z5990 u94 94),Z2070,Z2070⟩,⟨(R u117 Z2780 117),(R Z7736 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4090 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5168,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6402,Z2240,Z2240⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4406,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 Z1583 96),Z5407,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6828 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3257⟩,⟨⟨Z903,(R (R Z4906 u15 15) u79 79),Z903,Z903⟩,⟨(R u68 Z1860 68),Z5706,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,(R (R Z7291 u64 64) u128 128),Z2667,Z2667⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z5029 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2819 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4120 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨Z2285,(R (R Z6491 u64 64) u128 128),Z2285,Z2285⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z632 78),Z4502,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1680,Z5482,Z1680,Z1680⟩,⟨Z2485,Z6940,Z2485,Z2485⟩,Z3353⟩,⟨⟨Z954,(R (R Z4925 u15 15) u79 79),Z954,Z954⟩,⟨Z1924,(R (R Z5745 u62 62) u103 103),Z1924,Z1924⟩,⟨Z2698,(R (R Z7460 u64 64) u128 128),Z2698,Z2698⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1183,(R (R Z5047 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u42 Z2155 42),Z6210,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2901,(R (R Z7831 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1424 92),(R Z5308 u62 62),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2334,(R Z6638 u110 110),Z2334,Z2334⟩,Z3052⟩,⟨⟨Z758,(R Z4616 u62 62),Z758,Z758⟩,⟨(R Z1763 u106 106),Z5553,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7035 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3418⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R (R Z4949 u15 15) u79 79),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1969,Z5825,Z1969,Z1969⟩,⟨(R u53 Z2722 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨(R Z1975 u110 110),(R Z5833 u62 62),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2728 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2194,(R (R Z6230 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z2909 u128 128),(R Z7837 u110 110),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u42 Z456 42),Z4240,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5325 u62 62),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R Z2346 u110 110),Z6654,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4671,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,(R Z5575 u62 62),Z1787,Z1787⟩,⟨Z2581,(R Z7085 u94 94),Z2581,Z2581⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4976 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,(R Z5864 u62 62),Z2044,Z2044⟩,⟨(R u117 Z2748 117),(R Z7647 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4058 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1244 57),(R Z5136 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2225,Z6338,Z2225,Z2225⟩,(R u121 Z2937 121)⟩,⟨⟨Z543,Z4350,Z543,Z543⟩,⟨(R Z1498 u94 94),Z5382,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2415,(R (R Z6710 u64 64) u128 128),Z2415,Z2415⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u65 Z851 65),(R Z4715 u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z5691 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z7209,Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1118,Z1118⟩,⟨(R Z2077 u103 103),(R Z6014 u110 110),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2785 117),(R Z7745 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4101 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5177,Z1305,Z1305⟩,⟨Z2248,(R Z6434 u110 110),Z2248,Z2248⟩,(R u121 Z2973 121)⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4418,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1592,Z5424,Z1592,Z1592⟩,⟨Z2456,(R (R Z6862 u64 64) u128 128),Z2456,Z2456⟩,Z3263⟩,⟨⟨Z915,(R (R Z4913 u15 15) u79 79),Z915,Z915⟩,⟨Z1871,(R Z5724 u103 103),Z1871,Z1871⟩,⟨Z2677,(R (R Z7387 u64 64) u128 128),Z2677,Z2677⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,(R (R Z5035 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2834 117),Z7797,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,Z5228,Z1367,Z1367⟩,⟨(R Z2292 u106 106),(R (R Z6554 u94 94) u110 110),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z651 u79 79),Z4510,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z5493,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u110 110),(R (R Z6970 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3373⟩,⟨⟨Z966,(R (R Z4932 u15 15) u79 79),Z966,Z966⟩,⟨Z1939,(R Z5794 u62 62),Z1939,Z1939⟩,⟨Z2705,(R (R Z7478 u64 64) u128 128),Z2705,Z2705⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1030 53),(R (R Z4960 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1985,Z5838,Z1985,Z1985⟩,⟨(R u53 Z2734 53),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1215,Z5072,Z1215,Z1215⟩,⟨Z2204,Z6298,Z2204,Z2204⟩,⟨(R u57 Z2921 57),(R Z7843 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4266,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5352 u103 103),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u42 Z2353 42),(R (R Z6670 u64 64) u128 128),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4680,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1805,(R Z5660 u103 103),Z1805,Z1805⟩,⟨Z2601,(R Z7129 u94 94),Z2601,Z2601⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R (R Z4993 u15 15) u79 79),Z1087,Z1087⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,⟨(R u117 Z2752 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4066 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5146 u62 62) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z551 4),(R Z4364 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨Z2428,(R Z6738 u94 94),Z2428,Z2428⟩,Z3211⟩,⟨⟨Z885,(R Z4724 u62 62),Z885,Z885⟩,⟨(R u4 Z1838 4),(R Z5696 u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3783,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1125,Z1125⟩,⟨(R Z2081 u103 103),Z6030,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2789 117),(R (R Z7759 u94 94) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4110 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z5183,Z1313,Z1313⟩,⟨(R u42 Z2258 42),(R Z6456 u94 94),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u121 Z2979 121)⟩,⟨⟨Z618,Z4489,Z618,Z618⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5450,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,Z3323⟩,⟨⟨Z935,(R (R Z4917 u15 15) u79 79),Z935,Z935⟩,⟨(R u53 Z1888 53),(R Z5729 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2683,(R (R Z7410 u64 64) u128 128),Z2683,Z2683⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1176,Z1176⟩,⟨(R u42 Z2141 42),Z6150,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u117 Z2847 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4178,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1373 92),(R (R Z5266 u62 62) u103 103),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2299,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2299,Z2299⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z689 78),(R (R Z4546 u62 62) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u42 Z1729 42),(R Z5521 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3382⟩,⟨⟨(R u4 Z973 4),(R (R Z4937 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1948,(R Z5805 u62 62),Z1948,Z1948⟩,⟨Z2710,(R Z7483 u110 110),Z2710,Z2710⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,(R Z5845 u62 62),Z1998,Z1998⟩,⟨(R u117 Z2739 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3884,Z228,Z228⟩,⟨(R u96 Z1219 96),(R Z5100 u62 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2216,Z6318,Z2216,Z2216⟩,⟨(R u57 Z2929 57),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4301,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1464,Z5359,Z1464,Z1464⟩,⟨Z2402,(R (R Z6685 u64 64) u128 128),Z2402,Z2402⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u96 Z804 96),(R Z4686 u62 62),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1816 u103 103),Z5676,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2608,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2608,Z2608⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3753,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1092,(R (R Z4998 u15 15) u79 79),Z1092,Z1092⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨(R u53 Z2759 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1276 121),Z5161,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z6394,Z2237,Z2237⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z564 4),Z4386,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z5404,Z1571,Z1571⟩,⟨(R Z2448 u103 103),(R (R Z6805 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R Z3235 u64 64)⟩,⟨⟨Z897,(R Z4731 u62 62),Z897,Z897⟩,⟨(R u68 Z1854 68),Z5701,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,(R (R Z7277 u64 64) u128 128),Z2663,Z2663⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R (R Z5026 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6086 u110 110),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2810 53),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u92 Z1328 92),Z5189,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2275,Z6486,Z2275,Z2275⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4496,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5460 u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2472,(R (R Z6916 u64 64) u128 128),Z2472,Z2472⟩,Z3341⟩,⟨⟨Z942,(R (R Z4921 u15 15) u79 79),Z942,Z942⟩,⟨(R u117 Z1907 117),(R Z5737 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,(R Z7444 u94 94),Z2694,Z2694⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R (R Z5044 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u42 Z2149 42),Z6173,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z2881 u64 64),(R (R Z7822 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5297,Z1387,Z1387⟩,⟨Z2318,(R (R Z6628 u64 64) u128 128),Z2318,Z2318⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4604,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1760 u106 106),Z5531,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3413⟩,⟨⟨(R u4 Z989 4),(R (R Z4944 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z5821 u62 62),Z1962,Z1962⟩,⟨Z2716,Z7495,Z2716,Z2716⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2033,Z5859,Z2033,Z2033⟩,⟨(R u117 Z2743 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3962,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1228 96),Z5114,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z6330,Z2221,Z2221⟩,(R u121 Z2933 121)⟩,⟨⟨Z529,Z4312,Z529,Z529⟩,⟨Z1473,(R Z5366 u103 103),Z1473,Z1473⟩,⟨Z2407,(R (R (R Z6697 u64 64) u110 110) u128 128),Z2407,Z2407⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z840 65),Z4698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5683,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R (R Z7166 u64 64) u128 128),Z2613,Z2613⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1101,Z1101⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨(R u117 Z2781 117),(R Z7739 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4092 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1282,Z5169,Z1282,Z1282⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z581 68),Z4409,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1584 96),Z5408,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6843 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z3258 u128 128)⟩,⟨⟨Z908,(R (R Z4907 u15 15) u79 79),Z908,Z908⟩,⟨(R u68 Z1862 68),(R Z5707 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,(R (R Z7292 u64 64) u128 128),Z2668,Z2668⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R (R Z5030 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2820 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4122,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨Z2287,(R (R Z6492 u64 64) u128 128),Z2287,Z2287⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z633 78),Z4504,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z5484,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R (R Z6945 u64 64) u128 128),Z2487,Z2487⟩,Z3355⟩,⟨⟨Z956,(R (R (R Z4926 u15 15) u79 79) u103 103),Z956,Z956⟩,⟨Z1931,(R (R Z5748 u62 62) u103 103),Z1931,Z1931⟩,⟨Z2699,(R (R Z7473 u64 64) u128 128),Z2699,Z2699⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3858,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1185,(R (R Z5048 u15 15) u79 79),Z1185,Z1185⟩,⟨(R u42 Z2157 42),Z6214,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2904,(R (R Z7832 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),(R Z4212 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z5312 u62 62),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,Z3060⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4637,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1764 u106 106),Z5560,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7036 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3422⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4950 u15 15) u62 62) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u110 110),(R Z5826 u62 62),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2723 53),(R Z7522 u94 94),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R Z4957 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1976 u110 110),Z5834,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2729 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1211,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1211,Z1211⟩,⟨Z2195,Z6266,Z2195,Z2195⟩,⟨(R Z2910 u128 128),(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4242,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5328,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2347,(R Z6658 u110 110),Z2347,Z2347⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4674,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨Z2582,Z7087,Z2582,Z2582⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,(R Z5866 u62 62),Z2046,Z2046⟩,⟨(R u117 Z2749 117),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4060 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),Z5137,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6342,Z2226,Z2226⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z544 u79 79),Z4354,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1499,(R Z5388 u62 62),Z1499,Z1499⟩,⟨Z2418,(R (R Z6712 u64 64) u128 128),Z2418,Z2418⟩,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨Z859,(R Z4716 u62 62),Z859,Z859⟩,⟨(R u4 Z1834 4),Z5693,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,(R (R Z7214 u64 64) u128 128),Z2639,Z2639⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1121,Z1121⟩,⟨(R Z2078 u103 103),Z6018,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2786 117),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4104 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u28 28),Z5179,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u42 Z2253 42),Z6442,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z590 68),(R Z4472 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,(R Z5429 u62 62),Z1594,Z1594⟩,⟨Z2458,(R (R Z6873 u64 64) u128 128),Z2458,Z2458⟩,Z3317⟩,⟨⟨Z916,(R (R Z4914 u15 15) u79 79),Z916,Z916⟩,⟨(R u53 Z1874 53),(R Z5725 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2678,(R (R Z7391 u64 64) u128 128),Z2678,Z2678⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R (R Z5036 u15 15) u79 79),Z1156,Z1156⟩,⟨(R Z2131 u106 106),(R Z6130 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2836 117),Z7801,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4166,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 Z1369 92),(R Z5233 u62 62),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2293,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2293,Z2293⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z679 78),Z4511,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z5498,Z1706,Z1706⟩,⟨(R (R Z2503 u110 110) u128 128),Z6976,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3375⟩,⟨⟨Z967,(R (R Z4933 u15 15) u79 79),Z967,Z967⟩,⟨Z1942,Z5795,Z1942,Z1942⟩,⟨Z2706,(R Z7479 u110 110),Z2706,Z2706⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4962 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z5839,Z1986,Z1986⟩,⟨(R u53 Z2736 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),Z5076,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨(R u57 Z2926 57),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨(R u92 Z1444 92),Z5354,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u42 Z2359 42),(R Z6674 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u78 Z799 78),Z4681,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1813 u103 103),(R (R Z5661 u62 62) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2602,(R Z7132 u94 94),Z2602,Z2602⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z4994 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨(R u53 Z2754 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4068 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1270 121),(R Z5147 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z6364 u94 94),Z2234,Z2234⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z555 4),Z4366,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1564,(R Z5395 u62 62),Z1564,Z1564⟩,⟨Z2430,(R (R Z6747 u64 64) u128 128),Z2430,Z2430⟩,(R Z3232 u64 64)⟩,⟨⟨Z887,Z4726,Z887,Z887⟩,⟨(R u68 Z1848 68),Z5697,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z7259,Z2660,Z2660⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1126 u94 94),(R (R Z5021 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2082,Z6042,Z2082,Z2082⟩,⟨(R u53 Z2807 53),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4112 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u92 Z1316 92),(R Z5185 u62 62),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2267,Z6474,Z2267,Z2267⟩,(R u121 Z2981 121)⟩,⟨⟨Z619,Z4490,Z619,Z619⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5452 u62 62),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2465,(R (R Z6900 u64 64) u128 128),Z2465,Z2465⟩,Z3327⟩,⟨⟨Z938,(R (R Z4918 u15 15) u79 79),Z938,Z938⟩,⟨(R u53 Z1891 53),(R (R Z5730 u62 62) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2684,Z7417,Z2684,Z2684⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z5041 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u42 Z2143 42),(R Z6154 u110 110),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2859,(R (R (R Z7814 u64 64) u110 110) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R Z4182 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1375 92),Z5288,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2302,(R (R Z6597 u64 64) u128 128),Z2302,Z2302⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4547 u62 62) u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1735,Z5524,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7008 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩,⟨⟨(R u4 Z976 4),(R (R Z4938 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1949,Z5806,Z1949,Z1949⟩,⟨Z2713,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2713,Z2713⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,(R Z5852 u62 62),Z2001,Z2001⟩,⟨(R u117 Z2740 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3885,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),Z5101,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,Z6322,Z2217,Z2217⟩,⟨(R u121 Z2930 121),(R (R Z7852 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,Z4302,Z517,Z517⟩,⟨Z1469,Z5360,Z1469,Z1469⟩,⟨Z2403,(R (R Z6686 u64 64) u128 128),Z2403,Z2403⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z811,(R Z4688 u62 62),Z811,Z811⟩,⟨(R Z1817 u103 103),(R Z5678 u62 62),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2609,(R (R Z7144 u64 64) u128 128),Z2609,Z2609⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3754,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R Z4999 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2067,Z5978,Z2067,Z2067⟩,⟨(R u53 Z2760 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R (R Z4086 u15 15) u79 79),Z334,Z334⟩,⟨(R u121 Z1277 121),Z5164,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,(R (R Z6398 u64 64) u128 128),Z2238,Z2238⟩,Z2946⟩,⟨⟨(R u68 Z574 68),Z4398,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1580 96),Z5405,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6808 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3237⟩,⟨⟨Z899,(R Z4732 u62 62),Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5703 u62 62),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,(R (R Z7282 u64 64) u128 128),Z2665,Z2665⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1131,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1131,Z1131⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6094,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u53 Z2817 53),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u92 Z1330 92),Z5191,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2276,(R (R Z6489 u64 64) u128 128),Z2276,Z2276⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4498,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1659,(R (R Z5462 u62 62) u103 103),Z1659,Z1659⟩,⟨(R Z2475 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨Z950,(R (R Z4922 u15 15) u79 79),Z950,Z950⟩,⟨(R u117 Z1914 117),(R (R Z5741 u62 62) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2696,(R Z7447 u94 94),Z2696,Z2696⟩,Z3596⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,⟨Z1181,(R (R (R Z5045 u15 15) u62 62) u79 79),Z1181,Z1181⟩,⟨(R u42 Z2151 42),Z6174,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2883 u64 64),(R (R Z7826 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨Z2320,Z6630,Z2320,Z2320⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4608,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1761,(R Z5534 u103 103),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3415⟩,⟨⟨(R u68 Z999 68),(R (R Z4946 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5822,Z1963,Z1963⟩,⟨Z2717,(R (R Z7500 u64 64) u128 128),Z2717,Z2717⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z4973 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2036,(R Z5860 u62 62),Z2036,Z2036⟩,⟨(R u117 Z2744 117),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z3966 u62 62),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1231,Z5129,Z1231,Z1231⟩,⟨Z2222,(R Z6333 u110 110),Z2222,Z2222⟩,(R u121 Z2934 121)⟩,⟨⟨Z535,(R Z4326 u103 103),Z535,Z535⟩,⟨(R Z1495 u94 94),(R Z5369 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2409,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2409,Z2409⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z843 65),Z4700,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5684,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2622,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2622,Z2622⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1103,Z1103⟩,⟨Z2072,Z6002,Z2072,Z2072⟩,⟨(R u117 Z2782 117),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4096 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R Z5170 u62 62),Z1288,Z1288⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z583 68),Z4410,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1586 96),(R Z5410 u62 62),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6846 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z3259 u128 128)⟩,⟨⟨Z911,(R (R Z4909 u15 15) u79 79),Z911,Z911⟩,⟨(R u68 Z1863 68),(R Z5717 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,(R (R Z7306 u64 64) u128 128),Z2669,Z2669⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R (R Z5032 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4126,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨(R Z2289 u106 106),(R Z6546 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z634 78),(R Z4506 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),(R Z5486 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6953,Z2489,Z2489⟩,Z3357⟩,⟨⟨Z958,(R (R Z4928 u15 15) u79 79),Z958,Z958⟩,⟨Z1933,(R (R Z5750 u62 62) u103 103),Z1933,Z1933⟩,⟨Z2700,Z7474,Z2700,Z2700⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3859,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1186,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1186,Z1186⟩,⟨(R u42 Z2159 42),(R Z6218 u110 110),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2906 u128 128),(R Z7833 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨(R u96 (R u92 Z1426 92) 96),Z5315,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2342 u110 110),Z6646,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4642 u62 62),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨Z2560,Z7047,Z2560,Z2560⟩,Z3424⟩,⟨⟨(R u68 Z1008 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1972 u110 110),Z5827,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2724 53),(R Z7523 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25239 ok25239)
