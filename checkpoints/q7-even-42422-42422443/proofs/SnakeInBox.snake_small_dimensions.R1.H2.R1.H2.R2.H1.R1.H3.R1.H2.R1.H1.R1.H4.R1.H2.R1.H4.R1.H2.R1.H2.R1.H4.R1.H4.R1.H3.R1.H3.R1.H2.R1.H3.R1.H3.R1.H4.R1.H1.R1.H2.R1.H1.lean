import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 738678303845810208) (lf 90117)) (node (lf 125906229469349) (lf 1080983764853276677) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027415749) (lf 8855419042361449857082) (lf 14027415749) (lf 14027415749)) (node (lf 1958091) (lf 1859644) (lf 1958091) (lf 1958091))) (node (node (lf 1384581) (lf 3457393) (lf 8191147093527231856678) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 8486313016404165951532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 134154513055892) (lf 1135039055815114838) (lf 134154513055892) (lf 134154513055892)) (node (lf 974899) (lf 114358605185036) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1080958477495304236) (lf 972891881472720976) (lf 11879587985)) (node (lf 1098979476296319140) (lf 9372026947921477763116) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087631) (lf 1044959917515800588) (lf 6376087631) (lf 6376087631)) (node (lf 136905775325369) (lf 6124994653782087483412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 139646432886789) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 102259816349750) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 792721501991600160) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3424599) (lf 936853186835775520) (lf 1204359)) (node (lf 126455112851590) (lf 1144037459715145824) (lf 126455112851590) (lf 126455112851590)) (node (lf 52232238784527) (lf 9150666026733141884986) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 1044959922079203408) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 3506553) (lf 8560181054193896308774) (lf 10403029131)) (node (lf 3288686631) (lf 837764093925867564) (lf 3288686631) (lf 3288686631)) (node (lf 66526963769417) (lf 9298239996915272777818) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056371) (lf 8191029986742780477454) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 98965106835508) (lf 13288308806) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 837768492509249588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051105) (lf 124804099964942) (lf 53332690051105) (lf 53332690051105)) (node (lf 2056411) (lf 6493992585651732906004) (lf 2056411) (lf 2056411))) (node (node (lf 10335977612) (lf 1080966174076698682) (lf 10335977612) (lf 10335977612)) (node (lf 1646789) (lf 123151745466422) (lf 1646789) (lf 1646789)) (node (lf 66528037642341) (lf 1022418281489170468) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 8560081966206000955414) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1220741) (lf 3277149) (lf 8191327234213792120864) (lf 1220741)) (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226540187664) (lf 1135026961187029070) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 909415) (lf 6124958620587021942796) (lf 909415) (lf 909415))) (node (node (lf 1155211) (lf 3506559) (lf 12752126000) (lf 1155211)) (node (lf 16174686381) (lf 1116987273641574444) (lf 16174686381) (lf 16174686381)) (node (lf 51133398212635) (lf 9372026976508780085344) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549861) (lf 87970459942926) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 1116991672560844852) (lf 127557845188696) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 1008905279020646452) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1013431976446263456) (lf 124804502618132) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1720444884832141422) (lf 96766955749396) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 126452897726542) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1144037459110920246) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1022435873809694758) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309873) (lf 8560226081394077073430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139269) (lf 3424615) (lf 7674674287159932289060) (lf 139269)) (node (lf 11611234467) (lf 1144046255808168048) (lf 11611234467) (lf 11611234467)) (node (lf 1794259) (lf 1135043453861691470) (lf 1794259) (lf 1794259)) (node (lf 132507191877809) (lf 7231862344203410636812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 837764097616855084) (lf 118759604551736) (lf 2214731791)) (node (lf 1482805) (lf 8412724198492798189612) (lf 1482805) (lf 1482805)) (node (lf 191323345518685) (lf 9298276037806919712880) (lf 191323345518685) (lf 191323345518685)) (node (lf 7986667575) (lf 999877188910546958) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 125351036895237) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 9371954894725486215220) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132901) (lf 124804636835862) (lf 130307766132901) (lf 130307766132901)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 125353386082390) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 981886979388588090) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 15235153968) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 8191147086930162090010) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 6789194540624220913696) (lf 548871)) (node (lf 8412526037914533249156) (lf 1135026961187028997) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027366541) (lf 8486511182484352008250) (lf 14027366541) (lf 14027366541)) (node (lf 2056395) (lf 1556579) (lf 2056395) (lf 2056395))) (node (node (lf 1646737) (lf 3359091) (lf 7305739406784581795878) (lf 1646737)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 1144052852273938518) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 127552744914956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1116987273641295879) (lf 14497071192) (lf 1543675923)) (node (lf 1098979476296204436) (lf 837768490630168628) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8523604055) (lf 1022399588314824718) (lf 8523604055) (lf 8523604055)) (node (lf 136904835801273) (lf 8191029990041315360788) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111115) (lf 102263641718842) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 1026922976333217846) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 1022424878290599968) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 90170020102166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3227993) (lf 12751994912) (lf 1335435)) (node (lf 3288670247) (lf 1080989262411497477) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 9372062984415078187066) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941733) (lf 1044959922616074328) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 3375485) (lf 118758396592166) (lf 11476787339)) (node (lf 1360147563826954254) (lf 8412553061706957799468) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 15101272265) (lf 9372081016405773746266) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056518695862450) (lf 855768601125404686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243022085866012676) (lf 981883680853491719) (lf 8191327260602071187536) (lf 1243022085866012676)) (node (lf 11511308765289616048152) (lf 8486340042399976734772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800657) (lf 16845488142) (lf 53332555800657) (lf 53332555800657)) (node (lf 68726792364093) (lf 6789149498030877360148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375612443) (lf 1135009369605242938) (lf 6375612443) (lf 6375612443)) (node (lf 1630279) (lf 136347495612470) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1022431475628900388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 8560117995003019984918) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3408225) (lf 8560289137286418513952) (lf 122887)) (node (lf 12416589993) (lf 1135033558256893957) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 1080987063388209230) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 78074720927756) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611021453) (lf 8925921287) (lf 118759067680816) (lf 11611021453)) (node (lf 1466419) (lf 1008900880974135340) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 8855473108646722584676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 90169483231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 83573018345606) (lf 1135006071070359604) (lf 83573018345606) (lf 83573018345606)) (node (lf 11585104749883086422042) (lf 1144013269855027252) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 1022401787874983958) (lf 827491) (lf 827491)) (node (lf 140204310257855) (lf 101165002326036) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813465) (lf 136347495546885) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 1135032458745249846) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 15235072038) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 10067083286) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335889) (lf 3228009) (lf 90166127984676) (lf 335889)) (node (lf 12550758539) (lf 1135043454599921784) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 1117012562409111638) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587536) (lf 855775198061051916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473613) (lf 981879285692973100) (lf 122058139484216) (lf 3288473613)) (node (lf 64325524332597) (lf 9298167914032467279916) (lf 64325524332597) (lf 64325524332597)) (node (lf 69825498701915) (lf 1022395190134030348) (lf 69825498701915) (lf 69825498701915)) (node (lf 139654621749478) (lf 12751847438) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10805780631) (lf 126452897726518) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 9298185932829023305780) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 16845553686) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178761) (lf 693636812161368086) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338083) (lf 131950455947350) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143177) (lf 1080966172667134010) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 124806918275128) (lf 909355) (lf 909355)) (node (lf 3440955) (lf 104463939895322) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 8191147090228696973344) (lf 286739)) (node (lf 3691323431) (lf 1144034161180262490) (lf 3691323431) (lf 3691323431)) (node (lf 114362766885004) (lf 9371954898024021098554) (lf 114362766885004) (lf 114362766885004)) (node (lf 1941613) (lf 1022435875957178438) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 104464745201702) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 981879282806997036) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 9298167939321234718810) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007251) (lf 7674512145478718750734) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1144008871808172037) (lf 15570813032) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 1008905279020384308) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15034212570) (lf 1022407284896333838) (lf 15034212570) (lf 15034212570)) (node (lf 1121531562716496056) (lf 6051252713483388846100) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805797013) (lf 1008908580038639674) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1135009369000722486) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 124805307924512) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 7674593214670058078230) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3359067) (lf 7674737335355692335136) (lf 1597603)) (node (lf 3825541157) (lf 1117018060839911524) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 131948912230478) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 1859676) (lf 1941677) (lf 1941677))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 828759092486406192) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 9297996777246626889772) (lf 3288702993) (lf 3288702993)) (node (lf 16711884953) (lf 9298185957018279116896) (lf 16711884953) (lf 16711884953)) (node (lf 8121131061) (lf 84671925010446) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220755) (lf 1026919680013271092) (lf 1044949469739319376) (lf 1220755)) (node (lf 136901614280873) (lf 9371783757939645825076) (lf 136901614280873) (lf 136901614280873)) (node (lf 12986944728738600517712) (lf 1022407285298987028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 91269397528596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1812127759) (lf 5772001285) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 1080983764853276726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 15235055652) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359023) (lf 10066821142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3375461) (lf 855775199671664676) (lf 1171591)) (node (lf 1400875) (lf 1117024657037197317) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1135032458745249870) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 5903633720499123699724) (lf 1974385) (lf 1974385))) (node (node (lf 647183) (lf 136348502523909) (lf 882806686598266936) (lf 647183)) (node (lf 3691405347) (lf 1135001672419557420) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868874) (lf 9298240002412830916708) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121147495) (lf 7305703364793423233038) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 5234933765) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 9150566944242804670516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892579) (lf 1130494776001740822) (lf 1892579) (lf 1892579)) (node (lf 1148555360443547838) (lf 7305793440084505690132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15100813465) (lf 138546787237893) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 1135033558256894006) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 1022425978875985968) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408183) (lf 855771900465643546) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 108862657576996) (lf 79791760605869320014184452)) (node (lf 33538124898341) (lf 1144052852877934716) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443449541) (lf 1080987063388209238) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367650955440) (lf 96766418878476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219409) (lf 1008900880973791239) (lf 1556540) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 9150611975841031946284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338135) (lf 1022407284762116108) (lf 6510338135) (lf 6510338135)) (node (lf 66527500640313) (lf 114358739402766) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 131950455947318) (lf 12416393365) (lf 12416393365)) (node (lf 12819243169) (lf 9298194940028278063156) (lf 12819243169) (lf 12819243169)) (node (lf 57731273252903) (lf 124804905009178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 138546787303429) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214667) (lf 981886979388653626) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 124806918537272) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3195197) (lf 12751945754) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 101165807632416) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1117015861816655968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756332327052) (lf 8855473085556978401338) (lf 129756332327052) (lf 129756332327052)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885787659) (lf 3408249) (lf 11140562982) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 1080958476085542956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038389123694614) (lf 9298185953719744233562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 675618013457858574) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 98965106638900) (lf 127556503011396) (lf 12013723795)) (node (lf 31339772813337) (lf 1116991671687888948) (lf 31339772813337) (lf 31339772813337)) (node (lf 17047478490) (lf 1022425976594284558) (lf 17047478490) (lf 17047478490)) (node (lf 1007707) (lf 720657308266528788) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 1035930175722176517) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490495683) (lf 125351037091894) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243913) (lf 16845635616) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277089) (lf 792716001816215574) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3490139) (lf 8191291205416773091360) (lf 172037)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 1008926169741606990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 15571116136) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 101166881374256) (lf 1206988890263601156)) (node (lf 11216124826914660876304) (lf 1008900880974069804) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 9298194964217533874272) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 855771899660337166) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147957909) (lf 1035926879268028468) (lf 999917870841036888) (lf 12147957909)) (node (lf 1116994424494424216) (lf 1116991671688085556) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179345) (lf 124804502355988) (lf 123710025179345) (lf 123710025179345)) (node (lf 16980590828) (lf 7674638249566820237332) (lf 16980590828) (lf 16980590828))) (node (node (lf 1288081172622163990) (lf 125351037091845) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1035937878814244998) (lf 1026943867054456886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803303) (lf 124807321796646) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 107762206408726) (lf 3506479) (lf 3506479)))) (node (node (node (lf 139271) (lf 3506533) (lf 792723698397610020) (lf 139271)) (node (lf 483371) (lf 1135039056419192944) (lf 483371) (lf 483371)) (node (lf 6107619411) (lf 1135033558256894030) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 82472767504396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9664848006) (lf 810742494416699399) (lf 107764488110136) (lf 9664848006)) (node (lf 12148170899) (lf 8855419034664868462636) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 9298240003512342544486) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800663) (lf 828740400788733966) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 9060401206) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 8486511179185817124916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 124804636573718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 114359142055956) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 139647037456462) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1135043453861691446) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 124806381666352) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522871) (lf 87971265249306) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384583) (lf 3285391) (lf 122056797306916) (lf 1384583)) (node (lf 59927477755949) (lf 810742496698466348) (lf 59927477755949) (lf 59927477755949)) (node (lf 134154915823812) (lf 1080989262411497558) (lf 134154915823812) (lf 134154915823812)) (node (lf 958547) (lf 9395732492) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 1035922479140667397) (lf 14496235580) (lf 14026940559)) (node (lf 101716973740197) (lf 9150620983040286703660) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909938767) (lf 1022425976460066828) (lf 52232909938767) (lf 52232909938767)) (node (lf 113643491687329514818043960) (lf 8560289127390813863950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139161) (lf 136348502523958) (lf 14564139161) (lf 14564139161)) (node (lf 12752191648) (lf 9372026952319524274228) (lf 12752191648) (lf 12752191648)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 7305631311597431685142) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565667) (lf 1008926172358901850) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794251) (lf 1116994970223034426) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 124807857881148) (lf 1941707) (lf 1941707)) (node (lf 3350935) (lf 999883785980575770) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 90170691190816) (lf 548869)) (node (lf 125906229502117) (lf 1117012562409111557) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415693) (lf 9150566947541339553850) (lf 14027415693) (lf 14027415693)) (node (lf 1958059) (lf 2056252) (lf 1958059) (lf 1958059))) (node (node (lf 1646725) (lf 3482023) (lf 8560081975002093977638) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 8855247897879028072492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134154915709076) (lf 1144046255204073558) (lf 134154915709076) (lf 134154915709076)) (node (lf 811091) (lf 118756651761676) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1080958476085460999) (lf 114361960726608) (lf 14027071633)) (node (lf 1098979476296319124) (lf 9298276000423524368428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523604059) (lf 15234859020) (lf 8523604059) (lf 8523604059)) (node (lf 136905641238745) (lf 6493929535256949604372) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627475) (lf 139646903238710) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 102260353220662) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1022413883174158368) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 87970996813846) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3473751) (lf 972881983854805024) (lf 1335431)) (node (lf 126455045701766) (lf 1035953265466703877) (lf 126455045701766) (lf 126455045701766)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974509) (lf 15235416144) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 3539321) (lf 108862791794726) (lf 11476770955)) (node (lf 3288653839) (lf 837764094462738476) (lf 3288653839) (lf 3288653839)) (node (lf 12691792317210438467608) (lf 9372026973210245202010) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859795) (lf 8559964868217642598414) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 98961818288133) (lf 122059079008326) (lf 1220629)) (node (lf 11511308765289750364184) (lf 8043618184630142189620) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690018385) (lf 1130525561790906382) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056379) (lf 7231862348601457147924) (lf 2056379) (lf 2056379))) (node (node (lf 10738630796) (lf 1080966174210916410) (lf 10738630796) (lf 10738630796)) (node (lf 15369576645) (lf 125351037157430) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227529) (lf 124805576097828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 96767089967126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3293533) (lf 118757993938976) (lf 1351813)) (node (lf 11879653541) (lf 1080990363466727526) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298454544) (lf 1144034160575987790) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735119) (lf 6493893502061884063756) (lf 8523735119) (lf 8523735119))) (node (node (lf 11610988683) (lf 3539327) (lf 107763951239216) (lf 11610988683)) (node (lf 16174686377) (lf 1135001672419491884) (lf 16174686377) (lf 16174686377)) (node (lf 50033349713947) (lf 9298276029010826690656) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072821) (lf 6125057700878335901710) (lf 2072821) (lf 2072821))) (node (node (lf 5838659603) (lf 1116991671687872519) (lf 14898937948) (lf 5838659603)) (node (lf 11585104750433446281242) (lf 1080962874132316212) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709958062240) (lf 1044959918052671508) (lf 123709958062240) (lf 123709958062240)) (node (lf 1720444884832141406) (lf 828743699323617300) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6509830169) (lf 131948912164869) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 1035953265466703926) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803301) (lf 124805710577702) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326257) (lf 114359276273686) (lf 3326257) (lf 3326257)))) (node (node (node (lf 204805) (lf 3457383) (lf 101166076067876) (lf 204805)) (node (lf 12550774955) (lf 1135043453861691397) (lf 12550774955) (lf 12550774955)) (node (lf 1728707) (lf 1144052852273938510) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 8191093036038052151308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473615) (lf 94566926106668) (lf 999900278654992440) (lf 3288473615)) (node (lf 33538930286643) (lf 8486511174787770613804) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911)) (node (lf 17114800375) (lf 9529950222) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 125353251864630) (lf 5972959257) (lf 5972959257)) (node (lf 1423171021246464044) (lf 8486529193584326639668) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108474179749) (lf 1044959918186889238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 126450683002885) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1008908577555464250) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 11812167728) (lf 892971) (lf 892971)) (node (lf 3309881) (lf 96767358402586) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 792721499374354464) (lf 155659)) (node (lf 8412526040113556504708) (lf 1135026961791287386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513037) (lf 8855446063959214129210) (lf 15906513037) (lf 15906513037)) (node (lf 2056363) (lf 15235317828) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 3391859) (lf 7674674288259443916838) (lf 1384601)) (node (lf 95119232770189) (lf 837764092583657516) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 8412724223781565628506) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 5534689832924518449166) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 1116987274648551468) (lf 122058542137436) (lf 1812111379)) (node (lf 31339772796967) (lf 98961281433652) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604047) (lf 1130485979371716622) (lf 8523604047) (lf 8523604047)) (node (lf 1121531563521933528) (lf 8559964871516177481748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698373275) (lf 102263641784378) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 1035930175722176566) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 1022425977802244128) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 6494001593950499291158) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3277145) (lf 7674728328156437577760) (lf 1597579)) (node (lf 3825541159) (lf 1080989263820882020) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 14496325720) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3391869) (lf 999890383050342438) (lf 13624270987)) (node (lf 1360147563424301070) (lf 8486340038001930223660) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 16711950553) (lf 8486529217773582450784) (lf 16711950553) (lf 16711950553)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 1243022086067363844) (lf 981883683873701940) (lf 8560262142076933308496) (lf 1243022086067363844)) (node (lf 12416622761) (lf 8855274923874838855732) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800609) (lf 1022399588717477908) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347548) (lf 855775198597922836) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214780943) (lf 1135009369739460666) (lf 2214780943) (lf 2214780943)) (node (lf 47834058006599) (lf 138546787303478) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 1022435873675477028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440941) (lf 101165136543766) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3440993) (lf 122056528871456) (lf 188423)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 16175079633) (lf 1117015860944044110) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 6493920523659648335884) (lf 17114734831) (lf 17114734831))) (node (node (lf 1417357) (lf 9060335621) (lf 11811913776) (lf 1417357)) (node (lf 3691421747) (lf 1026915279752052780) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 9298194966416557129828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007221) (lf 7231871352502177021966) (lf 2007221) (lf 2007221))) (node (node (lf 83573018345606) (lf 1144013270325116980) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276715) (lf 8265123228703135580212) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 1022405086409916438) (lf 843875) (lf 843875)) (node (lf 140203773386943) (lf 936830091722719252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319057) (lf 136348368306254) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 1144039658134208566) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 16845684774) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473717) (lf 8560289131788860375062) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598033) (lf 3260777) (lf 999889283538452516) (lf 598033)) (node (lf 837764100167843978) (lf 1144050653250650117) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564352197) (lf 1135026961187029078) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587504) (lf 7231871351402665394188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957261) (lf 981879285827190828) (lf 127555697705016) (lf 5435957261)) (node (lf 31339638464533) (lf 9371954890327439704108) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338139) (lf 1022399588180606988) (lf 6510338139) (lf 6510338139)) (node (lf 2039929) (lf 107761669537806) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 131948911968261) (lf 12416393367) (lf 12416393367)) (node (lf 17047216314) (lf 9371972909123995729972) (lf 17047216314) (lf 17047216314)) (node (lf 9003056068993060733092) (lf 1022405086678351898) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211529) (lf 84672461881366) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 136347495612421) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1116994970222968890) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 124807321944120) (lf 811083) (lf 811083)) (node (lf 3473723) (lf 999883785980313626) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 96767761055776) (lf 548883)) (node (lf 3691307043) (lf 1026943869403299936) (lf 3691307043) (lf 3691307043)) (node (lf 1062963874826322060) (lf 8486529196882861523002) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584194661) (lf 124807858061382) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 3539315) (lf 891803990382575654) (lf 1138699)) (node (lf 130303739076749) (lf 1008900880973873196) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 9371954915616207143002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1144008872278605868) (lf 108864805060676) (lf 12013707411)) (node (lf 11437512781245968597014) (lf 1026919677798301748) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139653010940122) (lf 1022408384407977998) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121530463204868280) (lf 6125039689778361270292) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805797005) (lf 1008908580172857402) (lf 10805797005) (lf 10805797005)) (node (lf 1459205866317692932) (lf 1144016568389681206) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500755045) (lf 1044959918857977888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522847) (lf 8191102048734865047574) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1117018059967332359) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 136347495612494) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 14898978910) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3506557) (lf 7674674293757002055728) (lf 1155085)) (node (lf 7583703085) (lf 9371783753541599313964) (lf 7583703085) (lf 7583703085)) (node (lf 136904298930377) (lf 9371972933313251541088) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566565) (lf 6125039686479826386958) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 1026919677798285319) (lf 13959397456) (lf 12147925139)) (node (lf 136901614280857) (lf 981883680853704756) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738600517664) (lf 1022408384810631188) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852565098911132447113276) (lf 6789194534027151147028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375563287) (lf 9060401230) (lf 6375563287) (lf 6375563287)) (node (lf 98531217785703672605851654) (lf 1117012562409111606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 16845668388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408175) (lf 104463671722006) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3391845) (lf 7305658340891777351716) (lf 1237127)) (node (lf 368683) (lf 1117024657909678192) (lf 368683) (lf 368683)) (node (lf 132506252353681) (lf 1144039658134208590) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 6051207673089068548108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79174434898054) (lf 139647037456389) (lf 936849882932019256) (lf 79174434898054)) (node (lf 3691405331) (lf 1144008871808516140) (lf 3691405331) (lf 3691405331)) (node (lf 1126021967331868826) (lf 9298276031209849946212) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121147479) (lf 7674638246268285353998) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 8926117942) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078618) (lf 9298140896832749518900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859779) (lf 1022413882503069718) (lf 1859779) (lf 1859779)) (node (lf 1148555359906676926) (lf 8560172037099036901396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813457) (lf 138547391594574) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 1117024657037197366) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 1130512369932877872) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3457387) (lf 114360215797796) (lf 1106053)) (node (lf 33538393350181) (lf 810742494550982700) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564237461) (lf 1117015860944044118) (lf 14564237461) (lf 14564237461)) (node (lf 1085497268139327664) (lf 828739301277106188) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731956877) (lf 1008900883591462956) (lf 13153894460) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 9298185928430976794668) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701903) (lf 1022408384273760268) (lf 69825498701903) (lf 69825498701903)) (node (lf 13872496543863466164312) (lf 118756785979406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 136347495350277) (lf 14563877013) (lf 14563877013)) (node (lf 12416589985) (lf 9371981916323250487348) (lf 12416589985) (lf 12416589985)) (node (lf 61029808136231) (lf 1022425977399590938) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326217) (lf 720658407778156566) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 138547391594582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 1008908577555529786) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125)) (node (lf 3244349) (lf 108861986488346) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 104464342548512) (lf 1335429)) (node (lf 92370185240710) (lf 1117015861950873696) (lf 92370185240710) (lf 92370185240710)) (node (lf 44535523139599) (lf 9150620990736868098106) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 16845946950) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033271307) (lf 3424633) (lf 882809991709884454) (lf 5033271307)) (node (lf 1062946280693907596) (lf 1116987273641377836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 8855473103149164445786) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 855766402102116366) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 114362497499206) (lf 14161207443)) (node (lf 66524279136309) (lf 1135006070465806388) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 1130512367651176462) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 7674566191972782178324) (lf 1007675) (lf 1007675))) (node (node (lf 87971266199692) (lf 1035930177802911802) (lf 87971266199692) (lf 87971266199692)) (node (lf 1614019) (lf 131948912164918) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 1022408385884373028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 7674638250666331865110) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3539291) (lf 8560226086891635212320) (lf 303109)) (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434513) (lf 1026940568519524430) (lf 62127843434513) (lf 62127843434513)) (node (lf 925807) (lf 16846225512) (lf 925807) (lf 925807))) (node (node (lf 1206988890464952324) (lf 3408255) (lf 936845484885508144) (lf 1206988890464952324)) (node (lf 11879686313) (lf 1026915279751987244) (lf 11879686313) (lf 11879686313)) (node (lf 52233044189211) (lf 9371981940512506298464) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712114405) (lf 720654011879129102) (lf 16712114405) (lf 16712114405))) (node (node (lf 1482901) (lf 1035926879402246196) (lf 1044953867785830488) (lf 1482901)) (node (lf 1531963) (lf 1135006070466002996) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 124807321649172) (lf 123710025179297) (lf 123710025179297)) (node (lf 139105000128748) (lf 7969786154746709934100) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1288081172622163982) (lf 125353251864654) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 1035937878814244998) (lf 1080987063388209206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 1022425978204897318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 891795195766030358) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204807) (lf 3539301) (lf 8191147092427720228900) (lf 204807)) (node (lf 352267) (lf 1135039056553410672) (lf 352267) (lf 352267)) (node (lf 5839151123) (lf 1117024657037197390) (lf 5839151123) (lf 5839151123)) (node (lf 111225344864161882050265136) (lf 84671790792716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9597698182) (lf 810742499986800684) (lf 108863999754296) (lf 9597698182)) (node (lf 12550824099) (lf 9150566939844758159404) (lf 12550824099) (lf 12550824099)) (node (lf 68725987057755) (lf 9372026979807314968678) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800631) (lf 8560117990604973473806) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 119852807667717) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 8855446060660679245876) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326211) (lf 1044916484390486036) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1144050653250650166) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 1130525564072607792) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178809) (lf 90170288537626) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3375473) (lf 127554355527716) (lf 1646727)) (node (lf 33538124849165) (lf 8043591158634331406380) (lf 33538124849165) (lf 33538124849165)) (node (lf 118761350267028) (lf 1080990361923141718) (lf 118761350267028) (lf 118761350267028)) (node (lf 958515) (lf 12751831052) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 1035922481221517356) (lf 753724) (lf 10805715085)) (node (lf 99517816152213) (lf 9298194935630231552044) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 1022431474018287628) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543862660726840) (lf 122055320911886) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 138546787041285) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 9298276004821570879540) (lf 12752126112) (lf 12752126112)) (node (lf 108203214782563297027211302) (lf 15234973722) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293453) (lf 7674566193072293806102) (lf 3293453) (lf 3293453))) (node (node (lf 125906229436579) (lf 1026940568519524357) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 1135009369000951866) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 124808529051708) (lf 1941675) (lf 1941675)) (node (lf 3547567) (lf 122056126218266) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 8560036935707285307424) (lf 90119)) (node (lf 6641602578041397330052) (lf 1117012563281772634) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713357) (lf 9298140900131284402234) (lf 13624713357) (lf 13624713357)) (node (lf 1859787) (lf 124807858864198) (lf 1859787) (lf 1859787))) (node (node (lf 1253521) (lf 3506545) (lf 96768163708966) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 9150395803058917769260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106587207) (lf 1135043453861691478) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 9395994636) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1116987273641295877) (lf 13960200272) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 9372062976718496792620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 1022398488803180558) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905641238713) (lf 6789077440436839301140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 139647037456438) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 981886979388424246) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 1022418281220735008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3490135) (lf 104464342810656) (lf 1597575)) (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 9372026955618059157562) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177901) (lf 16846028880) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624254603) (lf 3187075) (lf 8560226090190170095654) (lf 13624254603)) (node (lf 1360147563826987046) (lf 8043618180232095678508) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 12691900403601495359512) (lf 9298276025712291807322) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1859763) (lf 82472901722126) (lf 1859763) (lf 1859763))) (node (node (lf 1243006692703223812) (lf 981883680853491717) (lf 127556637229126) (lf 1243006692703223812)) (node (lf 94300641405253634983526424) (lf 8264979113515059462196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690018337) (lf 1044959917650018318) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072701) (lf 7674584206371291693076) (lf 2072701) (lf 2072701))) (node (node (lf 2214813719) (lf 1116994970222804997) (lf 2214813719) (lf 2214813719)) (node (lf 15369576645) (lf 126450683002934) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 124807321780260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 828744798835245078) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3318163) (lf 999887084515459104) (lf 1613957)) (node (lf 12416524453) (lf 1117019159478976517) (lf 12416524453) (lf 12416524453)) (node (lf 12396716473473078722576) (lf 1026943867054456910) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1040495) (lf 6789041407241773760524) (lf 1040495) (lf 1040495))) (node (node (lf 11611021453) (lf 98965106622469) (lf 108863462883376) (lf 11611021453)) (node (lf 16174686353) (lf 1144008871808450604) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825608357357961290) (lf 9372063005305799114848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549813) (lf 6493992582353198022670) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 1116991672695062580) (lf 15570108508) (lf 5838921751)) (node (lf 11585104750433446215706) (lf 1116991671688151092) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709957996704) (lf 15234924564) (lf 123709957996704) (lf 123709957996704)) (node (lf 1720444884832075870) (lf 7674674278363839266836) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1297089471455625232) (lf 131950321729614) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 1080989262411497526) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 1130525563401519142) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 118757322850326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335877) (lf 3506535) (lf 104464610983972) (lf 335877)) (node (lf 11611234443) (lf 1135043454465704056) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 1008926169741606998) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 90169349013516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 94563771711493) (lf 1044936275599786040) (lf 5435957263)) (node (lf 33538930286629) (lf 8855446056262632734764) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690034775) (lf 9372081028500401651824) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712130791) (lf 104463134851086) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 125353386082358) (lf 5973155865) (lf 5973155865)) (node (lf 1423205656064114740) (lf 8855464075059188760628) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9003074085041039229124) (lf 10067140630) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 855768601662275606) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 126452763508822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1026922976333381690) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 16845766704) (lf 909411) (lf 909411)) (node (lf 3359035) (lf 8560117997202043240474) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 855780696961450016) (lf 286731)) (node (lf 8412526040113757855876) (lf 1135026961925505114) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906414733) (lf 9150593969139103825978) (lf 15906414733) (lf 15906414733)) (node (lf 1663147) (lf 16845930564) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 3424627) (lf 8560118003799113007142) (lf 1646745)) (node (lf 97318390243469) (lf 94563234922540) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056437) (lf 6124985643284297842702) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1556572) (lf 1812127763)) (node (lf 31339772698647) (lf 98961818304564) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202833862875) (lf 1022401787338113038) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933496) (lf 82473304375316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073868947) (lf 981886982274367546) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1080966172666970166) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1022431475360464928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 6789149499130388987926) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3293529) (lf 8560172043696106668064) (lf 1335443)) (node (lf 7046766631) (lf 1080989263955099748) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 119852807929934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072813) (lf 15235481688) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 3416479) (lf 122056931524646) (lf 11476885643)) (node (lf 1450033) (lf 8855274919476792344620) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 8855464099248444571744) (lf 15101272217) (lf 15101272217)) (node (lf 8389599349) (lf 693632414114856974) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876947) (lf 1008905281503756340) (lf 118761215164496) (lf 10268876947)) (node (lf 12416622745) (lf 9150422829054728552500) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 1022401787740766228) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675347516) (lf 7231871355800711905300) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375612439) (lf 1144016568389681157) (lf 6375612439) (lf 6375612439)) (node (lf 47834057990211) (lf 1008926169741606966) (lf 47834057990211) (lf 47834057990211)) (node (lf 108807456308923179341512744) (lf 124805576359972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457325) (lf 104463671459862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3490145) (lf 127554087092256) (lf 319495)) (node (lf 15637881001) (lf 1135033558995271782) (lf 15637881001) (lf 15637881001)) (node (lf 15101206673) (lf 1135030259721961550) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 7674512144379207122956) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 9060401157) (lf 122057602613296) (lf 1171471)) (node (lf 3959857203) (lf 1080958476085805100) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 9371981942711529554020) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023543) (lf 91268994875406) (lf 2023543) (lf 2023543))) (node (node (lf 10201784454) (lf 102263507337270) (lf 10201784454) (lf 10201784454)) (node (lf 105015911276699) (lf 8412697181293080428596) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 1022407285433204758) (lf 811043) (lf 811043)) (node (lf 1148555360443678942) (lf 9932603412) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813457) (lf 136347495546887) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 1080990361923141686) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 1022418282294476848) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522869) (lf 122055857782806) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598041) (lf 3309929) (lf 11006345252) (lf 598041)) (node (lf 1417261) (lf 1144052852273938437) (lf 1417261) (lf 1417261)) (node (lf 14564352149) (lf 1144034160575987798) (lf 14564352149) (lf 14564352149)) (node (lf 8892402629997261095088) (lf 91268860657676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 1008900880973791237) (lf 118760007204924) (lf 3288604689)) (node (lf 33538661720085) (lf 8486529189186280128556) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001999) (lf 1022401787203895308) (lf 53332690001999) (lf 53332690001999)) (node (lf 66528440295481) (lf 8191246159524894654478) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14563877015) (lf 131950321729590) (lf 14563877015) (lf 14563877015)) (node (lf 12819308721) (lf 8855473082258443518004) (lf 12819308721) (lf 12819308721)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 6051252714582900473878) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 136347495612423) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214723) (lf 1135009369000886330) (lf 5302214723) (lf 5302214723)) (node (lf 811051) (lf 1022425979412856888) (lf 811051) (lf 811051)) (node (lf 3506491) (lf 10335256602) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 828750296393383968) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 1035951066443415557) (lf 6912532515) (lf 6912532515)) (node (lf 129756332376204) (lf 8855464078357723643962) (lf 129756332376204) (lf 129756332376204)) (node (lf 8389533805) (lf 1022439174492110918) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 3252619) (lf 972868784883204134) (lf 1006739467)) (node (lf 792728653582860428) (lf 1026915279751790636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 8486529214475047567450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 5903633721598635327502) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1144008872412823596) (lf 118760409858116) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1035926877187260468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139653010940122) (lf 1130494775464869902) (lf 139653010940122) (lf 139653010940122)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123))) (node (node (lf 10403094669) (lf 1026922978548154426) (lf 10403094669) (lf 10403094669)) (node (lf 11953940559313576148996) (lf 5772001334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498665) (lf 10738229280) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211553) (lf 91269531746326) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7969930276531855818784) (lf 1089541)) (node (lf 3825606697) (lf 1117018060974129252) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434569) (lf 138546787303502) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 15235530846) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 8191183127821809025072) (lf 9887652990688889487364)) (node (lf 7583703081) (lf 94563771990060) (lf 7583703081) (lf 7583703081)) (node (lf 136904298930329) (lf 8855473106447699329120) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566517) (lf 6493974567954688507918) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 1026919680147488820) (lf 122059750096976) (lf 12147957909)) (node (lf 16711622825) (lf 1008905279020580916) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 1022413882368851988) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105000128748) (lf 792714902304587796) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375563279) (lf 119855827861582) (lf 6375563279) (lf 6375563279)) (node (lf 98531217821732469624815622) (lf 1135026961187029046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659657) (lf 1022413883576811558) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440943) (lf 999903580947988502) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3424613) (lf 91270471270436) (lf 1368199)) (node (lf 3959791659) (lf 1117024657037197319) (lf 3959791659) (lf 3959791659)) (node (lf 1080987069898621072) (lf 1080990361923141710) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 6124994649384040972300) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174434898054) (lf 810742494416699397) (lf 12348522552) (lf 79174434898054)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331803290) (lf 9372081021903331885156) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121147447) (lf 8191147080333092323342) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 9060335670) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 9371927873127721943092) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859747) (lf 1130500273559961622) (lf 1859747) (lf 1859747)) (node (lf 9408965512754617893054) (lf 107762072190996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 138547525812302) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1135039055815114806) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 1022431476434206768) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473719) (lf 720660608948895770) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3506539) (lf 118758262374436) (lf 1187975)) (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443449493) (lf 1135030259721961558) (lf 16443449493) (lf 16443449493)) (node (lf 974965) (lf 101164465455116) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 1026915281966759980) (lf 13288128572) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 9371972904725949218860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338127) (lf 1022413881831981068) (lf 6510338127) (lf 6510338127)) (node (lf 13872496543863466164280) (lf 999877188910809102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 136348368306230) (lf 12416458905) (lf 12416458905)) (node (lf 104465954111648) (lf 9150666023434607001652) (lf 104465954111648) (lf 104465954111648)) (node (lf 65427854647335) (lf 1022431474957811738) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195149) (lf 855771900197208086) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063587) (lf 138547525812310) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107521035) (lf 1035930175722405946) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 15235219512) (lf 1941731) (lf 1941731)) (node (lf 3277117) (lf 114359544709146) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 999887084515196960) (lf 1597573)) (node (lf 1035920284480454790) (lf 1135030260326170720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784583) (lf 9298194943326812946490) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 1022435876628267088) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812062219) (lf 3449251) (lf 104464745463846) (lf 1812062219)) (node (lf 1062944631225090188) (lf 1135001672419295276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 9298194960918998990938) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 7305586271203111387150) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 98961281417221) (lf 118760544075846) (lf 12013756563)) (node (lf 66524279136297) (lf 1144013269854765108) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690051161) (lf 1022431474152505358) (lf 53332690051161) (lf 53332690051161)) (node (lf 2072827) (lf 8560009907512451268628) (lf 2072827) (lf 2072827))) (node (node (lf 10738679956) (lf 1035930175722176519) (lf 10738679956) (lf 10738679956)) (node (lf 15369543875) (lf 136347495546934) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 747687706351681572) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 792716003963699222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3195229) (lf 114359947362336) (lf 565253)) (node (lf 11879653543) (lf 1144039658134208517) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1080983764853276750) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731940491) (lf 3441023) (lf 999895880608219184) (lf 9731940491)) (node (lf 132503030833321) (lf 1035922479140945964) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 2040053) (lf 8191075022739054264334) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1080962875541815348) (lf 14496268376) (lf 1237015)) (node (lf 33539064487963) (lf 1144013269854961716) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025113761) (lf 1022425976996937748) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 792714904452071444) (lf 2089087) (lf 2089087))) (node (node (lf 1288081172622131214) (lf 125353386082382) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 126457260597382) (lf 1117015860944044086) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789404841) (lf 1130512369261789222) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 8560181045397803286550) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335879) (lf 3359079) (lf 96768029491236) (lf 335879)) (node (lf 3959775267) (lf 1144046255204073477) (lf 3959775267) (lf 3959775267)) (node (lf 6107586627) (lf 1135039055815114830) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510795824) (lf 87970325725196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 94566925910060) (lf 8560226100085774745656) (lf 1187857)) (node (lf 12550824083) (lf 9298140892434703007788) (lf 12550824083) (lf 12550824083)) (node (lf 191321466445914) (lf 9298276032309361573990) (lf 191321466445914) (lf 191321466445914)) (node (lf 7986798679) (lf 101164599672846) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 119855827861558) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 9150593965840568942644) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 1022431474689376278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3416479) (lf 9932865556) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 123154362794070) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1144052852273938486) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 1044959919931719728) (lf 909421) (lf 909421)) (node (lf 3211577) (lf 8191102050933888303130) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187973) (lf 3408241) (lf 6789194543922755797030) (lf 1187973)) (node (lf 59927477723173) (lf 8264952087519248678956) (lf 59927477723173) (lf 59927477723173)) (node (lf 134154915823764) (lf 1135033558256894038) (lf 134154915823764) (lf 134154915823764)) (node (lf 974947) (lf 8191246158425383026700) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 15570108476) (lf 11879456909)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087639) (lf 1022435872064864268) (lf 6376087639) (lf 6376087639)) (node (lf 136905775456473) (lf 127552879132686) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107127827) (lf 138547391594550) (lf 6107127827) (lf 6107127827)) (node (lf 104465954111648) (lf 9372062981116543303732) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777095) (lf 1022407286104293408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326221) (lf 720658409925640214) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 1035947767908483077) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 15234465852) (lf 1958115) (lf 1958115)) (node (lf 3178821) (lf 127553684439066) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 91270202834976) (lf 155655)) (node (lf 8412490009117514285188) (lf 1117012563415990362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513093) (lf 8412724206189379584058) (lf 15906513093) (lf 15906513093)) (node (lf 1859755) (lf 124808529952848) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 3539313) (lf 828753594928267302) (lf 1384593)) (node (lf 97318390292645) (lf 9297969755648862617644) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1144050653250650198) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 122055186694156) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1116987274514333740) (lf 118760007237720) (lf 1204243)) (node (lf 1098977826827436180) (lf 9372080991117006307372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054863) (lf 675618016075104270) (lf 6376054863) (lf 6376054863)) (node (lf 136905641107641) (lf 7674521155976508391444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627467) (lf 102263507501114) (lf 12550627467) (lf 12550627467)) (node (lf 5570601027) (lf 1008908577555300406) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 124805307662368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 738672806287671318) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3211609) (lf 999903581619077152) (lf 1204363)) (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 61028197523471) (lf 9298276008120105762874) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 124809066020952) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403045515) (lf 3219847) (lf 114360350015526) (lf 10403045515)) (node (lf 1360147563826987022) (lf 8264979109117012951084) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 12691900407449987383320) (lf 9372063002007264231514) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1728691) (lf 5903651735997144842254) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 981883683739484212) (lf 972891874896052304) (lf 10182836929063844724740)) (node (lf 11511308765289750265880) (lf 8412553066105004310580) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332689952801) (lf 15234875406) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727329235005) (lf 90169885884436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214813711) (lf 1116994971229945914) (lf 2214813711) (lf 2214813711)) (node (lf 1876165) (lf 131948912230454) (lf 1876165) (lf 1876165)) (node (lf 66527500738601) (lf 1022425978070679588) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 8191183113528157863958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3375457) (lf 10738171936) (lf 1105927)) (node (lf 15637749925) (lf 1117019160485757030) (lf 15637749925) (lf 15637749925)) (node (lf 15101206729) (lf 1035951066443415630) (lf 15101206729) (lf 15101206729)) (node (lf 909391) (lf 639588116927201292) (lf 909391) (lf 909391))) (node (node (lf 1187981) (lf 9060139013) (lf 114361021104176) (lf 1187981)) (node (lf 1080961228892078224) (lf 981879282807259180) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357961242) (lf 9372081019704308629600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007269) (lf 738668408241160206) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 1135006070465789957) (lf 127558247841886) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 1135006070466068532) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709555343520) (lf 16845537300) (lf 123709555343520) (lf 123709555343520)) (node (lf 14093884496544902529118) (lf 8560117993903508357140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319065) (lf 131950455947342) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 1117018059967332406) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1044959919260631078) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 999881586957320214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598021) (lf 3539303) (lf 936838887815741476) (lf 598021)) (node (lf 12550758563) (lf 1135043453861691399) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1080983764853276758) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 747674507984289804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 94567060389932) (lf 12348784696) (lf 2214731789)) (node (lf 33538930286613) (lf 9150593961442522431532) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690034767) (lf 9372081032898448162936) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114783975) (lf 999903580411117582) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 126450682740741) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656064114732) (lf 9150611980239078457396) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9003074085041039229092) (lf 15234940950) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 131948912230405) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1035930175722340410) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 101161714024504) (lf 909387) (lf 909387)) (node (lf 3391803) (lf 101165404979226) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3408207) (lf 792721501521838112) (lf 548875)) (node (lf 1368103) (lf 1144034161046044762) (lf 1368103) (lf 1368103)) (node (lf 129756332376260) (lf 9298167921729048674362) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224444023323630321834) (lf 1022431477910601798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 3473779) (lf 101166210285606) (lf 1646761)) (node (lf 130304007577765) (lf 94563771793452) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 9150593986731289870426) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 6493920524759159963662) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1135001673158066220) (lf 14899724382) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 981883680853508148) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 139653010940122) (lf 1022405085873045518) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121531563521802424) (lf 84672327663636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 981886983751221386) (lf 981886982408585274) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 1116994970222805046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1022435873407041568) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 747680005542428694) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3342681) (lf 107762877497376) (lf 1597587)) (node (lf 3288670245) (lf 1117018059967332357) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644899552838074382) (lf 123151745466446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 16846094424) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 3441021) (lf 127554489745446) (lf 13624369291)) (node (lf 3288703017) (lf 9150422824656682041388) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 9150612004428334268512) (lf 16711885001) (lf 16711885001)) (node (lf 8121131109) (lf 8191048001141289992206) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 1026919677798285317) (lf 999913472794525776) (lf 12147925139)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1022405086275698708) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050675216444) (lf 8560036929110215540756) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375612431) (lf 1144016568994218042) (lf 6375612431) (lf 6375612431)) (node (lf 56630687948871) (lf 1026940568519524406) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1044959919126413348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522861) (lf 999881586957058070) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3514795) (lf 747687702123823140) (lf 581639)) (node (lf 8560118009301034123428) (lf 1144040758115811430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948497) (lf 1144037459110920270) (lf 16174948497) (lf 16174948497)) (node (lf 139654084813030) (lf 81373255860236) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 139279) (lf 126452897726469) (lf 127555160834096) (lf 139279)) (node (lf 3959873587) (lf 1116987273641639980) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 9150666049822886068324) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523817079) (lf 792711603769704462) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134634630) (lf 102263641554998) (lf 10134634630) (lf 10134634630)) (node (lf 105015911211163) (lf 8855419039062914973748) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 1022408384944848918) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678910) (lf 12751896596) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1843361) (lf 136348502523982) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 1117019159478976566) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 124807321878576) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 127553416003606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598057) (lf 3359083) (lf 12752027684) (lf 598057)) (node (lf 33538393350187) (lf 1144052852743716988) (lf 33538393350187) (lf 33538393350187)) (node (lf 14161584277) (lf 1035951066443415638) (lf 14161584277) (lf 14161584277)) (node (lf 1085498367919390896) (lf 8191147079233580695564) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 1008900883457245228) (lf 122058542137404) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 8855464070661142249516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 1022405085738827788) (lf 69825498701911) (lf 69825498701911)) (node (lf 66528305946681) (lf 108861181181966) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805780629) (lf 131948911968263) (lf 10805780629) (lf 10805780629)) (node (lf 12819308705) (lf 9150620987438333214772) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 1022413882771505178) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 6493974572352735019030) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 136348502523990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 1144016568389845050) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022431476971077688) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 999903581216423962) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8560118000500578123808) (lf 1138821)) (node (lf 6912663591) (lf 1035951068658057312) (lf 6912663591) (lf 6912663591)) (node (lf 129755929673868) (lf 9371972912422530613306) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3375481) (lf 999890383050080294) (lf 1812045835)) (node (lf 1062946280693907620) (lf 1035922479140749356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215052822) (lf 8855464095949909688410) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023651) (lf 6493929531958414721038) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 98964972421172) (lf 122058944790596) (lf 10403111059)) (node (lf 1515577) (lf 1080962874132054068) (lf 1515577) (lf 1515577)) (node (lf 17047486687) (lf 1022418280012775438) (lf 17047486687) (lf 17047486687)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1026922978682372154) (lf 10805747853) (lf 10805747853)) (node (lf 1459221259681832964) (lf 123151745400886) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 66528037642343) (lf 15235022880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244321) (lf 6789194535126662774806) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106501) (lf 3473755) (lf 936836689597956128) (lf 106501)) (node (lf 7046832169) (lf 1135032458745249797) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192783) (lf 139646433149006) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 16846143582) (lf 8523751535) (lf 8523751535))) (node (node (lf 1206973497100812292) (lf 3359103) (lf 8560118009296671146032) (lf 1206973497100812292)) (node (lf 7583703057) (lf 981879282807193644) (lf 7583703057) (lf 7583703057)) (node (lf 1117015867454455960) (lf 9150621011627589025888) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564533) (lf 720654009731645454) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253525) (lf 1035926877187244037) (lf 127557308317776) (lf 1253525)) (node (lf 16711622809) (lf 1080962874132250676) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738332016672) (lf 1022418280415428628) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980590836) (lf 7305703368091958116372) (lf 16980590836) (lf 16980590836))) (node (node (lf 6375530511) (lf 123154362794062) (lf 6375530511) (lf 6375530511)) (node (lf 109964519030918) (lf 1144034160575987766) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108608659625) (lf 1022418281623388198) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457327) (lf 12751912982) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3457381) (lf 6789194542823244169252) (lf 1630343)) (node (lf 352291) (lf 1117024658043895920) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1117019159478976590) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 8191029985643268849676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79174434898054) (lf 810742499852582956) (lf 12752191544) (lf 79174434898054)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 1126020317460381850) (lf 9150666050922397696102) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800679) (lf 96766553096206) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 5771804677) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 8412724202890844700724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 1022418280549646358) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560226080294565445652) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 139646433083397) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1144046255204073526) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 1022435874480783408) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506487) (lf 8191075029336124031002) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253511) (lf 3539307) (lf 11006607396) (lf 1253511)) (node (lf 33538393350157) (lf 810742496161595436) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443285653) (lf 1144037459110920278) (lf 16443285653) (lf 16443285653)) (node (lf 958563) (lf 999876089398919180) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 1026915282100977708) (lf 13959299132) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 8855473077860397006892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8523620447) (lf 1022418279878557708) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466033208) (lf 9530212366) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 136347495350279) (lf 14563942553) (lf 14563942553)) (node (lf 12752191664) (lf 9298239976024551850036) (lf 12752191664) (lf 12752191664)) (node (lf 108203214782563847118798918) (lf 124804905271322) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 7231844335302459260950) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499043) (lf 139647037456470) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663171) (lf 1080966172667199546) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 16845832248) (lf 2056429) (lf 2056429)) (node (lf 3309885) (lf 118757591285786) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 10737909792) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144037459580928096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 9371981919621785370682) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 124808529150032) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 3473785) (lf 12752044070) (lf 9597722763)) (node (lf 1062946280693858444) (lf 1144008871808253996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348761) (lf 9150666044325327929434) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056403) (lf 675618015605342222) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 98964972617780) (lf 999907975236386886) (lf 14161240211)) (node (lf 66524279136281) (lf 837768491972378676) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690051153) (lf 1022435872199081998) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089211) (lf 87970862596116) (lf 2089211) (lf 2089211))) (node (node (lf 10738679948) (lf 1035930177937129530) (lf 10738679948) (lf 10738679948)) (node (lf 15369543875) (lf 138546787237942) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 1022413883442593828) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 8191147084731138834454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3244381) (lf 972865486616985632) (lf 1155205)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 12396644407632502259728) (lf 1117012562409111630) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 6051171644292049518604) (lf 7449927759) (lf 7449927759))) (node (node (lf 11610988683) (lf 3473791) (lf 11811651632) (lf 11610988683)) (node (lf 11879686289) (lf 1080958476085739564) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278171) (lf 9298240000213807661152) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114357) (lf 8560009904213916385294) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691192343) (lf 1116991671687872517) (lf 122060286967896) (lf 3691192343)) (node (lf 33539064422427) (lf 981883680853770292) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622460577) (lf 1022431474555158548) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902529118) (lf 8191147083631627206676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1288081172219478030) (lf 126450682937349) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 126457193447558) (lf 1135030259721961526) (lf 126457193447558) (lf 126457193447558)) (node (lf 136904835915977) (lf 1022431475763118118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260721) (lf 108861718052886) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598023) (lf 3408231) (lf 828752495416639524) (lf 598023)) (node (lf 3959775243) (lf 1144046255673950320) (lf 3959775243) (lf 3959775243)) (node (lf 6107586579) (lf 1144046255204073550) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074417) (lf 6125057699778824273932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140973581) (lf 94567060127788) (lf 114361557975096) (lf 1140973581)) (node (lf 837768498751226002) (lf 9371927868729675431980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1567320846489067610) (lf 9372081023002843512934) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 7986798647) (lf 104463134588942) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 123154362794038) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 9298167918430513791028) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3449251) (lf 122055723565076) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 125351037157381) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 102260353384506) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 11811971120) (lf 893027) (lf 893027)) (node (lf 3227961) (lf 91269800181786) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253509) (lf 3441009) (lf 7674638259462424887334) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 8412526040109193527340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098997070428668052) (lf 1117024657037197398) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974931) (lf 108861046964236) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1080958476085460997) (lf 13289111622) (lf 14026940557)) (node (lf 828761849185206420) (lf 9298239971626505338924) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451407) (lf 124803965747212) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905775456441) (lf 5903633724897170210836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127819) (lf 138547525812278) (lf 6107127819) (lf 6107127819)) (node (lf 12349472928) (lf 9372080995515052818484) (lf 12349472928) (lf 12349472928)) (node (lf 131407277777063) (lf 1022408385615937568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 125905692598437) (lf 1035947770123173978) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504331) (lf 8486484160886587736122) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 811068) (lf 2056431) (lf 2056431)) (node (lf 3195205) (lf 6789140497428692369440) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c15982a4a40f180c2f98296a40b180c2ff8350a2c7458c2f85203875e15ea900c8631106208a8ffc6db163147f63a391e9054947ee065829ca3f30b3c1a051f784b20b3c1a451f582da05228f9c69109a11cfe38b873ea3e3180c2f99186a3df20c48f6c8b9115147ae44187b6a3d31edc44188be8297036c06c8027010a052a8f3c761117e1d128f2c05504350c9e193807123c71f848f0c8790edd477e1c483b88aff01542bf821c8613010c11d81d904110bfe17f86930611477602a823d043504563c088a70f29044e08a81130d5101960348065012e02d28edc2d506a1476602081710121475e0ec8206a3ab1b2c18151cf80ae474281dc35f22d540b68e7902d079640ea8e9c6290c4617528e8c38b076d473e1e983cf205547362e983bd23970f5c1ec840ea3931c8c131860ea38301548e051c780aa08fc0484f19832a3c62000c00d000208c40f751c5899e183a8e1c3f90c1d470610f8031077546fe1ec8454a37b015c1ee8090a377413432a903ca3730db480951b78aa21c7c37386a8a36b064418351b3832e0c1a8d8c36f06e643023cec8a70f3946b611d91aca35f0dbc84f51ad80aa076410f51ab80aa08f411051a9888e02428d3c349037e1e3e3f388ad0f1d469638a87e50fda1d9c3b188a91072131c26486790bc21cca360c0d10375189e38e86270d821cd28d1c335066e02428d0c7170db61d1a8cfc3e701214676446889d0fd1466e45c87e4a3331c5c16786db069246343a051978eba22ea8a4d14909b145a62a486b70c3645a28cac2d5060d464e2a78564a32311848c5c721231545e609d819ca2ef1c5c32183ef0e7e19fc2625155865e0c0a664c3e10e150d2e0c08348867b0cf466b8cdb06961ae466c4a41828a06e235cc6b923050d2e27b8717069630648aa8767115245dc45d875d0fce290433d86ab0d6a1acc5b68cc922f245ac1a0817b04aa04ec0d080cb15ed45e609d835f15ee080c19783089483290c52091790e5e1cac1af835d0c22186457b8b6d1992032c19786bf0a9e080c14e8301061215b413082650226463e1ce8032a2f3290c52084db19360fe48c786bd06be0d7457b8b6d0c62032c197813b082e068c18483a1039645760e381fd0121455638b9154869713dc38b834b11521d9c8aac8b722a90d2e8bc8717069645728c4c2030a9e0e9c2b6515d8e2e45748c4817b232619d433c87431176062c3ae8c9b1066131a8aec72306ae18341318af722ba136c8c88c9aa3271c5c0bd91890e5617742f087451176062c3ae8c9b106613221a5c2d5069a0d2c5b686b522fa2bdc8c9872b0c22032c14d8371033d464e39184db19360fe48a7517d8d6a18748c951798e2e45e41318af70c8a18743a288b70ece22a48be82d516da1ad48c9c3610e5945f63918353231245728bcc7230e2e0d541a882d522aa2db445d86b50eba20cc8c4917922fa326a8c4c4db2311464623084d6a31f1cb430886190c3a332457b80cb074e0fe420b517f8e2e463a8b5c71722d61d9c454917f0fce1d7445d918f8e861d1433a85dd0e5945fe1a1867b22fd463645d9175915a1f9a8b5c7170fca22dc1a186810e85454e1668340867b454c66c833d0d5e332431386ab0e750cf619e8c1922a6336438e916b16da0b54362918d0bf60d5c8ba9188a31b454c66c873b8e3a1cea8b5ccdb09ee1b3c38b8743116e1d9c44b916b0dee0c6c5e651898316326a8b5c49d18f545a60f6855e867b336c27b86cf0e2e1d0c45d875d0fce454c66c871d067a45a40bd8345068609541668af716da18bc8b5516999b613dc36787170e8622ec3ae87e722a633648b48343059e2f328b4c71d0302326c8c69168867b336c27b86cf0e2e1d0c45d875d1116454c66c871d231205ec19e81811936463439d85f90c4e135c66484570a921a228c6c71d0d22462e1fc84d6a313336c27b86cf0e2e1d0c45d875d0fce454c66c918516da0b3412c8348a30f032c14d51858d8a460e38e9168a2a7336c36784f70e2e1ab48a984db19361c841fc846109ae05ec0c58c190e8622dc45d87670eba211c45487e722fe0d7c1ae8af716da18c406586cb0276105423e81a30862126c0e08536a2ff0d142f1872ca2a7336c36784f70e2e45fc4548767116e454a8c0c72306a145fe3568cdb0dd61c5c395872f0c22186430e8cc915ee153c8bf8c1906ba2db406586c904060a7c2b3856d05760f8c2ec517f8e4645d41318c9b07f2062c8a7517d8e46062c1aa517b8e2e20c441987670eba22a445d872b0bba1cfa8bcc7230e2e45dc45b876711521cac2f0861d09922bdc0bd826306a945de38b9154a2eb336c38b84f70d9e1d0c45d875d0fce20cc8ba916f18322f3445b87671152225c8b88cd90d5a1cac8bb86110c321a4c35282d519922db41d3831b0aca163c37a516f830209648b784c68e731c7439c51778e461ab48ae872b15ee178413184c902f60d5a8bac4db22e733648b8c71d22d945be3438348a2db18b48ab516b8d8a1cea8b4c62d0e75459e38b864504a61d048b2c5f11176458e4568870a2c31c640c08344a2bf22e445b515d8c3a1cac35586b50d5a2db466b915b865e04ec18151598e4617ec8abc6c30e7545565e686db22a71cfc3218c54a2a31d8c460514f89ae45363538356a297135c8a4c46708d200ca2e9c38b077d17462e8808f0ba5) (ReplayFast.packedGroup 6 0x28ec2278090a54f040c04846a1a55e1a54346870d0b9e17343504d47947228ec94946a19bee380c95386a106b60d741738af3256a351a953c5ff0e46265c4ca92a725720242350c6a10c1617fc34692b30606010495b8a3b01224a4c95cc66f02060dfa95bc35f00824ad447b80912526072c1bf52b58c160b041bf819705354ace49a8b6912620d7c048929314fe4ac6062829aa55f1a8434a87230d1a4ab42e18e03066e1c3c6fb817702e60c0c6a382e716d22c9c1bf835f058229fa956c6950d1a1c2c0bc870ca5570d8455452a9875e26f2953c997132a4a4a952d22d0f954a8e3b7812510f21e12950c4a723c301c48f0882aa5374a6c3b6529f87a2058c29784a7088a4a76414929b912a20623cfc8950f3d4a6607c8090a52f05e4048529589fe30d2949c2c505860242948c25506be0d12947c15702ca12523f7c3450fde132a241c22f03dd11ee23d86910905455e8ab84d70c1e11a42338265251b0984019528b871a0e2423c528985ba0b6c91b525f8e320b3c0c0834b098e1fbe3f787fb1075489638f86e70c9a1d3a8a5c71b24bd1d76370914a8bef4894596875d16fa17ec2fb85f306d20d461a8874ea50f22744105225a44a4a1a931c46109a1495e4278814a4a705e41249243820a0242915c7fb0fdd4896912922aa4771f54916c88310c5489638d861106be48b445c88a9244948b61af87e504aa2c648fcc71b23f11d0645b87e50e2e1d043408340a45718c45425203a33622a28ffc45909ca13128f3c71b030213ac264516d8a96480a8acc6d70c7a1cfa8abc6050d46135a8a5c14506292d9e1d7857690e321349154767873600ca3afc0f701a91cd631087348ebb452c92987458e461d148b68b7a8e8b1d748a5817b0c8a495c38b884d0e891d763ae86230c6247fc5ba475d8e461d748ab8b7a8ebb495c8a5915903061d7c0bd86450e2e1d1445b88bb0ece1d7442888a9106621c45b380cb150a094c30e87bb2486132a5b3d257128a250420a841907d648dc1c883a709960b6c5b386790d0648b430c81e70abd456632287172476479c409475fa2961d7c4a289410bf61834133826922b22dec9318b5d24b2060c019839b082e103c0ca853908f54a1e3168b7aa297452c39e85190ebd48ee2188b3907de0344215514f87c602428a5c94512820d5e391914b06ae453c16d82dd247549fe8f08070a2971c8c306826704d2452a49fc7970fbf22543ef475f8ebe18042f9893f24ae251459c927f01a2030477d8415089a0362941c2470bb149fe4a28b3901b649d60688efaa4d30dbc2a1475f8ebe495c887475fa4fe1d7c5be482d905a1f8e42287e28ebf49d45a8893f24ae49a458c88bd0db61d7c4109283039e150c24d8b45250b116424a5283828a2d12940c1cf0a8549fe92b87230e9a2d144a286e716de2c640a282171f9a42b40a7802d044549f6311866886a31a6c1a8527b8c6e1cfa93cc8730be147ce325874c8e6f47cc39b5275831649d293bc1451f9949d6391927507fe135293ac941128a48e4391927506ad49a61b4926916f949d6391860d04ce452291cc7230d4e0b6c16e923909b10d66391818b09aa134c30686a706b1453639184d509a618348a648ab8eba22aa939c76711521cb2938c3a7081d49be1d08478a3ff2a148ff8b38a49b493441051878c62461a936c49b08f949ae1319186906322e4418522b8e32132426385e7245549a692b8b1924cf19148d052618e2e1d1292ec6430e8924fe49f872322d924fe5ae872316f624fc931925c927f495c887926124ce2dec5ae9257127e443a932c64b0ea524fe38a9257128624fc1b48b7d1632497c82588b706e20dbc3b390cd21d2211c9325267a4ae07044a2819d1ff204dc09881a502923f1a92ec4db24ba13545a8525f8db61d0a426c715116e22ec3b3875d115220cc92f47638ec62132932c2350a6a14cc07883d102ca478e03891e30651498e26d9252a4c305ec5bd871524ae0da45be86450e8a22dc45d87670eba22a4419818b16a2497e26484c70bc219e4395525d89b60fe45a8525b822e053a1aac72306a9496623184650065495e5a28507167149562808b38a4a7062c5a852518c8a493e38b86db0e81493644e88bca4971c5c36b863d0e8149262a5857aa48f090411d8566a48b15442aa821ca2cb459439f52438d0617c2437c76710de17c2920c5f1115222e443748398ec620e2916c72306ae05ec26586790d0647ec542922d0c3a1cb2916c729245948fe3918356a4671c8c919517789fe1c5c8cb872b11521d9c41888b722ed465e27f83ef0c861c5c33a86790e7e465c262523d915a20ca91dc3ff24730ff4019523787f60fdc0195197a32e20ca91ac63123f548ce0c18356a463218445e51ff87de142c30b86370e2e47fc3148b670a9222ec917c75d10e248b612985f0a45719fc39f52298aa6155401952258c5a18a45bd922516cd489e36c85050e7d47fe8ff873ea44b1acc39652238cb2488645588ad10f9487e8af887aa43b185c904865924371ec445c887aa43318c48e452178c6e485638b8740a427153c31591c8a42347b445b47e78a9617c4438875d0f66217c45d82ab0af610943a347bb87de2ce23b0c54b0fce1fac3ae87610f66217c43982ab0af6108c2f847658eca1eea907c579241b1ed4430c89d10c1482e12c82a4a413)) (q (ReplayFast.packedGroup 6 0x4b6c527498391f6254e10b90908fa7010c01f829912c6245c46e87b783da010c837472d80e6020400d807f04364b1c021803f05321c54022860900fa006400b836901a605244c189530db61cb43db83611272191412982170fa63e147618e5f036e09dc8fe47d384a61914139827b23fa39540db8e408f6f005c03e807301a6010402188d711f6085c82a82e505da3ca47468f0106de06ac789472d808a1824040801b00e6010c01f829904364b1c1b489830e2a1cb449888f5144a094c165821722fa191436d88b1115e22a4441889d11721edc3e988b705564b7418a472d808a1824040801b00e601fc021803f0532086c963836913061b6c00c81490e2a18643598e1b13ca24e43228217209e39ac44188b10e5939ae1298549007e01143db8863054a15e413a85591cd5279602181ed209e085c4f281451f0d386e35986190db64b1c38a804311ae23ec3228217209e1cb41658549116222bc441889d10c61f4c2bd8579061e0ea42c7855905d6386a970c6b30c324b7e38a872c92a7010c01f829900e6005c03e80d312c6245c46e836103da254c0688ec6a5bb06dc3a3498380e6020400d821b0086252c51f89831226293c1b092db83da085c82752c78aa24b1a14cc2c104c60a6296cc6e31c5d4b5e3708145113a1f4c18852d58a9221443d4855d04fe163c156866aa0bf417c7c3830d209d1f2e177827f0f964b4e44187aca5a341b47a682eb21a94b3e255847aa59b00fc022844b08314b2e18b82fea593010402186bf23291cbe38a872ea2a709648a952c78b721b944fb52c5855a0a92961c5b923db192433547418e5a47b43a048139106204a960c4fb0e7d49ce93987e4a57f183420b4e6785be1aa26cec71b04b20d02445c2c1053d087601f80431ccd035e02080432329007600e85b9008201cc00d80430102087406b92bb003a16e452586410b1e01143048a390a92010402186b712fa1b7c10b82cb1b3a15e442f88ad11161a2422b86bd09014af610b90548f57215444e87aa81af010402180d725772524951c32f05fd035e0228609147207b406b890ca537180c337520fa3d61faa446c89d08ae22328ced19d0d11414e32086df042e483c15447b191721ec27a9c1ed1b45007600e80431b62007402286091472382c2ac8e389ea3089c6e34d159a2a01c200ec6bd00393cb60388d150175399e131829c9c5f192c3a74e1b808201147968f510ae23d4a636c44b0cd127de3248586803b17fc00e8a6f0dc6192c386866b06da1d3a00ec01d13a527ce2308480803b007428289f2803b007406bc2c113ed00760228609147201cc00d8081121a007452586e50c92086c2c3401d8c36005c039807d01ae006c040856f043a25f4041801d00e615bc1dc86d704a6190c38b803f0086085c63691fd04e609d47334c6d8dae190c38b82171d86414c21187e68c13153c30449f7807e010c14f46098d76170c2b245ff8bfe00fc0228609082d215e4418856930b22543b68070926b110c350d29b00e11a5642a889d115d182e0b580908bff182c35089f7130a17fc33789350e421c7c34a868d058a4a4c8d1870f096a31b23c5c8a50f15379625a8090930b16e42c7854900a2015c4c287091bca386c7174e37915a222c3444e1b9c4a386c20f8d289c5f015c4d98e2f0916386a6f2c0531ad1261602987210e3e1a54346870f130a35a46f2830d1bed379602a8dca930b126c4c2895d12d2255431e84ff12b211641d78e0c9bb7136c8bb4dd39ad20c346e549f78d4224d422789f69b8b267c1ae893a93ef1a5434689f70e1e199c6f291a29b7b4a8c0384d55904e354645387809a470d745534d1b95120d745594d158eea1daa685c797038927de22786670b9e38dc25a8539256646f402980511a2a27dc6aa82a31a1527de0288d511a3627dc6914d519a2a35444fb82a31bb527de24789f69aa30a8c6e949f78e421c7c4d989f709fe276a68ac05500a2014c68a8d511b7a371424784251365379602880551bc938de390871f18db143c71b871f18da4ae695c84e509ce13a461b52b9a572313c27c8c76a57313ec27f8c2e98db1c8438f8c6d19264ade61c850518c931b6390871f185a310e63684ed188530b627784f318594ad664884fb18e937966e58d2905463792959c4b508a7114c04852af859a0b3c58d52ad862222f4955c89d0fa54a5635b9201913a223644686888f8f22b43e34829912a20a26d9cdb31952318c27c8c889c7748b43f54e0d8dba124c90085768eeb229c3ba4db39b6613ec94a4db398d614146204a3b82ee040404846a18c1624d434e86950bfe1a3433586690e1a4ab412481050d4236cc04891c700ae161c51d8a4c8d431a846d9c043008a38ec6d985591c19351e1af835d11ad1a86082868d0d2a1c3412492ad0d3a17fc3918091238e008c02b8587065e0b041b686a11476267c49d88fd03da0d748324a3b9c76372c2b88e1a8c1724d434e86950bfe1a34957860b0b8619ac33485650e1a159c1248105008a024401186a184920cbc16082048c1724d42ff86a10c1609242e7866a926b1a542ff868d0b9a19a41f2870a8c171a84957860b1a8e1c8c70182c51269182e35092af0c1617fc391866f1476380c49a80ff05360cbc95992ab164d4ace1ae92b2926b0cbc49a91a3132a0d744984935932e0d7449a4a3b9472) (q (ReplayFast.packedGroup 6 0x142451288b7117a230445c889d109e211c4108791092e124c22b8459176212ac069837f0e42070407a81bb1dde05ec8e884d681a72eec5d3814112de25ac069837f038214dc1e980f1064d166637183818d7a1c32150cbcd042a15c4116820f0b1e19042a58bd50e2a2e9c4b6896f12d605345e984430eda164c2ce8087049e0a8c1508bc503ce08040ff8b1715320d8430e82b10b32034c8be8157028622c44548071110622e43b487ad10e61f9445b88a5050a17c48a9924b0eae026c5c68bd7002a0da41c083bb21fd16667528d671ad24a8a069cedd21b6034c01583ba8887176463e859904420534048844312ee1e04867497799ae2f4c7808c7e8f03053411085d921221db65e68593178a153c842857112ee4312221c14d0442110c66b8bd31faa31fa221c781046e03740a682210bb22f3c4b5896f179a2e9c2c9859d178a153c3b78f95214e423c0a086f100e242a43b684b7112a1b1c28d88190aca110c1cf83af0776428a3b7cbcd0b3a2e9c11b80dd0ae20a8c66c8ec30ede05840a08f828edf25bc4b580710eda1dbc44a88790f7a1f847124ec381ea0ef47774e258e2a0ae4190837d22fa0d8445488b90fca22dc8a9924b171a0da45eb4cd9877a436a5e7c781029a08845e78217054631ec0a290c91d492f3e84786f11f1642a24bbc6c707760e242b24935a41e0aaa3c0c2210bb24544857459b875e0f1449a459984421e04712808502a233645e7897312ee3c4c86785990b36088484290c70ae243141dd802b005e034c0a78ed701ca3b0a789cf2b056e0ad41518f130caa166419390de9e2744dc8758efd064e034c1e2802b0776449266cc08519b2496c0b4814f004e034c78990131fc6069c76b4f139e5646ec828865505463bc2712c7810442053404880dd19b22f3c4b989771c4a433c2cc859b1d8742e47618fa29c4b053466c897712e62f3c06e82b51c4a19542cc90df1f863b0e0ab83269c4b05344bb897301ba44dc8758fcf02ae0c9c21a8b9c99b333648278fa099b33cac82790eb061a3f3a3c0c2210f02021466c8ec302ee05b48098fa30356069476b8f131fc533660428f851e5638947c3925b02d233640a74e258caa389471182a31de24a8e0699273815202ac3074f87810a3f3c7c38177209a0a8c0d28efd1e263ff27c3c08505660a8c77e8f8701a62a3c054809f05351e061108f85029a024406e92731d8642148678de121723e8c02685ab0b52165c2d0815712ce2e945e1807102861b1c3b58565114e11cc3c081251e8149ce79591510caa0a8c8648ef0a2a30a8c77e90c981ea0dfa7c2cf85209e05340b68ec30caa437c378912ca09f413c848d08521720c347d1504f9e56195486f830d1f853e1685790eb061a3f3c92d814d02d2053c0428cd9a122413263ec2210bb23e140428c7d19b22f54827821724b605a40a7802701a6426e7ef9007034e3b3263ecc7d17b2337410b90851e5742bc32a90a69e27029c0694c7d98fa426c5e8859717563e1c0bb837e98fb3c4c63e81451e56426e0b4837e9e570dfc0e881771e55424601380d320a33bf40d38ffc9f0b08842ec814d01223e148274fa1a10642dc1868fa0a09f33645ea8fd519013e160a68f85190a2f6466e8fd5842e05147ca4f85829a3e145e88bab0b2e3e1c7c5c4b703a60dfa7c3cfcf2282122c1de91249f0b3c4c63e814506fe074c25b8f2b99723ca624e8fc49e27165c10b90ae9e03051410b8f8a9d87433c86486f121713aee80f90f70a5e43e2746c6070c0a02c491448158c7a15e23a3c7170c8610ac3a39151102939ae34786970e1539a638c871b1809397e322850b01a246848f482aa9c83142c2848c349c371aec2e1870a9bcb186c0f6827e99931c6438b8ca8944b190436b874693cb1af4258870e93773ba4151909e89e726ec27984ef186926ee626850518e9260e35d8cc90ac924e695a871389e613a462047118e221a2c38949318a8e23ee2598de4919305b40b5870e8f6f1af423086a88f5301e401182088e5b3f547be81b11d7517fe35e84af0e150a6638a92728437457c428401d8082010c951801c80e7152c32086df1191007600e85ff05321edc38a80450c1201cc00d80810f52086c963872d1262246c49c861904b20b3c1a082170dbe19043b0891e8e5b01cc040801b0bfe007414c87b70f52086c9638715008a1824396861d11f62654512825322a6085c36f86410ec226ea47dc5ff003a0a643db87a90e5a07b400d861d0d6a01cc040821b0e2a00fc022825311f6454c3f288b925aa258e300841691f707b49638043257a266a464c2170af11ede01f80431116351c48d836111c11ea614c87b70f52245a3e9c6450e831c543a047a98c3a1c540228609006a1bac35a894d12c6232412c82cd22a615240f687e5117221443d487c50aba157c13f82ef05ea08dc1e782b102ba0c9a3dbc03f00861cb444588d68e5b0a6401f804311161ad438a80450c12238447a91530c3249ca14cd2c900e6020400d821b258e010c01f8299008a182439692d90fa61edc47d83611272085c828827b1cd123ee020804311ae23ec10b905105da3caa3dbc0730102006c10d803f008601144c189e50db61edc49889390c8a094c2a4821721364144734855904ea15e4527d20d05491ede03980810036086c3db895314492796021894b147e) (ReplayFast.packedGroup 6 0x450a8efc2cd0691476e0c58b8ca3af0c0458b51d18b1e164c5e2904f8c52413a8e6c507174d46e627a8b9aa34f47bc39540d381a62f345cd80d122fa2e9c1de8564a2fb03e406c5157834e14d28a9c7630a6145465cd80d11df6036406d80f5004e029c82581491ff606947e651498ae23bba864c2430419424612585d4a1170fbc2625089857e0aec04850718a162e6a829c1170291414690c8a98a09f1b1c7eac3a723251f063b587c105711eb61d386c70ad9034e0698bcd12e21eb41de8b9b0b3e034407b8eee8f5b1eb45d34fa1893a1bca7c6c25906913e2e36e85770de6122c7e74f8784961762408c8111f0b4a1c2494f2d81ee036278cd0a90ae24472789d0e90de244fa0a1d16310bd034e4b8917101a505060a0814307761d6a3f3c6470fcd1d8632387609e0300dc7964ed18e42455a3f7c71b0fdd383638b91fc96cf1c6c8d3444384aa110a4c1c051254522e62a58e0c915b114495948a785664872452c721229122762a789829137152c829489581de4a7a449c6dd16cd1cde390873686a31c7c1a8489180ae47321a5c71b069520562a588148f6f1c843db488f8e36454a445c6251115222638d929091071c648ff44838076120a43cc63b2411052e029814a90d7064c78c486986de46e21a2c71b0689156e2a4855a8aef152c2bb41f1807607c20f9c03b03e507be01d81ee872700f41c94395807a0e5205cc037017102d601b80b4816f00dc05b40bb806e02ea0a3c04b028d049e01c81268433013410c412b807204aa1cbc03d072d04a601c8128824b00e409243b3809e0eca1dac04f07690ec602783b08e871c5c3a145798a9615e2429c8ad10a51dce45c877290bb22e442e47cf91721f3a401c87910051e8643c87a08ef321e43bc484f90f221aa3dfc8790f7d206e43c881a901721e44054759912a1d62404c89510d1200644a88008f1b22543c64783912a1e0a3fdc89510111f663fd87d88f9b1fec3e647af8ff61eba3c9c7fb0f25209642788248f23213c3c84881910649e2436c8831101215644e889a8f9322743e44805913a21523fcc7f9100920be3fc882e903b1fe440e480d8ff22032422c84510d91fde42287f68f8321143e047a7908a1e9a3d1c8450f4520f6453883c8fff229c3ff47f1914e1fc21ddc8a507751e9645287a48d13224c344487791221a2243ac88f0d111dce44486888be321dc2f8477190ea17c2038c77300e11dae3b880708ed31dac038475b8ed201c200ac75b00291d663ac80149d87079c2af4e7f8a0606041a186870e2e0d142f786810bd21cfc45d8833915a20cc2654e698e2e49721a0c71b06810d2638d834886871c6c1a143478e360d1a395c7150e551cce38a87328e631c5439844c98e321322265c7190995131638c84c4898f1c64263455d8a9215722afc5490abd38be02991f49c4b1c7c96c4cd98e3e38ba3afc0510ebd27de2a889f6999318c49354c7d8c464b3239ac71f24c91c7638e8734979f1c7c8f9457f847a15fa512c23b23c925de2a7924692df015c8ef48b780a6496a439c643244d218e39191da904308ec8eb421f80aa087a111c05504450efe02b83be8773015c1dc43b780ae0eda1dec0570779174e02b85d28ea31c7c3a8474f8e3e1d3a3a9c71f0ea51d3638f874c8eab1c7c3aa422180aa0882103c043040d135639084d489a71c8426944d98e421362268c72109a1135e39084d68fcb1c8493141e58aaa07921c7c553071d036e02880da8b1b15442c6414f80a6053a0a6c0530299036602880d881ab014406a414980a605222b3c54f0acd15ae2a7856a8b1715442c545898aa216222c3c5510b0d16162a88584840b010c102420d80860832104c0430411082e021820a86a71c8c1a947a98e2a45f22b4c54f0ad115b62a7856c8f031c54734476f8e2a33223abc0430f51182630f86088377015492240d3829a2f545e68ba70376034c3ab858f0b322f4c1de8b9b0b3e0ebc04390c504421dbc8514757974e2f343ab83bd1736167c06883af010e431477785d501e618ac2b08e7f153209d4838457b86d22e32221c35f030246948b040d3979a2e9c38a8bd708861e042bd80d317a6164c3148bc481a72f342b880d28af722fc44188630dba19042a5857b0f5b0ebc5cd47818e2a2f342a58bd70dba190422188bf1106218c3c0476d84ee09cc73241bb8376193c5d38bcd077a2e6c28383af22461d2c87f41bb979a06ec3b68ba717ae152c36e924b117e220c43186410f032d9c5cd476d8e3e2e9c5e683bd173603441d78eef1c3249cc06d4757974e2f341de8b9b075e4492221c50914490a8624e8ef2837706ec1508757210a088404384428eaf1bac5d3896f12d6053411b859f010e037411090a7211e3e541e98141064d167e5d38bcd077a2e6c06c859b81a215961d78eee88872e9c5e683bd1736036406883af1da10eee3ab8014854306ec2c78ba7179a25b44b7896b029a2f4c22185930b3e2f142a783bb05421b1c3b643bb979a164c5e2854f0aca1bc41dd90a88acb153c84783bb8d8e491a150c54f096e1b1c28d8565248e0a841cf90a71f2a055c1dd80f10b36428a3b6d2470ed90a862a786c70aca491c1cf908b1f1a0eec07881410b3642220ddcbcd17aa15c415080d381a60ef486240d38b1e1c4424d86eb179a15c41168ba70dba1c54151859917ae)))) (q (q (ReplayFast.packedGroup 6 0x11fa9a1c58f0b0d4d061678181069217bc8f351898d8e462299fc8550ded4cf60688647054d4cee3f98783024d4ce60a788b702320d4a99bc77311514cd6167875ca667085c84f533185962caa942c1452509455635f9154a65f183414d532d828a1b84942532b87de0344323842aa6530b3c1a15327a34a0d0a992c16d02994c8e11f8220a643132498fc3ef18b54c762f985fb06a14c6e3458693240a1d3a98cc6cb027611f298bd1ef09914c561cd8478a627099c8c053118276068a987c2d506054c360b48148a61735443b4530984064c1e315856ca60b0fe48ed53038316462a97dc8550fd14bb618b86f6a49712040bb83e1096d47fe1319180a3eb0b5435451b98d421102838c8bb11561caa5ebc6190d661caa5ddc0a901b52e6e1318862962f099c2bdc26924b112ce09d847a81a7034c2bd924d17ae41c425986910af647fc069857b249a2f5c25986bd162d12ce069857b249a2f5c83884b325f62ec2259c0d30af649345eb84b3162f2f4c3678b9b162e034c2bd924d17ae190c39f88bf117a204c94381cf07de412c2a18545093610c45d3842b03564a122c5c6e50b1512ce0698b170af61b94259897112da12ac38792730a852c5e922857b01a649345eb8bbb25da47d45d891b9162e2e6a8fad1f524954bb697692fb8af64bde1fc87e4a5db15ec5d88bbb230647d45ea526f8b663f52926c6e70c9a1d328edc631019610528ebd17b098a17842f3872b24221cfa828c32f0e1925de9268494908f212442388ab22be16de39585dd0e7d162e2d9858a8af72e6c2bd85b717ae25dc92284e3162f1aac32186bd0d8e1b2c5e98bc5162e1b3c30c873f117622ac96f835d23b646424bbd2ed25f62f4c356857b173616dc5eb86430d9e138c39f88bf23d622f442a88bb11564bdc4128bc50c32215c5d3846125be25dc23c83910abe464445b90510d3649bc1cd83b723ae1bdc5cd926301a23a942458eeea3af079c18b82e523ad25de4b8896d093614ec25484ad0dee0c5c1bf82ad211225da828c57b01a64bec5e98b9b25ee20948c884610d5a2f1430c87210aa21aa48289301a4c6034477449779532034412982a6904b0fe431483a7248e14e4207458b8b0a162c2f98977104a479297fc49b0de54bee9768b9b0b6e2f5c2bd92f7174e21cc45f885701a64bec2c785b3178a1864359855b072212ac97ec46108f14bee97b80d30dca4be6255870aa5ef16dc28b52f5a4224b7a979c1dd04094bae0c58356904b07642b345b78b6e2094925c6c317a920962bd85b70d561b1c3659191178a2c5c0bd861903162e34166835d104916de2bd80d30b6e492c97652e987120eda925c50d17a648943568461236e414492592e388c2491c7ea83a707d212dc0b984808b6f15ec06992250dce15442db8bc523062f5430c86b30f6e4146164846112e225b48c8817b069a04745c6882506ba2c5c0c4876782760b5c3b38480904b4b7c90183428b6f1b9c2d992e925e21c2a2bdc0d30a22146497185b701a6138c5d88b9b07de2e9c28c864d0d7a2f4c8b88bd508b248943638bc50a921b2c58b86d30d561c642a892ef239e15ec41a8839240222cc16687a920a22e322dbc0d30a3219343738bb1174e1164288871909c64bac5e986d323062f5435685b7178a152441292e3a5e24b8a43bc60d0821209697783a9076e0e3494591b709360b24249882510ed16de3148fd5074e16d42db856d25e611e423183b70b1a07648f252f392e225b429c84ad0832031c04852f18c9a1b9c1ed83e90b094bbe32686e70b1a161412085daa5d714645d8851109c64bac976d18317a94bae06986e709561c2c2e0858f0e1e12cc9748bc5244a2e9c22c8b9b07de4bac2bdc4cb030215ea975c6b30c3225c441b88570ab60e4423d91d9089a07342a344b3896616fc38552e98c9a1b9c2d9870d0b0a161c11f83b700624792973c1a51f6d4b660a4802701b5474612091e4a39b22cc395515183c24792069cb9b239a034a7c5d23d0989034e0699150979b0e4c3fc807081a74914069808d25b22e9c0a692e717362f4c2718bcd0c7e12a48e88bb10a1a11845eb9159117e22f491688551f161b1c1d28478a3a30ebc31f86dd0a9647449328892a5cf4b6406992e589664b8e22392d4a5b34b645e98bbb174e12743568bcd0da2152c5cd863f23a2224c37992dd90ba225a937c46124dd4b6e821903309163e0a96cc0d30a2e144437186bd095e11842ff83e308f122762e4889ca5ab073c2a352cd8c520e8c8c952c99c6e22ea963c31706014af635e84af0e1d4ace0878148a54722ac44c529f81a23bb2948c11724f305ac0a4515197364544068808501b23bea939c1d3234549c612685d4a4d7098c91f524b8c322f12069c0d324d6492c12685d8a4d72e9c0698bcd17360ef41d78b9b12e225b419b91a3029a03447df8eef01ea498c81981a51fe549961f7845910be219491e9257104a132c21781b10931498e05380da9fab18a47ea525da09a410c37890189e273c4c8a3525b9f6e122c884524b974e2f4c5e68b9b077a0ebc8e89124a48f11842cfc3a708f1034e069808512e2167a3c5c1470f161d6a922d17117a93e2e5e98bcd178a174435785931f15489e31492708ebf029c3af521d814e035290cc6e30e9948262558710a3ff2ec48fec3f909a147d68dc91f389b6) (ReplayFast.packedGroup 6 0x24cc08d8e2e9267013c777804d1d9a209c2c08efd0b06016c6948d270d261af4363941d06123b747648a331de611c423a8eeb12663a4a413c04d1d9a013c7778827043e00b48e0814894671b1c35e8a330de23bac4a1847705d63a4a413c04f1dde023c04583b9005e052202dc04d1d9a013c777805b294e05ac0b691c11dba3bcc2c086f11df9016e170800700b6529c09c94a11d26209c6a88126a94f52a4365804d1d9a013c7778d291a4e529aa50c05b00be05a40b68ec11de6528425354a98276013c77783db07ae0234365847f08ca0522519c6f10ab228ca499c2eb0ab224caa53c149005e046c2c183b8a94b046c0a751c1811a022c8e054a3847e087aa50c04d1d9a013c777852f1de20f641db802f0062052404591e4a93f0764102531385b64c4aa4ec58d23a21612a4dc56d048e464aa4cc629073a15b2a4bc63105395136357944ca92b1b8ca3f506b820604141bd4e779cee41ac13a90bca92703f40828412a92303d490e548f8cca1984307548d87f2135226cc6a709b12296306826704d22292a45c45909954cfe99f88bc8e6b0da439a5489a34602442e78710a90f0b04335543da87a225aa42c6d908b219caa41d2f50e7d475e22c94828ce7136c8eb46718ce617cc3384c6d8c4631b2449c54b1125520e26d94818e5647bc845547f86d21d3aa3ec6d309b61274951c72b25461bca3b9c2cb0dc21dcaa3dc43707de18e430a84db0e5622c445488b3102620c43b1842b22ae1322a3cc16b029948e642e88a889b313641ff9238a5831b64960547791564b7a685c9851a1551d6315829aa8e71684379547185ca1572a37c3af1f7d51b645e88550de551ae91588c324294b7637992dd0aed51a616c8113060d519e37a946590aa21faa31c5b10c9219a2a30c88110e9517e9db92148e9b14343a6545d875e21cc28288bf102610a2a2dc4db211620e44598730a8b30ebc45c545784aa0d02a2ac3a70c11514e2c7904ea86718dc36785a1286648522bdc6a7284e15ec91f51898c624622a28c39b071d4b1e45f88bd10ae21542ae86f503ce4b1aa1fc69b060121f6a1f88be90a7214c43e53c3a78622f27eac3a71faa11eca27c3e9096d51362d0855aa89704ec2405449a2be4852a23c2d9025e0c0aa22c629081e105c8c980ff0b961724048544388c24c62a20c13b05fd50fe4368658a87b457c39f543b8d6a0d7496f5439a43e1cfa761c3911d8550de0c59190a86b0e9c24053518c564d42a19d21f0cad0cf619e8cb4a86301cc10b88670fb20c528a8c5c122a2163237ec7030dfa1aa2a17c2eb03dd50b60b587070e0250ae0a4811b8236046435454298212049a20cc5d526be176a208c4190bf21042a13c2db04ce48faa12c12728470c84a10c7e30f0d507e1e18383024a50041c9541d82d608fc19c541b81ce00dc02581091b7950662fd860d0829505e1c18392a82b19343aa5413872650463fc877ca81f1764a06c08b096d502e04284b69e333c648a0540981fe1152a03c3dd07795016345869908f9500e2f98601082950063fc8788a7ff05dc25b53fd8caa451a9fdc08f010e11529fcc7090bb1488e30a9222a7ef0f244c253f58bf2183414b440b8806102c30753f3846200ec025815724fd4fc612683e90e12176a9f7c4b70d7a1b94354447188d611c435453ed84da08129f5c11d0d514fa60848124a7cf1bf42ed844b096d4f962b185da8f4701b4035806f03de1e8c3c3877b27b7049c00580b4802301b4035800d00224f6a9f1c79f0eee02ea9f0c70906714f7e3d1877aa7bb1ddc05a53db816a4f669d18124a7af042c09253d58f461e1a079c09f01e603529e9d21527a346341a053cf84c649ac16a82db279b0a6c14e93cb84860822911d2230e554f26365813b278f0c0c1838245040d4f1626d84e9268d453e022914ea787215437a53c18bba48529dfc6950ab51a063408340a77b03bc0728eb49e4700e401e803b1e454eee11391b8a7730964153496f87ae25ba9dbc85511794ed60eb81ee8f1f0a3410346c1808a00fc209434584b21b043c78344a7671fec3de53b1842e397a9d7c41f09314eb60b4814ca75703d406c53a983623ae29d3c369274b0d4c1aa869b0c061d3a9d1c7790f094e863678742898b19fc2f384c4a73f0b2c188539d84a64cf29cdd2610e86177433a872aa733051418853978c5e1cea706c6451c194e561f485daa72707b435b855ca7230b2c900538f8bde0d229c6c35d111d4e2e3229260a63b0da498d931d0e754e263689200a70f09641a5538584b220ec915834aa707039c05d538183020d1a9bfc1ed05dd4df630c861d15dd4be637192f8a6f704ec8ea537987de191c21753778aae0e529bac2170eb94dce3ec86888be31d942f853718e5648443a1515b8d7a0b548ad536f828a05347e6536d8d92464a2c5c6bb0b154dae2f584c4a69b1ad430e934ca6d3163c039520586d21d443a9869b24094d9e3718750a6cb027c01953638c3a1caa9b0c6df0daa335a9afc6e50b191afe37286bea6bb190c8d0535b84060bfa9acc6e30d7d4cc61679330a6af1b8436a8c7e8d7f1afc197870ea6ab180c431517ba2f621c29a9c2d5247d4d461018566a69f48c4039523b8dbe085c039923b061d4d361b08732a697152c36f9200894b110494e84a4a6930b541a95347909a1d0a9a2c6cb0276)) (q (ReplayFast.packedGroup 6 0x55ae3d788b4aad34bd490a445388a2114aab3d43b24064e32ab2c59100e5515e166835b28ad556e18d86d50de9050602581408fcf1c5c3f354e58a965392a6fc15b29bd20b60b2882ca88b1aeca2253ef8aa24fba2cfc6c70b3d41c630a9070aa771854aad54e38786538a9efc22727bd1e9e11687a6a8b7139ca2d542582ba50928a8c69b22a13f563638fd4a7cf0f849f352658a0249928b7c71b22dd51ae36d946aaa370f54a9d45838d9e546a2c0c5830b01506e0aa941aa8bb190ca2e540f87d2503aa18c6df286151ee27a947aa5c71b1c97148a78c76229aab1c2cf28ad54ae326952aa49f18dc927541184965042a9bc3d52a6d54d60ae9534a54f014c95355278492549aa5dc22729750af631282bcaac3056c092542f846250ba9fcc24d27f1557e27b9266aa7f091ca9f552d87ce54b2a76c17729d94ace0b392b2a9af091ca6b53e1849a4f829dac22727695136309944c9bd317d46f448938c7e224aa31c61f28c51e3e121878ea77b03c49de526f8d7649ba9bec61526f94d76285935ca48f1b1c92348158dae2052aaec23d043d47de38d91f680b7012402d54158dce5052984c6c9261128960ec8a249043010c410546ba8d647e2a95c6e7293941c6838924ea5130b64a955233a46e4a24919555ba5ea493a946d1e926793b46065854f07f23b4420b860f030a06241ce928ca65714049955559a45622d439755578dc62f3aaaac5c52599554e3648203246a5264132826100660b640978306aaa3098c1a8c36906a1553e1608cc8aa9b17742f193d2a52f092494b554b84860812aa4c3e70cce551e12585da8eb70f44078875a8ad71b1c2b543b187b20ef202fc4870a460ec402f84a28763121c20e83b0aa8b012c0ac8984a6db08149b68206aa871aec2b354118cc60a3c163406980de01a405d94110729550607c921caa7f158c104553d8216057c092553b847254e60b28984aa6f059437884a6801300f4400898500120e4aa9ac2eb025554ce97785d0802301b403580108f7f1efc3cc519f8496467aa98c0af015a183aa97c1050496199c163552d8cce3e1aa95c2d7006506360c68032a54f05a495351f58e4647d24c1c0f7130554a61ec83b8aa4f091414a46218c421ce2a05c0892815549631d82a6aa47230c93055218a2e1352520c50924ce29043c888c0aa3f10dc0688ef0aa3b1854a1d551b8d5a520aa8cc2592331545e1d7859311714fa60a993e8a7d7187c2b34845908a16ba08fc11f27d5544e04a9512aa2b17443d6c6290f59544e06f80b6aa2318a42b3428b8516183aa87c03d079649faa86c3db0121542e3bb80b6aa033454a805413a8265402a84c787053f1f8c1944295852a17ec14f54db82ee536aa83c56309014f860bc93e0aa0b0f641db550387ba0edaa80c0eb016d53fe04b80b6a9fb093404854fb88c2135aa7cc0f501a953de2e1861f0cd553aea7594f0a9eb05e48e354f387b60edaa78c795038953be12391bca9d71dd43ff94eaa9db0f9429f84b6a9d70e4c00780b6a7ef013c9fb54e98032008404854e7802e007c04853db8eea4f6aa10d4210255539671b885f2491538e0278383179900460378275002207c43cf87a10eee1e1405a800b0249538612685d6814b056c9eb40a38146029430754df807207143ca87971aa2001e4c28007024920b6253882d0651527e11d949e9b7b00e46de54dd812a02d2a6dc03f01f60242403c3930ffe201aa6cc10b283d4f7e05c93df2769535e1f193e4a9ab1dac3f183208f4f01341e485710ed61e9c10c4d5582be04946aa84a2a9a7045c71754d1877a0efc044802b01a9533e11381d703e5533612682450acd532e22a8623082d53261eb92e8a33f04148cf54c7843e531601480d4a98300f41e6927e9bd3181ca604d399a7236846f482ed1a6d530e0708d1ca9830a746d1829aa97f1a3c39d54bd81d602eaa5cc2e702ba049a7a8d4b91ea236baa5dc2ed27694f2e93f86f10fc20ca26d1c54f0aaa4f2a69ccda31a720b946984da385ce0bac6d154b9846608b46cd54b3a9661da2a5bc0e701de33eaa5ac9850ed21ddc9edcd5127b552ce6a8812a97e30bf45f854b1813e0352a57d4ad1bba08a46e354ad846e08b46da54ab87b64d42a54c8810fd60d1aa50c2a31a4950ce309943297e3153c2aa8bf0a85b50b465585a1196950b62c98597195936262ac8d889c4f013c0258d5a9c3f387c297852d1c4d387e70f852b1c3950762a78555048e0822422c8450ed54d462a8855307710af615e824d0cd5250e02089428ff30f94a058454872f01c43fc8396a56f173433451e18a1630ba5f8c245041128ce39e92b9256d250e08880a124510d0e41d922b068524ce1f38667109f041422a482b8312061401948278c6e1b3c90a480b8d924d422c1c4fb09d22fca2c0cbf109de2ff202dc04b00b63a92184d1e10945017e405882a80b734a4693804f009a3bbc76688270b02160c499805b0e1650b4386405b9a4e34a40268ecd009e3bbc41385831266046c02d805d9c5e3bca02dc3090aae016c0268ecd283a3b746938d29009e3bbc41385831266046c2c08efd0ade017c02e86f10b5e213c41594a102910c2602d804d1d9a507476e804f1dde209c2c08efd06123b245198ef30de2250ca53c2e51dc547060f082de946701347668d271a52013c77788270b06) (q (ReplayFast.packedGroup 6 0x48ac46187ed1072116427d873f0bcf179c2655653a456230c3f4845909f6594c90056a98daa1ab4aa656a7904e48543218abeacf32d4c56e964119415536167954d25be59e4ab456a5867205e4b51c44b0a8d5a862fc86010cd55a7e043808506715a760e78378ad37073c1bd5699850e0a3c307569786d60ddab4ac1cf06fd5a4e8ee837ead23112c338568f8c921622b46c36b2c755a2e18b837ead130dac1bc5687904e22fc43686372aca196418b82ad06fd5a160bd95198c8a54629cec2b327395a0e060968187f61052b3ec629246e59f4019547584c651d29bec8ab26f959fe068850b1dcd59f61ce840eacf703449bc539f86364e7aab4d54d2ad159e645485e9233647e2453c597042e229ab3bc1451f89512612c9448aceb094c1598280ace74d7455c5671859e0d22b2ec5030e85591e0c5963f87f254828aec2c1230e180c8ae55a18c460b048ae9670a8930d049018732a3e31924b1f515d8c4a0b0433595a107ce032c227965d111645741bf45e5ac8e177c2f294490e5518be31787389da347c4768553b8c6e54ea234c14f116e11a2accc5a12b3159c633582c10196461cac5888b2cdf0984a9f566d8f920bba360c6230d8159a62f99668acd718543955669a806105cb33c3df08a959960c58510acc746541958206acc30214163565f8a06131ab2ec32d06564a4c048844f0cdd583e1b0960eac9f203400a5641ac82209a903c2cf09a2135c271817b2c9e1d0a15ec245240e0af2b2dc8bd0e7d4dae45788a9240220c49b555a79152457c4398b969047569c411475b87761d6a71dd1f71c7601cab2cc61f0cd1595e1b09568a763094c9d8563f8c3e58fa838c63720e159561289198a5df1b9c32695ed0e420fe4318958b260a1b0476892eeaca7179439f565184aa0d2ab27d18d0691593690682aaac97090411055e9842e57a2b24c5ef0bd646741a556478e2a38dc90088bb115e4f02b22c2cf030257526f2c6cf24f51eae30982b327261eac6f253d38c8a09649e955dd83021c6c9c395d50fd25774265564388624caab20c8bb22ea515ab1fc5b10cd557be1f795eeac7b14443a8563b85820dea7c2cf85117958e6301829aac6f19142c156358c3e464a9e0d3c10e5558ce32196318a161cfa40ac593102958be0bd918a90df152c43747d386be095430e87d29d87105c761888aac5b034474752ef87be5324977555986ba5562a0ac51128294cde1669337287558ae30e9566ac5306740d180a1031d4df69be872aac4f0954159933cac4b43e487e86f121a9588e0218041060d57ee38d91752bf558863229214a3c314248f0561f8c6e1854ab45449a89222a2b0ec44f238d5566aac888eac372bacb0cc50315a9585e065819eac2b062c9a45613a086584677981ab1f89583e0688ee2abf757ec71b46c18106011401f807d29961b02b06c17b0339582e0e0819aac13574c20b45858c9a1612b03c63b0cb9581602280430ad911a6234918aac07112c982560187f210529c4c54b271157fe3e688b4abfb4a2435455fb8bda1a141a04541886215029d7c1450dc24ebc0df55f987a626129ccc6e1273157de1e9843eabeb1f8c3bd55f38dca1612154c04d00920aa2af8c1b11de957be3238880abdb015402b858c914b18d445255eb842e21e2af4c6350b2e1b442bc55e78c721962733c02f0062399aaf2c6c92aa9578e09782feabc3032ca0c918690df18fc43755df80620e74ad455dd8bd64802ad1c5872b461632aedc2a5241a15e29a1d1eb10da0a9432c820f2685079616b81e4abb319343738586abaf483c99e55d58e3620d441d9201245617b41a442978c5607e414b5265875e4994449504990f61ec49dc4ebfa0923afc0db8f8083cb09840f255d38bf2183414e55d181e6067aae7c043007e0a52ae6c18f0222068aae5c50d29195726017818eab8f047c0c751c38c46470a9c8c6d5272157160fb829cab87032c0d14e97835e3a5a452c5970cb1136645284d9247d463e364918eab83168466e55bf880a103430755bd8382068a429c6130b4251344298658ab7717ccadcc601081d56de31d8658ab6b16cc3728586a31f18a48c9918f0acd01c6038881d087d56ce2c781e70acd21161e98844815f02bc0508414ab63317c65184f9190556bea4d85d9232556b62088415008a48daad5c63f24930ebc9329248a31f07ec8c755a98ada526c10255a7a45a49227c5d2c108b213ec7c588baab4b21bc43d55a387ba176aad0c2c10c4a19baacfc217061e0a94aced1eb0fa9566e837827b1cf550fe345943eab33215c436855d04e61962acbc58f0cb1565676e94791d4902a693180db015248faac9c1a71dc5059ea3c814d02ce0c0aac8c6190d661572ac7d58d1056134c26a846907fe00caac6c46707fa1342ac5c3f9019618c420b55898066015ca95558780620e34a9541e583ee0792ac2c2d524d546a622691a8ab070ff41ff882b00665606097819caaff4b7c90191f88be30fbc2f8933caafb1684ab2d3c3104d293e10b8a4f2ac952a638d94a8aaf709342ed487d8c6e184c41385a110f955e6371874eaaef164c03947ef8a06060493087430bd2179c33f87eeaaeb4b7c9089266aae71ea4908938aaae31adc2d0955aa79b18c49e647378a1a1ce42fc8736a8cf519c32c556faab64edc413556d86c2094c15987a91bca) (ReplayFast.packedGroup 6 0xcec20285e30bbe0d2490084bf19320af449c8ca10582461c620892b2831101636a917104ba0cfcb1088bf10ae22ec31880cb2d9a32642a482bd2d8a32841f58ec2867f5ad419f825d0a361bac39484050d931b2409d83a71faa120423d81790d4e0c0a202d6a906ba5b1c35686d514f613a426d8673080a115c4814729867e5b1c39485e30bba18648cc818115ad1ca636a825d0d5a5b1cb54835d067e1ca4167871b111a2b5c3cd92150c862ada3cdc6cb0276152445f88bd10ae215490084572632120424d83910f351ca653f872914f524ae068851506d645f477347298c322232202c899112e22ac8af93c0867f101419f83a72b15101619f96a90d5a1b5416784050bba1ca490a85e5117a115c42a89038d8e413c1d3858f25fe11e2202c33f080a5aa41ae86ad04ba1b5444691890c562d3c16080cb074e236e95f91868f37157c37b81e725950cfe3cd96a906ba1ab412e86d50a360cfc2a48619111a1cf419d96212a3222fc0bd96c523220fac8ed836b22fa1454b3f8b32911b13a426d9370867f2234b42833e911b06049e244058f36101237dc0cb0341101636a825d0d5a41c415e84db0a361854b54835d2a3205ec19f86c70c56581406583a70f5a1bec8c8841703f204c44959236867f46445a642bd904e22f442a94330a5251ca12ed17104ba209c45e88bb10aa22ac15e833f0d6255c4aad858f2a3a413c658433f857a097441388bb22ea45c4167833f111a236c2028c9091b745c415e888d04ba209c45d9175067e5944574488d867e097415e8827117a22fc42b86d5059e1c6c35696c70c2a29f4365813b111a2b8437dc6eb209e3f542c781c72d0d0cfe8b8825d057a209c45f8857117a1b54167871b067e2d7c46d8c910d96215409d9443111a126c658880b0406163c17f83170df5236e167825d104e22ec8ba9386867f0974356953b059e1b5441388bd255623fc15e96d311b654640bd833f0daa240c09d8b691016080c2c782ff062e55925b4d6d11915240e8c88b4a857b5b4c15e48ff809a012c18a42bd84ba073c47f82bd0c2a209c45d88ab28765b1c35689030d8e481c0bd819d02762da2903c6c7104e22ec8ba88bd0daa0b3c38d83490bda480422b9207027650d2903c6c716d3209453d49038c2a209c45d88ab28765b1cb5e8a7f11b2236a47fc25d11fe073c15e48ff839e19448b888ff0d8e240c0bd819d02762094b3c49038d8e209c45d9175059e0d2412a882515b923fe41388bf10ae22f431b88ff04aa5904acc91992d762da247fc8550daa0b3c38d8af32ae222343658a8691b71ab48388827117a215445f88570daa21f4abe9433289a51cc078831f063a530442084dc84bf1b2c23c847d07425aca12ed68d2d525b1c1ae825d04be2d6c572879b8276032cb4281a084bf073c12f82bd81965a140cf425fad1a09740e796a906ba5b1c35686d5059e1c6c541813b159a06740bd825f240e2b6212fc1cf027606740bd8acd11fe240c36a9443157e5a9c24d8505117a23040a28a4125564a1c42a8791062206fc24b86f3063e0c7407083c91a15097612e82c1057a06048c386452ca90976b4682bd11b60b3c36a86ad09725aa41ae96c70e7a1c6c47688f114fa1b2c09d81812c36452c9a388bf117a22ec394885710aa45d41a585ed04be0974900845708be117423e84810776126c1c883a70f361bdc570831d03de157a336c62308920e8433683e908f5236e35696a906ba5b1c0e788db2d5a58ea46dc1cf2d7a236a903c45909f6594caea88f3a71e132a46dc6d511b6235cb10844b117a151c42a849b095212b437b92932d150af6b4696a906ba5a2447996b5169604ec36589f90582573c39e833b06d65464b06817b0396071c0d080bf01aa0af40fe81f701224964adc9318857b0b0418382ff05ae0af48d891e5137523ceb4696a906ba5b1c35686d50dd62b5453e84610d9604eca21848109360f84b3988bf117a215c42a86f7062e0bfc18181e705ae4ffc23086cb027612041c888ef11e60674ac1882b240e0e7c2f1855f15c154fe0ec953ead131bac0e7873d06760dacb44837b05865a94b5ec13b2c1b5834a8c568da2e25a3465f81cf0daa0b3cb109519117605ec8ba819f2d7a032c57f56d383025462b46d6d32d195336a668338ada71b54b1096cf91765b368ba96cb859e4e1a936d26d0ded5a368b896cd2d1a3244b5ac6d508c20964b674825904a4bdab46d1712d9622f495581cf0e7a1b54167833b2d120c5c188968d22e25ad2b66c25522e21b54b668c912da31184b67c3f9240d5b3612a826d22e20b3c0e796cb117645d41a4817b033a04ec8c896b6ad9739048a556c9858247c2b63c35f2d51223642a888caca30b3cb2855998d5e209c45d9175117e18dc30b9598ad8b1c6c322825911011b16362871cacdb1abc167831b03da515c1ad966d0fd122362a486af111a5b02b61c6b12ab54bb6976837eab335664ab156c1a89a51cc1c8849b08f151ce3579472880b1184574825528ae0d245af817b0d9604ec26b81a1080a1202adcc3e1090131b6311844b07d20f84adc8c6ca563422495856bf81220ce4062820305295af612a945706922ddcb5dc17b22f15ae62548546ad6f2b74a2b8b52ad6b051456856b382720242b58d68b06215abe1c88480ad5b1cf419d836a8fdf39fc8c687eead57))))) (q (q (q (ReplayFast.packedGroup 6 0x4844930554d86be5532ae3d35d18951a0693087430bd21a0298bc17b262d56f612c95eeab475754265559986d23362acbc8bf2715208e4118498aaff1c5c167919d23f14f0e0e78544a60317448a352658c6e4982929c25322df0acca924cd384aa0d7cabf4c1f828a2d9a60ec6dd24c9306e45d938a98271b6caa64c099062466c8b74bff87ba091c2ed4bf5944a07f4ad146638cc6183a3aac36910c6180c3aa4be78c961d325c5c6cf27863792594d21f24292aae3d087f4933f165c2c88cd2933b12ac4cdc6bd0e1d227635d864b0dc62272450c3db0771066e4ce8bff13364bdc27186c3183a066c60486bd18361b2c59486ab17ea1274369899f1132228445587630f522aac982958b019610c423b95bd0a6d267e37b831b1715266e4ce8bff08c2266c4cf8be71556304c130860d09ae20ac60cc39b2b15304e5f38aab24a626745ff819b260a562c8c383a1057e11525f3d253183245c460e899d17fe46440c481850c2e11844cd899f0c760acc5f3876716521ea4ab688b1182621b4acb904e97cf45c460e899b133e26745ff91910312061491492f708c21c843549599183e1d249808be6ab33138c39e9573165204ec8aa86e8a4a726745ff819b25ee494c28b53798582461a929c99b133e26745ff91910312061491492f708c21c8432595a123862e2c45b8bf517ce498c135814501a2078c74d87490d51386e35a947a913b187c2e194f71c36227433492530e194dbea9895c6a39b4e8c9f4499d833630248b88c1d09b626745f380d11dee03cc931819e9d07213443893c524c220e433a85dd239926760cd8c0922e2307426d93ab1dee03445f34999826e11ea44bc50b1cd10eae1d0847a83374dbc0cd8bff0a1a307c5fa8be710e622ec455864309c645c460e959907564b7c2c18896875745c460e937916521ad49b7819b17fe143460f8bf517ce21cc45d88ab22e230749bc8b290f522aac0e788bf1026190c27196790a8e10c41d895c325660eac7df9033035610b21d5d36f03362ffc5fa851b08c22f9c2868c1f0db221cc45e885522e230740e79379165222ec45587a9155659e42a383b10756122c24287151332306c9598d6527222e2a4cccbf50d7a11f45c592b3028a0b2c6b28fbf090a38da1d5cbf5133a266488e83ab1d06306c35e847d17164accb3b4e83a0861bdc379831704720b940b0837f20ea0b047415679a6de066c5ff850d183e2fd45f38873117622ac8b88c1d26f22ca43d48aab0db2073c45e88551336267c24d84a9095612b460d908925d94de60cd8bff26de143460f8bf50db22f9c43981cf117a4a1c2719443027645e424d85390346534c5c580f3028a125c752841f1f85225e35a8c1b165212aca21419ba6de066c0bd9679112e45c460e84e30a3626744cc8bf517ce11641f784cb106e204c0e7926301a24cac9bc8ec1086203bc1d585470936534c2558ea51836055424886ad0dee1bcc11c8d0a8337073c8bc819aac87102423d419bad0e22c4409968922e23074594819b15560d840cf901f034e03cc771419b81962f9c0cd968d08e6590c2a3568dac861042b45c6c7074e1044a4d91a8ab33185430e861918322aac609844b01965662b43d171183a073cb435689839e4dbcb3c88a922e23074b43d17916521ea4b0b8aaaad0b112c208567989c620c4b3c84cb08b22fd2b3cc3ef17cd4dbeb3c8b8b17ea4dbc0a284ad1f9a4eb42a1536f97ea4dbc5c554fd87ce53f2b3ccbe70a0e2fd2b39cefb03563f32b2ac6d924f5594e2558546ac9b1b3c39f564189b62f5ab1dc1e305bd586e11e81df23c95836409842eabbf0f84022805101ee4a5aaccc3a70821560e1fc86c080bf0f1c02f557d8c62098c91a80cb074e07e49198416aaef04ecaadc6cb060d547618b94c0aa3305ec9a954c182764c3e365930ea90b0e440918480a5ff188c97f5465821236f2a19c6292bbd470e39091c2a7f313a4a4252e3a5c6209636388248d8331f436053938c364e4a9e0c3e927f14be635e92f8a58f1abc96347678d261d9a965c32b25954ee6311866aa71f16c4827535b84b2575c9c645858dce161297fc44b0cdd17b641a883b240248ac2f68346a597091c17f52bf86b62c1a8fec50d23f9481e121837ea297069c9dc4e838486410c68580dd01ce0b1c1468e82a217112c96a4ed1a47a220a761c2cf034a0d2264cc2c1230e180cad04c8bab9e1c847684b718b6215a25b4c5a128e6519431c84370cad2d3610b964d2aed24ae32685870b0a083c1d482ab085a23ce92b87b88f37032c14a47298eca0aaa202c2cf1b390cfe09d935a857b45d491e88f284bb45c412e833f2d6a101416788bb22ea1ca412a96b5057a0cfc12e851b22e21b541a588bb22ea1bac38d96b71256186c357879a92575adc3648c988e5322ec8ba96b5057a0cfc8b896cb15b91c4e21b865c8bbf18dc32b42bdad6a0cfc12e91710dd60af435786b10e26282c5068c9916a604ec405820326120bfc1f185de8e2713a4b67914a8bbf0cac19690892d7d1016389914a857b0af48b8825d067e146c39e833b12720dac28a910a857b1b548b8833f2c4222f406582bd10aa18c436a82cf0e36240c8c487ad074e413c22b869903f2105c208858f07ce4d2c8e786012ab652745b842bd8daa45c412e833f2c4222ec8ba88bd0196146c39e82cf0e36) (ReplayFast.packedGroup 6 0x4aac2308a5714a631cc1ae8b7526322f4c25484ad059e051484496b098e713546718c7f0db2316c3218bf5184258c445d917508c258bc9948bd297eb295c52992ea8ba7554c66744d589aa316c300850d0e9a493434c8c7f19ae174c5fa84d289ab1434ac684d518fe493462d8cd7077e2fd61d78c5b24c6141c94f472f8e622fd43974c4b834e3b9a606d3ad06f92fd635a8b750d66333c30e918915f92ef67348c5a96bb45c46704ae789f61164b5582bd0692286e45d85e90e7d230e2c788928ee319ec96f462d8dba45b21ffc6cb0e4218141ff95fc824318b40bd8bbd0242303412c87710f2247dc3f5922b23d6230cae38cc51896034432382ab042e32dc92684e3037e0514639462d8c5a323c1fc862d29f6323a442c61d19a51b26a2b918d10e518b63648cc30c5a221250cc259267a483c8b048858d921ce466148598182105a3a0c5490c32490497046c98d9221643a08b5c8d9304846068181024230345de82cf15ce18741af8255068e48ac45a8121181a50ec9708b5d0d9232ba14cc299068d21660658859191e562c98283df10e304eca2193ff0345216636591831986286450d9553195e18642a48121181a5af4625479b8aa2153c2eb4741824230349c687eb245a2ef4ab386110c2a32f416093790c061d043359369196d1d0630c861d195e5b2457346758e8219d433d93d08ceb485433a87408ee323044388cbd177a1dc49278cc48ee32ef48b88cc302423034832835f15ce0d745ae8871197a18543f688b30e36286c50c88590f36323c91a955304a232bc31d91f70a922f5c26087708f3721648b88cc302423034832835f15ce21c465e8615110a4c143cd8431055a581a42cc121181a45c4661906506ba2d741af8ae710e232f430a885903ce080c65786b30aba164465b86e70c9a2fd2832c7ed024230342028bbc92a7185496f48718fda04846068a1b14322ef416791f72da62b9c4388cc50c960604ad08c8e90e32304b6a438b8b1a161c1c595028733101410b920f0549048650d8a1907322b9c4389427177a04846628369263a0d4c66182d520ca2d74b6c836112a504861cc8ae7177a048465b93b11895186e1268338824321c45de86db0c8a1c5c1cc8ae704a6509c0908caf0a92186cb6a88bf117a215c44092ab07d65b6c5ae82d5247e31cc30196dd2dc252742c486992cc55b863658a2523ca08fc180566390e22ef40a282d5247e09a4365839915ce32bc30d9427143628642c796df06020c5c188867b0ab60e441c7966300655b7e1238206adbb21c45de8a19143631cc0a285092daa22f494386db0e7a0ea424c8459191e145c26c56db90e25b5445e8121195e15245de86db0e2e286c50c82cb0d6e4804639845906ae323a090c39915ce5b5445f91eb2dba2d7436582d502ce5b6c43882d5247e09a430185fb1432286c36594270b62159c8c98a2513ee162434c8389006604cc09056dd8c8a5b5445f96dd2dbe0ab48f856df8c3e16c48f592d307322b9c12982a5041e27dc345871d0ace330c0f3861d06c209fab6ed6d5117e47ac1cc8ae72db732f49ce8c4aadb3509c1a983550d261a6c16e85fb0c0609a4ad4949d071200cab6ad5c7177921c6438818b191d512e76f901b03563eb29e7cfb103563b8a958ced903563e924a9ccb70446254a438c871198a4c746618369143628640c1818726264ac401952f5873a105a958d3130732286c50c925907364ac4240813b28954ac636586c720c921c6281887107322b9c661861d1432286c0c181870e324f3c1a692b116ba1b2c5de86db04a61d0c45f813b060e4bd40fd8caf0a9257bc62552f582761b2c019925927920e7c24052b187322b9c661861d06c21ad497a92b0a79f0e644388cc3030e060c50d8a19262600cc9e7869305aa512ea199064a79f286c50c8183030e4c4c0198399230217ec9e792590d8e0e7ca2595a8a79f21c49e78cc2a0cb32bc989839915ce2d74105836103da41929e7d31307322b9cab993c916b921c63138caf230a2d7435b92b1117a0e64573861b0a921c645de86db0596459c90084bd256222ec91e817b10e245c466152b19cd2312a2f3d15f1062116427d85e7258145b631f916c86a3192c1a84399873232bc50d8a192af949d61b493130c9a484c1c5952a87330e642ab826301964f3498996d50aae18c406593cf1432286c9758c8f0a061cf4664875f1896145493a43998c62286c50c9585030e060c16a86cb04c6530409d830703ee07f4019925909024c641cc817925620242b6bc0a100655b561b48cc4ada70954a2b834116ba0d7c365871d1985598e3659447025e598a621d2b918852ffe0fd88210b1a2ffc2c356d1a4063672a8bc63f2a2d5b3e76e8fab03564062b5ec71b2d7949f6325927cad9b164c44956cb83024e0434384c6ad8f032cb04c6312c115b1642b9590ad7f11640c084caa603493498056bd8a0206041f795bd0fd620dcb5dc4cb0d0e3e3296ec6d3075e18fc96e56b783164e9aacac0d1028a5652b46c1452d193e863698fa0ad6b0b0433856b38c8215dab56c2ff290f076c13546258c4a521ab54c60d081d5a9e8f2832b2d255a961fc851709a15a360688ea4a5bb164c96e568984625642b43cbd504ba308ab3cc49b28e710c42a3493f82c2071449f8320a76f1b3c6f293b728e5575627b938aa423)) (q (ReplayFast.packedGroup 6 0x1544a16516180a24582947c5550aa600fcb6b5285812e03a405a52758f2a3544a9a5249846e4fda920c6a30d1e1202529c24d0e12294a919c04d045a1da2917c00d0169368e352868f0606368a910c6050bea103a90ac27b2769483e35b86b515e5316e0208c5aa3df164c2c88140a2db45b40d281a71a11469e32c922112a5460e2a885552ab945de095804f07924c2a8b6cd4b0362343a8b0c0410aaa154c0538111006544ce08381489a37346c61592bf16fd3e2e7c58d8aa25b0f241e38e289f1735fc2b88d929b93372471c4ef58aa21554a514dc99b9215c470c4db19c72382c2ac8db09b8f31fc6c94d8997ba2c741ae8b929a9309345294d1b9a360d841af8b309a1b153c2a8824d07c6175a671c29b040d33866a48d0d035635aa66bc231046a367a667c66706fd330e11a80ed057132be709852d1c1d327e378832698ff36246be4c5b832e06447464c2185d6509260fc6a50d1e0c0a5fac03b0462342a42cc6050bea21625e9c0ed127d2ef62fa94be96eb36c46f082751a052d7612081ba95fb022404385d495cf19546f04a618486081a52fc00b2ac1295ea508dc694ab0f9422a47ab84a61eaa529c3e70f3529462fd86030cd526be1f29298934f18548bb49a3a08e44cc2939142932f411c89e852f2265262e296852b22592136371874c8b9f17342e780908e7f224c0cd459ba2e226244d5849b1316166c4c784f90e7e21344d34993a25e3bd420f911e8e7f1cfc2558992884b3bc4212911a910744d4891841f1df51cfe39f8883131e166e2cd92f69107220c27389889107262426d851b0b36126c1f788830a6210dc4d188b9135e190c7c5898a917301dc03d9557096d220e1f78849247a220c4c5459b8b36262239fd1711355166e39f805700a221c40cd859b13151fbe321964c8e7f145c271849b131222e44c7850d135e262c25589a70e7e26ac31386210fdd1cfe32186d900ae0154356873f117a2154379858f104a265c9db92dd13465a3c0cd49c5875e066a45cc98909c612ac4d3805700aa01e403d849b1316116442689ab0c4e188439c89970bb617cca8b85890335213622c884d135e21c40cd83af0c7e545c45c9453132d21c632686e72bd9213635686d308b2015c02a8643258222f4943885509261bcc1d7858f03365a3c82787ef93464edc4cb475b8b7257ca2e9c61d245d153602194ee890f08fc8f243ad938e2714019435986b2121c1d684d98a12142c61843ad89c6298452f83ac892f01cc0cd448786b230942858be886b3121c1b4848709c60d62243cbf70a0e2fa222dc48709163f32209c0572a190fc607e8105283105060a08c2108262fd464f43ad831613620a0cb5d0826327c23083ad0a36050445d88ab07e20d741af8b7515fa1b2ca21813b09020f84065887087e3104c64f92e125c6333a0a0c14119c631fc4398c5a87db1d74ace82aa842b0b3c60f414187da1fa494392ab0fd6204c8f58259075a29545288c7f07e2316c32380d1267a0aac107821519ae19342c685870752163c0a0935717a5050611483ad18fe1fa494387eb1026215c2098c9f14aa29440a081d722e24b8c6709591199d085611480d10c8e1b741d7821502810fc63738bd319ae085c99a43ed8826327c1f68cd7075a146c5e9840522e24bbc670835f15f90fb62a68bd2828313d4216842f086610e41f883ed0282126424b845b093e1d6a2a6c64104b2085c62d80d105561ed4955933518fd104e20986c32306104e1d6841309ce316a209cce10a9a2dd42e98afd0826338c3f784d518411fbe1d684db14ae294c5de88bb11562f5cabe8cce88271ad41d684db0fde0d74610826306d20d540bd931f099220e44598a5306d2098c1aa9181023a061c52b931300661a9c34983ad09b61cac5eb8611199e49d41ce80cb24660e3c20983d92b5d1fbe1d684db0fde3084131836906aa05ec98f8caf09911fbe1d684db059a060499345d38a9a2dd467083ad09b64d3445883610c3a094c62d871928b61a0caf7454d875a338428d8a5714a615342e98c210fde0b541b483530306061c989803310c617ec365813b29824f2458b919506560e7c8db936d281e4d123f7c3ad09b6338c5de872f909a05ec83245d399c2153457e835f04aa0eb426d872f115220c48cd83410d0e422c62d454d8a9a05ecac281811841153667085d3075a136c52b8a532aa6333c3599321075a136c8d343ad875a2f4a26ac35d0fdd0eb609084d5193e330c281871914aa294436d8c5b26ba0fbc45e88bb25564a1c91e8ae7184231fc22c8145250a132c24c817b02fa05fc1d6906516ea0b2c2a686b516b94196a60813b26920dbc0ce454d89320f1c1888e37251e1534253882f00292b9e66186db0242135464f8181059e2b9c63f4cd382c2342a661cc5b18fe048426a8c9f0a020fbc6618c2117a633160c08459099620ec91591f69987338c09084d5193e0da49128bd319ae4d8463f8c5b0c7e085c9244bff83ee2ffa2e9ca5714a618642e943998c820e6265ec35f04aa32de3228674995f47bc3974c8f84920b1a639c61d2cad13566398ce109aa338c62d8c7f14ae294c9758c210c5e461457e86c916e931ce26a8ce318fe1b6462d864317ea3084b1888bb22ea073c6398afd11121b240bd917916e931ce26a8ce318fe1b6462d864317ea3084b1881cf117a) (q (ReplayFast.packedGroup 6 0x14c028804700aa1bac3288d2f1876225470e8dab1c22347c6e083c50076107c9dd4895912a35d40d28d5c96bb316c3518e0b26325074347847d026204dc1f1810f0c0a17d420a8c511a5a34ec66b8dd71bb2367c0b1852b16ba33cc1138db499e70f8c6968dd70aa22d740a48db51aa601344b78cf31ba1335e351868f08fa04c409b81491c16011462d83e30d461a3c23e8137263250742fa8605082a335c67e810f1a5a34ec62885511a5e25bc67f8e2c99af34b42a78551044a335c11782290baa3684b0e8d9a99ff389c67f82751b5a35346d3852b19e533fe7138f0101760f1c3ba8e130f2a14ac0e24cfd821e316c2fa8605082a1a8c98c8cfd19fe14ac6884cf3878e33ca688ce0b07c634b467a941d19e208bc628810f02c6382c1f18d2d1a7615444b78cf9009e0f1c6854c5b8d461a3c23e8137026205247058c5b0d464c642a784090c0e15546888d21279a082a690c10f01c21544705896f1a6a34bc713840918a234846808cfd19fe33ac67c8cf10a56122c11983089a43382c2048c51021e03842a885552a261ddc4c28225043e3d42688c5511c16316c4b786a30d1e11f4098813726321024087854f0aaa34848b08d111bd2082a690c10f1c161024351868f08fa15444b78d351a4201142a78d271a221d5c7464d27821e039c01b85511c160f7c4b78e270aa61024022855500a203e40198091012608946934d2199d233ac8b08d209a7703b40738cf49a4f34bc6934d35a25a38441ea8e169a5f058c0aa8d5e9a4f1da43ba80b719d634860d28cec9a2331447138d251a3e34846888ce91a1234641ea81630a5608cc0738cf389160c2262dc10f0382151c0878e1f0bfa17d462d4cef809e01346dd4c5b9cd6048433492991c71316603c8bbc98a300ec01b8cf0987703bca614c1f807200ec6984bbd808a1a8c2fa868f08fa5a0c0989228957b135c06a483d9ac60f246ad44d7813e029c0d0410f821e135c6cb4595849a476226fc0f31a4d135e9d58d26821f0344087415182120c34a12410f9c161544087815112de362a0a8ce0b02a2102498f8cf92a261ddc3c180cd09ae356c0298c3b1a7a38141b78ded1bf20574173812a89af544c3bb878303624fa46b981911a790546705855112de382c26b86050a9e181c35285550d1e05448ed883d1a7a5b7c0c98bbd1b4e46cc6fc923f1ea5135e0a884df0c0a1a8c30386a50a9e154498f8e171a7a20f40c980cb177a135c6b98df9247e2f942ca8c5903360d7c55e4be598a22aec1af8be48b2b00e41e980e5009216442ca91b902be38440da8e150a76144252bc7790169137e2a881bb92de383a087ce0b09be043c6774151832e20f2087cc1f1c4633cca8987770f0605440878a5703760dc46f041bb9b9e34ec6f58da32a6a3692087c151021e06ec52bc37306de373a0ddcdcd06e237aa087c473225a33cc2a783df2a261dd43bb80df006e01240228555021e4a9c0dd813b04123d443b48d4b02ae357a087c049019a01e411287691a96055c6af810f18b5054667995130eee1e0c3ba80df006e012406685510aaa0a8c0a88a57043e08fc11d82251be636bc6a595351c5211cc6a1415188121a8c2a885550d1e0f2411b876902a2048c67d815d08fa0684a698d4f2946355a0a8c409008a15442aa81511a5e014c746810f044634ca697c409008a34bc23981311d1a01546e081591a9d05460a89053032234be2a885551a6634ac10f823f02ae34da67dc15328c933ce2048d02983f0f8c60f80df01c633ec2048d2d19e9307e1f18c1f0eee544c67d84091a5a33d41518b5d19e533ee67d86050c0e1a942a785550d1e476c0c98bbd032e5b7c91f83071bf634fc7a98da8983f2d7460f8dbf054637541b88e06983f2d741f184091a5a307c01b8cf3054633d2696c54f0aa234ba60fcd2d16ba1e0c0248db51b720dbc6db82351a9637042398d332a6a307ca0e8d9a9a5b1e0c02482a31a5a199c6e78d3506de373269ac7830a9e181c2aa822b1a96375c2398d352a6a4de4b6f8d9e9a970f1ca9c4d2d8a9e0f8c34b85510d1e17542e892712122091c6e68d9f2a6a34d4239870e99df153c2a88d8d07be10246778037012a037c05b87771a5a2d746bf82a31b0634be33390909a5b1e0c0248d93079234b46c784731a5e4fa46a594791b0a057411c89849a5b0f2402486a30d1e126ca8d847d1b0a2fc46be82332a8a4acc6a544df89be364426f8d2c8e670d7c3994d2d886220f430286070d4a153c2aa868f03262ef40cb923f1bfa35048ed93c70a9e15541058f531b59137e30284311c16181c352854f0aaa137c6cb883d03262ef40cb923f1ae234b48ed93c9041635b47a9c2ed1c032c7c59d835f14ed30ee0988c5a907b18142fa841489bf181421886a302f6135c26f883d09b6476c55b854f1876181c3528555247e4f245f08b3304160d7c7a9483d8d4618140bd84d70bea1a3c41e873b188120f60bd81810c0e1a945de923f17d9137e351860502f6135c21883c501ca011430386a50bea15542a9868f087e205c41e8e01247e1cec26f932113122f8cb4181cf006604c40ce532183020d7c8ed8ab689bf137c0c08beca63f15444b74ae79c722b9c7114c2d8c7a520a519cc2d14654c760b49052a51f014c08b928ea617065c20b52ef80a24d9295fc173253f0f9425b52998a9e) (ReplayFast.packedGroup 6 0x334e021804519a534460228a390c12296267dc04b19f5316e36d957e96eb010401f8b74940b0c6c16582ee8f17012c3c549cba2e2299402187ad14621864090807d007e011404189cb1bb6316c5024d0f810601f4628c03f008a3142686c043008a1b1c30f856c9a13152494a4d0384ee416a67ec07f00820114041868b19f9340624e86d30ded27ce020804513e533fe30a873099fb1a6425b847e99f3479c2f796ca99ef06d40d88f7e99eb3af40d98e9499e301040218f1719db3ffc176901499d71a9c2404ce98d161a642404ce39fa24ea47ba4c5b87f2316a669c6bb260d316ea65841098a311542084c3b8c52581247ac6190c3a23d260fc6ad28f92e2e4be8949063629925bac1cf03452d8e848870c94a70b341ae9568907b142428589b28e77140c28589b4815702ac06d460788da11d435445838b4218dc30c86cf24f622fc2c18b8b10ae51c2087c007072218142fa840f043e20f452f819716ea065452985550a9e1e3c0038391032e02946e386a5032a181c91f8d870bea1a3c39d8551230622540878f8b025e066c5b1835d19952dd641e8a5f043e065c6c180e31a1e04c444a4a5f800e0e449204a53a2da35aa44ac03f0aaa154c977483d800e0e4426fc6050bea105a10fc21f01ce0384674917d296d0c1e00383912441087e07084de821f15442a99528814b0f9c69640079c16043c183800719fa34ea003c10f112a001c60f8307107a02946818cd3043e089411b823318b520f60038c1f112a043c41e8cd3295633e241ec10f000e17d4302841519c606ac44a94ab1ab6534c6b940a5821e225400380a5183e056c01c804f0ed20f246818cd3043f087c3bb878327d2359ca698d7a843f043c60f85f50c0a10546818cd3060e153c2aa9513270609b461d96df16e9001e7188e0b0812001c087852d1c4502967058c1f021e3544052800703764fa410f8409107a4a3c6ae852d1ac120f6003810f1aea14b46bb421f912a33b4a698cea800f043c60f815b00720c1c7058007081234ec10f883d14a61e543cb81bb19ea492467c4a53821e382c0038409060e34ec684421f821e382c0038409060e34ec60f815b14a6087ca78810f060e34ec60f815b1aa206ec0958cf705c20baca0e8cf0843f043c705800708120c1c69d8c1f02b6087a529c10f1c1622540038409060e34ec60f815b14a6087e68094f103771dd46a88a5f016d001e18386050bea105467f8d0d000e06ec7108ddd18a208d46f941bb800e0c1c0dd821f047208dc6e641bb9c1615441e981ba843f33fc60f94df021d001e2fa8d0d19fe181420a8d11043e001c628cd13009e0f14628421f860e15442aa8225043e52ba628c10f183e056c6288cfb1af24a3c6b140079a22345c1e2804f112a05e42fa83071a1a33fc7058605082a043c60f815b07c2011406391c719ae314467d80071ade4a3c6a94d179a2222540bc85f5060e343467f8e0b0c0a10540878c1f02b60f8402285511a26031c8e394ad000e25bc6e84d139c1622541f093511c2d001e01c83d30caa111440c8783000d344644a81790bea0c1c6868e0b0c0a10541f080450aa237547108237018e471c6df804d1a2206ee1e481ba9a23043c67f85f50c0a105460f815b18a233ec6ba928f1ab9343644a8e0b1a221c246864d1199fe382c44a83e10a9e154468b85d5044a091c4b78d11021e307c0ad81c529be1e541e28d511a25344660f8def1b5249d46884d17860e17f42fa866e9a27307c6d395351bd9344667f810f1a13307c0ad81c499ff0c1c08780ef01da3752679c0ed0389338e44a8e0b0aa2338c4b795411ae5338ea558d18987735e4aa08d24907b4c7c70543078bea18141838415107a550461d483d907a30ea669c0e7014a32be9d194fe9877382c44a8473060e582c087483d983e382c44a83e10bea181418384151a5a041408780452956534c41e8ce91a4a346468483c9283608e41168d1729ea344a41ecc1f021e03840ad80391c1622541f085f50c0a0c1c20a8d2d0aa215540d58ceb107a358ca89955d0eea48cc6a74c1f9c1622542398d44860f03f42aa854f0f1e382c204889507c211cc08780450d4a1a3c1838cd3183e577c94b8c3b00a6015c6578cf319c6356c6848d4d1ab2107c176892099c7043c0ad8ce327d133ce67f810e995f015c02a804700a6043c61d8caf19e633fe68e81ab1ab933ce087852d078a36b46b08dc3044e33ea60fc10f19a6056c705889508e615542a7878f183e34e4095878519e633fc688852d1b5a37c411894ab1c26013c68fc3c524fd344670584091c4534161e4927e99ff382c67ec409021e03cc61d4cf39c16043c07e840919e652c461d4cf39c162254669810f02b615542a7878f08e634e4677c12b19c73544a784cd39c16225423985550a9e1e3c60f80fd08120f8408780451a8234fc29680ef19c6014c0b69351252e024469e8d37044a013c1e28cd299c7043c705889508e6102469f80ef1a8214b42aa854f0f1e34c46958ce31a7234dc8c182311a660c3449f4ce3821e382c44a84732bbe06ac6824cd78a9e1554a57878f1ea1316e303854f0bea15546718d9e98b33bd46774c51821636f25dec48b09452d761e8843f253a128a44ac10f1c160114351854f0aa21a3c62d83e308fa4c6409b941d16ba10240ca80c718b22ef43cd85d5237a)))) (q (q (ReplayFast.packedGroup 6 0x5abc0034a3f8c5a28ee9188872947345f4b3f4a3184424c8c12087108d3f152435b82cb1c6d1a4635186990d3e1a44a524a2b8bc617a4908872a9443005c1f29242943f0564245841f16b9287627291d6942319045a6491f809e247a0ddc0e703750076166801c941f013c6a545d38e2a174a3a0c7150e81282e28d8c4293e71abc96e49d38e3256f20c6c0ad03191cce30e8732871718041c549cb8c7e30724d4c4fd2659268636591b4932b054ca144993821652e24c8c6cb23e92636365944692571b9c49549878a0e4eba2f8c7190be125f636592c68fcf1b5c3f349758c52322a4b6c6012cd1258e38c936a929b1ac4ab7494b8c6a293a0b3c6cb02cd252635a955892831ac49c8493d8d9e5592493c03d29c519ce3659468807f13a4339400f802e0fa41258a3a801300243bb80b7000a003c01f491f81de347a48dc8ab22ea0b34a1d85e30681030e00b83a708ca496491b80c3082d245e7e48ef70356411a489c1a71d3d086e6f2821b28992436084890782a6507a273c4e71203145c97b48f582c6058437b473b8a5240e2273c5150e76288450889d909ce23d426d917114e11cee28a805700a21cec4808883228626d426d917113a9240639d851500ae014444189b691eb015c0288992831b005c133818c860b1b2c18245bd8b7a47b2474c2772509238e00b91a291c3005ca7e48dd87c24ba246bc6130c2a2f221cac38307860e523e9c1d7299e164c10c477f879600f407781610ed11b164c286c18eee544a305c6bd08f90e1e13d93de8607184c369849d16d10c061ef847a83d3185c12982b304fd0776165831b0d55035e365830081070a5414d81db0411020600b8091252e092c386407f8c3e170caa1407d802e014c30540458d960db417f8303048607741034043802e04ec3658303288e1a9c3b340418b7619a201fc03d07962f3200bc0170d9601040228ceb2c45007635a801c806b17cc4b1401d86ba512200bc01700fa020c5ba8c5080371ad4b3540198c2a559a00bd171003a00fc021888b22e201fc00c801b0102005c4a0890714ca0d848f2833912ea343451881ed0292417a00bc03f0086222c03f8081002e0ce448b88d722e2252406b894b007e010c01a8d4712360da4acd40358102006c8f2807f0032435484c830d02923ec200bc03f0086222c8b8807f0032006c04086b1006a479419c8d0d16ea33f4acc8017029226544d488e1129a0d840f6905e806b00fc021888b01ae244c06b917114de0d846868a3f03da45c406b8a6f008631f4ac18a1f20d2136c5074017803600fc021888b19b201fc00c8149010247948b8801712fa58ac46e4017802e01f406a917106361b5401a890d06ba4ac48438ed919e20a8c1b890b0806b0b3438d8041007e00d4021804506b6515c82f8e7321a23d0c6f390871db23e943f481e904ea48040268095021242c41c383bb06e21dfcab09014873309641cc46ab8d6e4dfa2b4c2170c59087682e86ab1ce1035e8b8821d0082010c471821d129215a4020804301ae1f4c79340d7843a01f406b80810d8a0b1c4be86db11de1b044d447d38d8a15a402182e711d20db483746c58d8a15a4021905c8d8b087406b86c514b115a610e80d714b215a4362c2ad0d8915a62b4821d0082010c95d821d01ae29642b487d3121a334c51c86130082011447a887b1a2e15647aa82ed21e523d610e915f24a225f23e9c569043a07b461d8a388ad3087401f8a650ad239c4ae7890d0d5709ec85f4569843a035c52c856910fa28e22b4c07d01ae0204163821d14b2010c022862b261215b42b489490d56163cab7897c8d8b0accae7890c81af035c3e9803f11ea1b1413a8e788d8b1f4c06b86c511eb00fc021876c81af188406b48e98082010c83182ed1e91035e10e80410086035c4a488e38d960bfc8ca897d065e26a412e8a6481af08743e9825301ae073c50e88e32ba9035e10e87d301ae0d6c4d482530c8a010401f81990316282c281926111c722fc8f5933d13a5035e3e982530ca2087406b862111c6344451c8b7111d2292a477c2cd27a523a610e8a650d9e2524322897d17160b2cacf48e3843a188406b89490fa607b4362c04320d9035e36287d304a6191410e80d712fa51ac4d447d3843a188401f804311162432360c03f0086098ca4b421d96ea08743288d0e843b1f4c10e86c111c6343463e958311ea23a2360c03f0086574c360475b8c921d6a10ec8ef0fa6010c49e89010f5a18c451586192ace08744d048ef8fa6247c49348e991d2376c477492d84b232da48fc041007e010c44582ff123e2372493c7d30082010c4b682ff123f0cbc69747d38086247c49387ad14561acc3e980d71341249e36580d70c3a19141298c7d13e6249c33ac35f0ce9249e4c889871bb6263248fc61d124e1b6c48f893d0c8a1ad4b2b491f8e4a007448f87a91152457c92849279a6225b448f8c7d13961b3c3d488a922be588248fcd330c3a1f4c48d891f18fa24b46ed9437124d34ce35686b5128134c6698896c96e3187c021804516e134c6392801c81af1b2c06b4d2f8d96010401f80431a5e09748ca88e111162682697c03f0086050444589069a5b0b2c6844c3b8d7630ea695d19b22be13dc3404d278a72104200ec6230039348645f886d0bbd347636590509a331b6caa64d178c6e1962689d15f0f89) (ReplayFast.packedGroup 6 0xfbc55d4963846e0c222bdc6a908f20e44003457788b2051437084f111ee4aac94389a90932126c24e83a915e215dc53f82cb26ea2bb48b8875b15e6483c57784db12c659aa2bbc57b26311216369886110aa4e242bb84850de52586357880510aa157437a81e7062e035a4adc31b0daa1bda11fd1e5047e09043864305848e093418249578d4e45524a8ca7b06be2c8a4a3d5b908f924de0858c20925f035c16b91e492470424a5c491d806e03a493f491b86ba246a488c54f0d761aa2262c4e9119a1d0c9308839098923e611c968891cb18acaa148d389564b9402f48d186ee090c06b48cd89d223043a184e91182233493048cf8dca16cc35d870c919b1b6427488c124ca233c46686431861233e46088b309d2136c9cd48cd918213a49308621118213a43219267173d16e637285bf0bfd124e372875b0b720ea4385849b0925232e0b294d4918b1a6498c48ad856656da44dc0cb2ba6476a42ec3691c49216e1b49355292921460e581c70b9d213630b8d30904b00ec01e855f8c32157a3e6c0c701211ebe0fc80c308f1193e35e84ab096b1b8c38740638dc62f9a030ca3b1125000e054917100061ebc0308a370d76018c53686e309564d64385870f128e163c18b84b512f5018e3d784ab00c50a06284814512ee0a020e9c0fd058d018e054917100c21ebc4f8863d0dae074c031871083a727c42c7897b0c7a0a0445f922d03a5018e18b832f128e25ec1658145255a0a02030c7af0006018403192f9209e28f2031c0630152163c3278a3d1372277c4e589fb0a1a2134398c6010fc9193e39885cb1302275c2c780a90c6a194401e864f0442034410b80731136219c15682b30eca2444155862b04a209644d6921327ea0a6c2b180f31d951cc635d858f0152214439884ab0dc64d64387831710491cc628686e30d76163c25593590e1e0c5c39888931396217c4ad87c70f99214635d84ab26ce1b8c934870e904b254425a891c8e63255c49184b5859648ea031c0a900c61b8c97c858f096a17242e189c301a2270c0548037077a279c1d78507139628042868e7d01e63bb225ac9b914522f9c4ef89cb13f5018e51e88d3096a2972030c73100c214244d840618152000c3d7873113721b5c28d806100c6019c01e88cb096a270c30a927b117e21b4827858f0bbe10fc40c8829094e12ac1d39114896b1aec2e196912aaa2dc425a8d348f9b00ec01c8317065e209449247318f5e000c05487cd10a2258431e86d726ba22fc45e922d0aee163c25587310e221ad4197892e8e6318f436b803b00721f2443085770b1e1c4418b832f0e6224ba428c3af13bd1f3605487af0f9a0ebc31e86d710e622fc91694530aed209635a87308f9b12ac3e6832f0e22255c2c7934f10491f3631e86d7007600e449186b510a2279c3e6858f0e22255c18b82cb104a344c17948518d6a23344568c7311c91f3631e8825039e1f32412c6d72c651f3630a88bf10da51cc32b47af93d6000c51780a9139220948278a030b1e272a140c5092341074e44989d0800702a48b8828100061ebc50489d113e21b740e995aa8f5f074453689f113a228fc0e9c21712f5074623091fc80071864699885110ba02a425592e50006112c2a381d303a2307446688c70ad2232a001c6190d6634cc428880525ca21fc42d87cd10ba457c2ab84ab007600e40018711062e0cbc02f88c5118e1cc616582f280bf0cdc19a8b8b19e2151a001c0a90c8212ac00180630076163c93885d500e62674123896b12ae1b3437196b31302595432b805f20e91a56384837e850b0cbcb4a4281815245c453186191a66216c3d7885110ba457c140890512e601cc2c791ef08965ad2140c8d122e2298c01b803b04a60a14140835f055a269462181cf14060dec4b983690dbe597453540a9815245c452440a98d2a34dc47c835f06c202a40cd46958d2a22c49698d3711f2187401b803b04a60a1234acd3711f21ea449b86cb02761cc44fe8461119e120434a83a714451cc669b88f90f5224dc09d861d12ce066c1af86950e624b7c51184db0d5a285452283a7259d259e69b88f90f5202a649b89e329820b5409d89bf00720cb40548967029a03440a28e8a8d2b186497086951a6534de4df80d10c6234dc69c80f32d02036a69cc0370196392269bc037007a45f477584091c9122b6160807f0b8607fc33888ad08a634d619b87109a6700ec01e855f8d66157a467c8cf06be310c0cd4d31806e00ecb3a4d1581d208a468a92849a5f52ec17687a10f0a26524d7c229061a2046173942488531b741d7863f09f20fbc22c88110851005e00b89ae8b9f005c2e743ff802e0ffa209c0170825347e00b968a913b005c44e4d11802e55f212fc01704bd326600b8c989a1f005c8ae4d0d802e59f267ec017231d33c600b91a899a7005cac74cb7802e5622229c01708a5322e00b955298fb005c9444c51802e4a5a621c01725d520ae00b882a9877005c8cf4c1d802e522258bc017162d15ee00b857a979b005ca224767802e1d9a5c5c01724e52dd600b90889263005c49848fb802e23ea456c01711592dc600b929286af005c1ab4b69802e48da5aec01724b12d3600b922894e3005c8e34a6f802e46f2019c0170065024600b809094cb085c51f47c1806e09dc3e04a5984ee09cc71f4a4f9cf209d48364a4b8d46)) (q (ReplayFast.packedGroup 6 0x4ec36584811a0633d467b813b174a19543eb937b0d4e1b2c2408d0319ea068c6108cbd046e0b8478681571e9a393c7988277061a0c84afa80ba9a0704ec9bd86a70d9612040d084091eb133de07180e91c7a0144053804299eb064c2048f1a8faf05840768ba5046e0b843eb8cf5053f04ac67d87870b520a7a67ac65526f61a9c0e08bd3038204ec0d181ab01e63a423ebc1c1027606749bd86a7059226340b080ed03822e9411b82e102f633d401c812b186e1e143c38d510fc61e5419481c50daa16a4919927f009e012467b83150fae1e440df852119c63eea67ad37b0d4e04ec0e08ba50caa33d45e98f0699eb4dec353813b131a33d25e9c13b0d96068c2048480974b2e9409d82e126f626343538bd3202e3d1c076815b025635443ca81c519ee3ea40d281ab1fca3b6caa090dd0a5a439267bc13b19eb1b2c67a4bd3a6f62e946108cf702ae08d4353813b0d960b840d1848119c610245e98039186e4fa41868785200a428448f90a497a73c747ab8f5b0a5a08d47978f1d061a2f4a67bcba522f22e9498882e1046a2e9467b815d02561e1401c937b0d4e04ec36593190902338ca698f811f7a247c2048fc099c7015c6714cf7a6f61a9c4c6813b0d963c2c67ace2f08f9338e09d81a3033a1a9c09d86cb014212041c48c7c974b2e94610c13b144a0bfa5d2d0eb18420ab45d282e119c630dc18690ae99c704ec7b04cbd82d226340a44c3782ba508c0954c21838e26340a48fce982718ac4e4c6bb2325270e4e489c297eb072c04848d1865623425f3c3cb0706504a17dc6cb05f61aa25d2cba517ce08dc114908c97cf2e9483e822d216d2e961158239046a420a5c5d08f045242e259fc1d923b92bd61738362899f183c267936e872b50041ca4af382c22fd20b6c16d08252bc611c95f895df0a34aa542818db20a02576c49d13512b8618f831102b21bda56bcf651fa206ac7544acb99c6069c0d28e9a94472b1c51181a503523a82563cac7144633d2563cea71ec606dc7eb427584ea3b3c721827b1d892aee8e680b4884305746de441d9106108420e8eee949f08c411a905c80130f2c004421d843a1db45274aa99d263c3c0d88f0c952b0cbc4ce4a7f873600ca536d5d903351f5610b8507075e1f52535c61d04a61c541f7864714d6220441b88b1211619e49b14a6b8d0619dca404a598c7e5162524c32f06f1027e028809f16d20e3c019477181fa323a1a0c35f04aa18743b8834091c305d408188e0948b116427e84c68ceb095433a4a418c3a32f23eac0d10c8e1d741f687d50bde583200bc051002d28fe0ed8204947b00e4a5a4a3b83b215fc02a856310422da4b4c4a37876e5324231847e9467046c9864a2f8e2a4cda030d45d0caa0182514c0d306360502511c1a719ed2856045966093cf00a44f34a0b95260514564413d827a1cb40d281ab1d59282639e84e52c31280e16682cf1639139627284e909de2b1a272cadf09ca2b4a500c6db0dae1b645d244c5859a13124f1c2cd13c527f6159839893f703dc04849f193e239340748f3893e303ac0788e4a83c7078c13589e7804e0b7a4f1c2cb170d277e1d4858a93af0154120809093a30954b3849c9939213a42778b3e93932d2c27d8b4093872d845aa84e5169126fe73b89bf04e609ec73749bf9a06398a4dcc0d10e8d26c613d855903e926b6044808f058d26967f18ff50caa3ff213aca591d8e09d47234981807a00ec01b8e6092f71b6c187497389ea13c461b494189ee47822bbd2b90aed18b6015803104d515de5198a0b192515065c982cb166113161658a8a83eb250456b84c515762a543168af50c8a140c8d088bd250e25cc45f881303ea2b8499585770a8125ce24d89a9159515de0fa81cf15c1131631689410a3107d60fa894115ad07d60fa8aa912e618b457a84c5117a2a5436d917115e64f140bd8577159525060fa894092d71ad41ae8c1283eb0cec0fa862d06d5259e27b926491ef13dc0c08e8291a70b5c10341f592ce234c56b896b155207d43168af511ee464497b817b0312138c8b5835d14fe0cbc02148d3a21a07d447b84db11a62b824b5c1f512d62b8447b88d3839e234c1bc496ba21a25cc4bd4941a86e2aa20faca950c5a2bd4578825d155225ec5788a950c5a2bd412e8aa90e2e140c704926712d622f40fa894114fd07c60eb822703e24f549f4497ba86e2b5a4b9c4db12cf45c45794935859e4cd40c089728c5b24d45768a95042e1b7c320896709c62b2c55d81450c5a0ebc41188670d0e1f649ba4935952a48941b48aa904b20b3c4bd893515762b2c10780d1028a57641ee83b7005600bc06d814f1d4925ee54a8aa9059e096432686e70b1a083c49aca9515762b2c32380d107d90d2e10b864104b20b3c49a834a92cf2a549268aed0c82085c4bd8af126ce0da44b3497ba49a2bb410b864112f61cd44b3caa915960964167896692f71bac9268aed042e2bbc2e885972bd242bc91693230446208444f81e12d86035c53f496792ce0fb24bbcfcd28f243a24b9c2bd0fa10ffe11a8d0a87fb0ff41ff496781a22aea0fac2d5279204ecaad81f5284e05eca6088f712ce2bc41998acb152a1b648c28af3278a2b8452084ab038211ec0d187cd87421f324b3c2d527921b3c281874312ce22ea4b5c4591595259e91e942702f6062c56b85030996) (q (ReplayFast.packedGroup 6 0x4c6406586a703460684aad937b263a07dc1b9812b1a2502f632880bd07ca1a440e788e78396115205ec115017a1a44af081cf038e04ec365837326f61a6c353870d128e12da348c13b2b86045226bc1fd06560bfa095c05109ae2d7208ac12b022a03d409d8abc864b0c3419243d787ae44dc1e4911a87af0f4c1e29124822b04ac32881cf022a2e9419fc1cb039e295208ac12b0276045400286cb0ca20f5c59493190d2228dc473833e965304ec0d0800529a628dc4738f40946f001473843d7839604ec59482c6867f11ec19f83d7146d344e7a088e71ce1341606f80eb1da5239e47387770f064fa47d1433f9e763ce479e8529067d2ca6121824905fd239ea898ed6822b04ac08a80bd11ce00148d8412b8276068c08a812a94673f6476081b11f05045603c81150f9904ae09d812b0345287e0d581ad1da9280677881ab1f8523ae0b081551e0904ae079812b000a23ac2d180bd11ce19443b8495781c23bc248aca331e3d23ae09d94d30339239e09d82ff26f60b5c827820682574c64353812b0f9b0cac9bd412b817a04aa235ceb51ede06dc808433f9e763ce44f88f031d1e287c79b412ba6321a9c09d847b034604ac3e68023209e4f22095d3190d4e0cb49bd40bd8276194405e812b0196068c0d0846b0e120fa425584b129820cfc17f937b131a091c35385d50396539c048818f10e25a92235c13b12ae4c62095c12b017907360e481cd012104ae09d86cb065e455417f86a705ae12042b196de817b194405e812b08d646249f840bd91ce04ec0028651065a04ac1f488eb0d4e1194aad8149096e073c8bc81a30ee202f490e85a291d704ac9f8813b0d9650d2473c65108d51f5e29690c68bcf185435691a68b473b5c80981ab1f4514f67f18fa303664332235c13b0d964dec17f86a70fad001629e832f000904a631b85df14022ca2002c0050a7a168c1f48179096e073c09485a308d61944002853d27e24c240bc83e92782118434c86a7049a45c42c7813b2ab6068c0ce80bd02f6004453880910c760e2c913843111ce179c43d865691cf185430b890e8bcf0acc47389150bce23aa2d1c0050ca204aa094c0050a7a194498c93f102520be43d641298ca204ec00286cb0252120229ec53d0b452fd697086b3277d2ef618694d48b4700142d1865102760bfc12383e929820ab43658bbd17e90a7e0af829e99df3d247d58e7519de3b7265bc1571e192fd6a8385d4977b2374438969691d33fd4682903c91bb0dfc0bb8bf48faf535c24045a38d96168c387869b26f5168e29e8651000a04ec9a294d705fd05d638f864d2a6232da0afc15d28420ca205ec08900ea02f4abd81fb16b904ae09d931908f61a9c094d4d72ab5045616c86a701821d9a008c5d910e20242002c2ad02760b840958011134a001408a86551eb2042c09487850ef21f5a08ac2e11d123d8408581290f0a1de447490fc800b057c32a812b022a00141b7910482bf045407d812b00220ab44d2800502ea04ec1708f61021604a43c287a11006057c2d1913701e23f3c5de8245082644941e2941719f6446411483e111b92ef687e8f610d96556c83d86a704e652ec4a388dd94e23caa2d1c15f05c204ec0958f6100220ab44d2810b02521e1440187a1022a03ec00280530b4623745de824529b605b41f09125282e44625ded0fd1ec2556c83d82d704e652ec2438f2a91bb0f141e5912511ba44622d1c12b226d057e170813b02563d8400882ad134a042c0948789105e045407d800502ea4c6423d86a72ab609142d18d13226e45148a091251f9e14a40af83d11779344e08a931908ca4c322d1c05707ae0242008c005022a05d4095813b0326344c32a82371eb23a0487b80e904ee414c7e18cfb15760f041e485a3012a446c0088ef100ae41cc07a82450121344e1708e891ec203a487e827701761ddc3c18995025244cc7e74d05834a3f0a08ac12b2376341409d86cb05c2045469886551eb2344c88d83db071934c689b852d228904568dd8d310caa04547ac4d31a37604547b04d05825604ec170847b2992341432a91bb1eb2446c689c039046e03b40ad91769a0b04ac09d82e11ec246ec08a8d050a5a14bc89d4d05a26214ac8954d0380923a721c6d4c9076e0e342404bd381da2f4a67acfcf03563bf2677c0951575338e0d781ab1f952f4e0718ec094673c340d58e92825719440958103146629545d2c13b0206599c23d4a33839e04ae002813b034603fc09583e502f22f4c353904f0196556c9e4824500460242095c13b2c86068a002cba50caa001409590de8913013c682429f81c603a4722412b853e040c328848914aa14f498c411582b604ac08a8cf2891300145d286550912437a29ec6a726f5122628d86cb0276292c0028ba5053e14fc29e8df71e92501487090e914660f547d5810909123552610c15b19dd1f5e32a82ad1d0243dc47489a4853f4dec3538bd2800b2e94170823719ea30dc9bd86a70caa0ab409d86cb0ca2251c681800501ba11541bf8cbd18423f0c18690a6800b2e943eb8cf526f61a9c09d86cb09020b8411b815d02561e1c3f183290b521e143bc8d510072195414f927f2466013c0028ce317a6102465e8c211caa3e3c13b80b499c74dec6718cbd18423e42671cce32061340e156969499ef0f549e54cf5974a19543eb937b0d4e) (ReplayFast.packedGroup 6 0x375c0408473082212ac257884f2a821b8c01a874f1baa105c38f847509be11b4354834d027618c49fd92f30c5218440c886b929a6353c10e81f5024e164414f412783362a04ab38afa81174f3c80f4081886a03cc3288dd70102049c1f48da3086a297c6ec92250dce078c0658005011614341b4962881173764326871f1b1a022c6ea86290f5a28fc30741e387d21c7c017811f0d8e0edc1494127a09e45c452f843b095212b42ac85390a76143428d8dd7086a534c38f865100b6090407e8d33000a57648648d7d174a1d2416382250492176c1b4962903c6041c23881268ab3032c21a443b886a19446a080811b1a502c21a8dd729a619440658193058e090221ac0810ca210d429c87f8886b02040d18da307c2104214fccf520990a4e1f49532810312ac04041279e46049c1eb89571a15049e79185db0d2240b478f886b120e049c3c2927f087603947008eb68483355467a85a30caa28020afd26317490206328808107ca50240af418f81c2039c724415f81020f943718dd70e3e194435e815f031e1d2c28884cd09024fec1c68a5f074e1bf48a885d4831f48943a78455006a0e9c57e415f8d7a1b8c386815f06de068a0afcdd7010255041f294d30ca211540818ba481433bac0d58fb88103375c0af84b103260284381870907d21b8c38f8651031e0da41bf80fd049602040028d4b10e224420c7c1930e120de20afc0a10e061c241f486e30e3e19440c7874b02be3754671838d244e4544848837e83c704740f1415f831e1d2c05087030e120fa437186eb1bae534c38f86b906e237545258415244e35dc208834d072252441c6915123a608949658241048e057c4f884351ab20a7c149443581d603c40728e4282bf091c0af872c85273e6c83f90b3061a359a0afc24704820894149815f19de34e41518e9282bf35cc700843502be58b2149c21d25a20a4c54341e3800a15620c7c0a10e120de4050870909621b8cb1e8dd70e3e133491283e90ca2599400281cb06ee092c48840a19bae37a40508de70dc61c7c35e870d065e37ac3a5836906da2b9c08f818f1a961edc98281e3090137ae328837b01961dc26f4cde703452806500903c8e5b08747788e81012a1cb26f3c6e31bae064c6f394030e9d379e37186bd06de1c326f0c0d1172d375e6e7853b1bae57449598a329bbb40647c1830d200d37661f485d9048e54526ebcdcf0a7606726eac3f90a2137460a9815d1f55373e8c885109ae735cc79982e51e41282e50589e3056629f26e6d2bf1aa5282e1598a0a9b8f0514a184a0b94162a4ca188ae299c345b46704dc38c620a6a6e0c15502c23eaa6dfcfcf1f4619547e14dbb8caa44426dcc30d21ad34e682a8f311a72423a6dbc9a51b5e34c432a8fcf03623bf20afc15f19f63e5a677c225048e087469a8cee802303f40084db581e628ca6d7cef11fea06c47e14dad82e6513a040c0fd010136ae6aa89a5034a23a468986551f9d36966d290289b5339c474486551d0136969738ff09b2336447a04da38a764ffa6c8cf610caa3d626bcc1a71dd12aee12392f2946728cc55d8eb103563daa55dc1a7034a3a92489c0f701011cb67e18f5915763a0209ecd91027a244c3964911812253a42ea802305be24422e0c5c1012135568dd901299c7297c6bc49af821226ba1fdcce31aa902c61fd80b09b3f1eb46cf92269b4303c40ae89269b3f527c1c54d9b8b1a54ac0f091b691a7234c8ea4d6196d229fc6b04a4b949635e2469c8d305fd35ce6b982ed05ce415a348c04b0d21364609e8f689b1f05e419c4d8d811e50326c5c161124d361e12581149b0b05848f14d83a0921972148c2890522183a6bfc5f9265d23ae2f996388bb723ac2ed4d7d87b60ef26bcc471082135de31884149aeb0954a54442994f22a0453d842914ed07dea7481f69ae7416485882eb1e6935c6a4880f3034135bea76841097eb2efc21b8b9e852718540fa8bf515010a2e149828a9a9f11b40988d4e97eb16445fa499f933e165c1ae819a9adb2e3c5ec9567163135ae581835d155d359e79c90bb21660b9c61b4d6180662d741c74d599ac235647a582eb20cd35866ac82e705ca3c926afc35d06c22a82665c2b303e9267e4cf95c11995357615981f50b422a126adc6b512a535668308f4505da434a681c3e925051a460278d028bb71a4477f81571e2d022e1f485db2a66022c6a64d5794aa1042015c02b2b91355677c81ad1d45354e23984109a9f57648e091b69a9b0f6c25b4907a0623c6c81589071ef533ae3498cea946f28dc1354d4b88ca1184b144d478bf65aa26a1c5531ccd35061f2940890d706544354d3b81de0f4c6854ced807a03bc69d41e383c656fa435cced10d534fe0d281ad1fdd23ae0ad88ea8023092c0084d3daa6200ca69dc3cb1a15057e69c815f05ce416269cc23105d6057a69bc2351a6b0b9c0af455993ce063a1cbc03b0ab20f3c1cb4d3380aa08f40484ced99da0b9c175900090d721ac78b82e51e21344e6898fe29a633b5c7f181b11f45344e80981a51f4533de2978c2093f728944fd96a6974b3ba481481ab1f6d2ca607580df1de12b5e01c94b2959708e467b4abd805228de016818e93f70b5caad495781de255a348c15d02b6054c7b841f7a9ce063a095ce8129ba3bc208ac05113f502f65658ad6800b001409d8115017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d46eb87a9198d375e3d492b49b77353c39685171a4636ea396c901157a032c31881a3022204dc5b48a7f2b5a34843964dbb86d643ba4a0c94118ee141c6274db78b4225f26d7c2c923a936ae12e8bac8ff318ac3fc4da98d5a55d26d3c2f51b4757fc96f4d239b4e368c1b08d229b4f2d7c592835f14f9368e574835b181d08be114822f20a9364635a82cd053135ce04284549adf0a341494d6784724fda6acd13d1f92122c8904d4f9a9e14826aac32d0121353e480850e9a4f1a6423c4a7f8c6235fc8c3841704ca098453f4d2187be105a305c4610c15345e690926495971b941c54997955a0d84595498b932e262c294852b20411f9628b87e487b30594565438f87be0f641c74a3f8c3a28fa051c60f0146521a4cbc98b220214b4811498ba20e440c29790248a471b3ca1e86f48a3f147c29145279316265a290c5211a2d149635e92fc866745d4455834086630ccc19845238a46349c2928527224d148e81f90450a4640da39dc5cf0e15147e28f873a9a97113c22480909a83076c121936c9a7b09840194d27a25e14bc89c4d17a08e44f4292914289a7145c269498b9316410c294903c8e7734f439d90408a43345c693451f8a3a148428f90349a7b14ac29691289a73465c9fc4d27a09614ac89f4d178a3a148482145818b023042563cac7181d34162fc86010cdd0e5e0038397124e369a67cc6cf1c1933d66598c0704ba2ee2563cac7198d33be00383910196137a671d169290a0bd2657cfc72be23fe22b8cfbf1f9e15c47ca4bb1957a00ac08b8d3c96c73a941518f9495fb0fa41f2867083c70f840f14afb800e0f3c1e18e1695cf1b3c358955f06364cfa563c25d177d2aa69159522950307dc21d4a5389d613d461e4405980210145d84a4b8e2e1b5c964915886630cc4048434b81a20d2a51fc61903e9288e6e48a269227014448949a39346288c81e85212269288e28f852d2095287e328884e941706d475c4a099dd23edc0d88ff093e319449fd499f9ef206c47e9497392e63aac0d58f6692e7069c0d28e9c92232444120c2412ce524ae3569222801303ac00443d7a6460f5a47bc4f712e51506501854091cb136c47b48ad8a0259ea441c617115907fe2e581fe90d718ec9a148198c8e24aa2f8c6470be11d9e35387668fa708b43e9475389d633e23a8c6b514a5160e35885828e07401c7ca81ab1d991bf66dd91048d2b14b47e14691a012057478a45db9ebe43a417590788b5f03ac657453da26a4ff486644e587a616ba21aca0909ca2baa214c05700662d741c48480884b1b1ca1a43fba42e487c68b43d7944a088c16b80d68527090c05041ff83fe2392106d4390cb90286469820c8103079c0f44035806a3f647c181b3209500d621a81a503523f32001c08100064acc01a80a101e614fa050c429006b000c2398651010249341498425014235f495981730a7a1a5409d851b0952151497b904f006a041479687530dfa26041b68369033e07dc112869107f624442ed8dc107ad1bf6121875714411a5600182931b9914f6149800308e635ba212c0810006109495980f30a7a14fe0ca843a8a7b1094214c197000510960018473052602049268173093619449598dd922e200d497b904f082237343a9843107ca53b48be844d06d204ec21d81f7157a0dfca93820b043a0fec0458429133e35aa149c08100064acc29e8425032a065c149453d8102000c212819725664934328837f2782065425584af281236aa235c195146510f6197837e884b020490c800308e600d2001d32500050a4e796843a81430fa47c34003810249341498003084a35f4796843d084a1944050808100060a4c07e85451b1a032c16340a185261094040924d01e635f4050843d8812244429e8241835e06b475240a181024864add83e10c0249343719367000619441b686bd244e2d8a001c24101020a4c00184250dfa49343288d7d01e62954348846b1bb2102428d83fb122202842ed8237007a14fc488424181020a4c0018425249a19442a2940f01e60902001c4250526020492686510dd603cc6be8691087a0f9407f84550812146c001846b06fe4f041fd89110bb608dc29fc0ed0d2a342a29ec9110142448c7e6890d1ebd10f614980f30e061096040842506e21d449b3868b0d32073c92544258102493421294ed052603cc3288193039e503c6db442585260204079924d0ca21b8c9b3921906d20dbc6be853f0be618040c981cf0196103c1f086bd000a489c38685d50b1e08946d7853d01e2109421e8a0a884b1a44554886b19f6042c7b5441d883a109444147f983f215b229fc3e50a7e502237ed40b01fe1512149d32505250f5e0c78d0a8527068c0408651052649346ec94ed280610446be93ab0ea60f841b893ff1b52364428d87f907ae1bf420e843f1032205c3c1877527d2544c75243fb87f63afa488cf83209606dc760490781d203ac863486b99f610847d547f981d2341237ecfc3226a06dc778446b8dfa11aa396c2bf057607da381c37f0e12090237eca1f1d2e3e7a34ac15b02aa3c322edc3cf0792444a2acc15b02c23d2221dcac7144610d67b581ad1ff50a4e04092190ca212ac0d19403020625b2093c9e701b502066eb8081032a020409384731a4e37320f1c3e50821049e04084731bae12ac2088191095e194442786950ca2) (ReplayFast.packedGroup 6 0x28a57dc00717612b86003942a82eb001c0ba44cf800e133a51dc0071475297e00395be9447001cb4c4607800e181a509c00726dd282e00395309387001c8e14983800e260a4c8c0071321047e003811e92c7001ca47411b800e046a339c0070ce511c600384708817001c20547b7800e1eda089c0070225250e00391c88c1f001c30746a9800e1aa24a0c32b065a114a49bc25923bd22862a5937326e9225606882590429216645b815e9047085c38147af86d60dea183c687060d1e6e6358c41193a2ed46028767859e1f5236ed6c5117d1a9637a89630ded1a8e45b8ba48d2f16445e446759e5a28ca25dc6a50976270c6f646058a1630ca2fac6cf0de916f62de85f514163f422fac1a9035e3aa22decc4b204d132e34984ca8af70f4c71c455586ba36422a9c6310f5d15463228e228a9f27946f7416789b634e208cc11902cd137eb0d85bc89a30c5c65b44bb83522502226c0b31bcd02960ab80a487730a1c6eb43978daa2b82192c0371a290c1e36e8822843f18a468f41c385b21d9a087c61d0ce902961158324807b08c449b4007807a001c1c886050bea4c2c52f403d807a001c1c8854f0aa2155410f807900aa015c3cd80a51f16364c5138c7f19de081a052c21f00a6043c01e879b00ae01540238079014a001c1c8854f0bea15442aa83071426137c6778cd726da070c1cb4307807a087c3cd805300a2358c0d58d24843f001c1c88859169a04c452f40a5807a001c1c880a500aa015c3cd8a5f09be365c66b821f17e22252052cd97014a0c1c2bd8e310c0a17d42a8855307721134003839109be14e430286a309a20f942a7855114be12b44a18cf1044a087c5f88a711c6a37246bd8db1097502960528306843f087c0038e191b1637d225dc4bb19291a3e03a807b08a9029601e854f0aa202942e845fd820a0f94628401782f2005a052cd49199d00f63028007072217d420b803d032e297a01ec03d0d2e1a3c2fe870d014a0c1a44ac0070722153c2a88db1144517f62fa857b007a09240bc800707221814a49922107ca005c03ec07d06da2e9201ec37f0af605e4003839109be00f40ca8131112a30b201ec57b0e1217d42fe866b000e0e4491084df07ca50242bd87091dea52bc2a885530a36228462c8afb1b2e00f46a24c2d82923382145c6dd185900f6003803d05153a0e99289108517087c0ad8d0a81470a2c0514e7d87aa5512509c1211426164c50b479b80f601e43cd4e2788c2492c7134e13883e384a73bd1050a5e4422331c65f0cc539ce1618d4a9cdf055c0b08f829c2f192c70b4669858a180c2fd8b710b8a19a41ef96348b7b17ec0ef85bc88fb2d7423e4de98e4247125c5cde9171539ae08082c6815702ac3074db9a13e36e47db4e67a1f643e429490f69cc7023404783389cc3192c28a4e55852a59bc14d43b9a3960ee2726c6cf28be1bda244c22d091132de6e88cb69c97063c6f38e5c9c8f0acc56d42a78c8a0a9a4ddc9bb218116f62de91e49c8b17ec94d45bd8b7a088a721c3c7079a444a403c3830786201c1da4e3f8b8a413a71ec1710c3538e632a84448b8316cc4e445bf8b7e170271bc12116c22c4412e8b249c5b091c1024e2987a20c22713c46108f92fd61ef88e6810718c40414bd597ea2f52437c2550e3621ba4adc49d12b5307e7d08c1f113217847684e239552367270ecd7d1c3927f66138b0302822f644fe8cdc9c43094c8b24e13878a46e2609d04f03e9172635d85c925990e962e483a5182513fe70984ff09f630c2709cc3d0a0a319a030c3ef00c118f610b863d0a960b2c36c8e131c6e53943e8848f0629387e3708d2c9c3b4a2c1df4e178c3e19ba70ac6ad2cd5384e32282cb2696596a1f8c3f12832384622582c69c1f54bc38847af8d7a12ac3d683a70f5d1cfe2c7873e8507185c15982530505382e560825d1519292e2a58a4a9c132dd421e416b82d650aa703cb1b04ba2dea702c09116e216f26fec20f0dce0e2a061c6310185020696980809bf70b3c91d49d393a62cd258bc6291bf521ae4318b17132117b63f5864d10d5132e34d870e88ff17b4265439f873e11fa6fdc3a70d8e56a22f6c71b0bd937e624288ae945f1ad45174df78d6a1acc5ab440f8bf2103a6f9c0e500e12f3637082cf240113e61d38bcc847f13e462441e183c208fa2fcc5f90c0219a26f8c69b0e191bf637e90c09bdf4af44eb83808d4b1a948134ded92823f426f5c4872d2537a611582352109379e0c780df1d81108611a80e30841376612282049ae702346b94a37815a28da2e3c247014117162e385c50121375e0ed8a60813b025c04e8e489b773b9c7f781b11f6935561f189d69a9f42f477082a3212d34fe00f8023019609ac2054c4b98963fba352c6a5138734fc7b246ff8e0a1bfc354494183663dd208cc119029d1a960d28fb48d3b069c0d28e988af71a9434786a30d3a1a5c2bd4347a2e20d1a3e6cb5d262a00ca1a3c517068e06740cf92b301e610ea21acb35168229945ac4347868e10d49598517030e1cb606d89108b030d8457544358346145c07988b712210d1e6a789410a2e10d480e83471fd616040ce4435868e10d46a791791a45160695981a51f5d10d6b0b8347868e4c6409d86a708f6068c9bd87cd0742031c6aa43478e5a24040bd8d4f1a4636ec2c089c3086a0b3412a83472456)) (q (ReplayFast.packedGroup 6 0x45c45c84045808a080c18184cf171d0c0e022820305822a2c30e8253170e0ab435683030e5622c48f5933d17010c0e325871f09b62e14234862323223cb40458a0b06c2010c5844203970e0ab45c6863b04062e3c2ae84db170a2e0c9718b8106062e222aec92b21ce1bc4001913c84072e345c380030c5a1c42022c0450406193c5c74203971a45c45c8863b055a1bac2ae8b89209e18a400185472a5a080ca97455d8d5a18542d088530cb2179c1c8887f100a15740f3800516120d84b638a8a808b01143108b90808b0b1416082c30ada2e3c54582531706192c1568b810c8e0344283933d0f6a1ee4022886124ae0d84584880b076e066c1d788932d9a10b42c78b8908625962022cb8101a23cb4771401186da0da40088561008a18ac33985f08e3b31642a346739e5a19cc5568b2b2c1e2fa2339c6e30ce517c600886b906d20dc42b0862b142a308c558861704a617c460789ad1e5a213ca8f8bec8be30ab47968bed0be21b0e00185428be303442868c05029a2fec2f881451a0d18ae008857906da1b8c31546738006266a316c9330a4d18ae1c0899b07d227945ba404580221b8c2bc836d06e21b2c9ac870d07d201144f28e08808b00441b686e30d961c349ac85610b1e0da409d91d5008a0b24467819b0006371c5fb456d91f6316449845618af200441b684cf8dc62b82008c36906e2004416084cf03360edcb0d85610ad916ee959819c8adb493432589c30a2115869268f2d0a1a0bec38e43b78dce192c38f95d90b1a0e2c2dd83b70c5a198a267c01105820db41b48371099e15bc8d5801105820db41b48371042e1904803908f063615841298d7b0f6a218403986f121524c943818f950ebe1b0a2b0caa314ea051408c8f94899f2abc5fc82170c82094c6bd87b525564dd416482cb26f62cb20d4d007215a06a40d78fdf19de3b32008c37106d200448d58f2d0336208c45b821721350bee959890a82275b3c14f86f11e3100461b8836d00221614aec9693144a586c91a8031135a0eda008c37106d20db400881130c9a493479682fb135a2854a9784cf0ac25a4cb0d802d029228cc0038abc8ac31b9c326924d0e4a16340a68a330056353404596cf0e0637745008d23061a14bc7e244cf8c52551a015c50d00560eda17dc63104060bec1ee95470196104420a85632ba50bee10186e70c9a1634512889a84070f9caa481752a5607e413091fa82eb193438f91cf29920a44511960882271b9c3268f2d0e3e1b2c40595d90b1a0f74aa3811305fe19cc06b92b305ae080c31581748407044c17f92b31016576412582e11e5a074c04596cf0e060c347528f891cb209ec04a93de82eb15b41c481748227202caec86e70c9a16341ee954704963cb41018bff0ac2074c373864d249a1c7c26786cb0dce1c7c17d81132566561c0bac1751465133e365819914165ab4267480b847a24ba008d17110160dc41b4857911fa4acc45b8199019603f46118c27135a285455880111a66229c536490b916e067247ec64b25661c7c311846915f6067246fd171184d202e1b48f2d22e2202a38ec71d1465202e5fd968d17d91c76160871f157a28dca958deb2bb2198c2dd91ce8d8706947ef457986d20dc4029805100aa21c42bc819b1046253a2bcc36d06d20dc46c885790d861ae44bf835d06be246446f8bf1000a25c2361c8710af225a4028805300f201ec4bc86c312fe189c2eb89650b260a7a361c97912d20144029807b06be237c5f889711f0e165c14f457990e201ec15685790d860d741af82590e3a291c4a2890b17e205047c3894b101628d238ec8fd05821c7247ec05500a2014c41188fc8e3b01d402a805100a601e403d82c71f0e1c74411893a8e3b096402a880b000a290c51682170b26284480281a71c751b0e6c9807500f22934361871d272e0b1a6c9c259059e1b7c10b86411af61ed43d992ab22ea0c547c6805500a2364a2bcc2cf10e2015402886b90af2293436f82170c8209646bd87b50f664aac8ba83151f1a364e76181b11d6515e61af86e304b2364c36f82170c8235ec3da88610af2163c1c04d9390e2371447e8bf1000a290a6c8c05306e201440454ae193ca4af45b848c991922b824a8cd9112a20d841ae8aa49b23301456e835b16a5362e1b086aa84ff1874692956b04fd35ee962837e9aeb073c0904d638236053a6a4c42b1026565a437c00326b11cce2838214897f18fc2a583ef0e36187412a8d7510de518445484bf0e6535163678db7104d34ae946935c977713dc1ae8d2b123622a445d917e8ea7136c3a940ab977602aa09ec19f033a03cc959813c9a7f114c5b8866e9a7b165c4e5492f944a24ba69cc3731749349630e92de98331b6496084fb08b23e122ded191030a3064203c2651a79100620384010c1d12ee25d92d90b79347e35692a29a2b069c77d4cef8ebe0dfa670ca2501ad30b6616803499af13fcad84ccf86d24d9a65bd10f205206b47db4c9d88a225049879695026a2dc264ac4fd0a0230d263fc6d5273d228637088a098b3383c1bf4c57862e24f2628c1450ae1312e5ce821718ad30ce528923e985b48744884bf185820dfa302c5090c092ec61b69180800f001c6f44663800e198a055c007015505ae003816a90d7001c4354b4d800e34fa37fc0070dfd0bee00382fa8523001c14840a3800e) (q (ReplayFast.packedGroup 6 0xa4433a817b05120d7c0ba428985122afa148c2ad18ba0a240bd867485130964aeb91f681530af440f4071a2e20a84148932506e20da41b68011008a01c415d80a91e5a0a22150c29100060aec0388011008a15e41b480a30542328217dc3110dde1252148c369002201c415d82fb09c614441b8854722e2011438f874b0e9210c418e82cf04b20a846358c4101a2191c10a83ed103205ec107952f033e0e2c148431da2e21e6c150c2cf055a09649c3855d05410bee1b8836906da00440228071057602a4926854322e23244626834b197102a628d8511249a3cb416791710f3602a47418c950a36147c4998f12857745c4008804500e215e41b6837104b20b3c15682fb0cea05ec0c48f8d00860a863f587e923d64aac99e8c3518c22cec14ec14518fd0a26626968d18e902a66308cdd0faa3212051c4ad09522dc2038c0a300e2000ca2180a300e20044022836d06d20dc432880a905f63cb4144850d12210a267968675122205ec2718289260a213c1ef958a8153053c33a817b19de02a20a7c14f029a009c04280d502e9028e1b882fb06e2028c79689108147028c022801106d20dc4796829d01160d745a1968d166d0a7627182c1146605ec04582898e4a0d741af8e01112a29e2051c3711e5a028c3a581191221028e1b8836d0af201c479683690e3e0464488874908c24dec09d83fd19d60bfc0d1840d014501c6022801106da0dc4038828906ba0d7c150835d06be09641568f2d053a001431d861512522d4459989250d5a034499e8edd1d821ecc3b28161063a22ac443966b2bce19742968d3a85430da4160855d14f50a7612c82ad187a2d3c56c933d0f6645d409d91f705fe05ec146819885130da41b88f2d203e3b8c04581a725663fb408b962882eb407cac980a880e301c4160801103020114167871b06e20ab479680a906ba0d7c12c8f8d0fd61fa48f5933d14ee2ad456081190dc2051422c86ad1aca4802054cfed116e022a038c1750022060402282cf055a09647c687eb0fd247ac43692ab10aa4cf414486150c765494154920b0cb21974067820f0422085c2c783d32bb202a462586ad072e01c2144c01104b20ab402282cf03023e343f591eb267a050436a86ad1892004412c82ad008a0b3c0c08f8d0fd647ac99e83711e5a0a2427195dd08b230c2144ce830a85044e27584db0225097e0028a8482eb004427584db008a044e167825924be19e427584db030230247c688a90fda1cac41c85e123cd0116008857906da0ab4022825f02ea044c14482c1053a136c275818108862a6c60486ad115225243958a730bc228fc26495e510762dc491581351b5e4e1a14ecbb315220964356835f0c3a559c692827f161e22a40f3919b01ae0b246ce428981a60a2400c8005161d0a2626d84eb0886302414488a91c2a2a6a144c019181222a4b358bd70d5a2f1c6458b188227097c02280110af20dc415681130c960b0416182890c465a8c63684ad1a7d0a265d68a9306be0d02089c0450022034c30a81132ace15b2089c0d30006044a08dc11b1c5d044e1b88f2d02ea097c022801106da0da4156854309c61d2c3a48547020a0a8408986cb051226b450a952f029a34ccaec83b10539044e15684e305420414796871f1ac60aec4d68a152a5e34ccb1295d906be2a5c1d8811285432ecc5d48b9d04b2060415042bb9ac619d43188a1285130dc42bc85430e960a22150c4590ac10a76089962506ba2c52144c54705761c7c678828908022662144c6310c1a0a2420b84772b8505d612f8045002215e41b683710e3e1b8c15084cf01a60edc00185430e1e1c442a3871d0e961aec12584470c6217540ba8419144a586c205829c876f0ab45d6834106ba21bc588434194322e5a150c6e304be0114008836d06e2146c15080d30a222f3a150c51b0006159212fd2f7008a1c94008836d06d20dc42868f2d0682034c30a80030aca178c12f8d6d00322c341db82a084bf3cb42bc83710232000c2868a33099a149c08293fb04bd178e00c856d800a2c422b2c2ad26b21c444998527172e4d6c58843418e9215e41b68ae106810ede0688b0a86830b04796850d008a00441a08a931bc20d7c77143418022011479682c106e20d045ce8b95151a12741af90f9264a022a1a0c011008a3cb4160837106da0da4156825901a24cf43da87b310aa45d4455938d06822a6c58c835f1112046434e8eb686831ab41a08a73151e202c3118fa1076e3b344489149152d0116008836d06d2011431082c1055a2a745d582591e5a2e7c068933d0f6645d4a2b8b1b1016188c1db88910aca2f422b0d33d07de20cc3d9455d86da0dc44c6813b2c510116008836d06e20ab406980450dc61ae412c855d176a267412c86b9173e2f5499e88f32655157631d86e3173e034499e87b90eca495c4438561177e2f5427a842b0bc2196c2c7870d10321aec34b8bd0808b034c0088371055a01148b88b9f04b24cf43d9923d22ea15745da85618a1a1b0a2aec1810a020fbcb5d4045808a0c0e8b88bbe808b004415680450bc618442ee85e10e722e7c5ea84f501a24cf4479842a808b0ab402280d30606189c5cc864701a210dc6c1430381a62e7c5ea82590c764cf490d865c808b034c156917117b2096431d85a10cb221ec3d8933d173d00462bc836d06d20dc400880450407) (ReplayFast.packedGroup 6 0x4b7a052c89d25c502763458d2680d33b8c0348ec1013a064c0528edd00a60dbc504409d80d23b0402b8eef00aa3b340298ea5004601e402d8e49006e029c0c88eb1013a043405d8eeb07860e0c09283930ffa20041dd877703ae02e49f68ec8824b39240348ec1014e0644758809d014a3b7402a8ecd05c20bf41c38ec88177014c75280691d82029c0c88eb11c92029476e80571dde0154766805b02b611cc779815906e6019413b8324814f39240348ec1014a3b7402a8ecd00a63a9401180791d26054c0538ec9024a02ec102875704da053417640bb80a63a9402a8ecd1d26029c76480691d82029476e802300f20b844ca87850ef204ac103826d0176053607491b082573a4c0298ea505c226543c280551d9a029c76480a51dba054c0348ec100ae3bbc02d85631dfa08b41e4891d236104960958eea814f09ec697407d8aae0e54092406980ae3bbc0298ea5004601e40aa807d014e3b24102875704da155c0a68e49031e0bb4775838300d2015c7778eeb078609b40298ea502aa016c78042ed80ae3bbc02a8ecd00b6158c77e822d07923c020a6c07d014e3b2403c802301960812053c0531d4a055402b8eef00aa3b3401d822705da3bac17c814d1d26029c3c28409123e3bc20a6c0531d4a06540a642f985da3bac02a8ecd044e00ec0298ea502aa015c777805b1c92063c13d8d2f1d26056c2398ef71de6122c295830885db0154766822700a63a940aa80571dde016c1e182ed1c92063c13d8f0085db04ac21f8e928257014c7528057121a3bba03ec0571dde014c75282ed1d2601f40c7895708122434775407d85c2014c75282ed1d2626543c288030ef2354401c81550382029476e80571dde0154766802300b6122477e844d1d920be42388769045201942418eeb07064ddc02a8ecd045201940528edd00ae3bbc0118079040e1e3c1368e49025601f4aa487091de5120e2b1878f034511c602b8eef00ee01e469483c3078a0f1c7758ef11de6158c9f38470889b0b840298ea505da3a4c4ca87850f4200e40aa80571dde0154766805b044e485448f927f1c923bc41e184091dd50bb617080a51dba015476682fd1d920bb421f8e4904f64f8c90a443f80a6070423542ed8382063c0ca82ba837726549ea848282b70f0c1e38eeb08e63bca052c0a500aa014c0388958829b069475840a580a63a9402b8eef09163bcc05282e1029a056c74984730376529c76441bb80ee014c75280571dde122c779848f1df614e494f807b00ea1d5c304845482b702941738ee2829b056c3c280531d4a05349f48e92829b3bc40298ea500ae3bbc2458ef300aa3b34115815700b611cc77584950ffe00243bf8e49032e3b02052c0531d4a015c777848f1df6122c779805500e23b34115815700ee01ec02d88c7029a3bc41e2815b0fc21e1405286eb096e14ec4ca8ec11d26255c23987690ffe12520adc0571dde3bc41e2805500a601c44638ea5091e3bec2458ef31d9a08ac0ab805b123e49fc760853b12be10e44aa414d80aa014c03889191d4a015c777848f1df6122c7798ecd00ee14e494f86eb014a1f746a8899502763a4a03ec225029a08a476e806507ce041403e414d878e08ac02d844d1d82056c01b81bb0ed1045e115830d0f15029e176899481330f440b2876a80cb026480993ad1f46012c08b8d3121820dbc85c815700ca065c738803722fa431c48380a7029a1ddc4c28af11716293c86781d923a1029e08b8fe30132404c03281971ce2025c05340658132404c9d681171a6201940798e7080cb3d0404c9013275a045c7d18fe321820dbc85c810d217e0b9c4918785087e071c0329424887f026480993ad022e34c47d190c106de42e4186908522fa2894863890720ba05349f940659e82026480993ad022e34c47d18fe321820dbc85c90bf12461e143bc80f500a208945c58a4f0472019404890cf04da531c2da85c6822f0264809843f0132404c08b80992026524476b81911e82026480993ad1f46054c11944cf85ce542449144cd8afa501a21fd3ad1f4604340848fe303223d02119d3d92a25045e0c98e70814f241c05b40998382045c68985a30a3e3e8caa090c7029a029c267804b099a378c6ef90cb0fae342c2ae81c5046639c43ca87990eea206c9c180b7087e111430b809b0132579c31c95a4846708cc116905d144a42122aec117038203cc2d1451f807200dc7a081951ce105361e283cb218a53248614117822e070493c837e822f045c7f181a71dae009c06a80850299133e06e80d4899b05540ad8fa325663d02265c1cf2d722dd224aceeb1de20f2ca0b412b965252f4095447785ce08ac56b43fd84c6032c664923504860ff498981c9057e0da41b881a3026e02440f18346888714a489f44198382280429796108393098c91a8cc90486032c20c81c9039a33c41d084108833098c91a8cc90486032cae1813719e210441d08b74881b0b740c1926a87fb098c0658d1127990ede45f88bd10da215432b96790de50e2e5ba8a7e8697199c2a343418a0606e20bac6df02e90c76255910a8577014c51942a185425a441b883732d390a86225965285231a4c265870b0cc649c2144c3e9259602420bac641042e576a038cecd061a3a92008c045002215e41b6837100e21b8c35e89e5257a2b840a684b512262dd400186b9055a)))) (q (q (ReplayFast.packedGroup 6 0xfc2ae89c6807f007c16f86d90522011c21886370c2a49ec45f886d0cba014403482df05220084023805700aa014c5b182a3215a428c29c848b2151008e023844b0043007c24683ad00c61234011802113b5008e0288053091a007c39e8513004601e419d807700f601d40fb8dbb08760dc402a81811d5e3f741518fe08043007c246803f008e008439e80570a1e14748914023875a123401f86b9003e1cf4289834912b2108c4c789ab0b36008a211c01f075a123401f86b912ba25fc9fc86b522b624621a4c48d003e1cf428983ad007e1ae402880530db60d244fa89db278a136c0bd8cae8693007c36d848d0e7a144c1d6803f0d72011c010843100a2014c0a28ea1069227fc52688cd278a136c3b191568693123400f873d0a26014c0a280550691008e26d8022875b1234023803f0042007c39e805500a6277450b89f909f6257c28981450693085c7c9403f803e1cf4480801f007e27bc367917113ea1ab44ee873d008e10c44ed84e909b6211c8bd853502f6070428783ac807f007c01f848d13f213ec39e8077008e4a7c2878348807f123422d917114d2007c36c80770846281c01f86b30d6a28d4055813b1fa9123600f84898e7a240222dc01f0e7a240424e801f09de01dc023929f0e7a143c89f4427839e14521d6c05100a610ea1a4c05700a60aee89f845b22450a4641e801e80c713bc27489da804301d402b807b0041011602b805526bd009624489d48047015c02985091f8e447c245913880431d6c22a401f808a14ec0e78427003e018c42e807900ee01ec03a81f700a20aea00fc42710e21b8c0e7871f008e01ec1a4801f292a0da466786030c0214e41bd91810d4e167c148401f90e201dc03a8021003e008c012807900f607dc28685430006166c52189e912e21d9c1d6434980a6073c02895cb087602f42bc8348884f011c225807500f2109c1638011039e01dc03c80cb03460de409d8338884f109c97b81cf00ea01e4902807700a2014c03d8a80884f073c28683488847281c22c89ee86931c7c023807700ea01e403d837b0e960da40fb8b4d033d011629d804500a201a48b880d113a901160288069008a03444db4045808a0b7e028806901a226ca022c047008a014c7e480572242123c218848b0a622124455807709ce4a7c438868f28aa132a022c04700ee01d403d8045253e115445c84e30a22192c371849b008e10c4a1b89c323221edc2cd825102f60b241a487ed0ec614dc0e08e250042008c2bc843d05bd011626d805700a601147df8fc50a563e0c438804700ea007c011807b08aa14743259437248e510c4e191910eae064c445826a808b136c438805100d2011c03a807b008a1234248848b1c561154325851d286e491ca2189c304a2147c1d78423084e37143a08a268a3f26244de89210c3228ba28ec9ff075e26d2022c05700a6447428e852b22464b6c023807500f6115432586230e3e01440348057003e008c03c81b1028a375428890ff1fe601143079437248e510c0c9808304d5139e02b80531ab1107e2879142822f055c08b4047883e139c0298047083e01440e7891100aa1c0c034807500f20a8c03282c7260a146220fc55d083e25540a289b2883f255443889c100aa014c10b8f94883b10dc89b43c585660192023c41f083a194402b805100a601a47db910521fe0f14023851f1e9d011e02382e1083a441402b90ff078a014403480e500a63edc20f8651132a1e1440d8440808f1074882805721fe0f14028806901ca015484f80531f6e107c3288047004601e42b28f4f0072054c2208e13102e08a4113877500ca41bca898205051a39ea2b2c41d220a015c87f83c500a201a40298fb7083e194428fc0e50882205c3ba81b12a263fc40ca8e7a883f107402b805100d2441420f90fe883b147c20e84e32785107602b805109c610744db84f11365147e28f853b0c9615e4311866e8a7715744ec451f8c42147c29d855d80a20344034453b939e27549d088bf117a22ec42b922d10aa22ac29d89bd28c627042ae807312a915762c785f9244d14ee367805700aa4b8429d858f0b265a3c4e0453b8d5a1bd4ac8831705ca079ca2089208a3f1cf418e84e68997015c5eb912113c24aa4513449586ba0492244c3af1499120e314960088e31bfc30d444d8c721c4a21fc6cf28da209a1ffc6e71b350eee1af80a6872b192c4e14387868e0e0e0c8860a864b142c32180d11a910be606d967e85db4acc0d0418f89d630220adcd7d280e1c2a095ca7306be2c6a092c125015702ac0ad8b5102562cb40c7850d249a2c645b782cf16721f545a2418f96fa2ce40958b2d168a21cc45f91eb0156096499e82ad039e1eba055c0ab02b62d444a2818f150a081e982958b07be032c9fd884f12ea020a0c7c15b16a20484055814102562cb4136835f14820acc5be8065232200444d68b45000605ec59c884f09e239dc1a240ab82562cb40ad8b5101562df44a28a4119322a12055c7210bee192c58c8b45028a2ce405580d108d23a920add25502562cb412c8b1902562cb40c096710fda20e45a287bb291505360e780cb2b8604dc0988a7f0716111c265412b928a310c5a8812b0e8a2df2095c369244a4c4c58c8b6f04464cca092d17116f50436256899881db058407683fe817713c493b40b9a05235e47f840a7ada2) (ReplayFast.packedGroup 6 0x36e206fd31d01bd025e8b8837306e2435c00480ed039e0dcc1b88097029e0b9c59282e702a62cc491291ab2666066a0a9c2e703821b6caaf84f711821e440a9909f061a06f40688b1e82a70ab41078a2523ba3834837802d03aa094c986942f1f6e4f54491409781da0b9c0ae810106e2054c0aa8097144a4774837802d03aa08c49868fb712461e143c387a10fc650bc194826d04ba346a04bc2e702ba427c04b822b263a4c347f88027132603543c38ee90fc60ca412e816981a22cf20aad22523564eb404b415386e60dc40a7c80b197a025a007c6e3096a003c38640fb9f1209ec72c40ed86e23d3a04bc0971f6d037e1a982dd2619025e186909e81170e9c913862929360a4203ec0cb052a226cb0483df00d10166065838a805f0fa44eb4009805e3ec40048f4d0212054c03e80592922064c77182331cf1016603e802f00b101f60178fb11fda01f40d2901e80fb3fb40178fb103624eac7714059a4c6022a004c00900fa016487b802f1f6206c48be8ee280b300240178fb1012e3fb402c80f503623b8a02cc059086200240cb8d5280b343e41e8802f1f62056404b8fed086200240b7804b1cce016473c803701d653fc3bb877d1052261440e8225088a011425184a7091616ac87a83dd21f9025e0c8800880fb06447f64059832e0022027d31309dd00260278e7921f6002487c819f203e14ac09b81310276039c01b802f1f620554025808b21e255043af90f700ca0f4407690d500b243cc237807d21fa08dc350857a80fb407c0738037005e3ec40aa804b1c0611c471e834d23821bac84c82292541016607394ea801343ec80f802f001214b487b917d0115002673c847321e604ec0cf8037005e3ec480f81550096022caa0875f21ee01941e5800901da08dc86a93e121f9013e0178fb1203e06540d28fec805f4c94027802f1cf2037c0748ee31e5a42fa017c04f005e016487a402f829e05a407981491dc600bc072867c80b30164879814f0d3a435434b81971fda3d3487c816529b101660a7869d21aa1a5c02781971fda3d3408590f900b242fca9e8789105e05a420490f71cce0394a9b8ee321fa0f8c6c340599e9a016403584211ae23b8a027d0f9029e025c73c81970d2e3fb47a6810b0d3a43540b280fb21ea013c1e38dbd046a08c433b90bf20da43cc03e8d6e81f71a5c7f6810b029e03ec34e90d502ca05a4079867500b636f4112823914de43f204bc69d21aa43e40b286971fda053c0b4809721ea0524959802f1e9a54142d790f6812f1a5c7f68097006e1a7486a90f90d1e283ca85468f8d2e3fb404b869d21aa053c0b48235047219dc85f90fd0d1e01ec87b469d829e0dbc8784697a63a053a347cbe721e519de86a82310cee41b233ac3d10cea19f6a8290f68cef4354701822b046a08e484c90bf21fa54fc4c68a3a8ceb0f1c1e690f5071243ca2d7c5af27ad19ce195920701ad0cc60bc8331096d19a60b780448cc7013c1e380ec8cb7092c03b40bda566065c05e46599b7619640da81b31d35196675481b71ec918b61b485308c5748e4692462799861efc679430790aa201436596c10d4e2582175c7d5028a141c1d78306801b012c11882eb147a26543d18785001a295a30dce591c9206ac72e45fd87de14040c096bd0d0619dc33e86852b4517e627e96be8bef358c2f8d3252566501218ac1a506290d56134818706a9178e55494568bab001458f411fac52047c0ce40ab8d6a1ab405585cf800a0502056c0ad2321171606380448b7f073c22586230c965a8c051866e8b7b14ac48b44fb88b213ec525459384c2571228fd5cd033d11463288206810f3bc49d5814b24c623a2020c0410c92147c043859280831924228804086870604166835d0686522a2dcc5cb0402550a2d1c6b10d9e31ca2cfc4ab0dca16e402f899c839b0734b51438789b61ab460f401f803e0e1a103c01f040d053600f814c8513007c14440a5803e02920e4c01f0391028e00f80a287fb007c1fe438b803e0e2a2cdc01f0b79101e00f84068b2b007c4a04593803e34fa2c4c01f193915f600f85fc8af3007c334456d803e39ca2b2c01f11c111f600f847c8abb007c2df4553803e38fa29dc01f0aa514c600f886a8a3f007c70244f9803e13e228ec01f0b8913be00f87cc89d3007c39d4331803e0cc21a3c01f068d139e00f8d4a8997007c53f4491803e56b2247c01f1ac1073600f81cc891b007c46e445b803e214202fc01f00bd030e00f80c2831b007c0c64453803e2882021c01f0085003e00f800e885b007c2ca4423803e173a10fc01f043d0eb600f8c9886af007c6874349803e343216fc01f19f90a4600f8cf0841b007c66941f7803e114a0e1c01f18f9024600f882a80f7007c61d4079803e307203bc01f229d01d600f81c280d3007c5ba4063803e24c202bc01f11f5015600f8b7080a7007c1ab4051803e2da2023c01f16b900ce00f8032808b007c048403f803e238a012d2bf19d1008e7e28f830a5e3f0a010c6370419007e16f91710042073c00f8047086200fc4ea864510e622fc8f588130046296c012939d2656243c506818b2c2d00968b8802314b601ec02382df13aa007c43988bf102647ac148843100ae015403c89ab04b24e7499580d1267a243c506842d055a032cac58025052a23ac2c4804527c900fe01080470896)) (q (ReplayFast.packedGroup 6 0xd7c00443b9810e2f143259551060a07d4004836116250e6e0f284ed173108360438621178907965dc8087178a0ee45e580870b7e2f12043c39b1796000c1cd8bcb041a0da45c480870d724d640f24087978e021c5cc41e59792235cab38b12810f07945dc843701a22e8c043849d22fa3bca106c1e517720e6c5e58651244a2f0c1068bc70ba2165c5cc80d1083a45f477e420d83ca2ee41cd8bcb0d724d645e488d716261ad4ab38b9928f62e24b5b8bae83cb07948b88bc883cb0e6c5e5820d06d22e240f28baf0c2a17f45cc420d83ca2ebc1cd8bcb244a2e8c5e18b991396163c2cb92f9178d07961cd8bcb0ca214349268bc303ca4d9c5e38ba31732165c283930083cb0e6c5e587371792143492688d706d200445c480652ace0acc58981f507ae0794106439ba2e20e6c5e443b98c422f241dc850917450ee61dc8baf2c064644a1b81f502f640ec5c443b988961cf425c81cf0a3215121cdc09117720e6c5d78503000a2c4cab981f5039213545c4439b8c6e0e6ca1b81f5021e2e221cdd43701222ee423481cf0e7a4c148be836b17490d463d481f4812302445c48b9906a22ebc26d8ddb134e28fcaa78bc486a302445c4851b0e7a591a048c51b0e7a2eec4728b13175e2e64b1f8643021e07d4ac580cb0c62164c1cd8090860b09140c683050a8e0d1a122c18d048a39141b48862860b04ec1228afd06ee0b540c6867123aa0c140bc8045281606341228e4506a20b548ea817906ee15141dc84610a310ee625886230081091609d82d50d964754aad8bb1065a15e41dc417584a605d20c6c589048a0634b23438f865a0cac022424585aa091404b88d1096d09168be818d0a32046416a8245247e10ec081800f06de294498780d707ce091c334424585aa09141c784b7865a139a1c7c589031a12dc9878191068d063616a83692b320d4439a9349012e234483586990c1a0cb42ca8045071e063428842458ce606444d0824523a912de16a813b22aa0f9416a813b23aa05e4aad824503ee12da211c4230ce113e60c486e30f6e192c311807509f116de45788bd0b6d1a763288d728d2f03446314693969e140459b468faaf2398a33ecfc721560c3487146778316453233ac23504564202317c62f16a918f65a98bb506363292317cbb70636329a1acc35919ad18967af8fcd21d226bc85645cd84c6370a2d7d31d2566068a2c8c75f122d103e31183e107d2103a2c3cf731ca23ddc7c089b11ed915ee0b9805500ae15ec2c38517002204ec73180968b0f0b14959800f185915ee0b98c6d00a915b699d836289f306140c5963b000d132e82783a70c52489c20b83e7281112c63748990894f16441fd44a3a93e0ffa242c6ad070e28742c7904f147d11c68d288a910621d4a237d45525c5111622c8934887b3f34a69913e88430fe427c84b1248d0ffe2c695030b0d0fde1ef809c8717390c88a83c322390de61ae800886ef015c21e437186e2116c325805727710dce16782590c82085c0398e3b2862219c0d8872882b7056c7df432386461fa21b8c0570c96188c337844f2772173401f837e80af015c0088e24869b0424408434b8d2637c20a9c0cb02a5078634981e086471c6c5e642e38c9a0ffa149c36d1a7108ce06584ca837b1ac45024155839e2922080c3f728a103b63258624812f025c1bb40718e2e18f2031c0711db9015e00782c50586018c02b810101da067428b88b7185904ae0c1836a81db05cc31182c300aa03b41f095bb256d041e25784b1008904060078063058a0b0c1a3805780ae0d2c388406385860b14007810100c60b1401f84af001e0d1a080c3370ad9025e0078378807b04ac083400f86e600f404b86cb001e04040e381cf02760bfc7ea8292829f06447134097820200f40048097039e0dcc1b88155045204ac98993a52d6e552c0c88193037a136c0a7412b8e4a04ac1b0835d151508a65498361162106f658783611521055601e837102aa4c4c9d2931b0306061c0c88429091d05560808009012e45c4083ca9d17220d6c58d4101838e00f4004809706e60dc4160862f01a6055408381011636435c1738f4f256608ca083c03d039e0dc4b5b91ff0d3658f2080d225235606f41ae90d70202427c0a492b30456041ca128f4e837b0ab4584863b037a2e3c35e800e837b1ad4912819b0c2a1c543688597114a519c43f82e3090a2e0a0aac09705820d3201ed1710079053e0a78e8520ee09ec539403d82aa06f41fe8155037a0dc49898009012e0dccaa5822914e6566c0cb8193007906f61b981bd02de4c3a114d0d705ca41ba0aac155012e0dcc1b8832304510d3600280d286470b84004880b0203040486b8fb7213e055c11583210fba35444918f4f03220364504422982aa0dc4114823383223cb45044229812e00240aa81cf06e60dc41568228825704ac58442299b12435c7db8f4f09a20b9c084892316222c24a12878709ee096411587e319f20c8a0dec6cb06e60dc49898b9b10c60b5446880d71cd615e4530415586e632f40aa931d0012025c1b98371256600f67f890d71e9e00f408582e7284a527c115909e82ab4c7495986fa82a718c40288d2123b5053e7ae82e721cd00f67a790d720de00f47f84097812e4acc0c8810106e60dc46dc8a09298a4772076c07b08a61c4204bc37306e2025c98980df23ba) (q (ReplayFast.packedGroup 6 0x72c0e78128849f3fec7e681b11df508fe279870c82531f5c0cb8129012e078c01f416f94a6323411f8c70825311cc0b7800f06de4acc0cb81910fc2014c9d394270aee144c3eb85cd08b6078c022847508da04ec098824f0b1e00bc123855d137e010433e834b0c22104421881670252345c22a8554825304a4575445589b6345c56f416795b22b9426d816686971154248424fa84e1c8c1a593ef247e088c2fd824f2936082a22dc00f08b60d2c61947e186d6065c6e6819708e60dc46ab47d7832e3732037c06f05ce34d42508c208fab282c0d04639800a2cc431c8bee8caf073c0ce46398daa18e42c785a1209e305a31cc6390dae185418d82e10d5a519cb6182ad113e226443688ab0cae356c21895e10f01114e0b98452809301246f947cd87d205e402247bf898e0b3c92244b1a2e212c23ddd1711b6518f68b8863c8d2f45c434b403da2e200f23dcd17112a11ece8b896868f4745c472047a1a2e227f23cdd1711c0d1e3e8b88ac68f1745c46914789a2e235aa3c3d17117c91e168b88e008f0345c468d477fa2e21e023bed17112711dbe8b8876e8ed745c49574769a2e2298a3b3d17114cd1d968b88cb08ec745c466a475ba2e22ed23abd17117d91d4e8b88b028ea345c46304745a2e232123a0d171197d1cee8b88c908e7345c45fd4737a2e22cba39ad17119491ca68b88c048e4b45c45bb471da2e22d7a389d17119711c368b88cc68e1745c45ee46ffa2e2303a37dd17118e91bd68b88bd88ddf45c467346e9a2e2313236fd17119111b5e8b88c2a8d7345c466f46a1a2e2320234cd17119a118d68b88c5c8b7f45c46314597a2e233922aad171160d131e8b88c22898b45c46204489a2e232a2242d171194111be8b88b1a88cf45c45bf441da2e22d1a1dbd17116a50d0e8b88a86863b45c456e4307a2e22b4216ed17115850a868b88ae8830f45c45584167a2e22bfa052c2dd006501d639084671a8501860668973133d017e06e80d92779013e8be93ab0a8d01060208a9f00ea2a4c02785bf153101068b880751526073c547804f15320c7454d86d3014a2a740208a91286e2a3454588730c8622f442a875114e6073ca21849b01464bb2020c04f15322a3c03a8a932d46188c546849b095a190c60c8041075e2a5a027d171151e01d45498a9d0c2a0a840278a9f0db2059c02f8a91039e167cb298a97086200840308a8c80bf45c45478a9f153a059cb2a88bb1156185403a8a93286e2a2ca1d8a7306d60552027c2a1000601d4547805f274e061c0c183690d7a013a150c41d22e20a8454f8a9b153a18545478307152e18d42cb8343151a34f4b5b8a90868745c454e86ad151e1c5454584c51bf250ea183d171153a1b9c326947f2ace2a2a150d171151e2a6c3698a9d0d5a185403a8a930c6e059cb2a82a103ea073ca2983b6854345c454e8a9b0c2a2a3c36981672caa22f42d08583060e29ca0b3ca8f0a0a2a32052d17100ea2a4c54e86b30d5a07d454d85c3054101d603a8a8f22e22a7c54e846f1522059c546407580ea0d0c54c4075814a01d454840a5a2e22a3c54e8a8d090a131a03aca8d091245c41ca8251153a029451f9171232205ec2308a9d286e0624545855514e61b2c03a91b689132a3c263849d152e27cc05281f488df45c42308a8d151e2a742448a9f06862a648c892f7286e0e54237817b031213e45458251147e021c54d8555093a29cc4f986cb00ea46dc54b44898a3612221a1c00522e22a3454e834315361ab4a3d869915210d0e8b88a8d153a0d0c54880050d3329cc00c96b715150d0e8b88a9d0686386c545885b14e51a16365813b008e1202251c6c7094513ce8b884f28887450c22191348cf7012c0ab8bbc8ce747a4153466987d2025c008848d02764b2a263c37115350d0e26d818109d6063c454966b0cf219ec9c284c680bf0d0c1b880d30006073c2a3864f088e017a332c335066e0a421a1c66506e2034c437917116222e1c5df8bad09fa0d0c1f78b968ccb0dc4069800310de19a43328b9716222e1c9c687eb23d6589c1038a928ccb0dc406980030cc919a68b88bbf0ccb14349404621974a498c6d244a78dae129a306d563231a499a2e8c64d07fd128e3d69433094516be0f688050f92338a2c4c719077115e609b82908a6f21543e496c32b6606f2276d19d2701135614681d2896f032c0cf81a1001e04c411942ed8b5e0bb2258d68719c9112e1f38103008910760028a7287730b3c1dc43bb92361f4463f43b988b259242fc84592c890eb656c9189192d0e6e0b9806885331f74194420d851a090c20181d312c619942048d408017002c9ee41e595d603b60908a9304ba2a9a048d06320ea1bc483d4087974608345e481e5010e02445e54087841a2f240f28087178a0dc45e3829901da163c1c383ad175d0a661068bc9010e2f141b88bc70d5a07d451f82990736152c3428bc30dce56641dd8b88853311645d7868708ae08345e48a3f03ea021c5e28371178e1ab4a1b8b8906be0954b178298873708345e481f503ca021c5e28371178e127435686d30e2a0ee42c7844b08620e6c425884910aa480445586f705921ea418b937b16250ee61068bc903ca0e1c5d78461260610721cdc1e5010e2f141b88bc7093a0e6c1068bc90a6e07041dc841d883a2e22225c08724fa2f1220ec1f507af) (ReplayFast.packedGroup 6 0x1b8c1ad83bd2c7a1b8c3a786010c1653eca3c81910c410ef6371899a86b73894214800318920ebc87f43078bfe0ef214cd25b21fd08d6a3c8c0c83c7101c6e14177a5663c7a0a8c60d12d62a0a05ccba529a602e2094ccb518921d045728c8d16b61b4435682cd097d00be0178103012d00be094802f039e373a094c23502ee078c9d686e30252072c00781032756153c6a7862502a108d60bb81e306e2000c01781cf09c652340b741e382ee1bac01781cf001e019400481e30252145c69b948d0aee3d7a0f1c02f039e040c1ad41778532003c0e7802f02ee4a7ca2781e327fe0f6c1f084551b1a04a40818ceb26f608d49788307275a034c5148b4318a22db211ac299039e4ffc1ed83e102ee4a7c0178129001e145c032948d046a15dc7af9135222e3684891435b8a2e52342bb90e8860f4bc41104299839e4ffc1ed83e10252040c9d68fab21b2436c4868f4883c7000cb1f86fc805f073c0c981e30dd600bc98e8193039604a4007810317160194004830701d209dc1ad8f0d1f56374417393db05310d6e032800917160d6c84782a3243a3b721adc4d1099e3cc4151921d1d250c1e7368e4f1cb226bc73a423b9e1a34d47d54225860e2a8c1ae8a7883771ce4183835b083900be0e58177005e073c0dd810306d61b7401894f30b0a08842cc8d8c8377072c09481cf001e040c0bb8369275a136433e802f0dba509c0c986750376040c0e7867d039605dc01786dd284e064c0f1c1e327fd06ee36e81d509361bac0838225037642d479f8d35217906ee51289bf047610f47af81bb20f11b768f282231b1a1b941c0467d839e0da426c93ad0252003c08186750cfa0542114c229060519f631280088ceb0da40e7851682a342d479f8f9f217a420433a82e702a1136627186770aed08ee00480650bb608ec31243e589b219f2081c1770dba0f940818a710afa0dbc03291af05464eac77446fd8a2615dc29e46dd80121b741b7800f00ca19c488291110dfa4c9407883d3046e034c7db804b001e019409f872f0f8239ea397c19301e6282236ec24d03961f32351ce991f1e0a8c7cc418d831a0c140078e4526a6218c0c8836f261d134e0fb8546803f007c2694683838e072c02245c58b8a087a340c32f012d19fe8ee942706d519f6641850718bd19ee1d39685021a031c2a9441f8aee107a0c1c1832b0118e62d2897c8c5b032c2c9813b0faa011a297cef30a5e3bc2308c8f51a751816115893e8bf71e0412e803c83cb04843c781e5170e29045e045ed8e3a2c945b08a4114f917062e094c90b15020604087ea81930324022455b8d8e0e9c3fc80c308f113ce48d88bb06ba1a04901917e89cb1a0c33f9164893f0ab46648018889b0a8c18941b9828a13c40dc4019813618ec3a986150e2a194400c8e47089a2abc24f8b050a06498445f88bd1182097c42b8813245a4a1c3c8800501562b0499588ad0caa010436d807309ca07d458b942703d205ec22c898689cb156c6968459100d127e3a983f10242097c70d8ac0889b1d4c30a85fd1581006604d8753286e2abc00c825e81370acc04d438986da019204dc26d013613cc03280cd819a025a120c22b0cf503363288c8f01ee51e45d2409b89e6026c1b5800904da185c3288065142a0db41c494370bf61bd43b487670dde1cd412986db24a2140c1fd88bf1c1a008411691eb041e45bc6ee80cd0482370469d851b0a290e26959905303390a0e80d8edf2896069c8298fe8816f0d841ad88de8137026c1418389016e185c07543898c0a026a141c09b0c0a1b9c04d833b04da185c32887a101d7559c2ae40b781360cec12982b30c2e09b432886f50f4217b48fc409b889a026c2268bea81370e24214809b0c22049204dc3892626000c0f482530c760acc21481210c2e1d4438a87a90d6a0d84ab688b104fe37fc969886d007607ac44082831106197404d80eb016e0f4c3bb880909ca15bc11189cd1896261424f9094889b0acc1c484290242185c226887b0f624e72308c2450eaa5854288460586b615722fdc3610abb0014092438980220f120f4c1e917f21d141eb81e917f21d142ae8379024907a60f4943718d107a63a2860509b607a427585fb0e5e0e222fdc1e9044f091431641e98c221d142fd8c87048a56640928ba90282000c1b489ed13d64ce43d488b110da47ac96983610c2a094c31d82b310f255b40f4888322de57ac8768fad0cba089c0678159108918461fe8ace8c0b181400281411aea0c122e9c3ef0c8a174c60d460582420fc464385fb8c0a1d1409283fd2ae62b3a2e7c0650b9b0044214455d8b9e0d5c5674389990e557c5d442d985b20b5c0e18389091d10a6214814b24c64eac6d244f3801e0192277c19311d510a60e7824887e30da49d381cf10b109a613486a0848b0da4122426981a618d4175917284931a8c05c424584d2073c34d91810d3613cc13486e3012e0dec1248429048a1dc41f844298492363cb4f8e110a8d0d4e05c93ad141109a61b486e30dce1a6c345918126260d4c1348183091e13bc4b78429257e351a279c36923fd124696f92e10d6a2c9a23ac051082d11b630c8da924ce09cc36e445b80ae53da175c2170c820baa22ad3ff001e2bf21a4d68306910d2e2c78c12851330a46128639172501de09d81c703960a2409d81c70966072c96580768253))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c1e985ad12de15c203dc0f3000203e403680b3001200a403d8195012254bc02184090d1a58d2048c00f12ae518c8d68591122a2804381852d05ce181203dc00f1465010ea97820c80530db48648a610052010a036c00f00020db47c1806b01e611ac00080f9016600241b6800f1e3e35bc0848811047208ac82690070b6246b2035cb3f1bb90006059800900220db400782990122366480182e5046201ec035806d000239740498f1f0146027c7c18109284a377411e961b04420d4c0e98649207a297c1e5902e8147003c048836d002202cc14c807b00d601b40008e5d20860f441e6903d081240ba04fc09329a608d2049d2b3001e02441b6801101660a6403d806b00da000472e81951b690006801823100120b9413d80010fba0ca4124833b288217ea03dc00f01220db404980d705fe0b5cb49807b2566377203dc00f01220db404980d705ae5a4c803804d0d4e0bfcaf180b3200608c400482e500760a64020813504f6397407e80a3049601ec537865b008a40f404f83e91d82410c07288ca81470244007800906da0a6406b82d505fe400c02082d72d26401ca1f80b304620b94008904d1a3a028c19092b31cdd028e0eb87db0fba1e943ce82190fa619045c786f5021e2f6a049c0b3001e02441b6809304920cec08d4093812600240078091200609ec72e80f3019e3b02049c01106d6003c0489003001209ec72e80b305ca004415680f300b63b04a1b81690012400c1728271046209f401d80930146535461b81771cdd028e823900300763654281926711821e4436d8e0d22ce09042608340812705ac5874091853202cc004801102c2024401d82e504620c1c06a80fb012605ec3af811b03160cec095805b01462bcc4c28d850fe61bac1b281490c5e136c56b8f5c829302cc004809105ca0a6418380d50126046c19d816104621d7c02d801102f6062c09580a315e6146c07d84f715ae14547af412b86862a24539836314f61b6c3f893c529e1028e048830701aa024c08d833b01660024172818b0462058400882ad04e2028c1b2846f08ce0edc3f987f124a21b6c28187df0f3e1e5445e8e0d0652071442a94cf09421abc2d286f281470244004827d01261d7c07d80b305ca0354183823102c20a64008812b03160524375823b02ea1b540f791dd0c5e07541be81c516c21e543ce81f30b4a0e04051910a86fb1ab425084db09d61cac68f88b307a6454a11dc6ad163a2c3c49f86cf11190526008812b0ebe02cc0b0800906da003c092832900ae1f7450a8d5102922454491823a82eb02cc004809105ca0354049818b00221d7c07d8307001e0ab437581ef0c5e05d45b9837d116e2d2448a838718410e06008800f055a28545bc81490c7624ac48a84db18410df62c785a90b4a2de45b589f70d164faa0bac59d02e907be049818b06fa07ba049c0110cfe024a1bec6ad0daa0244004827d04f603ec05982e5060e003c4468c211c9e067407988b7122907be004809104e202cc17280d5055a05ae6958b3281f702cc004809105ca035414c836d001e4acc07d80930ebe0654381861b04f64854539879f0d82018a07dd2b3016600241728011001e477433f836b03aa1d7c0ca833b0c3609ec1b18aab02d503561b680d705aa046a049c093001e28cc00785ba812700441b5833b060e02cc0048091001e03dc07980d5012607bc13d8e5b0332069495980fa860f3cb41834353880608f4b0d896303a50c1e0078e4b0532255c20180e11a520374059809104620024172801106da0dac1838a33069e258c0ca89ad142a24546998063186d0c1e20192b3046a0d3c8298963142908d6007819c80031e743ba82e504f6000405a40919e5a3b24183800f046a024482a804d0166058400492b31e4e0d4ca69907500de11da1a9cec9034e3f6a048c29923ba00b408d94270ebe3b240488a1502920c1a048d1dd0236509c3af8ec9001e08d4016836d101602cc004805701220d4c092409183563e249598e2f1e4e41d404882e70cce33dc83940b7816e04921adc789024908d6070823501e63b2214cc29902350d4e1738f2725660c1e0d58f888533098c91a42498012400c17283630fe61e7c0b593b503aa5a4c8034235a006039c73241ef85ca0d8c3f987f50f3e1de49da80b51cd905ae172823103dd046e008836a81670db40598e75001e40640798edd034e3f9c1b6800f116e046a059c36d001e4064059811b264a438429590e682373eac80c96cf034a1d7c7f340b386da003c80c80e7023607143ca877506da003c059819f0ebe544c76e411b8ab24acc6e040f984861352044d2251c4a1b8c04480f9000631ec5d3811b266503e637180f9085258f411a862127560e0c1a9414b8df62d041b08ac881f3003c7968248811303e4044411bac964c8c1c040f98dc6025c383871f023600bc31040f58a5e3b02044c3070dc6489438f808901ea28c44dd93ab06fa1c140b5829881eb052c2148933001e262a044c7110dc648940a5874f1c4a0cdc19a8a3106b626ec044804501ea03e44c54089811203621adc42906b602244d680cb12d90d6e007884f13150c1e0a59225076253441df940700621c44a5189bb001e149a0a5c6e3244a0c1c87f8429244a38941ad8cb50006311c06891091dd2122c0a58fb686b71b8c912835b060f501c183435b8852) (ReplayFast.packedGroup 6 0x1d0c03788bb08b245d4242806d0e8250dc02b84c702f624da036c2cb028a1b84255863526ba22fc45e922d25560c4418b899d0dca1c44461917280d705043d986a10a1205143708743117a4aac14e872500d61a1ca8e831080d71a840a0807322e61ecc28486e10e8622f4955829d0e4a0514943806d0c8a0a0424c849b075201ac462858c80d71a8428486e10e8623043c881450c0601ac31a40738a121b843a188bd255622fc9168645028a085c039937506261a1c378828080df0b2c2848717028a1b843a188bd25564a1c70f937509321a644ef917280db0a7439281450dc2083c18983170eba0b24670406b81a254640df4061867612c40a086a10b2e14240c084850e4205ec069863526ba190c45f88bd10264aac99a820f00ae1d0435e84ab29f617dc29283eb159653248b983af085e073c03040578a3658fa02ac0d3059e1a8402a848500ae01760bd919080af096410a80d10c690156278845915da060405440438c6a1a840698043090a143492682688087141c21483ef06d2331426340398dc61c7c021924d00721442021c63501a61a840a29173075e1af46b1815a8073034c26382590f7e00e431a817b0c8e0344350826929f637f41f6403984b218d406887330d4100de39487b911de0eda014c001012d004e233879b0e6d004600082c300ae00440098d8f012d004e00882c30002003c009813700aa00a426983468053192c3478096802711eca0283a119b207341a34011858a000404b838f002215f41ef84b280230b140008097071e103c00082c5012e0e3c09d83aa80174c3c1b54007816e0d6a000cf2d000e4c940078007000200441b6800b25660dac9878013284e2bbc0cc4013806e003c008836b0316150c2bb904a8017003c00480b300022cfc02d801306da058407081a7035e002c01c80290456426c0d48037800e00dc00040398002001c7fb913f006f0bb4008836b0316003c07c96a30a21002e00981a7000e002c45b8f0e80530b9c0378ad6802702cc0008007167e3b34115800f1d8205840098d2904860024008836d006e4acc1b580a11d264c3c173954b005200b402e40379c96010c4ab40298072016c1ec8efd0ac63bac1e68ad6802702cc0078ec102c2016c00380010486002413682bf051a392c7248a251d9a08ac0098eef02da3bcc9598e9305ce01bc51e4013816600045128ecd04560a34724800f1c960b041368ec102c200240058e9305ce4f6c3ee805b147a0ca41e483c30dd63bf4a6b8eea80174acc003c001048602cc004836d001e00a413682bf051a001c00981ab1e5a002c725861b053e289411c8037009639bc3818063069a24540358eef00da3bcc1ea8c9e80db05cc209406b806e359c3d38777245d002e00380130356003c01482bf00020a3413680b31cde00241b68f2d1c96186c512870300c608ac1a6891500f6024c7798eef045600dc02583c70916045c4c2800a8027003c01482bf000e0004146826d016639bc121800906da01ac72e8f2d006e392c7608095016a1ddc3fd87830f1a248c78f806d209a01ec8218091028e004c0499033078e283c1da822b0ade46b48034093826e1532048cd9925b60f7426691cf144501ee1f4839a80db012c11c8af11cfa40f42299042800f003c7c1800100520a3472c80e7006e0b0413680b31cde00240088f2d00b63a9404a80b50eee1dec3ba87f70f2a071428d800703b23e54115807a800f02cc007800100520a3c15f8c2d1e5a28cc1468e5904da3e0c0738ea5012a02d473787750f2a071428d8287002201b4003851480db003c0598e6f1f060004014828d1cb2039c1368f2d1d4a025405a87750f2a071428d877b0fee1ddc02d803705820024008806d00f726141e0806906d60cec57a8f0d02e6213c20c406d847208ac7e7857f1f2900a679680b300da01ec7ca822b009a003c7c180291cb2039c01b8e6f1d4a1b14008836b001e28cc0368f830052396407380b31cde00041a780910eea1e540e2809f0126280204fcd6904860414a9782c71f9e198420083cf1f7102460368ea50052544c72c407b944a0002036c001144a02cc036822b001e1c0c059806d045608e48578dcb0002090c07b82c72822197c4c1406d80da003c05980010122208403d830d034a1c0c3af8fde80f702cc000809121920b8403682430356027c03d82c6813f003c06e80f7020a24fc0518a00812301b40258029001e02cc73780010486024450a89ad058e045406e81050356186c5008037013e0714051c52d1ded027e73787970f322bc4a87829f0ac63baa048c00f01660004162807b061a289406c870280f701b40258029001e02cc7378009069a01ec7258091127e06ac30d8915006e15eca6a8ef301ea0f54a97829e812301b40048011055a01041b0870b035606b49c582530ce501ee16280d880db00a400780b31cde00041b6806b1e5a003c00080b300da08ac512900680db003c72e80371c9601b481e8ec1012a012c0598009069a3c7c03d83d10796410c239902e80f700dca80406d8096000412180b300120db400781052a5e0b1c8268239069a3c7c2bd904324ba0f54193402980da0004059836d01f203cc014807b144a018c0488dd30085024607081ab00b6003c7378f951f8608ac04880938a5a3f22048cfc328c6155c32881c519da1e5c7dc88090ac6)) (q (ReplayFast.packedGroup 6 0x323424e8fc5005e4e544fd8fcf2bb247bc64d405d807201740318c0100ea0d7c0a68ad880eb01740698063180209648fc922b116a028a031c05d07e2328c0698c67009e050419d83590072499c45e92ab053a2d3c3228051192e186445d88ab05aa1b5431c8bd70a9222fc42b851b0e2a13740e49577107e2b640f388011c42157c1c2839280bb50dc97b804f01a6074402e814507ca146c01c814100ea309403183bb264a00bc29c8b791f063f0c0778c2102763c3203ac04f01a601740a287210282097493388bd255631fc59586cb0bee0dac7db406381a601740a28039009e050461283bb28862de202ec04f0282034c5fb825d1905013e02e9437009d017603a8063065e00e402e83791685017604a80d3009e018c19786e30f6e279c06d81e1013e01d40449479000200e40a286a306ba2d6c02e8b3680eb018c197809501a6013c3718bf717d21af43db82eb00ea07842e8819a80c70254069804f0dc61c840548c310d7a1edc2cc899b01a2358c0f080630cd2049a054c0950112000403280d3009e1b8c39081450d7a1edc2cc899b1ac60784334812716c5017606984f1028a0964167804f01a201745b34095812a12ac06980a9028a1b8404a804f0e4200e435e860b0a4a17dc09194c90166309462f82cf016a0c443e887c700862de435a835d05e102d60a28317133a1b94a378cda81670f9406980a9028a1b8404a80b317d24d7445f88bd245a4aac94380b506220c5c4ce92090dca1cfa05ac6e10d0e4cc424c86bf138902ce1f280d3015205143708039059e02d405b8317065e0c4459b835d016502de05a809501a6267490486e50b1e0dcc62a40b581a60b3c05481450dc202549ae88bd25560c4418b80928153025402780d300722fdc64184ab0c160b3c618812326ba22f43e481cf00862d0c01486b506ba0c5c17840958a2e4bdc027c04f169e02540218c8c809f034c0548c01009e328c4b5803881671f449559175117a47e42f491a08153034c0278ca319ae319c0a286e10166456c5a782cb06224aac05488bd22b2326a059c31701a6013c6518cd7012a32344ce92090dca163c64d934f22b102a637280d3009e328c04a8c8d18ce05143708c3d26ba22f4955831105962a545a7404f812a32342558c6701a6193c18b8c3d009e565204acc6709e2146c37580d3007202a405180951946144caaf88bd255602cc60080b5011b02345a740b58dd6319c27880a90146146c04a8ca30a26034caaf88bd255602cc8ad8c008167034c01c8c67028a1b8416784f3266a0c445a7822b1a6a046409d8f08812b00e4371807318020d7404a8b4e8153146c35e8c6701a622a48af955f19461c7c3718d630a2202ea051c03925c2014464b40a180a22d9204fc50d0e621d3204ac32f1a3a19a49ac4093839e00a2048ca5d027a034c0bd86e1028a29147d98f7d106a20ec00092ab250e1e4c7ce89a9093206fc331844c811b0d841fe8ad881171994014c02906fd01ee473833f060101863188d7717ea105a028c06100a201be3d681f901861092028c06100a21eb48278247074e01bc674847b095612b468182911b3d01be82787ad048e01841d3806f08f60fa46818107018e104447381a280df0144030806f0c02132a037c3a719d2128a030d04f00de01841f4855a80c31eb403781f9209e091c1d386c700c2030c23c81730192087a030c06100df01bc97180510f5a413c12383a70d8e50cca81807b02de022c2ec856f011a143c8919117100e4acc6d682ba811b1b9c32684a2811701ec3d6904f048e0144102806f25c605041d3803907d20f9c2da8411032e0654a13806b1d7604a4605407ba09e0144037807b011a12a41f3821f032e151a03dc7ad209e091c1d385d900f602740b985c480f71eb482782470af2367a037c5c9084201bc27f816f00f6193cad8406f80de14ec030c1310f5a07e4030407386d20222037c42124de0144827858f007201bc045836100e501be827842124de163c037808b95b22bdc55f89cb159901be028904f084249bc2c7806f00e72d0c5a78b6d13962cda037c0390c3a01bc3d6904f00a2527c55d842124de048c0f386c70d6a01cc04583171b460bda045d4070b1e0244287833d00721ad430e87a9215a448c45888a90aea15cc916915f2906022c64140918e46091430384b480e700e435a85c924de413c2c7807310be22ec03d864f0116320c8ac8c7a811700e40458c5f05163152045c89310e6336a03dd04f085a05c4063821e80e71ad4a3b406fa4de0144827858f007201ac037819b16562fdc5568be911261ad4315406f884249bc0918051209e163c3d681e700721c54037861d04aa01cc5a18b4f16da2cdc2a5863f11260fbc0a140738c3a048c3d681e70d6a0b346d3406f80722a0c57b8abf159a1ad416682f5254a224a035c99706ba0d7c54140518f5a07ec8278247074e18a4035842508f611941f48051244e105c07f8045095a35ca035c7ad03f61b1c099813900a2022c265406180a2132a01cc0392489015e38d845909d901562c595b50b6653242f989c880870a14000815480731a8402b859700861d04278803906d24894134403980861d04263803900aa050202bc6a10dc21cf42848743117645d402b84c70f7e01847c6405780ae456c035406d82f658fa02bc6a100d61c94284873d0dc2) (q (ReplayFast.packedGroup 6 0x4a20f7c191232102b609d80ad08c21b2c24040ad8e3e118436580ad0d5107866c685d6815b0b64056819483b3030c39541b38a7a26940d98dbe82630ff413188630002332205bc0d10dd1016606580b7034601640988089000208ca05bc0cb001e370c25b826104ca02da02cc14d0196068c09b813100b212bc1a341d7829a11848c58185035901be065863100de1eb41d3813103f211d20dbc27304ee26fc13a81b71ca50756959853e83a71e3c09041cd8e1a13ac24441c989d611c467f41c5826a0a42024c86d0cba0f4c8f582a925a6094c426887924a6026c1088048837f026c3a940498c2236048048881063e106c02441af856615520b8c6310196395446d40a1865e1b2c002937b02e21a6c05041ada60a562c1ef8233143e0042084c59b021102ee230801e807302ec01c407b8ca201ea0d5c67b007106360c680388023004401c41a98ca20a22039c073007106961828038832b0e5401c418f89f200e20bbc423007105d61b8803880d701ac01c40ab8ca202aa0b9c595007105c61bb803880c3018401c416f89be00e20b6ce61007105ae2a9803882d31944473416788b600e20b0c51d0071056e682803882af13a401c415589ce00e20a8cbcf0071052657e8038828f194419f41438ca228520a0d38f007104e6249803882675a8401c407f80fe00e2095ca51007104a69dc8038824f4bfc01c4123a6f200e208fd6a300710476336803882370d5c01c41198ca225b208bd54f0071044e8f880388213270c01c410583ee00e2080c65129ad03fea2a803880f301e401c40fd8c1200e207dd2c3007103e632891be81ef170c01c40f58c9600e2077c6490071039e311803881c3187c01c40dd889e00e206dc44900710356337803881a719ac01c40c98ce200e2061c6ad0d6a049205dc0112d3502de35e8191005e11f2052c2db014902d61b493a70167025c989929124c6121c14989ba81530dbc050c02f0e1d027e19d85fa8123184c25340758a1626e2039c011258501ae008969080c3004470b405d88424b8a028c24d0f99013e2318100809b14042b0404382c2189a006c157001900e6004804d007201741af835d00a2173c069871f009e060425c80430d262d0c12c821505461112021c1cf0676013c25c80390e2a1b2c09d8043029a047c0558acd0d9a0ee2028c03900ba0d74027805116b6136c0509641031e22a2028c0d3009a1c7c01c805d06be013c25c805100c22b940b381f52c8222a4418919b2681018609d86cb09ae18c425b80cb0346072c0e3800f09de01143168946809b00e402e835f009e013458080d3029a044c660405d80720134027805d09b601846128cc1039e0724580836116f20b54a60813b0232034cabb8c8303460514512877100e9018602e806b048a00e402784db07e20da4298806080d71c7c01c804f00ba136c25c8c0b015210a404f81cf029a00a403580d3062e1b2c09d814512ee1d2408f405d81660244039804f00722fa41f78a6b00ba2ab45eb9317096d01ce1b4822700e605041f8804f0972505406980390d5a4c4c0278061016a2bb440f805107fa4df205acc7b01a615bc10b822321390246048804f0972107a048c04d184a00e4059851b039e02d4027804d1906116408c8090816b2de41b083fd160102ce026804f0a02317c054c04f09fa12e40b7809f87e22fda04ac17b096d023631481fb0691018601c8b5b07fa0182026c04d009e12e439e85130a0600e48f9804f0a06034c93388bd250e013402884b90e7a144c36d80390e2a31c46568459028a26a470f849909362d6c1d48119057501861b08ae4809b034c02784b900a201340e7814d00c2023409d91792c522af408e93c8811b013c2819267117622ac01c806b02a21242026c1c900c2014428d80d30db6013c281803924ce22fc45e88bb10ae22ac046809f08b2028c050804d007223e404a40a391561c5434f8350813f00e45a187a91599025601c86b30a924a1c36d804f0a061c5422c81451352387c900849915060c2c1e3882d0de2094c2368cf8809b013c2819267007222fc42b88250d66152445e928725561f2436d8715012a013404f8459028a26a470f920109322a0c16882d3078e459c10b85d307e60fd4b2783b2813f00e45a18acd0596362a04ac6db12f60c4c165814516850236027850301a6499c45e8855117e215c39186db00721b2c09d82d520ca53042fb93c902f655dc18b8267268e079c41080090e4e02342af839108f6126c25586f702810236a6082d5027631e40e78bb1028a068c03ac0f316c60192031c4ab0a85018601c8051147d01760288c14809f02540319437009e0174046404f80c60fe402e8039009e050435680d300ea027c5fb8885159a032c103813b00c2068a04fc0d3028a013c0a0849d00c6464445b805d1f923f14a05802f14aa1a547c1409580c64bdc02e8516811b302c02e8c7101a6013c0a0803900c6051462484610d5a22141dd8ae516b64624365813b263232b44a3849b13e60e341718cb480eb50dc031c0d300ba32340318c67009e050424e8ca30a262b9c05d8119169d018e633804f0282017464680390d5a034c03180a3115e22a442a919b12b62d3c113840480c700e40318c01048a0da4298808c80c7319c069814500720d745a7811906be2b6409d84d7075a4624027814100ba) (ReplayFast.packedGroup 6 0x39c08b80fb03ea31149d88caa809f000c6598b57006237dca9d896b06c2301c1fe81f480631d940189189054200c4001804f0f1e0284090404f831a000c38683030db6015a018c0030e1a0c0c36d8031009e0a8402bd217117e0acc12991eb016e5492027c13100061bfc38683030db600c490b88bb22ea1c7416593870e76000c38e86ff059a1c34374850b0aa211443c540318006013c300816702421e3c0988030809f00c402786030245013e00180e102ce250c0e940318542000c38683030dd24ec40a08712804b1cec181871d0ed61d9437d80250db6152435b84592bf6286c62d4025847e000e001804f004a00c40ba812080630094001804f0062016c04480b500c2015c0458b4b17fa0d7414e87d122ea223a045c057016a000c008805b004a013c08e808b0a92152c60381130335022e02b8089016a0094001804f00b6047459282cb0636116403086ad00621dfc36986890fb24e6202bc0610d5a000c05a808900b61b4c012804f00622e1c5d68b1103020d74166845909fa11fc2f785eb00ad0186001804f004a00c439d805b016a1bfc08e830280b7018437580250006013c02d8b4080c30094001804f00c202d45f9406186f20094001804f0df5013630c861d010e01bc020402b8f5a0e9c0fd8684804b00940158003005200440ba804f01ea068c094804d02f2513a026d6430a4d00ae001813b03e5009600180e7000605d401281c7016a004407a80d301aa112c123800900b601f401a4025809a000c0308175009e00c41d3802500550136001817509e2004402780f50062039c02680d50a22036c0a8924d03c21a2c2f88e1d05750096001804f004a0272044c6eb00b704ec001804f0062016ca02802a80b7000c008804f281636340a483310919013600180f5002204a2015c51102a1000e0048005000600ac0e884508057000c05a871f029a032c318802b001e0afc08c84b71416147a015c0cb00de020c4f895e08047357c3c24003815a02d401a802b0006001c24e812708d2016a001c0b5006a00f40a280890dc600ac001871f0d7a2324054812700463e0c8be85bc805702d4001878b03a2073c2a3802b01160132093c0b5006a000cb3b803c815b02d40e7878b006a000c9d6803d028a3ca400386e301121af40544035806a06ea02dc02b000600a4a3c805b146645f4293405b805251e40af86eb00525a7ca3c80b5007a00ac28d80030e3e0e246168a37243a37543a596130c1e12743148035044a049c665966d0e7100ae00186eb016a1c7c3c581cf08521b0c2e7854700521d2c223917d007a51e4519805b17a6584c55e8a37005637ac6ec840b08020e2c117814f0ad602b201ac22506c20d7c5904017a64a005c0868179026600bc4888035196e00040ae8142802f04340bc8133017200bc00184ab0d7a12bc3808709066a4c94488801712261bf20aed5410a89050e05c8003289e4a7c37e41338172000c28c40b9a86e00bc00187af00023cb405c410d805e00a2085c5c90f5a413c1d38247021a1712079c6ef0dbe1b5c385811d00ba1222071c70b0dde001414e846680c750dc05a851900c5037eab881f480c7073c03140bd894233ea058c0e7082902964f8844a811f36ac649405381e60752006c00b0052003494880ea801b412c0cc8ffb01e63452005c0b300020dbc029800b00ca0024047931d2922064c0c881b7014a3bec8748e871f9a3d7c83c80e3001902960e7808f031602d42bb408f8166002400080650016014c04781a101e6029413990791fb606d476440a5811e014c059800900160dbc19d80a51ff643a47af85db02ba042c2b640a580a602d48a681cf0aed023e02981cb039e453405a92b301b215dc127400b839e02cc1b794c10166002c0c894272566014c09880011c5a081404780a502d206ca052c0b300160644a138131040a023c716820b0396065c00080c9026604ac06c94cb247e02c41ce80a48017014c33b80b300120004032836f016a002c5128053017a4c742bb8624817b04c4a138b170415014e05a80530316109a029c053016a109a059c0b3017900e6b4d8131017a1d7c01c81cf02862e9205ec0bd01be28240e795d081bf02f49598656817b02f406f835529f219640b1c0b50a2d02f60cf819d01e602f20a1d29120a6050c1ba41598efa07320a7c1a3005204ec71e4127883a127438e411d89fa060422c86d3059e16240a282bd0fa2207c17d40eb9222498c01a404d809a0474093812101d6136c0f48615000a07644548831012a2912075c04d0c2a02d40758c02824f053408ec04d016a049c04d8aaf023a048400c85ce823b060426d811d0391049e02680b518062b6c5d980ab110904761af835d04bd013639a875107de02d446f818103d211642fc8837102609642fe804d0ca64caa084d567185102b605689810612342c0a28586815b058c0ac8586809f173407a8126806300c4027874925ed013e21480310dc61a2c027814f2321013e008837a8063017407a8109032a05440f7804f033a063c0c4818b00220474094816f04d600c41ff94e10051013e8c880ad01ea1d340f7802f08f653240e0817b031606140c48193032a0424027848f04a2077c0ed800f07fe04a42c780090f1600f40fb87910372087411241f78fda2194b38849683df07bc05681f381ea00440ba80291c7a)))) (q (q (ReplayFast.packedGroup 6 0x32c318859301e604d4097807d02a60bf40fe8045039600a2079c6310196135c0d181c70396003c02295e11afe3482001c00301e5038e00180e28213000c0844145800605620a1c003035d04ce00181a88027000c009409f8006027a093c00311ed048600187ba823b000c34b4119800658fa08bc0030aed044e0018540821b000c50140fd80061e0207dc0032a4103de00192b881eb000c55940f180061d8a076c003163903ae001836a81c3000c5a440d380062fba05dc003185102e60018518816f000c28a40b580062e4a057c0030e1502b600186ee8153000c36f409d80061b5a047c0030d71022e00185be810b000c2aa407f8006122203bc00308cd01d60018b3c80e7000c5b9407180062cc2036c0031511019e0018ac480c3000c56f405f80062b4a02ec003182d015e0018c52809b000c5b5403f80063332018c03f0051009e00180270062015c28a800d8016003495980ea8063000c0188bef158a559c30c806f18a500c6001836b01a200c428a8ee724c603649d58085097500c600180d1004a58fc0bd92631dca00c40eb8ab280630344323891b2ace0d741a2880f0bc214b421540278006009c018804d00ae145455b800b01a20174ae8800b08764acc006405da4c63bea02bc0032c8d0136001802517762a94550836b2c7e034493185171dcd00c6001802517760ff41b583fd03ae000c318851517c212dc51c80af05f1009e01286b509b6009c9c588bb1156013439540278d6a4fe426d86db20e20b2c9e293710bca211c2db8a2b0986177422e92ab02fe05f40bd8027006214d40e0813c8063499c45f91eb006203c407282a68063499c45f91eb05961b6c0188057054e0aac10882b880af0b2c0d381b10a660c4463f83d106321292018c8ff0f7a1f0c40e844100ce0f443ac853304260c52013c8cd24ae1b6c6958e5f00ea22b41088217086610e41da93b3057100960018027009e1dbc02b805d00220184359803102420094098800b031a15dc0368aeb008229f447688f115721b3c9d0864505960c6c06883ef117a34242918e4d0e8e4aac42a84590b4e017c1cb8e2880db000c027802700ba00942bb818d00c2015c2a4806d16c2174c59a406d80c20d8400440258006009460880570a062e1c93388bb004e018435986192aea0174008804f0ede15245f183ef0c86458c1288123154e09bc03240318006009402e806d170e304402c80e7006101b6001805d009e002c0149479066e0cd407381552d06145439640618006009437f83030e1a017402b850324ce22f495580610242063438e829d0df50186001870d0606015c281926711761b6c027876f004e028438e869f08b21bea02ec003004a015460886ff00ae009c0028b2500ba000c0128055000a2c9460886ff154e1ea44548b8722be493a02ec0590242140c2c140578006013c0128bfd175a015c649924f117e47ac059800119922b549ce8c3880af000c0278c93004a2ff43228bad0db6009c39d86190d66045c56a818d2cae2d2a012c003009e017419d802500ae048439d8c9312d602845a540258006009c012870d0c3217f46274025804a009c359805d04ba04840508d1912d6016453e402580ba0974090805900ba097409080a10676013c01385570f16009202ec30300c20174013861900060cec0368071000a046c0f24071867601b409086cf009e009c2a48b4b2c42274c45f406d8006028402c85ec80c3009c30c835d125a01760018bc080b7000c05d401f8006007a027d2f70087000c28b403180e62f8c55393b10335009e0018031009e04840138cf5196604c40fa86450b462d5c015c0050319009e021802700ba001409d818d2c5201dc8274027804e00aa02bc003011e2ff2021c031009e010a029c2cb06361b543e492ab037a0bc418881f1061d010e021805300de1e2a029c003008638dc02b80e10d8e0484356805300b62e1c29b88af1a4a01bc076405b8d5a09745d0804d2b4e4b7a029c003008638dc09086ad000631dc5e086e11822162414e8c930fa245d4036932880870024001800b286e144c26c813100ae038400886c70452052c0a2800d026e4acc02994cd1efe395c7d38f9f04ee010a02bc00300ae2d8402d81310b02002202dc00306f2304202bc0030242015471b800913c60d745c38bf306361b3c90b92d711790156001801700160d1a027c0310142013c0378054803f118400f40558006015c02a8bc100822e8458886d900c1015602b805b0db601545a0814b0d6a587a02ac05b00aa29f435a82cb12d62a9ca1b8ad509f649bc571405580ae18dc36d8061249e22fc12982b323d60a94af5820f00aa2d62030c6b506c2587a02dc00300b62baa00fc0b9003d016e314800300ae313c63b85c1197657ac906856880af000c00880e102ce01fc07b80fd01f6180451281e7019225bc20488eb00c2015c02d8b6080af004407d8057086a187436d801101f61c5435a836100e231bc6178253042e1d843f3938d07de2fcca1b8c6480e3000c00880fb0116311c03884590fca30e2045c2cb10e622f43e482ef01130c5c086871080c3000c0088bc1008208a45cb8ba116221b242828b87286e45f40b68d4e80b731dc5758cbb189e0ebc1b082172125015e5718ab914ca2b22027c0030142021c0278cb316ae00c402b896b180d015e00180111966) (ReplayFast.packedGroup 6 0x1400a801d00320094a3d8074803b1acc35a804c8033001400b801b002a008c089802d01fa0084129801901da01c402680e1003a47e2010c1f5008203d402f8d9d003b152422c8322803300140168017002a008c07e801305660064043805d0732167c01f40198566094c00280170026008c089802d01fa18540f687ab0f96163c18b9208802b00641598015016600040324019802a004c002801b005a005c03686b500c60094a3d8066802b0014016801701fa005407a80b500e200740cd80191162356a00cd1eb2bd50056009801b002a136c0858024802b0014016801701fa004c01086b5002a03b41cc926f0031008600b8615000a044c01680fd289100769378012803700b400b8009003602cc010943700c1006e0168017002603ac34080fc8033185400b819b003a006200bc02d003e00e400b801b0c6e259c45d8005115600f43dc803b1ab6043c53d403d8092005a01dc01712ce22ec455801b003e00e400287b91ab62c8a01cc01f003600b418e801712ce22fc8f58042803f005c009851b003d008600083c4802f004c01281cf002e151c3328020804750dc011401b8096006c01d87570036012c01c8967117645d4002803d0076594401682dc807b080c73f802d007900e625c8038809712e401c80498a36015201dc3ef0076009421b8324807712e4011401b8972185400d8ddb00730094011c1cf002e02e42a1401b802e140c9c588bb115612e405c9281004a239426d801b00aa1752010c093004900660028072802b0acc0364013802602ac0168023002a00040e780cc802b00540168018802b00840098039117622ac4a9966b002a1b3c45e8855117e21b48f592d30c6e185401181cf0a361ea442682b310f2494c44182a90cba08b406785a90c224034434804920125354120869125663dba00cc023003203acb4d40198026008401c88bb1156254cb358015117a215495587c9117e21b430a80230a360cec0208019056e0ad4029803b11b223541b187f70096177c49e8099087d012e2c7904f1ab900ee15a82b70d9e253414e8c7f06360b2c2d4804b027e33ec352803b05e5014e30a81cf05aa060c6a281f500f6020c2c78c568033004c0108039117622ac4a9966b002a1b3c30a83fb0b1e21f46094015804200e445d9175117e21b440991eb0c6e004c30a87150046073c04d80530db600b4484890500320fec32e858f07a60234a1b8adb0a06097c82781f50146024425e845d08b2117c272825b04ae2b0400a88ad101a0ed2046c0eb155e40348a591f680a7010409880f3092a2e3a01cc021112e499441384e30a064bdc61f4021800a008c0e78053004202ec24f8039071200a2010c0a5011a04c403680a7110621ec3d88020814f163c2d0904f0099012601182b30daa18ec00986150e2a073c28d886d0092220a052c023011a00e409880130186000400986150046073c28d863b014a094c15987a906c20e2413f85e7201622c445790b1007607ac8f5886d10aa1bb415486110cb9029602080a50fb2228cb6195710695029614e805e811b04cc029c01301861854011833b021a014c053814d013d014e084812480434e7403a401380260474054802d010a494c3da92ab01c5004e01680210026237c31b875304aa014c39a818123321bd2029c0130ea6008446f863725ee138c2f1855c8027004c0a680228027014c12e80130081014e0028021011a379445e92ab00a61cda046c4e30a064bdc3944083931a1b2c0e7862900f6163c2ef8431011a5a0c06b9499038501ee31486cb05be159c0609683040207140d1401380421e8c41388bd255618dc00985e300a71ce414e8202802700140098021a86e04c40df8827117e47ac010831d00874e742624021826206fc011803900020cec2818827117a22fc43691eb0d9e146c002804309c2210c42087f71036014c9ce802080a72154020834306ce55c435880528043185c15992531106008407295f6808700142818827117648f445e88550d9e073c09e817b2cbe132422b86790bc2240c021804101be0d0a021c827117a215445f886d23d64b4c3678637039e146c42682b31106008480782a90b561842011c023009e02dc08b804300f60dbc887407b82d20f7c88b800f00ca1a740529147046e072c07c9123028e44fc874816500f63a1c074892680f7065c03d40438052008c4f8869d000a0ce2011c025008610dc011800b0202046498281930012120c20880830f0e0e4406584e30436022c069835f00cd032e0058025024e032a080c0230016010c05b81170197003c29e80090222032c318829b052a040443b4111801e019432a8025086e020c8a184430a52040c87480050f0a03f4174843e8047009402184371346138c05b9437260a0024002878501fa008c31b87570bc60b72041cac10ea20d7c5f54043804a020c08c81110086268a088d305038e072c0079491032601940048ef10906104474082a304ee429c0fa8d55226e168400c4083816e045c89a402d81e6032c1fe802d2a4e01f60758096805b032c097802d00fa020c0d18111033d020e31880cb0396003c0228d7f0746105a03ec1c7025900b6097802d019603cc0418209001e01f4096c12d034504be0a680f307fa032c097800f0346067c03781ad026e01f455e8208825f18c406580f31afe078c97a808281e7)) (q (ReplayFast.packedGroup 5 0x39240c980fa802f0004008806504ee0022003c00b0396001406c802d000e03440758ee8800f019c7058aa0800b0004002805b004a006400086bd0022071c0e5817702ae0fdc03c4003800200940278145000602dc003801b0886071c0e580db00f1001e0008003000b004402780b7004a052401789a301ba00c2001c017009e05140018025000a1cd41db86cf274222f445d87c9255645d40038729006e025449b40078002000c32280110e6a01941db86b10262002431e875b063a09cc72682cb18fe0abc15880bd05e5001602780b7002e051400380010022000c38b80650012001471988bf005a00343ab81870c860fbc13782791101001e19d8009005a027c003401b809e009400cc0b70a41005e0008015831a004400a801703960e3c03e4017800200440c680eb06f50056000814909660f7c1f180c880270e3c014400580064e8473487508007000400280ff0002004c04780a9015a0014001943700fe11640d5904f004a03dc045858f093a2962001c0030009004e0008141000b00b4002400f824605c40954005810a001400780f1015a1abc00980af0daa005409d80171b1a234a00ac0ad00021abc05786d50d9604ec0c6809d002a005e000818d013a02bca21807f0b1202a200ac5490daa1abc18b871b059e00543f48103033a05ec4e8401590aa480422b926c8027000400880af015a1b540e79695031a0c5c0b9809d25aa03248bc849b0b1e05ec37c92fb13a1003e0508005815203c4002800f015e021403b80ad03ba1f143e7829c800b001403f943701f9003e078800500fe01dc0428013001e1c6ca1b809c80271adc05782cb08ae1af4a1b85af013a1fa4ab1400f815e1b8435b82cb0a9221d43b988570f8a4e4c355858f0111001605786e100ee1adc165854909721c6422c86890d3e1f6440f829d015a1af400080af0dc201dc1658121114204e40474001800a005c00a8001003e01fa000c015002e01dc009800f002a005c05484590e32000413680af0286387c12987b5023a5492007c0590109000600d800100261a0404b801b001e00040098015002e03c400c85c9066e0cd4034811501fa0a0a00dc015002e03c400c86290026172404e86bb00361a0c0ff85cb0b72021407e951100ee0204447401b802a005c00c801300360cbc00e814301fa42fa00ec015002e01bc078401b86ea03ac00cc015002e03c400b8015002602cc00080190286019200cc6bb03fe51d41d2840d04c602fc0628297008a041c0238033026e0e7a00ac0170036001400a801d00320094010947b00ad008601680170036001400a801d00320094a3d80212ada019a010c01b002e) (q (ReplayFast.packedGroup 4 0x1e001800100220014126810502b6073c2a380510002031c05840058126000e00180070016003c006800504ba1ab49d088bd117621541998041000200440148123062e005409540058002003400380050022000c0148009062e0d741af8125065a0cac073811b02aa010406480d50b1e03bc6fd8af8801b003c006800500262fac0018025005a2abc30e8ddb009e300a009c0010016001c0028003034a00240928361004d0036005800d000e00a400080250006001c005800f0d5a004418b80170c861fbc29188bd0b1e2154064812b1a02036c06e8123002600d40044017804a000c005800f0d5a4e8445e88551a022f7a00ac58f0be9003e00080150002004400480170676003c07e40178016005c006c1630019005e004800b000603f4038826d004d002e004802509ee009427a80030016019c1af836101a600ac03a400b8002001c008837b026203aa003c025024e0004003826d0396071c0088065001600240738129002e03540b08193032215942e3876c802f00040088065000e0024139800b038e039c094811901aa02dc225824720f1002e00080ef0c66180400880050006002c03280070c3a09b40e581c7002e0344151801924c2043c45f819b17d648b4b1b881502d61e1a00cc00b07ae034a00bc1cb01b2001c77d80b7002e) (ReplayFast.packedGroup 0 0x1000601ac0018001039e00140038179023d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34949 : (runProg 6 (evenMask 217) (s34949,get4 s34949 0) p34949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h31 h64 h78 h87 h91 h94 h96 h102 h103 h106 h107 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7401 u94 94),(R u1 Z4 1)⟩,⟨Z905,Z4633,Z905,Z905⟩,⟨(R u102 Z1951 102),Z5562,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2744 117),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3829,Z7575,(R u68 Z166 68)⟩,⟨Z1099,Z5083,Z1099,Z1099⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5812 u107 107),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2922 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4174,(R Z7782 u31 31),(R u68 Z377 68)⟩,⟨(R Z1336 u94 94),Z5189,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2416 15),Z6022,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3088,Z7040,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z615 15),(R Z4365 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1659,(R (R Z5420 u91 91) u103 103),Z1659,Z1659⟩,⟨Z2649,Z6301,Z2649,Z2649⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7455 u31 31),(R u65 Z25 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4672,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1986,Z5581,Z1986,Z1986⟩,⟨(R u117 Z2781 117),Z6666,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3863,Z7616,(R u65 Z206 65)⟩,⟨(R u23 Z1130 23),(R Z5104 u103 103),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2259,Z5833,Z2259,Z2259⟩,⟨(R u121 Z2941 121),Z6914,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R Z4272 u103 103),(R (R (R Z7829 u64 64) u110 110) u128 128),Z436⟩,⟨(R Z1415 u32 32),(R Z5331 u107 107),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2458,(R Z6086 u110 110),Z2458,Z2458⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7083,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4406,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5474 u91 91) u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2677,Z6358,Z2677,Z2677⟩,⟨Z3493,Z7236,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3746,Z7480,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2053 u38 38),(R Z5730 u103 103),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6718,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3885,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u96 Z1223 96),(R Z5145 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2304,Z5849,Z2304,Z2304⟩,⟨(R u121 Z2977 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4302,(R (R Z7848 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R Z1469 u31 31),(R Z5383 u107 107),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2502 u110 110),(R Z6154 u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z758,(R Z4536 u103 103),Z758,Z758⟩,⟨Z1818,(R Z5493 u91 91),Z1818,Z1818⟩,⟨Z2701,Z6430,Z2701,Z2701⟩,⟨Z3550,Z7281,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,Z7516,(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),Z4720,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5750 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2895,Z6798,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),Z4134,(R (R Z7726 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1288,Z5172,Z1288,Z1288⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z5869,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨(R u57 Z3015 57),(R Z6998 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4345 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,Z5402,Z1518,Z1518⟩,⟨Z2599,(R Z6218 u110 110),Z2599,Z2599⟩,⟨Z3335,(R (R Z7172 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R Z4600 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z5534 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,Z7340,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7423,(R u1 Z11 1)⟩,⟨Z914,Z4641,Z914,Z914⟩,⟨(R u102 Z1963 102),Z5567,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2749 117),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3833,Z7581,(R u68 Z170 68)⟩,⟨Z1105,Z5087,Z1105,Z1105⟩,⟨Z2196,(R Z5816 u107 107),Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4179,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5313 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2420 15),Z6034,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3098,Z7050,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z634 78),(R Z4380 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),(R Z5425 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6318,Z2662,Z2662⟩,⟨Z3420,(R (R Z7214 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4677,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,Z5585,Z1998,Z1998⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6682,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R (R Z7626 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R (R u23 Z1154 23) u31 31),Z5109,(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨(R u106 Z2279 106),Z5837,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2945 121),(R Z6923 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4283,Z7834,(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1420 u32 32),Z5335,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2465,(R (R Z6100 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3178,Z7096,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z709 15),Z4414,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1765,(R (R Z5478 u91 91) u107 107),Z1765,Z1765⟩,⟨Z2683,Z6378,Z2683,Z2683⟩,⟨Z3527,Z7246,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,Z7486,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4701,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z2068 102),(R Z5734 u103 103),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2833 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u102 Z270 102),(R Z3915 u91 91),(R (R Z7681 u64 64) u128 128),(R u102 Z270 102)⟩,⟨Z1235,(R Z5158 u107 107),Z1235,Z1235⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R u121 Z2981 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4306,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1473 u31 31),(R Z5389 u107 107),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6170,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3256,(R (R Z7127 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z797 78),(R Z4541 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1828 4),(R Z5497 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,(R (R Z6446 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3566,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R (R Z7527 u94 94) u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4724,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),(R Z5793 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2906 u128 128),(R Z6809 u31 31),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4158,(R (R Z7731 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1301,Z5176,Z1301,Z1301⟩,⟨Z2404,Z5954,Z2404,Z2404⟩,⟨(R (R Z3050 u91 91) u107 107),(R (R (R Z7008 u31 31) u64 64) u128 128),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4352 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1583 96),Z5406,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2609,(R (R Z6232 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3351,(R Z7184 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z869,(R Z4608 u107 107),Z869,Z869⟩,⟨(R u68 Z1864 68),(R Z5538 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),(R Z6494 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3593,(R (R Z7353 u31 31) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,Z7431,(R u1 Z15 1)⟩,⟨(R u23 Z922 23),Z4648,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5571,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2753,Z6634,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),Z3840,(R (R Z7588 u31 31) u94 94),(R u68 Z174 68)⟩,⟨Z1118,(R Z5094 u91 91),Z1118,Z1118⟩,⟨Z2209,Z5821,Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z6895,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4185,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1364 u31 31),(R Z5320 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6046,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨(R Z3103 u128 128),Z7068,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4394,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,(R Z5429 u91 91),Z1712,Z1712⟩,⟨Z2667,(R Z6334 u110 110),Z2667,Z2667⟩,⟨Z3465,Z7221,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z7468,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4682,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,(R (R Z5721 u103 103) u107 107),Z2030,Z2030⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z225,Z3877,(R Z7633 u94 94),Z225⟩,⟨(R u23 Z1185 23),Z5113,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u106 Z2284 106),Z5841,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z2950 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4290,(R Z7838 u110 110),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1435,Z5339,Z1435,Z1435⟩,⟨(R Z2475 u64 64),Z6114,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3182 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4517 u103 103) u107 107),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,(R Z5484 u91 91),Z1787,Z1787⟩,⟨Z2693,(R (R Z6398 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3536,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R Z7492 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4709,Z1023,Z1023⟩,⟨Z2073,(R Z5741 u103 103),Z2073,Z2073⟩,⟨Z2859,Z6749,Z2859,Z2859⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z3962,(R Z7689 u94 94),(R u23 (R u15 Z301 15) 23)⟩,⟨(R u57 Z1250 57),(R Z5163 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2342 u110 110),Z5858,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3001 57),Z6975,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R (R Z4325 u91 91) u103 103),Z546,Z546⟩,⟨(R Z1495 u94 94),Z5394,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6184,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3260 u128 128),Z7145,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4545 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R Z5501 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,Z6466,Z2713,Z2713⟩,⟨Z3574,(R Z7298 u31 31),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R (R Z7551 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1081,Z4732,Z1081,Z1081⟩,⟨(R u106 Z2176 106),(R Z5798 u107 107),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2910 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4163,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R u4 Z353 4)⟩,⟨Z1311,Z5180,Z1311,Z1311⟩,⟨(R u15 Z2408 15),Z5974,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3072,(R (R Z7026 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),(R Z4356 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1640 96),Z5410,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2623,(R Z6254 u94 94),Z2623,Z2623⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩,⟨⟨Z887,(R Z4613 u107 107),Z887,Z887⟩,⟨(R u53 Z1887 53),(R Z5551 u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),(R Z6518 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3599,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z7443 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z941,Z4662,Z941,Z941⟩,⟨(R (R u102 Z1976 102) u110 110),Z5577,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3859,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z181 1)⟩,⟨Z1125,(R Z5098 u91 91),Z1125,Z1125⟩,⟨Z2215,Z5826,Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R Z6907 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4256 u91 91),(R (R Z7817 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1397,(R Z5324 u91 91),Z1397,Z1397⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6074,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7072 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4401,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u106 Z1740 106),(R (R Z5458 u91 91) u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2672,(R (R Z6348 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3472,(R Z7228 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,Z7476,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2039,(R Z5725 u103 103),Z2039,Z2039⟩,⟨(R u53 Z2809 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3881,(R (R Z7642 u64 64) u128 128),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R Z5141 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨(R u121 Z2973 121),(R Z6937 u31 31),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4294,(R Z7843 u110 110),(R u106 Z482 106)⟩,⟨(R Z1444 u91 91),(R Z5370 u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2485,(R Z6130 u94 94),Z2485,Z2485⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7112,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4529 u103 103),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R Z1814 u103 103),(R Z5488 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2697,(R Z6414 u31 31),Z2697,Z2697⟩,⟨Z3542,(R (R Z7271 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3782,(R Z7502 u94 94),(R u4 Z144 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4714,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u57 Z2095 57),(R Z5745 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),(R (R Z6763 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4127,(R (R Z7711 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1271 121),Z5168,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨(R u57 Z3011 57),(R Z6982 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4336 u91 91) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,Z5398,Z1499,Z1499⟩,⟨Z2576,(R Z6194 u94 94),Z2576,Z2576⟩,⟨Z3321,(R (R Z7162 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R Z4552 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5506 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,(R Z6478 u110 110),Z2717,Z2717⟩,⟨Z3579,(R (R Z7306 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R (R Z7565 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1091,(R Z5079 u107 107),Z1091,Z1091⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5803 u107 107),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2917 57),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4169,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z367 68)⟩,⟨Z1316,Z5184,Z1316,Z1316⟩,⟨Z2412,Z6002,Z2412,Z2412⟩,⟨Z3076,Z7034,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z592 68),(R Z4360 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5414,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩,⟨Z3376,Z7195,Z3376,Z3376⟩⟩,⟨⟨Z897,Z4624,Z897,Z897⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5556 u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2740 117),(R Z6542 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3613,(R Z7392 u110 110),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R Z7410 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z908,Z4637,Z908,Z908⟩,⟨(R u102 Z1954 102),Z5563,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2745 117),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3830,Z7576,(R u68 Z167 68)⟩,⟨Z1100,Z5084,Z1100,Z1100⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5813 u107 107),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4175,(R (R Z7783 u31 31) u110 110),(R u68 Z378 68)⟩,⟨(R Z1337 u94 94),Z5190,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u15 Z2417 15),(R (R Z6026 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3092,Z7041,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z631 78),(R Z4366 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),(R (R Z5422 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6302,Z2659,Z2659⟩,⟨Z3415,(R (R Z7201 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3721,(R Z7456 u31 31),(R u65 Z26 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4673,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1990,Z5582,Z1990,Z1990⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z6670 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3864,(R (R Z7617 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u23 Z1135 23),(R Z5106 u107 107),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2264 u42 42),Z5834,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2942 121),Z6915,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4277 u107 107),(R (R Z7831 u64 64) u128 128),Z440⟩,⟨(R Z1417 u32 32),Z5332,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2459,Z6092,Z2459,Z2459⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7087,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4408,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u102 Z1750 102),(R (R Z5475 u91 91) u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2678,(R Z6362 u94 94),Z2678,Z2678⟩,⟨Z3495,(R (R Z7237 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3747,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4696,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2055,(R Z5731 u103 103),Z2055,Z2055⟩,⟨(R u53 Z2820 53),Z6719,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3886,(R (R Z7666 u64 64) u128 128),(R u102 Z264 102)⟩,⟨(R u96 Z1226 96),(R Z5146 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2313,Z5850,Z2313,Z2313⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6946,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4303,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u15 Z506 15)⟩,⟨(R Z1470 u31 31),(R Z5386 u107 107),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6162,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7118 u94 94),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4537 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1822 4),(R Z5494 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2703,(R Z6434 u110 110),Z2703,Z2703⟩,⟨Z3551,(R (R Z7282 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,(R (R Z7521 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u117 Z1058 117),Z4721,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5752 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2898,Z6803,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z340 4),(R Z4146 u103 103),(R Z7727 u110 110),(R u4 Z340 4)⟩,⟨Z1289,Z5173,Z1289,Z1289⟩,⟨Z2401,Z5870,Z2401,Z2401⟩,⟨(R u121 Z3026 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4346 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5403,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2602,Z6226,Z2602,Z2602⟩,⟨Z3337,Z7173,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R Z4601 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z5535 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3586,(R (R Z7342 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7424 u94 94),(R u1 Z12 1)⟩,⟨Z915,Z4642,Z915,Z915⟩,⟨(R u102 Z1966 102),Z5568,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2750 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3835,Z7582,(R u68 Z171 68)⟩,⟨Z1108,(R Z5088 u91 91),Z1108,Z1108⟩,⟨Z2198,Z5817,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6884,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4180,(R (R Z7791 u31 31) u110 110),(R u1 Z392 1)⟩,⟨Z1343,(R (R Z5316 u91 91) u103 103),Z1343,Z1343⟩,⟨(R u15 Z2421 15),Z6036,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3099 u128 128),Z7051,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4388 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),(R Z5426 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z6322,Z2663,Z2663⟩,⟨Z3422,Z7215,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7462,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4678,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R u117 Z2786 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R Z7627 u110 110),(R u65 Z214 65)⟩,⟨(R (R u23 Z1155 23) u31 31),Z5110,(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨(R u106 Z2280 106),Z5838,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2946,Z6925,Z2946,Z2946⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4284,Z7835,(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1431 96),Z5336,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2467,Z6102,Z2467,Z2467⟩,⟨(R Z3179 u64 64),(R Z7098 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4416,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1770,(R (R Z5479 u91 91) u107 107),Z1770,Z1770⟩,⟨Z2684,Z6382,Z2684,Z2684⟩,⟨Z3530,(R (R Z7247 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R (R Z7487 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2070 102),(R Z5735 u103 103),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2834 117),Z6736,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z3930 u103 103),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u57 Z1239 57),(R Z5159 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,Z5855,Z2321,Z2321⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6963,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4310,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1484,Z5390,Z1484,Z1484⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6174,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3257,(R Z7131 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4542 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1831 4),(R Z5498 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,(R (R Z6448 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3568,Z7290,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R Z7528 u94 94),(R u4 Z154 4)⟩,⟨(R Z1070 u87 87),Z4725,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2164 106),(R Z5794 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2907 u128 128),Z6810,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4160,(R (R Z7732 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1302,Z5177,Z1302,Z1302⟩,⟨(R u15 Z2405 15),Z5962,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3052,(R (R Z7015 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z580 68),(R Z4353 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5407,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2610,Z6234,Z2610,Z2610⟩,⟨Z3352,(R (R Z7187 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z875,(R Z4609 u107 107),Z875,Z875⟩,⟨Z1871,(R Z5539 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2731 53),(R Z6498 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3594,(R Z7359 u94 94),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R (R Z7433 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u23 Z928 23),Z4652,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u102 Z1973 102),Z5572,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2754 53),(R Z6638 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,Z3841,(R Z7590 u94 94),Z175⟩,⟨Z1121,(R Z5095 u91 91),Z1121,Z1121⟩,⟨Z2210,Z5822,Z2210,Z2210⟩,⟨(R u121 Z2934 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4186,(R (R Z7802 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1366 u31 31),(R Z5321 u91 91),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6050,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨(R Z3104 u128 128),Z7069,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4396,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5430 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2668,Z6342,Z2668,Z2668⟩,⟨Z3467,Z7224,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7473 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z4683,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2035,(R (R Z5722 u103 103) u107 107),Z2035,Z2035⟩,⟨Z2806,(R (R Z6705 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z228,Z3878,Z7637,Z228⟩,⟨(R u23 Z1186 23),Z5114,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2285,Z5842,Z2285,Z2285⟩,⟨(R u57 Z2951 57),Z6933,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4291,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u106 Z476 106)⟩,⟨Z1436,(R Z5365 u103 103),Z1436,Z1436⟩,⟨(R Z2477 u64 64),Z6118,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3183,Z7107,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4520 u103 103) u107 107),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1788,(R Z5485 u91 91),Z1788,Z1788⟩,⟨Z2694,(R (R Z6400 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3538,(R (R Z7261 u31 31) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,Z7494,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4710,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2076,(R Z5742 u103 103),Z2076,Z2076⟩,⟨Z2875,Z6750,Z2875,Z2875⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3970,(R Z7691 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1251 57),(R Z5164 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2344 u110 110),Z5860,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3002 57),Z6976,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4326 u91 91) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),Z5395,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6186,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3261 u128 128),Z7150,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4546 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R Z5503 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,Z6468,Z2714,Z2714⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,(R (R Z7556 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1087,(R Z5073 u91 91),Z1087,Z1087⟩,⟨(R u106 Z2177 106),(R Z5799 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2911 u128 128),(R Z6829 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4164,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨Z1312,Z5181,Z1312,Z1312⟩,⟨Z2409,Z5978,Z2409,Z2409⟩,⟨(R Z3073 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4357 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1649 96),Z5411,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2632,Z6266,Z2632,Z2632⟩,⟨Z3359,(R Z7192 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z4614 u107 107),Z888,Z888⟩,⟨(R u53 Z1888 53),(R Z5552 u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3601,(R (R Z7382 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R (R Z7444 u31 31) u94 94),(R u65 Z22 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4664,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1981,Z5578,Z1981,Z1981⟩,⟨(R u53 Z2760 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3860,(R Z7597 u31 31),(R u1 Z182 1)⟩,⟨(R Z1126 u94 94),(R Z5099 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u121 Z2938 121),(R Z6908 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R (R Z7822 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1398,(R Z5325 u91 91),Z1398,Z1398⟩,⟨Z2454,Z6076,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7076,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4402,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5460 u91 91) u103 103),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2673,Z6350,Z2673,Z2673⟩,⟨Z3488,Z7232,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,Z7477,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2040,(R Z5726 u103 103),Z2040,Z2040⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z6712 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3882,(R Z7646 u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 Z1219 96),(R Z5142 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2299,Z5846,Z2299,Z2299⟩,⟨(R u121 Z2974 121),(R Z6942 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4296,(R Z7844 u110 110),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1447,(R Z5371 u103 103),Z1447,Z1447⟩,⟨Z2487,(R Z6134 u31 31),Z2487,Z2487⟩,⟨(R (R Z3209 u94 94) u110 110),Z7113,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4530 u103 103),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R Z1815 u107 107),(R Z5490 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2698,Z6422,Z2698,Z2698⟩,⟨Z3543,(R Z7274 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3783,Z7509,(R u4 Z145 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z4716,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u57 Z2099 57),(R Z5747 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2882,(R (R Z6778 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4128,(R (R Z7717 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1279 121),Z5169,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2351,Z5865,Z2351,Z2351⟩,⟨(R u57 Z3012 57),Z6990,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4337 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,Z5399,Z1505,Z1505⟩,⟨Z2581,Z6206,Z2581,Z2581⟩,⟨Z3327,(R Z7168 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z843 65),(R Z4592 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z5507 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,Z6484,Z2718,Z2718⟩,⟨Z3581,(R (R Z7319 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R Z7566 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1093,Z5080,Z1093,Z1093⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5807 u107 107),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2918 57),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4170,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u68 Z371 68)⟩,⟨Z1322,Z5185,Z1322,Z1322⟩,⟨Z2413,Z6006,Z2413,Z2413⟩,⟨(R Z3077 u64 64),(R (R Z7035 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z599,(R Z4361 u91 91),Z599,Z599⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5415,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2639,(R (R Z6290 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩,⟨⟨Z899,Z4625,Z899,Z899⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5557 u107 107),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2741 117),(R Z6546 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3620,(R (R Z7396 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7421,(R u1 Z8 1)⟩,⟨Z911,Z4638,Z911,Z911⟩,⟨(R u102 Z1957 102),Z5564,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2747 117),(R Z6574 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3831,(R (R Z7577 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1101,Z5085,Z1101,Z1101⟩,⟨Z2191,(R Z5814 u107 107),Z2191,Z2191⟩,⟨(R u57 Z2927 57),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4177,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1338,Z5191,Z1338,Z1338⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3093,Z7042,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z632 78),(R Z4368 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),(R Z5423 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z6306,Z2660,Z2660⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z7457 u31 31) u110 110),(R u65 Z27 65)⟩,⟨Z970,Z4674,Z970,Z970⟩,⟨Z1995,Z5583,Z1995,Z1995⟩,⟨(R u117 Z2783 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,Z7621,(R u65 Z208 65)⟩,⟨(R (R u23 Z1151 23) u31 31),Z5107,(R (R u23 Z1151 23) u31 31),(R (R u23 Z1151 23) u31 31)⟩,⟨(R Z2266 u42 42),Z5835,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2943 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4281,(R (R Z7832 u64 64) u128 128),(R (R Z462 u14 14) u42 42)⟩,⟨Z1418,Z5333,Z1418,Z1418⟩,⟨Z2461,Z6094,Z2461,Z2461⟩,⟨Z3158,Z7089,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z706 15),Z4409,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 Z1752 106),(R (R Z5476 u91 91) u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2680,(R Z6366 u31 31),Z2680,Z2680⟩,⟨Z3498,(R Z7238 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R Z7483 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4697,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2056 u38 38),(R Z5732 u103 103),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6720,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3910,(R (R Z7672 u64 64) u128 128),(R u78 Z268 78)⟩,⟨(R u96 Z1228 96),(R Z5147 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2316,Z5851,Z2316,Z2316⟩,⟨(R u121 Z2979 121),Z6947,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4304,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u15 Z512 15)⟩,⟨(R Z1471 u31 31),(R Z5387 u107 107),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6166 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7122,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4538 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),(R Z5495 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z6440,Z2704,Z2704⟩,⟨Z3563,(R (R Z7286 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3791,(R (R Z7522 u31 31) u94 94),(R u4 Z150 4)⟩,⟨(R u117 Z1059 117),Z4722,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5789 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2901,(R (R Z6805 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),(R Z4153 u107 107),(R Z7728 u110 110),(R u4 Z341 4)⟩,⟨Z1299,Z5174,Z1299,Z1299⟩,⟨Z2402,Z5871,Z2402,Z2402⟩,⟨(R u121 Z3027 121),(R (R Z7005 u31 31) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4348 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5404,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2607,(R (R Z6229 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3339,(R Z7179 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4602 u107 107),Z859,Z859⟩,⟨(R u68 Z1862 68),(R Z5536 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3589,Z7351,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R Z7425 u31 31),(R u1 Z13 1)⟩,⟨Z916,Z4644,Z916,Z916⟩,⟨(R u102 Z1969 102),Z5569,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2751 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3837,Z7586,(R u68 Z172 68)⟩,⟨Z1114,(R (R Z5091 u91 91) u103 103),Z1114,Z1114⟩,⟨Z2204,Z5819,Z2204,Z2204⟩,⟨(R u121 Z2931 121),Z6888,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),(R u1 Z398 1)⟩,⟨Z1349,(R (R Z5318 u91 91) u107 107),Z1349,Z1349⟩,⟨Z2430,Z6038,Z2430,Z2430⟩,⟨(R Z3100 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z644,Z4390,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5427 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6326,Z2665,Z2665⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,Z7466,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z4680,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2002,(R (R Z5717 u103 103) u107 107),Z2002,Z2002⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6686 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R (R Z7631 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨(R u106 Z2281 106),Z5839,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2947 57),(R Z6928 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4286,(R (R Z7836 u64 64) u128 128),(R u78 Z467 78)⟩,⟨(R u96 Z1432 96),Z5337,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2469,Z6106,Z2469,Z2469⟩,⟨(R Z3180 u64 64),Z7099,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4417,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1776,(R Z5481 u91 91),Z1776,Z1776⟩,⟨Z2689,(R Z6386 u110 110),Z2689,Z2689⟩,⟨Z3531,(R (R Z7248 u31 31) u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z4704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z2071 102),(R Z5736 u103 103),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2843 117),Z6742,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R Z3938 u107 107),(R (R Z7686 u64 64) u128 128),Z281⟩,⟨(R u57 Z1242 57),(R Z5161 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z5856,Z2334,Z2334⟩,⟨Z2999,(R (R Z6970 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4314 u91 91),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1485,Z5391,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6178,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3258 u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4543 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1833 4),(R Z5499 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z6450,Z2709,Z2709⟩,⟨Z3570,(R (R Z7291 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z156 4)⟩,⟨Z1076,Z4729,Z1076,Z1076⟩,⟨(R u106 Z2166 106),(R Z5795 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2908,(R (R Z6817 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),Z4161,(R (R Z7736 u31 31) u94 94),(R u4 Z351 4)⟩,⟨Z1305,Z5178,Z1305,Z1305⟩,⟨Z2406,Z5966,Z2406,Z2406⟩,⟨Z3061,Z7019,Z3061,Z3061⟩⟩,⟨⟨(R u68 Z581 68),(R Z4354 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1637 96),Z5408,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3353,Z7188,Z3353,Z3353⟩⟩,⟨⟨Z882,(R Z4611 u107 107),Z882,Z882⟩,⟨(R u53 Z1883 53),(R Z5540 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2732 53),Z6506,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3595,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z7434 u94 94),(R u1 Z18 1)⟩,⟨(R u23 Z930 23),Z4653,(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5573,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2755 53),Z6642,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R Z7592 u94 94),(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),(R Z5096 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z5823,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z6902,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4188,(R (R Z7811 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1367 u31 31),(R Z5322 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6052,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4398,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1736 u42 42),(R (R (R Z5455 u91 91) u103 103) u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2670,(R (R Z6345 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3470,(R (R Z7226 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7474,Z35⟩,⟨(R u4 Z987 4),Z4684,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2036,(R (R Z5723 u103 103) u107 107),Z2036,Z2036⟩,⟨(R u53 Z2807 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,Z7640,(R Z249 u14 14)⟩,⟨(R u23 Z1189 23),(R (R Z5139 u103 103) u107 107),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2287,Z5843,Z2287,Z2287⟩,⟨(R u57 Z2953 57),Z6934,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4292,(R (R Z7841 u64 64) u128 128),(R u78 Z478 78)⟩,⟨(R u96 Z1438 96),(R Z5366 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2478 u64 64),Z6122,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7108 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4524 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1789,(R Z5486 u91 91),Z1789,Z1789⟩,⟨Z2695,Z6402,Z2695,Z2695⟩,⟨Z3539,(R Z7262 u31 31),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4711,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2081 u103 103),(R Z5743 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2878,Z6751,Z2878,Z2878⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4125,(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),Z5165,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2345 u110 110),Z5862,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3003 57),Z6979,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4328 u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),Z5396,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6188,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3263,(R (R Z7151 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z811,(R Z4548 u103 103),Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z5504 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z6470,Z2715,Z2715⟩,⟨Z3577,(R Z7303 u110 110),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R (R Z7560 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1088,Z5074,Z1088,Z1088⟩,⟨(R u106 Z2178 106),(R Z5800 u107 107),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2914 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4166,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z365 68)⟩,⟨Z1313,Z5182,Z1313,Z1313⟩,⟨(R u15 Z2410 15),Z5982,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3074 u64 64),(R Z7031 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4358 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5412,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2633,Z6270,Z2633,Z2633⟩,⟨Z3373,(R Z7193 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z892,(R Z4616 u107 107),Z892,Z892⟩,⟨(R u53 Z1891 53),(R Z5554 u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3602,(R (R Z7387 u64 64) u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7450 u94 94),(R u65 Z23 65)⟩,⟨(R Z966 u87 87),Z4666,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1982,Z5579,Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z6654,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R (R Z7601 u31 31) u110 110),(R u1 Z186 1)⟩,⟨(R Z1127 u94 94),(R Z5100 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z5830,Z2248,Z2248⟩,⟨(R u121 Z2939 121),Z6910,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4269 u103 103),(R (R Z7826 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1403,(R Z5326 u91 91),Z1403,Z1403⟩,⟨Z2455,Z6078,Z2455,Z2455⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7080,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4403,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u102 Z1744 102),(R (R Z5461 u91 91) u103 103),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,Z6351,Z2674,Z2674⟩,⟨Z3489,(R Z7234 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3743,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,(R Z5728 u103 103),Z2047,Z2047⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3883,(R Z7649 u94 94),(R u78 Z256 78)⟩,⟨Z1221,(R Z5143 u103 103),Z1221,Z1221⟩,⟨Z2300,Z5847,Z2300,Z2300⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6943,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,Z4298,(R (R (R Z7845 u64 64) u110 110) u128 128),Z493⟩,⟨Z1453,(R Z5372 u103 103),Z1453,Z1453⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3211,(R Z7114 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4532 u103 103),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5491 u91 91),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2699,Z6424,Z2699,Z2699⟩,⟨Z3547,Z7276,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R (R Z7511 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),Z4717,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2100 57),(R Z5748 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2883 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),Z7721,Z334⟩,⟨(R u121 Z1280 121),Z5170,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z5866,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u57 Z3013 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4340 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨Z2582,Z6210,Z2582,Z2582⟩,⟨Z3331,(R (R (R Z7169 u64 64) u110 110) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z4596 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z5508 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6486,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3582,Z7329,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,Z7567,(R u68 Z164 68)⟩,⟨Z1094,Z5081,Z1094,Z1094⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5809 u107 107),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2920 57),Z6866,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4172,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z372 68)⟩,⟨Z1328,Z5187,Z1328,Z1328⟩,⟨(R u15 Z2414 15),Z6010,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3086,(R (R Z7036 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z612 15),(R Z4362 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5416,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2645,Z6294,Z2645,Z2645⟩,⟨Z3380,(R Z7198 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z901,Z4629,Z901,Z901⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),(R (R Z6554 u94 94) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3632,(R (R Z7397 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R (R Z7422 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z913,Z4640,Z913,Z913⟩,⟨(R u102 Z1962 102),Z5566,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2748 117),(R Z6578 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3832,(R Z7578 u94 94),(R u68 Z169 68)⟩,⟨Z1103,Z5086,Z1103,Z1103⟩,⟨Z2194,(R Z5815 u107 107),Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,Z4178,(R (R Z7787 u31 31) u110 110),Z387⟩,⟨(R Z1339 u94 94),Z5192,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2419 15),Z6033,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3094,Z7047,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z633 78),(R Z4378 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1668 1),(R Z5424 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,(R Z6310 u94 94),Z2661,Z2661⟩,⟨Z3418,(R Z7205 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R Z7458 u31 31),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1996,Z5584,Z1996,Z1996⟩,⟨(R u117 Z2784 117),(R Z6674 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R (R Z7622 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R (R u23 Z1153 23) u31 31),Z5108,(R (R u23 Z1153 23) u31 31),(R (R u23 Z1153 23) u31 31)⟩,⟨(R Z2268 u42 42),Z5836,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2944 121),Z6917,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4282,(R Z7833 u110 110),(R Z464 u42 42)⟩,⟨(R Z1419 u32 32),Z5334,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2463,(R (R Z6098 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3177,(R (R Z7094 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z707 15),Z4412,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5477 u91 91) u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2681,Z6374,Z2681,Z2681⟩,⟨Z3505,Z7245,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R (R Z7485 u64 64) u110 110) u128 128),Z88⟩,⟨(R u68 Z1012 68),Z4700,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z2067 102),(R Z5733 u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6721 u94 94),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z3914 u91 91),(R (R Z7677 u64 64) u128 128),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1231 u87 87),(R Z5157 u107 107),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2318,Z5852,Z2318,Z2318⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6949 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z517,Z4305,(R (R Z7852 u64 64) u128 128),Z517⟩,⟨Z1472,(R Z5388 u107 107),Z1472,Z1472⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6168 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3237 u31 31),Z7126,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4540 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1827 4),(R Z5496 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,Z6442,Z2705,Z2705⟩,⟨Z3564,(R Z7287 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3792,(R Z7525 u94 94),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),Z4723,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z5792 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,(R Z6808 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z345 4),(R Z4156 u107 107),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u4 Z345 4)⟩,⟨Z1300,Z5175,Z1300,Z1300⟩,⟨Z2403,Z5872,Z2403,Z2403⟩,⟨(R u121 Z3036 121),(R Z7006 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4349 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5405,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2608,(R (R Z6230 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨Z864,(R Z4605 u107 107),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5537 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z6493 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3591,(R (R Z7352 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R Z7430 u110 110),(R u1 Z14 1)⟩,⟨Z917,Z4646,Z917,Z917⟩,⟨(R (R u102 Z1971 102) u110 110),Z5570,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2752 117),Z6630,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3839,(R (R Z7587 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z5093 u91 91) u107 107),Z1115,Z1115⟩,⟨Z2207,Z5820,Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z6889,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4184,(R (R (R Z7795 u31 31) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1363 u31 31),(R Z5319 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2448 u103 103) u107 107),Z6042,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨(R Z3101 u128 128),(R (R Z7067 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4392,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1706,(R Z5428 u91 91),Z1706,Z1706⟩,⟨Z2666,Z6330,Z2666,Z2666⟩,⟨Z3462,(R Z7217 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R (R Z7467 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z4681,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2003,(R (R Z5718 u103 103) u107 107),Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R (R Z7632 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u23 Z1183 23),Z5112,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u106 Z2282 106),Z5840,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2948 57),Z6929,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4289,(R Z7837 u110 110),(R u78 Z472 78)⟩,⟨(R u96 Z1433 96),Z5338,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2472,Z6110,Z2472,Z2472⟩,⟨(R Z3181 u64 64),Z7105,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4420,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1782,(R Z5482 u91 91),Z1782,Z1782⟩,⟨Z2690,Z6394,Z2690,Z2690⟩,⟨Z3534,(R Z7254 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R Z7491 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z4706,Z1018,Z1018⟩,⟨(R u102 Z2072 102),(R Z5737 u103 103),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z6747 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),Z3954,(R (R Z7687 u64 64) u128 128),(R u23 (R u15 Z289 15) 23)⟩,⟨(R u57 Z1248 57),(R Z5162 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z5857,Z2336,Z2336⟩,⟨(R u57 Z3000 57),(R Z6972 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4316 u91 91),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1487,Z5393,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3259 u128 128),(R (R (R Z7144 u31 31) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4544 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1834 4),(R Z5500 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,(R Z6458 u31 31),Z2710,Z2710⟩,⟨Z3572,(R (R Z7292 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R (R (R Z7538 u31 31) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1078,Z4730,Z1078,Z1078⟩,⟨(R u106 Z2171 106),(R Z5797 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2909 u128 128),Z6826,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4162,(R (R Z7738 u31 31) u94 94),(R u4 Z352 4)⟩,⟨Z1310,Z5179,Z1310,Z1310⟩,⟨Z2407,Z5970,Z2407,Z2407⟩,⟨Z3068,(R (R Z7021 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z583 68),(R Z4355 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1638 96),Z5409,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z6246,Z2613,Z2613⟩,⟨Z3355,Z7190,Z3355,Z3355⟩⟩,⟨⟨Z885,(R Z4612 u107 107),Z885,Z885⟩,⟨(R u53 Z1885 53),(R Z5541 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6510,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R Z7367 u31 31),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7442,(R u65 Z20 65)⟩,⟨(R u23 Z935 23),Z4656,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5576,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R Z7594 u94 94),(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),(R Z5097 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2214,Z5824,Z2214,Z2214⟩,⟨(R u121 Z2936 121),Z6905,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u91 91),(R (R Z7816 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1394,(R Z5323 u91 91),Z1394,Z1394⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),Z6058,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4400,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5457 u91 91) u103 103),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2671,(R (R Z6346 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3471,Z7227,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R Z7475 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4685,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2038,(R (R Z5724 u103 103) u107 107),Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3880,Z7641,(R (R Z250 u14 14) u38 38)⟩,⟨(R u23 Z1192 23),(R Z5140 u103 103),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z2293 u107 107),Z5844,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R u57 Z2955 57),(R Z6936 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4293,(R (R Z7842 u64 64) u128 128),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1439 96),(R Z5369 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2479 u64 64),Z6126,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7111,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4528 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5487 u91 91),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2696,Z6406,Z2696,Z2696⟩,⟨Z3540,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,Z7501,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z4712,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z2083,(R Z5744 u103 103),Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z6761,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4126,(R (R (R Z7704 u31 31) u64 64) u128 128),(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1270 121),Z5166,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2346 u110 110),Z5863,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3010 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4333 u91 91) u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),Z5397,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2560,Z6190,Z2560,Z2560⟩,⟨Z3317,Z7161,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4549 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5505 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,Z6474,Z2716,Z2716⟩,⟨Z3578,Z7304,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u68 Z161 68)⟩,⟨Z1090,(R Z5077 u103 103),Z1090,Z1090⟩,⟨(R u106 Z2182 106),(R Z5801 u107 107),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2916 57),(R Z6845 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4168,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨Z1314,Z5183,Z1314,Z1314⟩,⟨(R u15 Z2411 15),Z5986,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3075 u64 64),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4359 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5413,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2634,(R Z6278 u110 110),Z2634,Z2634⟩,⟨Z3375,Z7194,Z3375,Z3375⟩⟩,⟨⟨Z895,(R Z4620 u107 107),Z895,Z895⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5555 u107 107),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2739 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3603,(R (R Z7391 u64 64) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4670,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1984,Z5580,Z1984,Z1984⟩,⟨(R u117 Z2780 117),(R Z6658 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,(R (R (R Z7604 u31 31) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1128 u94 94),(R Z5101 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2249,Z5832,Z2249,Z2249⟩,⟨(R u121 Z2940 121),(R Z6913 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4270 u103 103),(R Z7827 u110 110),(R u65 Z431 65)⟩,⟨Z1404,(R Z5329 u103 103),Z1404,Z1404⟩,⟨Z2456,Z6082,Z2456,Z2456⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4404,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u106 Z1746 106),(R (R Z5462 u91 91) u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2675,Z6354,Z2675,Z2675⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3745,(R Z7479 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2052 u38 38),(R Z5729 u103 103),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2818 53),Z6717,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3884,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u78 Z262 78)⟩,⟨(R u96 Z1222 96),(R Z5144 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2302,Z5848,Z2302,Z2302⟩,⟨(R u121 Z2976 121),Z6944,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4301,(R (R Z7847 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1455,(R Z5382 u107 107),Z1455,Z1455⟩,⟨Z2498,Z6146,Z2498,Z2498⟩,⟨(R Z3232 u64 64),Z7115,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4533 u103 103),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5492 u91 91),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2700,Z6426,Z2700,Z2700⟩,⟨Z3548,(R (R Z7277 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R Z7512 u94 94),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z4718,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2102 57),(R Z5749 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2892,Z6793,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z335 4),(R Z4132 u91 91),(R (R Z7722 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z5171,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2372 u14 14) u38 38),Z5868,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u57 Z3014 57),(R (R Z6992 u31 31) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4344 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z5401,Z1509,Z1509⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3333,(R (R Z7171 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R Z4597 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z5533 u103 103) u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3583,(R (R Z7331 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,Z7572,(R u68 Z165 68)⟩,⟨Z1098,Z5082,Z1098,Z1098⟩,⟨(R u106 Z2186 106),(R Z5811 u107 107),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2921 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4173,(R (R (R Z7781 u31 31) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1335 u94 94),Z5188,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2415,(R Z6014 u110 110),Z2415,Z2415⟩,⟨Z3087,Z7038,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z614 15),(R Z4364 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5417,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2646,Z6298,Z2646,Z2646⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z903,Z4632,Z903,Z903⟩,⟨(R u117 Z1917 117),Z5561,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34949 ok34949)
