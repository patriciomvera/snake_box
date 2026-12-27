import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s38813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 140750106181670) (lf 90117)) (node (lf 12013838499) (lf 1089656) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 139651802185806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 65427989127239) (lf 124807858847814) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1646745) (lf 3359055) (lf 127555966140478) (lf 1646745)) (node (lf 11611234443) (lf 7600869300864496861228) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 1135026961187274842) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 3375481) (lf 140753059414120) (lf 1543675923)) (node (lf 3959840803) (lf 112162266251316) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 124807187382286) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 846773496901402644) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 139650460008506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587355) (lf 1022425977802244128) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902529118) (lf 1153011675298037792) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204359) (lf 3326247) (lf 999902483181191216) (lf 1204359)) (node (lf 125905692598437) (lf 1135026961187028997) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 1035941172046774350) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 124808529051710) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3277145) (lf 140752388063326) (lf 13624270987)) (node (lf 103915728511147) (lf 112161729380396) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945487) (lf 9298194966416557129828) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676909) (lf 1153043559793541132) (lf 15906676909) (lf 15906676909))) (node (node (lf 3556941843) (lf 3383707) (lf 3556941843) (lf 3556941843)) (node (lf 1387139475112869924) (lf 131953475846196) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901657) (lf 124807187431444) (lf 8120901657) (lf 8120901657)) (node (lf 2023603) (lf 1153035863748902932) (lf 2023603) (lf 2023603))) (node (node (lf 10805747853) (lf 1135009369739460666) (lf 10805747853) (lf 10805747853)) (node (lf 139100905971885) (lf 1135009369001230394) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025179345) (lf 1022425978070679588) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304291885296) (lf 1153022670414479392) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1351813) (lf 3522869) (lf 8191291214212866113584) (lf 1351813)) (node (lf 15503515811) (lf 125353252028516) (lf 15503515811) (lf 15503515811)) (node (lf 6107521035) (lf 131956428636256) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 140752723689542) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3490145) (lf 8560181070686570725444) (lf 1171471)) (node (lf 8707709976289488437388) (lf 125355869110316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 1144052852273938552) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1153012773601722382) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 981879285827190828) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 8855464075059188760628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350171) (lf 1022424877619511318) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528440295513) (lf 120958896750614) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805797015) (lf 1135019265209892940) (lf 10805797015) (lf 10805797015)) (node (lf 13356277955) (lf 13691191372) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 103365904982064) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227913) (lf 990910676015448096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3195205) (lf 990899682509619256) (lf 598033)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 16912449656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 17181728988) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3457387) (lf 1153040265150922822) (lf 5435957261)) (node (lf 62125695672361) (lf 9371972904725949218860) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1022425976460066828) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363537) (lf 8560226076996030562318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563942553) (lf 927840488210939956) (lf 14563942553) (lf 14563942553)) (node (lf 135252279607446) (lf 9298077849736501100602) (lf 135252279607446) (lf 135252279607446)) (node (lf 16980386013) (lf 1022424877887946778) (lf 16980386013) (lf 16980386013)) (node (lf 208915598884972) (lf 7674638252865355120666) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1318945) (lf 1135020364117164039) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 8855473095452583051340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971941) (lf 124807187726392) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178773) (lf 972880884611612708) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3359011) (lf 7305739412282139934768) (lf 155659)) (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 981897976518230094) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 124809066807384) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3244369) (lf 140750643232836) (lf 1006739467)) (node (lf 12550758563) (lf 8855247897879028072492) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 8855464099248444571744) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 7969822179145682452492) (lf 8389501029) (lf 8389501029))) (node (node (lf 3422773267) (lf 3473785) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 9371864822732938641460) (lf 12148170915) (lf 12148170915)) (node (lf 5973368853) (lf 1022435872199081998) (lf 5973368853) (lf 5973368853)) (node (lf 811091) (lf 1153018271562596372) (lf 811091) (lf 811091))) (node (node (lf 14698111115) (lf 918836587625283642) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486450858) (lf 981886981401952314) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690018385) (lf 1022439171941974048) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 792721499508572192) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3440941) (lf 936845484885524528) (lf 1335435)) (node (lf 8412490009117514285188) (lf 1144034160575987719) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 1135020364117508174) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 1022425980218163268) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217707533) (lf 3440987) (lf 120960238354494) (lf 42334217707533)) (node (lf 97318390243469) (lf 918828890037256236) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 9372026978707803340900) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 1153002877996924942) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 8265123228703135580212) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034163352) (lf 1022435872601735188) (lf 15034163352) (lf 15034163352)) (node (lf 1728691) (lf 140752253517844) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 927853682484691020) (lf 14832377997) (lf 14832377997)) (node (lf 8523341883) (lf 8265069198701746569292) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 1044959919126413348) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304157569248) (lf 936852087324147744) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 188423) (lf 3440955) (lf 1153040263674527792) (lf 188423)) (node (lf 2751782949) (lf 1144039658134208517) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 126459138850916) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1022439175163199568) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1216014781350232070) (lf 3424613) (lf 8560226106682844512324) (lf 1216014781350232070)) (node (lf 16040468647) (lf 138550008840236) (lf 16040468647) (lf 16040468647)) (node (lf 101553310987325458780586000) (lf 1022399588180606988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958095) (lf 103363622977550) (lf 1958095) (lf 1958095))) (node (node (lf 3825410069) (lf 1080958476085460999) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 1035926878395613236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 124809334931478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693419988264484920) (lf 1153029266813255702) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14966595735) (lf 1144026463994478599) (lf 14966595735) (lf 14966595735)) (node (lf 14161600707) (lf 8486484170782192386124) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 124806381420592) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178765) (lf 140752253616160) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3162439) (lf 990910677626060856) (lf 1187975)) (node (lf 15637749925) (lf 1144046255204073477) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 9298167939321234718810) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3408241) (lf 990910679236673616) (lf 9731956877)) (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 1022439170599796748) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 1153040261392826382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738707987) (lf 981883683739484212) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639449) (lf 8412643141396086767674) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034767) (lf 124809334964250) (lf 53332690034767) (lf 53332690034767)) (node (lf 208915598884972) (lf 1153022670011826202) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1319065) (lf 1144027563506122759) (lf 1319065) (lf 1319065)) (node (lf 1026932878649892996) (lf 1080976068808933452) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134568224772871192612) (lf 1022431476971077688) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293461) (lf 1153035864822644772) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8560118009296671146032) (lf 548883)) (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1008919574282502222) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 122058407960670) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812062219) (lf 3391829) (lf 140751448539216) (lf 1812062219)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 9298194964217533874272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 140750105968652) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 8486430114392524308532) (lf 1466515) (lf 1466515)) (node (lf 186922882973716) (lf 140754333843470) (lf 186922882973716) (lf 186922882973716)) (node (lf 2023669) (lf 120958896734228) (lf 2023669) (lf 2023669))) (node (node (lf 12684894363) (lf 981886982274367546) (lf 12684894363) (lf 12684894363)) (node (lf 1126002723126591642) (lf 9371954898024021098554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 140754333990944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153061709118619870) (lf 7969786161343779700768) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1597603) (lf 3211569) (lf 140749300023344) (lf 1597603)) (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 125358956118106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 1022439174357893188) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 1044953867785797694) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 8265069181109560524844) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 9298240003512342544486) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 1153003977508569102) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 810742499852582956) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 9298140896832749518900) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 140752723279892) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7674566193072293806102) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607381) (lf 1026932874152804428) (lf 14832607381) (lf 14832607381)) (node (lf 3825606689) (lf 927853681478058060) (lf 3825606689) (lf 3825606689)) (node (lf 123709890961569) (lf 124807187578918) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260675) (lf 140750106132512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1153049059767681072) (lf 1237127)) (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 139653278580836) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 140751448006736) (lf 909421) (lf 909421))) (node (node (lf 13892706443) (lf 3359079) (lf 1153040265016705092) (lf 13892706443)) (node (lf 96768433111182) (lf 981879284820557868) (lf 96768433111182) (lf 96768433111182)) (node (lf 123709085573325) (lf 1022408384273760268) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 140747018321934) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 16577405095) (lf 1144013269855305780) (lf 16577405095) (lf 16577405095)) (node (lf 123709890977997) (lf 1022405086678351898) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040507) (lf 140752253534230) (lf 1040507) (lf 1040507))) (node (node (lf 14966546575) (lf 981897977524863054) (lf 14966546575) (lf 14966546575)) (node (lf 5167947843) (lf 8855446073854818779212) (lf 5167947843) (lf 5167947843)) (node (lf 843875) (lf 1022431476434206768) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 990888686051000356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187973) (lf 3293511) (lf 140752253812792) (lf 1187973)) (node (lf 1400875) (lf 139646903238776) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1026940569861783642) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 6493974566855176880140) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 3506545) (lf 140752254009424) (lf 10805715085)) (node (lf 16174686381) (lf 7600896326860307644468) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 1022398488803180558) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 1153049057485979662) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270064576834265106) (lf 1035926879268028468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11511308765289616048152) (lf 9371873833230728282170) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576329145255452750) (lf 1022408385615937568) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 141304224653501) (lf 140750106083354) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15100813457) (lf 15033475168) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 9372081008709192351820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 140749837197368) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 140752253648932) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 891816092124102704) (lf 1204357)) (node (lf 99517413499043) (lf 1080983764853276677) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 8855464089352839921742) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 17181409379) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403029131) (lf 3539285) (lf 140751985410136) (lf 10403029131)) (node (lf 90673421184014633310388236) (lf 8855274919476792344620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609573945543) (lf 1144037459111116896) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 1153035863212032012) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 9371873829932193398836) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 1022408384810631188) (lf 6510288969) (lf 6510288969)) (node (lf 2007219) (lf 1153029266679037972) (lf 2007219) (lf 2007219))) (node (node (lf 14832328853) (lf 102263507845178) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 9298185936127558189114) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212121) (lf 103365099675684) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304359002337) (lf 846777895753285664) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 303109) (lf 3391797) (lf 7674737344151785357360) (lf 303109)) (node (lf 1324114368157466630) (lf 1035953265466703879) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214723) (lf 138553095848026) (lf 5302214723) (lf 5302214723)) (node (lf 108807751488355205353373736) (lf 1022435875957178438) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13758505101) (lf 3375457) (lf 140752387293246) (lf 13758505101)) (node (lf 8707709976289488486564) (lf 9298086849239174463532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 7674566188674247294990) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253527) (lf 927836090298646572) (lf 1253527) (lf 1253527)) (node (lf 134702591025301) (lf 8855446060660679245876) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 1022407285433204758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800679) (lf 7305739397988488773654) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200020) (lf 1080976069681348684) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925618933792) (lf 123158993305676) (lf 175925618933792) (lf 175925618933792)) (node (lf 141302345441489) (lf 124809335062566) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 1153029267484344352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3547567) (lf 120958897029176) (lf 335879)) (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 139653412798566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007727) (lf 140752723837016) (lf 1007727) (lf 1007727))) (node (node (lf 2214731791) (lf 3342697) (lf 990906280519008326) (lf 2214731791)) (node (lf 130853696225422) (lf 8855446056262632734764) (lf 130853696225422) (lf 130853696225422)) (node (lf 132505178595529) (lf 103363489062924) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1153029266276384782) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877015) (lf 1144008871808172039) (lf 14563877015) (lf 14563877015)) (node (lf 101167016493206) (lf 8043699252721969889338) (lf 101167016493206) (lf 101167016493206)) (node (lf 14832853197) (lf 1022418280818081818) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 1153009475872096282) (lf 2089211) (lf 2089211))) (node (node (lf 122056529363094) (lf 1035941173053407310) (lf 122056529363094) (lf 122056529363094)) (node (lf 6778626117) (lf 8486529206778466173004) (lf 6778626117) (lf 6778626117)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 990893084097576996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3440973) (lf 114361826410558) (lf 1253521)) (node (lf 10994520700901422022666) (lf 1144052852273938439) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707800064226900869260) (lf 1035947769116541018) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 6789194529629104635916) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 3424627) (lf 1044956074325377112) (lf 14027071633)) (node (lf 1466419) (lf 8486340042399976734772) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 1022408384407977998) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 7305631310497920057364) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1532059) (lf 98964099989511) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 124807187529760) (lf 15101321423) (lf 15101321423)) (node (lf 9445872513900345000124) (lf 1153040262198132762) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 126457662455886) (lf 127007486189767) (lf 127007486189767)) (node (lf 8707908163813707907236) (lf 16845865022) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195163) (lf 8560081975002093977638) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 1153030367398641702) (lf 548869)) (node (lf 8338730055520019054755) (lf 1106040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278150) (lf 8412697195586731589710) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 65427989127207) (lf 114361826566224) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1646761) (lf 3457359) (lf 17181409342) (lf 1646761)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 52232238784583) (lf 1144034160576233562) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 7969786150348663422988) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8265060178308352278580) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1022424877082640398) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7305703368091958116372) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 1144013269854748679) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 8412697184591615311930) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587343) (lf 1022431475360464928) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902529086) (lf 846768000148488224) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3244331) (lf 1044938479454978096) (lf 1335431)) (node (lf 125906229469349) (lf 1135026961791287386) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 9371981930616901648462) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 15235514430) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3342681) (lf 140753059151976) (lf 13624369291)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 9371981942711529554020) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1153049057351761932) (lf 16980484301) (lf 16980484301))) (node (node (lf 3556974613) (lf 3408255) (lf 3556974613) (lf 3556974613)) (node (lf 1387139475112869908) (lf 12080578612) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12691900407449987383320) (lf 1022424877485293588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056419) (lf 8560262109091584475156) (lf 2056419) (lf 2056419))) (node (node (lf 12684894357) (lf 1144016568389681157) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 1144016568390189114) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490649) (lf 1022431475628900388) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304291885280) (lf 103364830937120) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1613957) (lf 3326265) (lf 1153035865627951152) (lf 1613957)) (node (lf 15503515811) (lf 125352379449351) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 15033368672) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 1022435876628267088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215980696489771014) (lf 3514795) (lf 1153030369411907652) (lf 1215980696489771014)) (node (lf 11879669927) (lf 126455380754476) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192783) (lf 16845865059) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 846773496498749454) (lf 1958119) (lf 1958119))) (node (node (lf 3825410071) (lf 1026915281966759980) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 1026919679140855860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 1022425977131155478) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295481) (lf 140750106050582) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805797007) (lf 1135019265344110668) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 138552156323916) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 124807187660848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260681) (lf 8560262115688654241824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3227973) (lf 1153029269094957112) (lf 335897)) (node (lf 15637749927) (lf 1144040757645852679) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 17046683768) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 140752723886174) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3539307) (lf 999920076843630662) (lf 3288604689)) (node (lf 3288702993) (lf 1035922480349102124) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 1022431474018287628) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 1153035863346249742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 927840484519739399) (lf 14564139161) (lf 14564139161)) (node (lf 135251876954262) (lf 9371864826031473524794) (lf 135251876954262) (lf 135251876954262)) (node (lf 16980353229) (lf 1022425977399590938) (lf 16980353229) (lf 16980353229)) (node (lf 208915598884972) (lf 7969786158045244817434) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 6509830169) (lf 1135020364855738446) (lf 6509830169) (lf 6509830169)) (node (lf 8412634141899923931268) (lf 1035940072535146572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 124806918291512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 120958896865316) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3424547) (lf 7674674293757002055728) (lf 286731)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416071) (lf 9298140911126400680014) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 14765490275) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3260753) (lf 140750777450566) (lf 1812045835)) (node (lf 12550758539) (lf 9371756731943835041836) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9371972933313251541088) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 990893082486964236) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 113261777895476) (lf 12148170899) (lf 12148170899)) (node (lf 5570600981) (lf 124809334865934) (lf 5570600981) (lf 5570600981)) (node (lf 811059) (lf 1153022669609173012) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 927843786880041018) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450842) (lf 9298140900131284402234) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690018337) (lf 1044959918857977888) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358953183) (lf 7231916398394055458848) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597579) (lf 3457325) (lf 972874282441359408) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1144034161180262490) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 1144027563506466894) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 1022431477776384068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 140751447654462) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 9371864818334892130348) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439662223) (lf 1135032458745413732) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 8412697181293080428596) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564262040) (lf 124809334915092) (lf 14564262040) (lf 14564262040)) (node (lf 9224480056518695862450) (lf 1153006177068728342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607393) (lf 13691297868) (lf 14832607393) (lf 14832607393)) (node (lf 4228325425) (lf 8412643151291691417676) (lf 4228325425) (lf 4228325425)) (node (lf 141302345490593) (lf 140752723410980) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 972880884343177248) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3473723) (lf 1044956071641022512) (lf 319495)) (node (lf 3288670247) (lf 1144039658604183652) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 131956697071716) (lf 13893198019) (lf 13893198019)) (node (lf 1049465172316979368) (lf 1044959922079203408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187983) (lf 3457381) (lf 1153035866970128452) (lf 1187983)) (node (lf 16040468623) (lf 139649520484396) (lf 16040468623) (lf 16040468623)) (node (lf 101553901283135817486237712) (lf 1022401787203895308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 972880883135217678) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 94566053412869) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 9371981916323250487348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029609626) (lf 1044959918186889238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1693419988264353848) (lf 7969885235038023893014) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14966595727) (lf 1144026464598868044) (lf 14966595727) (lf 14966595727)) (node (lf 14161633475) (lf 8855419052257054507084) (lf 14161633475) (lf 14161633475)) (node (lf 9445746396616225063072) (lf 1022424879364341808) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195149) (lf 1153043561135718432) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3211591) (lf 1153040264211398712) (lf 1253511)) (node (lf 12416589993) (lf 1144046255204073479) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9371954915616207143002) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 1152999579327774732) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3441009) (lf 8191327260602071187536) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 1144008871808794668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 1044959917515800588) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 999920073085534222) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707979) (lf 981883680853491719) (lf 50031738707979) (lf 50031738707979)) (node (lf 8120639541) (lf 8855364999165921312826) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 1044959918455324698) (lf 69825498701915) (lf 69825498701915)) (node (lf 25502392428) (lf 103364428283930) (lf 25502392428) (lf 25502392428))) (node (node (lf 1319057) (lf 1144027564110495822) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9298239989218691383372) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1022435875017654328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 990910676283883556) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 1153022671488221232) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1026940570734198874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 9298167932724164952142) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 124809469460574) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885804043) (lf 3424597) (lf 120960776110168) (lf 2885804043)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 9371981940512506298464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315497005) (lf 120955674804236) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8855364995867386429492) (lf 12550824099) (lf 12550824099)) (node (lf 186922480205844) (lf 1022401787740766228) (lf 186922480205844) (lf 186922480205844)) (node (lf 2056437) (lf 140750106034196) (lf 2056437) (lf 2056437))) (node (node (lf 14832378011) (lf 981886982408585274) (lf 14832378011) (lf 14832378011)) (node (lf 103916399665325) (lf 8486529196882861523002) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457315872) (lf 1022408385884373028) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1153061709118554334) (lf 990888685782564896) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7674728336952530599984) (lf 7158066364012550996100)) (node (lf 1324080283297005574) (lf 1144037459110920199) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 1044959921273897028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11610988683) (lf 3277151) (lf 140751984590910) (lf 11610988683)) (node (lf 103915460010125) (lf 8412643133699505373228) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 9372026979807314968678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 1153006176531857422) (lf 7449927759) (lf 7449927759))) (node (node (lf 1252013892092182534) (lf 837764097616855084) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702859493557) (lf 9371927873127721943092) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844703002698) (lf 140754333892628) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023543) (lf 1153009475603660822) (lf 2023543) (lf 2023543))) (node (node (lf 14832607373) (lf 1026932871938015239) (lf 14832607373) (lf 14832607373)) (node (lf 175926021652528) (lf 9298086866831360507980) (lf 175926021652528) (lf 175926021652528)) (node (lf 141302345474257) (lf 1022424878693253158) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 936836688792502304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3375425) (lf 103366441549880) (lf 1368199)) (node (lf 3825541157) (lf 1080990361923141639) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 131956831289446) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 124809335472216) (lf 893003) (lf 893003))) (node (node (lf 1695887) (lf 3424615) (lf 999920076709412932) (lf 1695887)) (node (lf 130853696258214) (lf 9298140892434703007788) (lf 130853696258214) (lf 130853696258214)) (node (lf 132505178595533) (lf 1022413881831981068) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 7305793436785970806798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 1135001672419213319) (lf 10268893333) (lf 10268893333)) (node (lf 16577405079) (lf 9372080995515052818484) (lf 16577405079) (lf 16577405079)) (node (lf 139103322218715) (lf 1022407285701640218) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007707) (lf 1153043560464629782) (lf 1007707) (lf 1007707))) (node (node (lf 14966513807) (lf 1008919575289135182) (lf 14966513807) (lf 14966513807)) (node (lf 6778560579) (lf 1008918474770874444) (lf 6778560579) (lf 6778560579)) (node (lf 811075) (lf 1130517867491098672) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 8560081973902582349860) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3342663) (lf 1153043562746331192) (lf 1253509)) (node (lf 3020251171) (lf 139646433427463) (lf 3020251171) (lf 3020251171)) (node (lf 121509793800333) (lf 9298185953719744233562) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 846764700271378444) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3539313) (lf 1153043564356943952) (lf 11879456909)) (node (lf 16174686377) (lf 102266661453876) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 1022401787338113038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 1153003977911222292) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270064576834265098) (lf 1080962875541815348) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12416622761) (lf 119859250413626) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195727) (lf 1022413883174158368) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304224522429) (lf 140747823628314) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1335331) (lf 15033491552) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 119860592590926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134705543946405) (lf 140752723574840) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293463) (lf 6789194543922755797030) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 936852088397889584) (lf 1335429)) (node (lf 125905692565667) (lf 1080983766262743130) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 1026933972792016974) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 17181728956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3178841) (lf 122060556173406) (lf 11476770955)) (node (lf 11068532859376786292748) (lf 837764096744439852) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967751) (lf 9372081019704308629600) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 990910674673270796) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967257) (lf 1022413882368851988) (lf 8120967257) (lf 8120967257)) (node (lf 2056439) (lf 8191246162823429537812) (lf 2056439) (lf 2056439))) (node (node (lf 12684845197) (lf 1135009369000722437) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021037) (lf 9371972912422530613306) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212113) (lf 124807187562532) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358904033) (lf 7305739403486046912544) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 565253) (lf 3424565) (lf 7969885249331675054128) (lf 565253)) (node (lf 1384615) (lf 1035953267681312868) (lf 1384615) (lf 1384615)) (node (lf 6107553867) (lf 139652607492186) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404901) (lf 124809335324742) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112711552868493) (lf 3408225) (lf 140753058463806) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 9371873825534146887724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 1135039055815180400) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 1153009475066789902) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 11543814188) (lf 1237139) (lf 1237139)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 1022408384944848918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 7674674279463350894614) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282853200012) (lf 1080976068271767559) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1597507) (lf 125358016593996) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 1044959919260631078) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 7969885240535582031904) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335877) (lf 3359043) (lf 140750106329144) (lf 335877)) (node (lf 7046897705) (lf 1135033558256893959) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 16107110512) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 140754334449752) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3359083) (lf 8560226107782356140102) (lf 5435957263)) (node (lf 130853293572238) (lf 1008900882584829996) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353743) (lf 124807187365900) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 990900779202691086) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393365) (lf 1144008872412823596) (lf 12416393365) (lf 12416393365)) (node (lf 135252279705766) (lf 8412634134196832010298) (lf 135252279705766) (lf 135252279705766)) (node (lf 16980353243) (lf 103364428587034) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 846773497304055834) (lf 2056411) (lf 2056411))) (node (node (lf 122056529363086) (lf 1080977169192976462) (lf 122056529363086) (lf 122056529363086)) (node (lf 97926681079912863791333380) (lf 8855464088253328293964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 140752723509296) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 1153022670682914852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384593) (lf 3457357) (lf 118759872987198) (lf 1384593)) (node (lf 1417387) (lf 1144052852877934716) (lf 1417387) (lf 1417387)) (node (lf 8707854109071898132620) (lf 9298194960918998990938) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 846773496364531724) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 3473779) (lf 140752254074968) (lf 14027202705)) (node (lf 3959857203) (lf 8855274923874838855732) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022413881966198798) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 7674566191972782178324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1794203) (lf 1135006071070359604) (lf 1794203) (lf 1794203)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114603743) (lf 138001327063072) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 140752253567002) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87650737709102135901454371) (lf 16107217008) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 131955220676686) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 107764756799556) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244315) (lf 1153018272770555942) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 1153035864956862502) (lf 90119)) (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8486484171881704013902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 124808529936464) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3178833) (lf 936856487249707076) (lf 7379454317793767374980)) (node (lf 1532075) (lf 8043591158634331406380) (lf 1532075) (lf 1532075)) (node (lf 44535523106831) (lf 9372081016405773746266) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 1482931) (lf 8412634130898297126964) (lf 1482931) (lf 1482931)) (node (lf 119860928987282) (lf 1022425976594284558) (lf 119860928987282) (lf 119860928987282)) (node (lf 974931) (lf 7674638249566820237332) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 1144013270459334708) (lf 14698111123) (lf 14698111123)) (node (lf 11585104749883086422042) (lf 8486484160886587736122) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479630) (lf 1022435873407041568) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 14093884496544902398014) (lf 7969741125347505913888) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3375405) (lf 140750106263600) (lf 1597575)) (node (lf 125906229502117) (lf 1135026961187028999) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 9298239990318203011150) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 17180680254) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 120959567183934) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 8486421102795223040044) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 1080989262948466788) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484269) (lf 5903624714399380570126) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387137825643986964) (lf 138550545711156) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034163400) (lf 1022425976996937748) (lf 15034163400) (lf 15034163400)) (node (lf 1859795) (lf 1153040261795479572) (lf 1859795) (lf 1859795))) (node (node (lf 14832378005) (lf 1144016568389681159) (lf 14832378005) (lf 14832378005)) (node (lf 16980091053) (lf 9372080998813587701818) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 1022435873675477028) (lf 123710025179297) (lf 123710025179297)) (node (lf 1157564759124345056) (lf 882808891795603488) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1105927) (lf 3359035) (lf 990910677089189936) (lf 1105927)) (node (lf 1892519) (lf 1135032459349426276) (lf 1892519) (lf 1892519)) (node (lf 13758980291) (lf 138553498501216) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110461640) (lf 120960238510160) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961593089371192508422) (lf 3375461) (lf 990906280384790596) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 131952938975276) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192781) (lf 1022395190134030348) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 1153018271159943182) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 1035922481221517356) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 9371972909123995729972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 1022431474689376278) (lf 122610245066907) (lf 122610245066907)) (node (lf 66527500640313) (lf 120956345892886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966595739) (lf 1144026463994478597) (lf 14966595739) (lf 14966595739)) (node (lf 14161584323) (lf 139651667968076) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 103365905178672) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 1153040262600785952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3293509) (lf 990906279579484216) (lf 598057)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 139654889193596) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 140753059471464) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3285391) (lf 140752253927494) (lf 5436088337)) (node (lf 7583703085) (lf 9298194935630231552044) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 1022435872064864268) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 990910674807488526) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7969822190145161576596) (lf 12080701492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 113262180548666) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520908) (lf 1022431474957811738) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 25502392442) (lf 8191147086930162090010) (lf 25502392442) (lf 25502392442))) (node (node (lf 6509830161) (lf 1144027563506122757) (lf 6509830161) (lf 6509830161)) (node (lf 1026930679425286276) (lf 9298194953222417596492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134568226422340206660) (lf 1022424879901212728) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227925) (lf 140750106165284) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 7969822198936891752496) (lf 548875)) (node (lf 55528357437477) (lf 17046741118) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 8412724217184495861838) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 15235514556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2885787659) (lf 3342673) (lf 972891881338503248) (lf 2885787659)) (node (lf 1417261) (lf 7527109346167288709164) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8855473106447699329120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 103363488759820) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 8043708256622689763380) (lf 1532083) (lf 1532083)) (node (lf 5973254165) (lf 1044959917650018318) (lf 5973254165) (lf 5973254165)) (node (lf 679987) (lf 103364025630740) (lf 679987) (lf 679987))) (node (node (lf 10805797013) (lf 12483338298) (lf 10805797013) (lf 10805797013)) (node (lf 1126003273486385306) (lf 9371927876426256826426) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332689952801) (lf 140748226584608) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 7305703374689027883040) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3506477) (lf 120958090723376) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1035951066443415557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 9372081009808703979598) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1022435875822960708) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 120960775290942) (lf 9887797105876965343236)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 1144039658134372452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 6789077437138304417806) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 131950455947269) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866572952) (lf 1022439171136667668) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549861) (lf 846764700942467094) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684796045) (lf 13691314252) (lf 12684796045) (lf 12684796045)) (node (lf 4228325409) (lf 8486430127586663841868) (lf 4228325409) (lf 4228325409)) (node (lf 123709890961617) (lf 1022418281623388198) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 120958896832544) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3506491) (lf 140752253747248) (lf 581639)) (node (lf 3825541159) (lf 1144039658134208519) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 15301804132) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110232232) (lf 140751447810128) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892722831) (lf 3506533) (lf 990910678431367236) (lf 13892722831)) (node (lf 11476983951) (lf 8412697176895033917484) (lf 11476983951) (lf 11476983951)) (node (lf 101553901350691461298454544) (lf 1022405085738827788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 140750105985038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825475609) (lf 94566926450732) (lf 3825475609) (lf 3825475609)) (node (lf 12416606359) (lf 1080962874669400116) (lf 12416606359) (lf 12416606359)) (node (lf 9224362949183415074970) (lf 140752723296278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1693419987324829752) (lf 7969930271034297679894) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10403111055) (lf 13825515598) (lf 10403111055) (lf 10403111055)) (node (lf 8338874188302428700867) (lf 981896877006602316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 846773497975144484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3227975) (lf 999920075904106552) (lf 1384583)) (node (lf 15637815465) (lf 138547391594616) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 8486529214475047567450) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 1153003977374351372) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3457393) (lf 1153040265822011472) (lf 11879456911)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 140752723214348) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 140752253468686) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1270046982567772170) (lf 981883683873701940) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8120639529) (lf 927843785873408058) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701903) (lf 140754333941786) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224719069) (lf 972880883940524058) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843361) (lf 14630821978) (lf 1843361) (lf 1843361)) (node (lf 56630151028807) (lf 9372026965513663807564) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644037) (lf 124809335210040) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 1153040262869221412) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 103365904678960) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1035947769988956250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 9371954909019137376334) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 127555966140515) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 3473749) (lf 999917877149286488) (lf 5033385995)) (node (lf 59926403915789) (lf 8264979109117012951084) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 1080987063925211232) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 140746884104204) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 927840487338524724) (lf 12550824083) (lf 12550824083)) (node (lf 186922882859028) (lf 1022405086275698708) (lf 186922882859028) (lf 186922882859028)) (node (lf 2007267) (lf 120956211675156) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 1026922978548154426) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 8855464078357723643962) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457250336) (lf 1022413883442593828) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1148555360443678942) (lf 8191147090228696973344) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 106501) (lf 3309873) (lf 7969876242132420296752) (lf 106501)) (node (lf 10847144904496058220550) (lf 1144037459715145824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 131956025983066) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 140752723673156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472331) (lf 3318163) (lf 122060555403326) (lf 13758472331)) (node (lf 130303739076749) (lf 8855364991469339918380) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1135033558257041510) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 6789122473134578204686) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252013892092182534) (lf 918828890909671468) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716973625493) (lf 8412724202890844700724) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002650) (lf 1022401787874983958) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523817079) (lf 846773497035620374) (lf 8523817079) (lf 8523817079))) (node (node (lf 846764701211852940) (lf 1035940073407561804) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175926021652512) (lf 9371873843126332932172) (lf 175926021652512) (lf 175926021652512)) (node (lf 123709890896033) (lf 1022425978204897318) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 120957016981536) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3408193) (lf 936852088934760504) (lf 1630343)) (node (lf 7046766629) (lf 126452763656294) (lf 7046766629) (lf 7046766629)) (node (lf 8043708269824413548682) (lf 15436021862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3457383) (lf 1044956072983199812) (lf 1187857)) (node (lf 1071953479747289230) (lf 9371927868729675431980) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 1130500272888872972) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 7674728318260832927758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 1135001673158066220) (lf 10805780631) (lf 10805780631)) (node (lf 12013854871) (lf 7600977394952135344186) (lf 12013854871) (lf 12013854871)) (node (lf 15101305051) (lf 1022408385213284378) (lf 15101305051) (lf 15101305051)) (node (lf 1007675) (lf 6493974574551758274586) (lf 1007675) (lf 1007675))) (node (node (lf 87971266216078) (lf 1026933973664432206) (lf 87971266216078) (lf 87971266216078)) (node (lf 5167980613) (lf 9298167931624653324364) (lf 5167980613) (lf 5167980613)) (node (lf 811043) (lf 1022435874480783408) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 1153018272636338212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3375437) (lf 107764756545598) (lf 1384581)) (node (lf 3959791659) (lf 139647037456504) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 9371972930014716657754) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3359091) (lf 1153049061915164752) (lf 14026940557)) (node (lf 16174686353) (lf 8043618184630142189620) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 1022405085873045518) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464107210014928) (lf 6493974571253223391252) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269907) (lf 1080962875676033076) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 123157785346106) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 1022418281220735008) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131228) (lf 1153035864151556122) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 123159127523406) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9003074085041039229124) (lf 12617277502) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 846773498109362214) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 972880885416919088) (lf 1597573)) (node (lf 125906229436579) (lf 1080983764853276679) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 9371972923417646891086) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 17181925564) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3211609) (lf 127558114312296) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 9371783753541599313964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858267791) (lf 8855473108646722584676) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1153040261258608652) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288921) (lf 1022418280415428628) (lf 6510288921) (lf 6510288921)) (node (lf 2023651) (lf 1153030366190682132) (lf 2023651) (lf 2023651))) (node (node (lf 14832328845) (lf 1135009369605242938) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 9298239979323086733370) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490653) (lf 124805576114212) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686305) (lf 7674674284960909033504) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1155205) (lf 3473717) (lf 1153030368069730352) (lf 1155205)) (node (lf 15503532199) (lf 1080989263820882020) (lf 15503532199) (lf 15503532199)) (node (lf 5302214667) (lf 125359358771296) (lf 5302214667) (lf 5302214667)) (node (lf 128108608659657) (lf 1022439174492110918) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13758734477) (lf 3440993) (lf 7674737355146901635140) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 119858310889516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1144046255204139120) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 1153011674090078222) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 11543830572) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 9371954894725486215220) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610379350227) (lf 1022413882503069718) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089207) (lf 103364159848470) (lf 2089207) (lf 2089207))) (node (node (lf 990895282450497676) (lf 112159112495180) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4765294659) (lf 126457528238156) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441441) (lf 140752723427366) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178761) (lf 990906277968871456) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3490115) (lf 936849882932035640) (lf 204817)) (node (lf 11342766245) (lf 1135033558995271782) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 138554572243056) (lf 59928551661581) (lf 59928551661581)) (node (lf 909355) (lf 124809469722718) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3391851) (lf 1153035867104346182) (lf 2214731789)) (node (lf 1450033) (lf 9298167914032467279916) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 124803965501452) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 1153030365788028942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 14563877013) (lf 14563877013)) (node (lf 135252279705750) (lf 8855355991966666555450) (lf 135252279705750) (lf 135252279705750)) (node (lf 139103322218701) (lf 124807187480602) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056379) (lf 7231916395095520575514) (lf 2056379) (lf 2056379))) (node (node (lf 122056529330318) (lf 1080977169327194190) (lf 122056529330318) (lf 122056529330318)) (node (lf 125907840311491) (lf 1026932873280389196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 140754334122032) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 103365099372580) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646737) (lf 3490125) (lf 14765490238) (lf 1646737)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 9371981937213971415130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 792710504392294412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 1153043564893814872) (lf 7674638256168252850316)) (node (lf 3557187619) (lf 9297996781644673400884) (lf 3557187619) (lf 3557187619)) (node (lf 745555) (lf 1022418280012775438) (lf 745555) (lf 745555)) (node (lf 9445818464106941382832) (lf 1153009475469443092) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 1135006071204577332) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 12483231802) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 124805307678752) (lf 140202699612367) (lf 140202699612367)) (node (lf 9335178535360133824700) (lf 1153043560733065242) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 13825409102) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074083391570215076) (lf 124807724630084) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 8560118003799113007142) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 846777896827027504) (lf 155655)) (node (lf 29140078338083) (lf 16912523388) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 8855419053356566134862) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 118759873077336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3211601) (lf 120959433932868) (lf 1138699)) (node (lf 1400971) (lf 8264952087519248678956) (lf 1400971) (lf 1400971)) (node (lf 61029271347279) (lf 8486529217773582450784) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584194605) (lf 846777894411108364) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8855355988668131672116) (lf 12550840499) (lf 12550840499)) (node (lf 5973368901) (lf 1022431474152505358) (lf 5973368901) (lf 5973368901)) (node (lf 974899) (lf 7969786154746709934100) (lf 974899) (lf 974899))) (node (node (lf 12550627467) (lf 918836587491065914) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 8855419042361449857082) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 124809335013408) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 846773497706709024) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3391789) (lf 891809487940730928) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1135026961925505114) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 9372026966613175435342) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755017) (lf 17181925438) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3391835) (lf 140750776483902) (lf 1155085)) (node (lf 103915728511141) (lf 8855355984270085161004) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 9298240002412830916708) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 8191020979543525720078) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268876947) (lf 3473791) (lf 10268876947) (lf 10268876947)) (node (lf 1387139475112755220) (lf 139650057355316) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123159866572952) (lf 1022431474555158548) (lf 123159866572952) (lf 123159866572952)) (node (lf 1859763) (lf 999920073488187412) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 1144016568994218042) (lf 12684894349) (lf 12684894349)) (node (lf 1135011022429913260) (lf 113263388508236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345490641) (lf 124809335046180) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304291786976) (lf 891816091050360864) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 122887) (lf 3391803) (lf 8191327243009885143088) (lf 122887)) (node (lf 1384489) (lf 1135032458745249799) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 139653010145376) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110461608) (lf 124809335406672) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1216014781417381894) (lf 3391845) (lf 8191291225207982391364) (lf 1216014781417381894)) (node (lf 11879637135) (lf 11543707692) (lf 11879637135) (lf 11879637135)) (node (lf 62127843418129) (lf 1022398488668962828) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089199) (lf 1153022669206519822) (lf 2089199) (lf 2089199))) (node (node (lf 2214797333) (lf 1080958477495304236) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 8855473082258443518004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 1022435872735952918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693419988264484952) (lf 140747555192854) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805764239) (lf 1144026464464650316) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 8412697194487219961932) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 138001327194160) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326217) (lf 1044956070567280672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 1153035866164822072) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1135039056419192944) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 8486511200076538052698) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3375473) (lf 1153043563685855302) (lf 5436219409)) (node (lf 62125695672337) (lf 9371981911925203976236) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 124809334849548) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 8191327224318187470862) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 981883680853491717) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 8043708259921224646714) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1022435873004388378) (lf 1826911) (lf 1826911)) (node (lf 208915598884972) (lf 1153018271965249562) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1297089471455625232) (lf 1144027563976278094) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 9371981929517390020684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134568226422340206628) (lf 1022425979412856888) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3277077) (lf 990899681167441956) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 990893084902883376) (lf 286739)) (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 8486511193479468286030) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 16846127292) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5033271307) (lf 3375445) (lf 120960239239248) (lf 5033271307)) (node (lf 26941055131661) (lf 7600896322462261133356) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 1035951067651424352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 972880883000999948) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 8412643138097551884340) (lf 1466531) (lf 1466531)) (node (lf 186922882973764) (lf 140752723230734) (lf 186922882973764) (lf 186922882973764)) (node (lf 13651140118577370775602) (lf 972880883537870868) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10805797005) (lf 12483354682) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 9298167921729048674362) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 140752723378208) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153061709118619886) (lf 7674638256163890004000) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597587) (lf 3522861) (lf 999895880608235568) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1035951066443415559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143177) (lf 123159932829786) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 124809335308356) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 999917870841004094) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 8043708252224643252268) (lf 130304812916909) (lf 130304812916909)) (node (lf 8191291231262545068174) (lf 9372081021903331885156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 7969669057857863204878) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 138547525812229) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 8855419039062914973748) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866572952) (lf 1044959918052671508) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549813) (lf 7305631311597431685142) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832279693) (lf 1008918475777507404) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 8855365009061525962828) (lf 4228259873) (lf 4228259873)) (node (lf 141302345474265) (lf 103365233893414) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 1044938478381236256) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1153043562209460272) (lf 1171591)) (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 138553766936676) (lf 13893197963) (lf 13893197963)) (node (lf 1080992018976014504) (lf 140752723771472) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171595) (lf 3539301) (lf 8560262135479863541828) (lf 1171595)) (node (lf 16040386703) (lf 8855419034664868462636) (lf 16040386703) (lf 16040386703)) (node (lf 101553901350691461164236816) (lf 1022407284762116108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 120955809021966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 94566053412871) (lf 5972959257) (lf 5972959257)) (node (lf 12416508055) (lf 9372026952319524274228) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 140754333909014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 1153040261929697302) (lf 1024123) (lf 1024123))) (node (node (lf 14966546583) (lf 13825531982) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 9371927886321861476428) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1022425978875985968) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 7231916400593078714404) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3260743) (lf 1044956072177893432) (lf 1646727)) (node (lf 15637881001) (lf 138547525812344) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 8855464095949909688410) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 6493947545257412608012) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3482023) (lf 999920077514719312) (lf 14026940559)) (node (lf 11879686289) (lf 7527109350565335220276) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 140754333827084) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314353) (lf 1153043559927758862) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1270064574753816586) (lf 1026919680013271092) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8120639513) (lf 9298086856935755857978) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 1022407286104293408) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304224653533) (lf 120958896783386) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100813465) (lf 14630838362) (lf 15100813465) (lf 15100813465)) (node (lf 12027628456416746422278) (lf 1144026463994839116) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 134705812644005) (lf 1044959920468590648) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 999920074561929252) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 882808892869345328) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1035947770123173978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 8486529207877977800782) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 127558584074344) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3490133) (lf 1044953873423073368) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 8412553061706957799468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858300559) (lf 9298240000213807661152) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 1153030365653811212) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 9298086853637220974644) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1022407285298987028) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 140747420975124) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 1080966174076698682) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 1026922977675739194) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401054597152) (lf 1022418281489170468) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304359002353) (lf 1153018272367902752) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 172037) (lf 3375413) (lf 1153029268558086192) (lf 172037)) (node (lf 1324114368224616454) (lf 1035953267547095140) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 6107537483) (lf 14630715482) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 1022431477910601798) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11611021453) (lf 3342687) (lf 17181671486) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 927836089292013612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 1144040757646000230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 846764700405596174) (lf 16175194343) (lf 16175194343))) (node (node (lf 152833727062022) (lf 927836090164428844) (lf 152833727062022) (lf 152833727062022)) (node (lf 134702591025317) (lf 8486511179185817124916) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844702937114) (lf 1022405086409916438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8121147495) (lf 1153018271696814102) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889287708812) (lf 1035940073541779532) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 175926021586976) (lf 119860458373196) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345474209) (lf 1022431475763118118) (lf 141302345474209) (lf 141302345474209)) (node (lf 3514795) (lf 140748226281504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3522881) (lf 972880885953790008) (lf 139271)) (node (lf 3825606697) (lf 126451891093511) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 138553901154406) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3309929) (lf 140752253911108) (lf 1140973581)) (node (lf 130853696258190) (lf 8412724198492798189612) (lf 130853696258190) (lf 130853696258190)) (node (lf 123709085573321) (lf 1022418279878557708) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 8191237152325639897102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 16577257623) (lf 112162668904506) (lf 16577257623) (lf 16577257623)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 846764701210902554) (lf 2072827) (lf 2072827))) (node (node (lf 999887088542466190) (lf 1026933973798649934) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6778593349) (lf 9371954907919625748556) (lf 6778593349) (lf 6778593349)) (node (lf 1876195) (lf 124809335144496) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 846777896021721124) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3391821) (lf 108864268189758) (lf 1646725)) (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 8117504253868195217548) (lf 8855473103149164445786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 1153009474932572172) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3391859) (lf 999920078051590232) (lf 11879587985)) (node (lf 1080961228892078224) (lf 8412553066105004310580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906933904) (lf 1022407284896333838) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014896) (lf 846764700808249364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269899) (lf 98964972961844) (lf 1269899) (lf 1269899)) (node (lf 101716906541208) (lf 125356808634426) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321435) (lf 103364831240224) (lf 15101321435) (lf 15101321435)) (node (lf 9445872513900345131196) (lf 8560262112390119358490) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2885984291) (lf 15436128358) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 125358150811726) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229092) (lf 15235252286) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 7305703377987562766374) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 120958896963632) (lf 1138823)) (node (lf 99517413531813) (lf 119855693889626) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 8855473096552094679118) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 124807723647038) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3227993) (lf 17181671612) (lf 10403045515)) (node (lf 97318390292645) (lf 7600977387255553949740) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606508239) (lf 1035953266674679908) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 140752253452300) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 103364025933844) (lf 8120901705) (lf 8120901705)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 14832607387) (lf 1135009369000722439) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 123710025212065) (lf 1022424878559035428) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564759124345056) (lf 7969822190140798730272) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1220741) (lf 3506485) (lf 7969930285327948841008) (lf 1220741)) (node (lf 1368227) (lf 1080989263955099748) (lf 1368227) (lf 1368227)) (node (lf 6107521091) (lf 126458870415456) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404873) (lf 1044959921408114758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 8191246189211708604484) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 9372081028500401651824) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 7674593210272011567118) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 981879285692973100) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 8486529193584326639668) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610379350219) (lf 103364160151574) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023655) (lf 972880883672088598) (lf 2023655) (lf 2023655))) (node (node (lf 990895282853150860) (lf 112158239719431) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97322144410151951708749891) (lf 131955086458956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345375905) (lf 1022418282294476848) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211529) (lf 1153035864554209312) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3178821) (lf 140749836894264) (lf 335889)) (node (lf 11879653543) (lf 1144040757645852677) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 139654083887216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 127558584336488) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3441003) (lf 8191327255104513048646) (lf 3288473613)) (node (lf 3288703017) (lf 9371954890327439704108) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595473) (lf 1022424876948422668) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 990906276760911886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675349635222) (lf 918836586618650682) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101305037) (lf 124804905025562) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 7305703371390492999706) (lf 2072701) (lf 2072701))) (node (node (lf 122056126677134) (lf 113258624122958) (lf 122056126677134) (lf 122056126677134)) (node (lf 125907840344261) (lf 9371972922318135263308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 103366441852984) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 882808892064038948) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384601) (lf 3539277) (lf 122058407919678) (lf 1384601)) (node (lf 12550774955) (lf 7527082324569524437036) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 9372026973210245202010) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 7305703363693911605260) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3252619) (lf 140752388325470) (lf 1204243)) (node (lf 3557187603) (lf 7600977391653600460852) (lf 3557187603) (lf 3557187603)) (node (lf 679955) (lf 103363623280654) (lf 679955) (lf 679955)) (node (lf 9445818463007429755056) (lf 846766899831537684) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 1144013269854748677) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 138550948364346) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 1022424878290599968) (lf 14967070927) (lf 14967070927)) (node (lf 2089087) (lf 846766900636844064) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 983045) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 138552290541646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 108864268427334) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 103365233590310) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p38813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244e8fa8912908b1d3c8b647bb8f7621128ecc68923b14a3634487638e9e1d8a945c321052e4a2641e882b91de20aa943cfe51e260c7c82d5285807a010c272847ea50710ec88652819a42366c18f8de0a4ff1aec26d84b4a4fb1fdc0b647658e9e1d9293dc6bb09b61bea8b6c763123f45b448f488391de220a3b4c769108949e617d8320a4ef24ac8d852758642232e46588ef107949ce01e804105e209ec15d52719192241c414526f849236ea925d24b00cd0e461628390a4db019c92580b0a4d70a1416d52698d721e3a933c6b70c2d499689e8852914b229449088b90b21498e8b9845ea4c323bc465525f8af21722063c047018d497635886068f8323fc3e08066a4b722340f38851100d49662669225a44a019a913c067244e084a92bc6890b9e0d1c10285e70ec649564648907122d494e0ab8084a4a3226c3f5c90d0fd548ce0af923291ef245447b870ea49f079c91dd23b0fdd1f8e48787e2a49b019c055924ba46e1efa09ac1010269491e92392498ad215ac6005247988e15bc5fa47cb8ada2fca0b9c1730f95491620084b6a48713b40425241809e014c16a48f9920e23e43874839922a20e244fc8ff113d48fe3ff87d5921a1f5291ec1e7113e48ee47f8802a437486c61c5239910e48de48787caa46b0584919c0f7010948c607c8084a45f1f2c48787eca45b15ac618522b8ade2fda914c067042a489e00287bea44b1f0447f8888a447013c16d481191fe2042910ca4b149e021290fc0ef0109444e88983b2a43b058c042521b8ade2ffa90cc2750705485e17892158d7a0b5a3b0c7612219484e1e483fca423094410951fd8eb6152c2a4867323f9483e0bc911987324462906c3150626467a905c7590d8e1e3a904c84f10b222ba89cd1391149481e07d8084a40b216442748d591de235248fc91f108a1e0e3a887830e0e0dfa901c8bb0b25480689e8910a3ff1b4c16e82d2a3fb1c7c3ca51fb81f613e48fcc08305ed47de43b91f5922a22ea440c921110147ce39c86b10f0147c633b87250a9947be1ce91c8871b1d741c651ed8c8e47ae1358376a3d3110c23a51e7885202128f2c6970f4d1fde48687f68f871f0c03351098eba19ec144828b2211478e309864aa3c304e404247bb8f7620928efc6990de94776356878091c3238433251db8d7a0b4a8ecc9110ed546863ae872906260c548d0854ea3af1d742a4872907211ed63da8912a3ab12f436a51898ea61a3c8c451d392221eec452910ca3a30a1433e51cfa33e19f28e6c437221946ee14291baa397034c25951c982f246fa8e3c2850732471635380bd0579470e49088a48f0f1d443c348c18d6a1e1a3dbc7b711811d863298760a37705e43ae83910e4246ea8e0c56308f546fe3ae830d071514a634891890f01149629280810a5146f63ae8390a3771d743638794a37322943dd88e70da946de35d867ca36b113c2258032a3671d443b0917923631d4439c86b10f0546be136864a8c17174430551ad8d1e1daa8d5c7970f1d46a6131825d0bed236e3dd88db0cc9469e34d82f1057122b63db88aca34b1a3c8d1c56f0ea21d8448887bb114a247c89448a7922a229a8d0c4510065467e2248445006546763c084f589ea229a8cdc2e50da546664698924a32f176c2ee8032a32b246443dc8ef10f5464e1ec845ea3231574351877aa31f1b4c8c6c913122a23a28c5d11111cd46263b4891ea30f1ab48c2c7510f05460e17286d4a303175c396869d0bed45fe069828505ad45f62eb86a122a945ee05e82baa2f345b448f48d3920e234a46ec8dd0cc945de05e82be8f031d443c05173a2e622928bac91f22e7248443a517182c60dda8b7c8a522db2484488516b821604ba3e1c8e50f8545a6188872b022e0d728b3c3c107fd0d2e020825d03fa08aa1a0c3410e320d2a0b9c90f100105c60b9800902e14596088810f0e55016e02f805b011602aa8b1c30707114586182835ca20b1cfc882515f807e056c042515d83fa08a411387310689456e0fe8228a2b30d141a0873104d2192a8abc055078e110c1fe44a5894a0f1c1fe51558eba09fc33e515382c610bc8a8514984f6452215ac03d056a11c405f515180a60984042514f84f61a9c8a6c4470cf9452e20f849909ed452636182d4a28f01542118084a28b0ab417b480f8342069c1a44005921e203a000c00d000a000403383ef0f7a21a6486886889c3138404247698f7624443b451438eae1a743968776a28310b4042513f80f2149a0c4c6c9096d06160c28189006544f64908844a277449c2c85139924222e227ac7b5124513be277807d09e944de25d843508c1441e883854ea26b41d4746845b20f144ce13d913181a60b5a891c5cf0d1a448a897c3cf0a1d17d62eb85f4a25b1fbc47f87d8a257081416e8296a2531d4435a843b0f021c1429948578eae1a8c223877d0e2e15323dcc7b910ad449e88888b88ecf1d9c32a837ea24b248c423c915108d448e10885e8a24312ec2c8511f870619543b1511d8852193288dc751114a229c3dd87b51222248c3b086510f01446613f838ca22f199449188dd922a237288ac36b0e9544363a9910ca227214c888c921123d443e3488766a21b13f4299510b8a9a1ca41c751098a9a441e2808503006544162ec86c3048a186a881c73d0f29191e03c807f05ed191632280830c8d) (ReplayFast.packedGroup 6 0x96c912d22509954c4e3da8762a623158c3be530f89fa446a908c44724214c169828592a61b0f141f0530b8e761afc3c65309814e0a7297fc6a7017a11ea88dc761223614cc49192fea60f21644445305917622e43da911126071d8c3288780a603444429992ff8cb61e0297ed2610bc94bee8bc8762a5f3080411352f787820ff2919d1ad097648cc48d52f58ec648041c052f387b2143c22f887b11294af62ae92bca5e307c42e552ef8ac21dd2976c5610b814bae34e872d0ee94ba63a3888b911624021efc69f07be17d2973c8f712454afe34e92bea5cb0f6496752e38f6a240a970c1630a5d4b7e1378648a5bb18843a452db84fe0e3a96cc26f0c99480e3b09202a5af0e541c752d58f7e207c11952d3849e1f027e1c28507113e167c286051f854a46948904ea5a31884883c68b220d4b3e89491cca59b08941a152cb9246229c8e652c98abe172a963c52521f94b161ec90d68ec3229c3da8760a5871eb43eb52c182661fac3d952bf8e5a17d295ec6a30ee94aee33687748f271b1c3c952b9a272164a95bc5e5256b143c959c89711994a7e8b78764a4db11348d5525da2de1d8a2a9c44d0aa6151a92bc51b0b2149162b186a30ef548ce3db8590a43310dc29952118aa2151a8d5c5550a8d45de132822ea2bb09b43245145887614ca894c50f223f224c454510b8a361d1a883c3d90bc912be33984ae92430f042004915915a14ca487c6210e8d243601a926c920f1d3c92b45298e9e14a23b3c74f0ecd241600f92448ec31d3c3b048ff8eb6441a47ec04122b923ee3a7911e91eb1d7488548ef8ade44a2476c5d1253d0e463ae8390826b012409a48e58ba24972471c26b246523863aa921891bf00e490848d98d4e45da468c7592355231e079914487071d541c145e58b9e1792092c0370249181e2e88606842b00e410a42178072085a109c03904250f6e01d83da815f00d405740ab806a02aa056c035015902c601a80b0826f012409b4133809204ca061c0470185031602380c48193011c0644235809608d2119c04b046508e60258238846f012c11b43f1809a0fc21f9c04d07e50fbe02683ee87ef01341fb43f5809a0fd23c2c7510f0918262e88608904f24544134877922a21da448c9151121230e48a88c69017248440547c792421f1a3e2c9210f89222e49088d08f6323943d8481391ca204a3e7c8e50f9d1f6e47287da90df2394445486d91ca21ba3d7c8ff0f5d218e47f8862903b23fc40e47ef91fe1fba3f2c8ff0fc9216647f886c90832164420482f90b220ba1dfc8c3077d225e461889690fb230c43e48d791de2382464c8ef11d907ee48381fa916f241c482483b920e20ea449c907112522d648388c890a3214445b486790a2219a458c85111b1228e42888a2911b2144446487390a221ca430c8b511ad20d645a8834903f22d440f4815916a20523d6c90f0f59217648788608ff3243c3fc47ab921a1eaa42dc90d1161206648688188e1f23f4387482391f61c3a405c8f50e1d199647186649013237c33243bf90ba0efa3e3c85b077d09e6411827883f7202c0fd47c5901207ea033c7c700cd1efe3e280668f7b1efc03347b38f7a019a00ac7b300291ec63d880148f5f1ebc00a47ad8f5a0052958c3d90d16118c05382bf040a17a2957c92b0f1123063a888c086ff1d541bf43818eaa0e021c2c75507091e263a887888a6f1d4c29b453b8ea614ea299c7530a6514d63a985348a731d4c29c45e78b9e179a2f4c5cf0bd10f362ed83cca4d31d6493452678bb2499a77cc4d31df147d634c91f4a50b1a64942521380aa484a88cc75d2231483e3ae920ea42f09ec90b51a98bae46a28b5c03f22d5459e02a9166a2ff1b248bf51918eae46428b1c75d22c5129602a84a4a2b709748ad42b581ea0ad2200c0550801101602a840487ff01541ff43fd80aa0ff2201c05508051e463ac87908f1f1d643c747938eb21e4a3c6c7590f191e563ac8794a2071d648814229808208a22a5c75b0a9515263ad85488a9f1d6c2a745478eb6151a2a6c75b0a99215e2ab88568ef31d5c3bc42038bba080a30dc5d90c3502fe01e80be825f00fc09745f78bae17da2fdc5d70bf518662ec86188c2f176430b46158bb21852113c041044d08be020822e84570104115422d808208b21f1c04307c50f8602183e087cf010c1f343e580860f921f4c04307d10e263ae838887171d741c5438f8eba0e3a887c74f221d17e62eb85f88bfb175c2fe477d8eae1df23bdc7570ef51dde3ab87768eeb1d5c3ba52998e9e4a6294ac74f25293c6e0208f1aa4e71a6c93951f18eb647c23d5c7ab002916962d285268143028433e52ad80ce04943f187bea55710042ed83c90e554aa6395811d25494a9e7d890910b1e4262952c6790cee02948cb52a3879611540138504a54306fc0dc8099017d4a7e3588608a53b0b0c1ad529b9f9a0ebc7bf52998ea61d545c552978d1a084414b52958ea61d446425293886a12ec2485291a0e60ec47e5528f8e72315a78fcc450ada2ffa77dcf1f1df54916015844f24893c7e2b6856b18153bee609856f18d1034622780d101490f36210842707993be635d844309653a9677d8ea5090a3be278dc06d004608aa753cf1f1d4e121478d527780a2014c1b151f58d76134c37d484f909e216493b47698e9e1da28b6d1111189)) (q (ReplayFast.packedGroup 6 0x13476e850d1db210748b58ea92966013476e83c1297617b44bc8ef0a3c7098c8f154bd8e8a178c52154bb87820f924bcd4b300963b041a78ec70e8a25e4286831f1db23af42f983e4a9730564a5bc4210a5552d622684b2a96752cc75d804b1d82013476e80511a22343c1ab8355069e3b448b4872b1d8e0f2428283ab03923b14a5a92ab080a107c22682c9096552d602582451d8152ce0258ec1069e3b441d68ec6a96320043f18124a2d7054c8b554af83fa089aa56c5fd04d217d2a55c69f07ba17f2a54c6a7057d529e07980fb08f1529637586e30cf9528e028804f03bd46860c5828ba3420a2aa50c4470aa2152a145c18b051646f28d0c72923410a2e33d8289051623faa4fc3d928c55276137815f06ed446e27e856f223550e6a1c8900a937111c2a354998a36480aa4bc9010e95525697d87808dff0eb43a546fd8dfe199c37e54938d32139437a45458e5214f42a29109237952464529144a91f44e492b548da21e46348cd548b8ec652269718746a90f51cc3684fb39f1e3ecc1d58f9ca90b4b8c3a554839232232436851a18a9e114c8d054818c561d1aa21c68d06d60844a21547fa87e179aa3ec61f0d56466a418c0ab05d648dc41846079116181aa3dc30b22ca0d22a3cd1850cba0dfaa3bc83b116e23e419185090e9551d63a49473916e23aaa38c2e5052d51be1b59278a3371a1c8cd546d907a2254190946b8e8a143a411c8d7104551a61b582fb11ee240c3a45467a4c222aaa32d46108c5518e2f2845f28c321f4466545f84d208baa2ec42907d1516e3ce92bca8b31ab41d493bea8af49748a25265a4ca0ecaa2ac7590e7a514e182872aa8a308142fe544f90fa23c2a26c27506fd50ce35687350c5650cc8c2544b89a247a2a1ac2dd286950eea1d8926a893089435082b89187230c4745447a74a2492a22c62b2887179ca1f8748a88318ac2f2543f9186240a97ed2fd12114d869309360a87b187c2f2543b91921b4aa1cd1110f0150de8c58780a86b081415c53358d424cd2a19d18b0da14e0618f8212a2af10041fe91572701501622186c9280950c61f7942f90e61f7a23fc6c305a511de23f866d08ed496e072925b099150b61898289071d50ae3028234a853200c0f354278fd604caa12c03501c21eca307c60f0801508e337867b08f550860af80eb23cd507e19a812ea83b10bc32585fd0c9a1a54325541b8b5e16b437d54198e6217f2a0bc06500c612141f78137096b21cc3fa44af895e12d2a0ac6bf0f29504e3df883505d550462c790fc8c4b093c025803903ea189411a8819101a1ecc3168214a81f03ec27c540d8b0e149298fc559263d502e2118402a813199c339847aa80f146c56354058d4e4d2aa01c1610a59500630f8c54a7ff3c849fec103278148a642983b48c4b00e4312861f24514fee041807b09ed463e341918ea7f3103c3e053f78d061d8a9fac73f0d86091430b53f38cda19ec15c53f18d4a4fbe397877c86c311a4238867c86b30d843908358a6bf09bc9af53ed829604d29d5c0e927554fae08c872a8403080411553e984d200b48b2833f27cf17bc11553e5824a002405553e38fd2084a9f0c353069a1caa9efc8110f9a02aa9eec5f107c94f6e24e83fca7b311ac1f053d7a46e206a9eac7eb02694f4e10b93d1846a4f3e40c880c8fd320543f453cd83ea08d29e1c08927854f2e91b87d6a70704949c18132a793022406253c3818a4f0c3eb53c7820e05bc09987ef0ff54f162f683e4a78748dc05653c1811602ac0b787f70f911e0e888913d0f05215642a8853108e44443c1435f8e4e1c741af53bf8eaa4ef446b884b124e1e0a9dec7030e164eee8c2912506fd4ee6226857f0a9d4ede132822aa31f463c3b153b584ce08a29d9c14127634e6408393af8fb21fbc09951e78086479a9d6c5f107d14eae04b80bea753110c9d3c55f25fd4e9645b8748a747141439553a1901624029cfd2550bc94e76383837ea737056c1988376a73302440625397882e104481a5395882e392a31cc7bf10c218e2490c41d12414e4e45b8924a72307d4109538f855208a2916cc51245a30f29c6c6890d222b029c5c043007a11e29c4c5db08014e1e83583ab20914e161869370a7071f8c3f653818d8219f29bfc83b06454df6337838ea6f712ec5df5379850a4d0a9bbc2550f854dd63459346a6e70bec1c05371850a46f29b7c5cf11f14db61e48504a6d710dc23153698e6a1e129b3c51b18b54ce61869338a6cb09141b153638e0a196c2995339850a4ce21c4c27f07320e223c7c73d0f1d4d8610285e6a6bf10bc327535d8422179a9adc7070f114d663978776a6af0d943a653558e7a482a9a9c73711f14d4613d82bca69f09ec16b534d8e621caa9a5c27b0cf94d261088320a6671a3c999453589fa14d29a3c3d90bd14d16112834887170e54183838aa6870e548b153418bbe0f6a99fd1b50cf94b3639892cca67b1d8c8bc8784a6771cc42fa465f8cbe14ca99cd1bd033e0e2299bc09700654cd611285f6a6671a4455353318f821f62997c083265b01fc297532b8cf60af2994c61d0bed4c9e1838344a5b70e6496d5325844a1a842fe5323a35a45bc8e653218ca61d8a98fc44725fd4c7613a82fb07094c6e35283a50ef94c6645b8848a62f111c2ac854c8637224c45b88f90a220c6c3a553158832) (q (ReplayFast.packedGroup 6 0x640108084ab1b005c00f8084866f0cdc194872aab17102c24184c8a7cb48dc9f25589885603e4278558787860f8aac2c47307c1560e137864aab0304bc19583390e5555fe3608616813b11b49d6409b8136027433e557d885655ee0ac8526aaf317c41f15577891203129eec42927b952be12e94aeaaeb1214062557380f6020c05f802b07c102be044845b015d128e01e80f10109125e24b84a30cf955c621585b909f155be3628794aadb0ea413a8782a7e30e849f8556b878a0f9aab4c57f0a8d0b2e16282cb0cf9559e081831f0249559614980ae8bdf17bc1a55563903e08d2ab0c039028a012420d9376aabf0504083955da49e04caaadc07d227d556612481f5042d555e13782670bed000e43687c300060fbaaaac4f709e21a6423e555386720dda8a0c0fb22814d0621684f30c92115c9a055518076104c3e153d9884a4f62aa7c091018555361d68df6aa970ebc6e155499b860ec46f05547813e465a9d9c0d9276555166b3858f1ac9544633c951086bf0144029835ea92313f4a485543819e0292aa0c58f1bd554fe06c8d06aa230afca0082bca81f1b3c6c14c899a2a052c6c2445d8d4a1c541d287770efa19e42eb85d90bb60a342b1856107ce117464495111afe54fc0d782bf057a3334a9e94012a82362c19a8d831aea1bcca07842b1b0a1d145a6554188b60384058553faa220e9422e85d70d4a1c543be85630bb60f9c2b0852529d954de037806b0a5d54463528715074a1df42b086792a6a1ddc38e86710e4a1c9c3ab819303520694a9b82bc991311743528715074a1df42b086792a6a1ddc38e86710e4a1c9c3ab87cd0fca3224aa082bf057a5004a8881932a7d544618b8d51033234540bb9543024a04fca888d36aa8703fc080919700a234daaa0c19d03523542644c45d0d4a1c541d2877d191206a46bc4c899912059c22e86a50e2a0e943be85610cf254d43bb871d0ce21c943938757057a3334a9fc1a52a6d32260b386a50e2a0e943be85610cf254d43bb871d0ce21c943938757014e0afc15e940119120cd40da953785e21e9c93b87950392072c954552f827e04d28dcc71d0e4e0d8c93b813b2549469e38e8727038e0d8a644c6a50cf20e9415e82bf28021c54393845d0efa0d140d28d7888bb175c3528715074a1df42b185db07ce15842ad86792a6a1ddc2ec828d2a6e54f48d382bf280211740cc83350256385c6ae8dfd19b6378401d841501ba54cc0a6825b0f9a1f0402580451b620b1c9524c878f9a078c3e0445d83c21c9c38a81b5068a059c2ec85d72a7a385c6908cdb05e2175c2ed83e71bfa0b742ec8be108ba32245ec8c8708b6146c7028e090856503a644c5d70bb60f9c6fe8be10c4632245ed851b08b638247028163194b10ac297445d97c2175c2ec8c9f18e22f74652850b0d5610dc29c845b08ba46e25f4c8c911552f862ec8be107b22fa4a95c61f17c52f86315862107b22f828d3c5d90bae1a9438a83a50eee54dca9e877d0ac6176c1f386792a6a1c9c0ce80b3035e0aa41a491a72a563784a978e171bfa2d0c2f18d9a9687175c2ec8b3f1686188c5a0552b8e4a1c9c135837700d6055c08e9196a34f0e94a9b82a90cf2469aa93d5271c661044725526faa5649bc6d4553d8dde1912a9bc6a50e2a0e943be86790ce20af415c819d016606bca9b82d2aa77053c0a38d28aa7314346f555378cf254d439287270bae1c54029834b232e0d141a7811caa6b010401e82beaa670374a98c08b015550062eb85dd276d2d362eb85d918b650046264b49969a2d22a97cd21063e366aa96ce050b1e3822a95c255049e364aa94c03b0072367aa93c419082a38aa913c1f5244d549606e80e519c5548e3e087bd0f9a4f963f193e4aa4311cc1f354eda9da3452a8fc3352a0d5476725858f1cad546e36794129b1339546c28d890b12360a72ace551c86162c7244e558b1e163472a55199a52163c69355178fe204ca96fc6f125bd545603d807906ed544e040808306ed54460288113232d543e2eb85d9189231543158c52a8671a04a19550d8b7e16d43ba4b4d8c3e2d32a85c0dd011602ac0b9c17303cd54262eb85d904de192c0408376aa0f175c2ee94d2991b3224643862b1919322631086231911541689e8836aa07178c6bf5501828204caa7fc04d0092350aa7ece6529f739643a28df2a9f310bc32554f786d62c12a7acd8729e7391c2c78e52a9e3175c2ee826904554ade34583d9256d53be71a850d1cb153b66bf850d1b0953ae2eb85db07c94e262ec9388a9d33964727858f1b1d539e235842507c5531e01f94c6a9cb1c74393835ca9c736a4697831f1bdd538621283e4a9bf109407a846d09f1537649188470701536e6f783b11bb153666c38ded0762375aa6bc34b05a5535607a84f0a9a7099c11554d18bc60c82a67c77f248e30baa66cd751ade0c7c68a54cb9b1e37cc1d88ddaa9930bc437b54c7821a02648cb54c5885a1bc407d84f6a9870e94a60c72d0ef952fe3628583220552f6356873523094cd63989334a96715ac5ba433f80920cfc75851e38cce19bc16b49798d4217d219fc04b1d82013476e94b3069e3b1c4bc873129723ba48f18423083a3bc419f8ed8a3c71cc40258ec1009a3b74a5d8ed923c63bc419fd4bd1d7a143419f8ea892f3013476e897929723ba24bcd16b1d52) (ReplayFast.packedGroup 6 0xdc09495ba892b046481181f11f0e0a547808037025203949fc88030929128e7fa8605046d12560f88f8701ca0a54a0681e6859b161c0f88f87052a079a0f8c2950232408c7808129004200640b082cd203610640f88f350092125480c85090946021473d80d501d6509476187d5090a4f22284c427202e1424070849b1cf5142601b812927f21f3480f81a9032639ec7ad808b2b4d12560f88f350092046481182cd203610640b082950252008400c84210946021473d80d501d6509476187d501121254abb9020892b10840b085a483e305840108019092a4064210808503e2149a24ac1131eb6046481182cd2036058414a8f01006e04a40108019005e125480b84270946021473d80d501164fe43e680ad08ae0f8224ac04d02263d6c20c80370252126c73d808b01c2492cad342959e02051c0a58f87052a4072166c42b27cd0a5680f85b10a490466780802102320a540a3814b1f0e17cc80e4295859a3f347808295203a10bc29580ff02b2058c79a9007063e4e0a14ac1191e0200bc2869017203e10a4ac241199cf612541668fcd1e0200dc09480ff004200bc6e28dc11b86371c306901d029614342849017203e10a41f283e10bda115c235901b01c2105c3e187bd0f8224343f3923711120a541488125015a0c7c18e808b0112023c8038f5b1d86046c08c94210e563e1c399858f1046133c35784c88c1b0b347e68f01085e183479a81590a55183609f80ff0c1a049418b831f28f6401a306d4170fc117ce217915885831434ad98473202d0ade15b866f0581126e0d4901e892b00bc026804b203217cc7fa42cd805e572c1668f351e02143480e81592b790b367808129005e04fc16690190846183480b93db0822406c9f487f3103e1254761849d07fe17fc30982371fe9125609f802f0822406c21193e90fe21f6c3f6860f00c2009c0168dc31b8e56fc73d82b52b9e120424a849b273219f47ad82a502360464113934d0451573e211802f07f956fe0448061246e0f5405653e782c203e4ac753db859a4064780813f009200dc09493e727b60354addc7b3282f1fac9f453db827e012401b8129003200bc8a393e90fe24f6c3e153e981fe04ca9edc1611f0e108c9ed53e78c1a405cadf8f00a7b7039406c901b27b63b0a9a0c0e120350b3616684090c1a405a166cf01027e00dc166901d0c1a405c1de842f009204a407f8021003204cc9f387ed0fe217fc42e886d0f860fbc06a8481010a05847c380e520364d043769024a7cf04cc308c4b507e5183601793dc866f1cfc32542cd805e573a094c13b1e6a0cdc803825b204604a421190190852405c1de842d2036019403180ff026640543f8941710da3b0c1f784832042072cadd4129866e401c12d902304a63f341268ff502763cd4032806300be091c07f802d005e370c6e3860d021a4fa47ad86110c9610042ef85eb0be2406480b83bd02661fb43f8885d0fb60f6caa78ec3059a4f9c73d82bd08b6089c80d812901de563a9f3c021003203a409380848c1b0cdc803825b2046094c7e6824d1fea091c016802f1e024f7480b860d045617ac9f395bf2baa575c32653e7805e0cdc80382531f9a096c81193dd202e3c04adf8337200e094c7e6825b204609347fa802d048e183430893e702763cd402f8dc31b8e14ac29281610b0e3e1caed872b02365762aedc13b1e6a017c08c95d9aabe3d6a8acc161094518360178337200e094c7e6825b20464f7480b8f01049a3fd4123830b068a456447e87310c1a193c34d850d203a575e292941b203d575630686bd0c99574e2f8864aab6f11cc80f54b1a962079a2f9c6130be551ee0b19590866f0cdc7e682552046571c80e80ff02763cd403181330fda48dc19b8fcd04923fd41a8825520460c44a3d95b700be00bc6e18dc708520f941f085ed08ae1cac08d8f5b203e574623995a51cf551ee19b8fcd04923fd41a88255204600bc6e18dc728f61cc419c8f010a1a405cae1c42907c90cde017833706a23fd412790232b8e4074ae183351e02573e28695cba7ba405aae1c247005a08ac2f895b7a02e1434780815b2b2117ce2118400866f371c6e183112b8656dc3958247066e45c480e802d048e08ac2f990172b9657362868f00ab97091c0ad8376ab8b06bc15e55b782763cd4031824701fe00b438b811102363c047ad81330fda1f8cadb901d2b9657144bcc22712f208aaae5c1632b93109c29555b780c604ec79a80ff02661fb43f195b72b8b0c5c09255b780c604ec79a80ff02661fac3ff87ed246e017c123802d044e08ac14686a10bea407cae28f8703ce54cc2c78e7b203611bc21295b6ab8b016c0d48e7aab875714ae155c782c656f2ae2cdc31b8e4fa4780802f06ea4f7480b850d2b7a4072ae1cdc31b8e4fa47808247005a08ac2f890172b86058cadf55c3848e0ddaae0c0210032109491855bf8a1a4072adec42f0a5556ee1d68f86ab73143480b55b7805e56caadac089018556ce28683e1202d56c6182934cab5f0f0420e83e0ab5b11b427855ab884e149aad4c1a5203d569e070845b0159569604580acab47102c1f7555d82825572ad0c26f0109567e2138084ab3b022406b80c4ab3710841fe5599877a0fbaacbc5b9204956561349146ab2744b49cc45bd8b7a4092ac8c26f06ed14b621585bb0a594fe602693f8ab1f)))) (q (q (ReplayFast.packedGroup 6 0x14247fa8261200e09747e6831f1046044c7ad8083025200bcab387e10fce21a44099331204237141f78013077a4d3410b4dc5809a122c6e2533182323cd40858f01006e04a40268823021e14247fa825d1f9a098480381131eb6559c3f393310f85142602685091b8b3714761534da02e177c1f24dc59046046479a810b1e0200dc087807f010604a40e981c720423e1c6e2934d0f8620140f385870b16149c80e534d9f0e046479a810b1e02043c03f808301ca406c9a685270b7b16f480e534d9f0e039480d85b32049371608c8f350226042c0dc450982323cd40898f5b0122371406c8f870392408424585090192004ca184dc582323cd40898f5b01220134411810b1e0200dc094886b8f821f640614509809a208c08c8f3502163c0401b81131eb6043c094850907ea0fbc30283bd2046405c134826f1f9a401c18f886b0f861f9cab3486b9046046479a810b1e02043c03d812901fe009c06d80d7203639ec23680bf024a0a349f1450982323cd40898f5b01220134411810b1e0200dc0878083025203fc017886b10d21eb43d983bd01b6035c80b901b0a1239ea411c1191e6a042c780810f00fe020c0a5829489371f64aa742958a56407208dc11b27d507c6044849a823307c47c381192b523c0208cc295203a04642dec10f010600bc28695b31b8a405a24dc0d701590a560f88f87023216ec997810e823307c47c3901b0232051480e810f010601fc2de852e8233046478081f12b523e1a09ac0130429046601b8049021e04a4017813510260a5408c87c3202e1064811826304d209bc7fa8fcd200e07d418f82170bbe570a14ac0e11cf607c424d8f86826b1fc409a41f181fe54043f9881f021e04a480a83ad200e09841338ff51f9a049e0fa8232823300ec20887c2821f0464087901d02ba4d34295410fa69a07c47c388231d860364087901b0232042c79a8141021a3d6c0248129005e049c80c901f27b2405c01d84130f661f5414a412783e23e1c4118ec301b2043c80d811902163cd40a08049025203fc099840d0fe21f0caa88035202e39ec07a8126a69b07c47c388231d860364087901b0232042c79a8141009204a407f842b084a40749a690169047043c80d811901de208c73d81af203d208e08c810f2036208c80e8127202e042c79a81f11f0e0504024812901fe03749a6d5512a2d208e010801902ba18362158084824f043c80d8119084a049cac7410f83e23e1c08c810b1e6a0444087812901fe00bc07282c106c239ec306803b202e208c074934d203a163caae534d804200640ae959e904704640f88f8701ca042c79a8141021a3d6c07f8ec3104640649d785f29047183401d9017005e10741f0860d0076405c07f81290232042c79a81f11f0e00bc087811105820d84adb8e7a8c1b04640858f3503e23e1c0a08049005e043c08882c101ca04a430687b28c1f1084042460d8232042c79a80ff03e23e1c0a094268be70244aba42c1880e10642059023058240621b0c03501ca05042d242c19b86371c2089017278a183c395429586c24e620f8d5a902331834160815503e24074780850d202e0464026804720323b0c20e80eb2b1d0466780860d02263d6c16081f1203a208c08c902308360a5401b8129005e1ef491b85f300fa03c4ad98e7b08ae56922f9cf0101fe18340898f5b058207c480e850d202e407c14a81192046106c0948823006e1f0c3f38125062e1ef491b87b3103205540108019005a02140d4841d1cf6406404580ab051a089c7e6831f040e401ca15834f1fe90b06411860d0232408c0f8901d052a3c047c385f3203656e42c7803702520b0420e901927f250a2160d01f0b1e044c7ad802f2b660b0422b8e7b011605ce0b980aca68320040f345f38c1a044c0da8f0103e240742f995b8904718340f8901d1e0200bc2869017203e208c7c380e501ba406c73d84250581208e0aa95c10352208a998c1d31d8603640e48f86a2b3143480b901f083a56bc160846b10474d0473d460d83e2407478095b91e6a046481181f1203a0a54780860d1f0e106c998804922b2208a998c049006e04a407f8425203603949605159a03e106c01b8129005e56cc160845708d639ec80d80dd0b1e50949fc87c310d21f3444488a1015a133c291800d0c460fca411d01f0836012409480ff005e406420e95af058211ac73d882320353716235901e9047509ca12460d9e6a012408c902303e2407420d82951e0204a401793ed0fd6407c0d48e7b284a406c212846b2b6517ce01785ed884a142623683e0892b4f543d942a588ae02b20f8c1192046125480d841903e23e1c07282a52032108414a8f01006e04a401783fd090217b479a811302b23d6cac785091d86011c99893988bdb039401b812901fe169602492c08a1303a47c380e51e0200dc09484ab204216342848f35022606d2284c04909471f0c40281e6892b565c292436189020ff2166c6cb09dd0a9614a811920463c0401b8129092a406c21582a51e6a0564ac780d527f2200c166957c854b009c78081f11f0e125480d842b052a0464811812901fe008400c802d1b86371c28480d501ba03640428e7b02663b0c0b187f30fda401c40f87e3024a0c5c18f8fcd056a089c152849706c20b3c251436188560d8427984f10b721bda284cf010232408c207804d052a) (q (ReplayFast.packedGroup 6 0xa0c1208202ad0f010401e82b6ad0b1b1c881445988b21b52b40d4192d0217dab41d325266a56c41e2968188520f82904c8e1241259b2b3fc62b23354d163989344acfb0f64b34514d8d324532b3dc0f3017d59e634988d6acef086415f56758abe02f40df51d58d5e4752658c6230da5329e65d8ca70c4232c2b39c62b196959961ec96652cdb13f4b365671a4c221ec958566f8ac24fc2a22c681288959b621b8538a2b315848ac566b811202ac9e5959cacd31a0431594412ccf230c3695665a8ce17a2b31c4432395598630e93f4acbf199cb2ec67308e90f0e1e183e6acb71a0431584fd07b210dc2f294670a71087610e8032acb35894b1b83e0acaf0f0c1f0565580ce2234264565382ba04bab28c62b2c85593e311961e8c0f181c3a4564d8c3e32e2b25c6810c3e51f4461935cac9312e423b5647848a11fab22c26d05ed4d9639f93649f3f3e7c1d583ad1f21580eb018546ac87188c6514f9fa01a0ebc7cf564189fa14e2b1fc051009e0772b1ec0fb05ed58ee1e58504a3af475c33d854aa447014c91156398c9a17dab1bd625010610a411385f6ac6b1a1c14d563382ae0dda8d4d1a92c6317dc88e85fca8e751cc3a3562f85b658b607682f6ac5705e4b10428b831615dc14556298af2589e06981daac4b17f4a568226ac4705e49c25621861a46f28e5c6c92395587e8cd961d91b6239a9b0c62b0d0250eca5e82dd124e4d8415c561b84de108c3275619860a0864b085617848a1cfc9fa835b0c3a0d943a45163850a458ab0ac0bd03da06eab09c61d040a583ab08c283047e080a909d3f5220a108c90984a50a994bd69468911227a444434492f507061c1c32e9184ac1f1a242f3560d8aee582e2aa8184ac131a6c2af84e5017a236423d8219233d0616b0381850a92152c28184530065581e28084510a8d581622380bd0d4e11f2b01c7250cf958060bc84e7860e4b6a270c4e709c157fe3159447297957f634b88d10e221ddaafdd5132bf309bc327543b8d5a1a04a5e862b287557de108944d2a0a51baafac6812be61eeca2655f3842209d4a3851ff8d864fd4122861d23fd5736488865d2b9957c613d869b0cf957be88293f507fb108c1fe53a989a24ea29dbc6a729524edc15e55eda8ea1b4aaf5c17b0a9d57a6417891ca5f74bec8c2524389d6490aa26c2fb2899579e3d887fd02dd0c2e3a8830a813b10ac04e558182b65602001c04d000557962b49456a557015495554ab873e52aa8c6c6832319578e39a949486c3041c1b054b38282079aa0ed4b316e54ef6137941ca59f195c9de48fd89fa4b3a12ec25d11f904662068118a46301449185159874a4562ab3c1492acd17ce06d85f2aacb037cab2557781b655daad8c5d72b6157860a28132815f036c057555382b6554aaefc0d7278550861379420a857093ca15538184a64e0296ec73725b91f1e2e987c683f717540fd47c58baa1f121dfc5d3077d575634f95d4ab6f03ccadb558f84d2563aaa8c2692aa14f9e1d193e6abbb0584296557d8b4255f2abcc4292af156262dd9588aad31134ab4539184924e42a20c6812881530e34e94c2aa2319a4a8855db82b6507a9c7c265271d4cce34193328aa715cc2a948ed8e7223b2472c73911c9234635c88d0918f09ac463433f808e0cfaa5dc41d2975576621394eaa82b1ceca0a53258e624c9297bc41d25ed459e20e9166a2b701048ad51178d92034c16d430b8ba2445c8d8430986160c22aebd19f241a05f41c755d58ac6530aae9c2f126a157461d2877aab9f07ac0f48084ab9b44f41bf54ab8e62089446c94ab050209f4019830b02560d22ae5c4470ab2152a9acc3a126b157069048384a777194432a93baab7f1cfc30d55bd885e14ba90ec26b243956ee3618618ab730f8c01580beab6f099415482f6ab67099411355a9885a1bc4136864eab3f105c07387b2ab2f10ac295558f8852574aac2c049028a1f0299dc227267608a2abac24f0bc608560fa8214859f0fbc00680c481430a1c16780a0aabb1b2425853ad88524eb2aa8c5f1045553060a887c0a87b1a6c37c54318cea19ec25b450981ea14228a0c26d228150a623695ae86130c240195427806208a2a12c3c127b1505e25093eb81de13c29f4c68f086e117a918c15524614f9e2b193eea2ab4b6c8aa93e382fe4f6e0be9196a7ab10d422f53c98a361d2c382850ea31b0b948878701a31a1b5216cc41f07fd0b4616c867505a1199638187010cc94f162e886ab11b54d362bd8bf4a6631a74a60515987121a9438c877ca1d724ac3c350dfa4c217a2773c6812879371634c826d0de2479c23a48239dce43ac24290de858316043c8429582de1fdc3f0412988220ef408cc48307dd04563e188a10a45043e91b95a48027004c80c81151046046479a810b1e0200dc0898f5b021e020c094802f052a407416090171b8a09747fa804b22b256cc3de8457203e48dcae84dc58582405c14a901d0026406408a882302323cd40858f01006e044c7ad810f010604a40178fcd22b256cc22b901f08e639ecad287cd0fca1f04ab3804b200e09847fa45bd8d2a17da160c295203a046479a810b2b990a5600982952031045601781191e6a045c08a82c12036042c78082950b79142623680be852b0464a5c8f348027043c03f80830026103414a401382323cd40858f01021e) (ReplayFast.packedGroup 6 0x5c6633b872aae2f091463e56158abe0e7cb0a56638af2598ab8ac11f036d5c4e3608614ae230c243955607829e542a909d5ef2426581a385c6610e160dfab87c4b90b851f263d587c8ae1b0b7415d56ef88325bbab85c69f08f15c262f183daae0f00f401f81b6addf0384b7780aca5af0c1c96b570588321f02b81c7170a995c061ec93d4adff062cb1056fd8c3a0f3c2fa56fb88321322b31c4d12cc55a561ec9694adf310d446b56f7840a0a5aa20c7470a0e5102b7ac05300aa186a658c6ab19615bce48b8764ad1713f4b4556f1886e1182273c18109cd5bbe91c84c8addb2bc499a8b68add72e0c9309686ac17090cb0556e9898e037436a865b08c15b9e062923fa47e079a0b9c08b01ba05cab72c3ab07623ed2b71c16727095b860818124a963040c0a394b0adbf00dc01d8512adbb222443183daadb315c442d8884ad9b059c88c56c98ace5a12b08c30f2c215b1e22685730a955af621b8755107a20dc46b91c306fa59b2b57c4b908bd5aa6143828300655a9e25e93d4ad4b11348e556a1a56617a2b4ac51326d6047c05381b48aa75a742a98c62acdf0f642e784370d0a498443d88d7220e1b3422f5669847e5832b33c11f0a21059609c8164aca31a34930882b2c920a6c1e780a708ed592634685e4ac1305d4b0451e183b6076406591e0ac3f0f6434585e528c351849b5560390b615c2966c50f0ace4b32832d065040a51baa3ac17b0aee1522a39c5d10d66235a0c2c69b287a169c275818507c2086c2fc546d8d66236a966c51721ab07b42e1504b873e1cc49929335044a4d14966955708520adc05b915e8aa75a742a9904b0f3a317a825d69d18c9154eb4e86cb0f421584b3796a12d3a43542a986cb0f421a8c22b858720962c9c1b582fb28da1cb4a28947315961a1c13a81ed28ea20ec45b83230e921d3409187370a3e56cc0b38385109644f4464885323361b641dc86af24b556ceb1495ef18b151d613a884911d60e148cd81670d561abcb1495ef184551ce30e96c70bee1a1c102900ea8db0bec1b5946d2d6a3142a36d6512d922b84a25868115761abc369966911d620ec45b96950645514601883dd2c494e8e8f6955706ee4b64b238157050e0a0c9b28311862200ca830c68724c220ac464944105361b641e780a72c91412e36583a529864ea413d965111b20814b668b4516321a042f386af2ccd403e13a8297251251ba745d4732335154e86a966f2d425a742a986cb0f424e8cb548bc50d961e849d1836b0d0a5144a3690610e5a412c807911d2b6601040118e8aa097544c8f6955720ca412c11392d90506591a830c2fb06d61d5483082752d6a51d463a8c1d0af207b4b52546d8ee21a74b66545185f61874b6396512dba09d4396869d09fa17dc2fa8205079e0a5c415946ca7471b2c1d294c32ca25b322a9d0d52cde5a84b4e8b090d0a5b644c289810eaa1b2c3d087570aa62a2c13a96a728a22c64b018b33086e5abc5a2872d27462d2c2e886ab2c3d4e8e2eb873f220a56bc1fd9625005a0c3c9d156af89fa1a14b5996bd2cb6047c053816703da06dab01c6c9089a15cc0c282832c05514658486852db21abcb5884352c3e1b4c5a285d111d21cb45a58827220a0a5cad79450a8eb1a1435784352c3e1b4c3819474ad4f2c243b8869d168a59f41ec86ab16965a9c9fa455396121a941d294c30efa2d1438b96b11632154cb5756dd8c3a188cb6dd3f518f95b6630e862327ea2d2ab6bc5390cc60e0ab6ac66307095b4e364844d0cf95a1e1ec9440a1ab0b94b4e968715954186b6386cb15c25b241ec90612da64352832c5f70bfa419496c56cd86d65b3482c56d3ac361912b57cb09168a5abc5995687ad3a1b2c3d086a505ba0e9413d82bd016e59bca6182b906961df438c87112d0e0d6c1a58f1b0e321c44a898267010a055c1b1566fad3a1b2c3d085612cdd5b3e1f28476ad8709141ad566fad3a5b0cb3786cb0f420e8cb675065ab5e4412745d00f20de3a2c323911d228217c483256d1850e00cab67c3050e5e1b2c99896cf0686594480f8265213a0bdc03e864ead9f4cc436596512d9b586c322909cac374fd4b0d9104aca318749fa9650ad971a8c9f356c9879e2b84a5d9441220a4984573890925b95b1e30e86232d8b4fd457356c385ca5a74b378acaad830f3c08f8512a0cb419422d9060ad7f0394aaf511d8bee17f413695af220a4472b22c07f0c9d3a2e745900f20de03ccb2256bdacfa196cb5dc3d928ca5102b5cc3cf2d6f12e423a56b58d0e084431594450bce1c1c93a56b387b251049598512ad631abc315868107b212f4a2088c391861b42b57c68109fa10dc1ec965b2882059c466887d112e118c28980a7023e06f2b56c27b23895aae1829325266a5a0c96695570e7e4472a50c57702f65282b52d6a502ce5706ae0966cad5307b42bb817b2d494996932944cad4f517484356a583b2076c8b596a3a75606dab37c6cb2cde1e82b50d69d2d3f588c5c0569d8af65a12b4dc23106ca0d6a2bac17b0ae95a262af80bd2d1a5a22b4cc55f2c295a5e0918322ad2b14343a65693884e0f82b48d4ab2d055a3e1cf86a70abe02f446c9535037606f411282190b7e04ac9d38477088a467c03783e4ad1b0e7c0f7812d2ce95a2e21d8538ad131a9c33a9409295254d410f84e08aeb15d42aa91fc8407))) (q (ReplayFast.packedGroup 6 0x498444885e70a22081408f8348898f06143d484c71882146c97294bf09de301c29284bb211a1dcc874565b884e0fa2972c51b0f5213f445296850ace473492088a91126144408f965b0e5a1a74897836506d64b94566565ba97e3062566d4bf1625131e0c28685098e596c28d84c52d022b341728e8b2d0a159c2c888bf1192475436c861d27ea52fc6024acdad0222cc262851b0f521d64566872d0d3a1cf4b4285670b2222f4449912f06ca0dac54283a3060a56c41a284fb2ccd596e0c2965b185d3a2e35586230e6e3a2ab2dc4c70d0a0614b428567239a22ac4648abf05ca4754b28d4bf2699593e39694738d3a17f2972c3a3060a0d12842c5d10d56593a263c1850f521a9422e83a5098e146c26296811166421439692e50d0a1d6445f887b11921b1c13d867d0866117c23083cf014e17d415e861d05ba1b62842c4c5210a22fc97250858d0a1d6443d88c90d8e09ec33e843308c2029c15e82dd0daa1b64355861d20cb4fd463648b38a365a1c315947324c21c144848746898f061461781850f520e943528685170a1d64263872d2d5652fc2778b1d17ea0dac35784bd20f2380c82a96bd2a264192263c28d187a10dc34283d92d0e596cb5896bb118a23348e1887d239a117c2b884c711661f3ca984b85aca22d5cb288b8516f5229625d856911492e16b34851b210a594434284c52d062a4c1728b8511e21edc9724b858daa1b64355861d27ea2e12b41d6692d03131428d96c9114b22948e6566996ea59468f787a8aae3010c02085fca567047c10285112566179a9afc5670a65087610e9680a27f07840da50858f521d6435283a5241e2dd428d873d210a2d745ac84fd2d8222f489f8b5b0e5a5a0c897836b15dd44fe31586812d1d421639e87a9241e2dd428d83a50eb24214b41913f06d62bec26294bf09de1494846513f8a3644fc26284bb2ca144fe9af913ea10b1ea49078b750a360e9422e9669210a0d941b5957117062bd4397830528aa0d1427d811f2d6555c6ab88af72d625baea5f8af0aae313f43978305068a047cb598b76a10b1ea49078b750a360e9422e84c5227e4d7c397945509f642145c1947387b24ad4b435085874a2dd428d84c5210a4d7ea8a9513242213e48465085898a146c1d2845d062e1cbca2a956b297e13bca39908d210a16449af83d90ad25bb289cd139239944fe82b90552ae210ac89f56e58ad24a0ab60d4bf16aa130c2b48590ad1f22fc45e9261112622dc2f385110e9a081418f811f06ca0d045775669972a2e1c92085692ca352fc5b55473917e5bac27e88bf117649844539687243215a45b452e5ad921642966c6c70f2944be44988b70e9a1d2c30e8705225e17d2920c4fd25c94846a8992e0844b146c28f4185ae3a06143cd8c62830b0894b8e879b030a13942a88699088e11ec942875b016a1af40bd931723e21404281914d050628440194f6f8aee48420c2c18506ca594411285538aaa15dc2a4871f0e5207b4b8394a32cd20d6a0c2c2250aaa5944b638553259a5c743cd874f030a3dbc48c8acb178a300413a8691086a484ca398c58830b5c742a9879b030a46b45e24185844a1d6c2aa965123e25c7435e95f108a209ec178924124e65b1c3cd8917116e484c62c873725ba1d24628861d030959460bd8224ac4308fc169546b888e11ea966d71d0f364b34112530982b604ba966cb81225706049c24f6fa21e46b45554f4183da06e2112d71d0f3630ecb8e879b18c6154cb10971d044a44ac3b2869909ca0de43af85870abe5c8c96683a7211e3dbc0f68fad037203948b5955f1e814b362af87651222470c48b889309fa139405e93a708ee10cc1e792cd221944ae2a996210eca2464415971d044a1a64272879b0e9e157cb91946b159609d434881ed2cc64c246288731225618ec62c8c012b671744359843b11ad4c263488765122e22dc48c926126121794b2883cf2dca11d496e84452b654c2630e862127ea3162895c699225617dca048205261151ae2af80bd28465a3a9a9d10707b251aa112d71d0f3630ecb8e879b18c608942a996212e3a1e6c3b2891123860de43af9353074e2f148e6966d0ace059c0f681d903b645ac9d581b4a6a71d9427e89170e9e09ec178964718b24d4c17d8b26844b5c743cd8c63044a5c743cd8bc50aa658843b2891109fa470c48c9261122e5c743cd874f2cda5b041bd96e326a6316462896fd8c764fd29a9c5d126a544ae34a86f9225617dab60c5532c421d9448891c32cda059c21b868f2e3a0c1489e8917116e24643cd874f0e1607b4b148acb04ea0dfc46b87072c2e31643598c00a5635bf42874225ae3a1a6c18285530f361d9427e89171126246443d9261073e089413d82f1057208149588bdf2c1e591c9a2c62117cd4ac613d869b086e4ac46284225844a5064b609344adc7224c3a785cf220e0f6447c87410a1d5886b8e879b18765884b8e879b17015886b9396e2a7b71c741869621030e49dc9ed57278aa65c7434c84e50eca5c8c9c25725824a1f9444457239222470c48b88930abe13f40b385390a6a10cc2b3847b08ea063c1e785c30a2e143ab71d71d0f362f14b8e879b2dc630eab90c15723d55b8e2a9971d0f362e0434787631222470cb71966ca0974cd4377904a8a3f147c29084a2ae3f45bc946571d8aa61d7cb8dd69d0f41) (q (ReplayFast.packedGroup 6 0xb4c05080d306a211541e5872a97532fd45dc4aa5915a47321c4c38926aa1e5c1114389ab62311c9aa8aa5074e0a3494c83890f5231145fa8765122e2444b42827b05e2470c2b3964717522ca4633836b05f6174439b9476954b2a949aa55b197ea1594ad895cb8f46427aad8cbf52d0a159c6178bb9239a22b448d91ad188955be79490fb0a1a435a552caa50f5155560c59370a91f15bc941465f91f2229c32f51838d76134c37c470f8ea21c3a5fad62317e9419634391829d971d54423906497eb2fd476593a3a716311a5fad37917e94b9645b96169dcb14948594bf596ea5b2c5fa4c3da3e23b942a64bf5a7460ea439a8c45187a2fd46174c3f8e6a245c48888b7222246c4b0b8c3e987b1cd4a4787651882244488894bc97eb27c43ad817b262e572c38f85670afe1e145fa89230d6a1ed4972928d1879523e88d930f17ea159ca28c44309a6472a9f3c73f24cd4e8e7658c46a7172c749678b74a31f1ab48c753838eb61af48a752cf87521cd43a8836b05f61984a3b884990924b3a387c6610e1e23e490292cf924a51e2330c661259d222e31092dd111623b29a6c0530eba1a6435e9385050a08fc0c193db239d474635e91d0a61b4264844850d1e254b9634892faa57310a4a7552b38d7a57c2934c3b12099455e05e81baa2ab174421d946ca25f1604881511dad0a15f4af74ecba0c23b2a160c73d05813b2e765908d8efe088c9aa4e89834e3a22842c18122113b2e765906f8e7a49a2832c70b11ed3b2e3cb8c4520c23b2a1c4cb75061a0e2455f4ecbad0a1d9448891c30ace3b2c6174c3d93e62afcb488c3ca0c31604816c17b2b953f062238559262e47c4772c5010a065aa433e4e9b80ee010c01e80712aaa4e2a552ce9b154a30bc772876512225a148e18567250652fc5584ee5a21e24448e196850ace3b2e94196509d371e5c6224ba9a39a4a0ca5f8ba89727443c3b1868f15452a961cf830715492cb621c95e695f3134c566c44308f10c1e17896ac84330e7c183827f22aa236410c95d6954b30bc3cb86b9188a1d9448891c3177247342b39102950310941f4496d8ad24ae4b7245f7820204fc9c144c78b0655ba111c1850f52088c351856327ce131c2fb872d2baa5144620896d06d6146c39e8aa492db146c59784fd159a15a4b7288a92386224c89788b90a1e495c2c983cf09720eb41d885fd08ee56dc81645f78d464f9c2b18c410a3617dc590836b12da1b1cb4294bf0a4a41a485695152a2647b427b9045075e3f040d381cb28460b5a4b6d093242241622fbc6a327ce1cf42b183a50efa1c645c944c78f521a8c9f38563098e1cb4aea945126620e74765851b20ca2a0434382e504ea25b41b582fb201e08142fb861d0e9a2424481890b1056211c41c87b92c6a0e1419183b9014e059c08f81e1036d25b628d945115023a2c39e95710bae1d6483083652d0a45a42928e9b12da2cb49fa824515f2441274dc51b08ae29f485683ad1f82069c0e58e9b2bbe3b92830c73d28a22a92540c51b0e7a2a041b58aa5954a555c830806b06ed2a065428a7d297e2a02832c51b20ca0dac83782e5210a47b45525085a10a14948065085a4224112837ca9314fa52fc547506595ea29f4b754ecb8f521a8c9f384c70e5a5754a288ecb0eaa2afc34382752d0a30bca5f934d2bde10ec8428c3ea0c355c4aab951327460ddc2fb8157295e089c18783629d971ea42b184c726620e745ba4af98c7a0d6c18796d122ad1db60809382898f1ea435193e70ac63b2c28d876d15f22cac1b584c70c3a188c8324af98a3629f457c836b098e187431193f5297e305a57cd4bf161d29f62618569291e5b923b6c7a91d9629f428d86a327ce158c315876d15f21a8c9f38b1a972709ec5c291c506960bb41ad963306c51db6315851b0f521a8c9f3856309fa131c1b5876d074a5a142b38a8305ca09d48308895115622fc28785330b220f3c21996b68edb146c35185630eda1df253ec51b0d464f9c53e906f06d61a8c9f38563098e187431193f523de2e4a837d1ef15ed29f628d86a327ce158c3158a7d15f30dac2634a7d8a3618ac39e86a327ce158c263836520de0e741d28a7d05ca3a2c57c93f5048a44141ac84232972193c1369044a0df1a8c9f385630efa472438c835b069609145c28af91d1629f2765cc3d0f521a8c9f385630c563b2c1b58e8f20de0e9455f44c7898e544c90895f921f141be82c95fb21393b2e35193e716393a3e1b596b4898f131c8344b8584f62362552c52520d1131e83795bd085e5912111c185098e2efc5c28bb9176e146c3d492b30e5a1a741118aa512065a0c30e862327ea2ef2552c4fd0a36229c44888390a1e0f3c2fe82052dca51bc97242238e7a146c34e872d2ae21d641d183052d5656c4b34927704462a841728525212e407488e826d05ee56dc8a080ed1d1e423476584c32bbd088e30e862327ea17d42fb8aa5261a088c172807d084e0bdc80e5669860a04b41ba8344a56713f428d87a90eb21b1cb4285672cd218ac959968f250614cc219934b25ca0dacb5a94bf153d4d2e352845d26955a3e28d88a9116e5a0e3a6836b16014ace39783a3060a4acab34d6691176229c9418baaacd3495c2618baba97e2eaa972d4bf15fd1db63b6852521254ace315868125ca1d341b2834325660d12972c9091206) (ReplayFast.packedGroup 6 0x583c92a928caf37104c20b93e8af131a64bc4544984f60bc41cf9448af3310dc46b5797a30252bc30b57738ac21e9ab47c5d72d1d45563a99154a3a31d748e85709882a5c228a7c75b229d5b4e3ad96d2a29b1d6c8a654758aaa51d274dd2851d35182e39c860a95f31a6457c534b8eae4d2a9edc67927b55a962bf96a4a6bb1a349ae55fd8f2e57f2a10c04f284123d62ad839d03020e3c38c977311e95e5602592c0a4eb1a349ae821124e95e4e34c86bd017a0bc413d82bb08ee563ca1e543f8d1a18849ae943f25b95e46345977aa57715840bd857725755e3e21584f0aba31a94ae8578d89ca11ec23b9409088a570ca49578b8d7a524abc4c4e50df55e1e25c847aaee30204bb856e981c65ba2bc2c6230c422d02bc0c3a32f015e0e2b092eaaf031584ba157618a3623dcbb0577f89fa30eabb5d76b25195df634e9570aef70f649ea5779923221ec9ea47bb8f760dfabbbc07909e15dd631092d1287e442abb5c6212ed506260698188a7ab12ec9ea57738cda1df2bb8c07909e5521e3558623290d5dbe35784c30da15db635586d0aed74b8c88557698d3a1cb428d8893116e4ac2bb3c3cf0c3a4afaa43d48722155d968e196e4aec7117c25c85c8aec3202c481888f25634ac4885575f82f6075abaec5670b215d6e2bd8792a3ab1a148ea515782f6455abaccbbf2d962c82babc6970f3a5d562b0877aaea70bc4a1e575187820f8ab96c1ed2e59532634d86bd29915d3e35d84b0ae9b130c36a574b898a1a1436a57498d5a1b42ba3c4c317d54cfe35d933eadf31a3cb7c57458ce611f2ba1c72f0ef1205e4518816ae8322dc424573f8ada2302b75c7572dd55cf626d85790b8d597634c84e5085e109cb2e9492a6b31a949ac573b8d924d3a169c27b0d7a0bc416957398cf60b52b9bc56b24315cd628d80a0a24315b489057338d6a2c4ab98c6b50ade1e2295dc5490a961c5c95d572d8aaa5cb2b97c27b05a95cb62bb817b055617140ae81b8ae5719b433986f685571714acb85c6853f0a7c155867cae530434b2946198d6e1862b93c55f09ca171ab91c1672c515c760bb80cf03b55c3e3a386d10a2e5c3ab89c0b5089211ea472c62311c95c1e3da8764843b1cc410e56eda7764beab75c6c926955b468bc928cad6f0084b5b56c18d361bda3b4c76906fd57e635b95f8ad7b09f4aa84e9b8d323a6a8abc55922ad3a6e021803d15f23a6ab5dc667281211f421284f6ad6f01ac09753118d464c42b5ac051009e07529bfd37f122d5ace38888d0ad6305ec5fa55f98d2a57e2b55c42d09e1480613a910f24020dfab3cc4352cf15aa635a8780ad231cd48ee465f8ea61e04492865f12455a3e2ec86451cc95a1e9389296ad071cfcb895651a2d60d62b22d4bb08e958e617d827504220e14a82d5050649510631586810e6a249c492944124c222dc18cc5e706321d229f7c3a327dd58de47c88a90a65447e288911f0a65510631585cf0e6a1d44493892524c222dca2088f8ac6719ec16b5627a2b60d62b02d13d118957ee39783a30eed57e631d86f69f831af43ad86991f8157c62bf9626abcf034c0ee55c58cea0af2a4dc559293517d634a85f4ab631a6c15d5479922e224c2885477a22244f4a3c48ed8c4223b2a36c69b057951962e8946c8c171ac430553f3914e1ed49909640a7474974941538b84e247fa64bd2f708f9304e8b581b497ab1564b024b398e7a1e42273c2272c6e58e21c6cbd5182612f464b40a19672139c13f80a103020e641c64b378a7e19f2273cb3709ce4e8a188c30f06214d1e1e1956b0a9d30fe06c81e689cf2ce40509209167202842738b37060a311c5ba83a9188a30fc3b252cba132428c3a2905aa53319ec22884532a6a00ca904c55b27e145b6ab6882497eb11345fa512b8d2e1e5c3ba4b938762412259cd16d17260e8c1ce938b16712fd62bf854a972745b4050912b188a0c148b6839517ea2ce45c98b75075230fa895d12b074d4676349919c843b55c410e470b908e1c2c46e4ba98a8e067c2a747918f222ea43ca516da39245b28f2c041007e0d228b6cb3922da1dfc0508c2f2715467635a8435277d45b65ba8b3907521dfc3d19082985f1cbc2ad83ca981b44f4a264ba98d721ea259ccc47166f0284594c5812d092b66965878495af0e5c8e440a1ac4602821e5c77923ca1df21c4c1672cd903268ce91cc81432dd41c4873507524b3c1e58ba90142032459484fd086e1c3c17c8ad7074a2a1a56bc2750d264efc3588b3726ca1cfc12293f5027256441ad40c981420e8c1e540a187120f2c5d492cf07520324050914315ae1ddc3978a87166a4a6413d936116712b5e34b86a515b22b5c517d4bd22da5a1a050c38901920f2c050938b071102865fa877f0f4e028455f40c987120ea40649082945b0f6459a40c987122ea4617843707521a4c13a93bf0d6a1ac439a84fd0e1e0c04904816902d61dfc3d38bf5019209149fa96fd0dde517451683d920e928b660683d181a60b42064ca2d145e303c0698ec901921f6442c87af07760f4483a95af07c241dc20383f4a5331a2c1ec86970eae1af4178934b04f610cc9f982bd040a029ca32934681430c1439786970efa0284178827b2b8a0d12633c6ef05a10f2e1c483a90efe2fd42b287a3216d0e261c48c468143117434b875705e21af49a5827b269e))))) (q (q (q (ReplayFast.packedGroup 6 0x5822931c4fd07b2144a65ec579095d32562b788c09823481449588c0902f1d4435a843511ae212c493935b06fd1e7e1ec946126e90a463cf8291186d1e7e93185670e2e526c62d8389182232f43bf872f0b0e1e7c93188170ace1cc464a8bb109de0f6426290cb02f64d1a64ac7171929304640b92630ace1c5cbec8c11192b1134af54817997a498c2b68cb50ace1c5cbf18547102e155464a48178e2e0e2440b949b0e2e5f92bf1ccbd24c615b438b84472fc65f96a3a8bd2afc7498c65e856d071232d438b881728ea3252931c72f18c20e249468cbd122244448f99262902f1a041ec881723590a4665e82912fc615ac62157e3996a32f4987873924c75f8462a4cbb8d020f6421b91cd098a498a65ac72f18c10a463978c6107124a3465a8587062e598c62d8291178132d63978cbd196a0ea465d8c2925af15bc4608923114e523a65dc389197a0ea434491a323665f846104cb5997a1d441c485cf0e5e13f4bf18cbb18522e8434086af0ade10ec65a89271246235c453827125ad32d665e872f23e65f8465a57e38d12468c5fe56958d5a1e1a29dc1670a75432630f90c8a8fb15542a4519581f613ca40bd1952d4d0a4648b8893123221ec93084fd0d121d3c1ec966f26ea441c9b585130a1e07dc317862d0522052c10988170a45505688392550ec532f61c4872f282a32f43d08cc10d024a3448c88c928fa2bacb4a97e1196e187cbb657e18e625f6aa3ec72f282a33041c48cbd251a2464464873128fa32dcbedd61b2c015a563978cc107124a3448891c3122e224c48c887b2d2a30ac25e84c317de32641cf855f213d5a5625c83890d021c5438996a5190613f4a028bef07b213148e684370a26143c64c856703da5d8aa0ac711282a57962bd92cca82b1cbc38887a924154c2e27e95e4a5cb13f4b4a43898e620e2462649d7830a1ea221fc917116e246446a87370e321c44304969b0e910e26bed8765087e1cd44eb80a1122e22dc885861d27ea0e2210cc6a70431275e9bc89d6952f4724199960093af0e24361843f0e6a5f6c3988715261646b488789d707521d8c3288a972309275e4eb8b5a952f10fc1c487350e324b9449249d793ae2a5a985c7350e3246ae9728916887f0e248d5843f014250540c2930aadbb108c134864ea82b10fc050857b235510fea0a843f23561cc42c08c30a82b0e24a0a91aa887f46ac1c494150e625f6c8d585670b061d94a4c851b0ec222ec2c880e5264610fc2618bf6ad8759b4b44d16f2359580638c87112d8549b69b294b9220946ae3988c5084335a2410c502b8ace0602772c04d0096182a59bc0370076145221fc4fd122e244444991c30a1e45148868411099610fcb6e41818e321c5c1ca8181071e19ec2a748e58abe02f4353978c8713239459b80a1071206149aa438987121af4772438991ca2cdc05081850e62328c65486450c460e24570839f21453b964728b3701421cc40c28ca31dca2b841c4d7db221e24448e186910e621c5c9bc8b9b04ea51d40f68c7522aa3074b31962907122f7a772c2d30d360bc411d86f70df610b43254ab38d3247424ebd30f0ade275a472c8e52fb61cc4b838923236231224ebd66316d123963988c49166e028447293792fb61cc439a911b0e2e0ea4a3a8b8291cb1ac439a8b3701421cc447289d707522da24ebc73113aa275cbed960105162acc6018691245652525e3c57324d9239659b80a10af2598c39897db166e0284772937920561c5c8d58bc7235a472c0c4891909b60fac46a88e518dd40ae22683a917053b96bed87310e323b9414291bd02ce1d9448891c32cda598c5dd4ee58e620ea45bb4b37966e146cbed873120561cdcbef97e119521cc439785870f461af428d97db0eca245c48d88b70f6e442c3a5861d1dca164c2cb856709721bd4336869917be12ec8e58c1c9dcb161c1d68ee4afc35f6c39b87310d624de45bb914f87524614856d1790ec92a5e5c1914f152d40ae3988c48966f2cdcb4285670e625f8448891c30b02160c6369283182d2cde39b851b0b0e1cc439787190e2a1c4c38886c726aa5a143d485672fc2245c488891b116e470c3db910b0e96164c2c8861d06ca0ec41d684b92fc6149481590ad253a1ba459b8564afc75a142b386c70e321c5438987110d321be494e867d229a10cc8868c30afc31d94bed57df8e6e1a0c311948aafbb1ad42b78780afb71cbc3988c4eafb31c5ca3a54478e6a511cb4857d78efe0612beac6230c3e32aabe9c29108c55106a2096909fe341348bb8ff0afa34734a339374a60b146c39a9304af9f108420057cd8d1e1c1492e9218af9703dc17b55a1885a5682be4c36b0e915f1e2268188af8b0b948ea57a1887e1104bd057c38f2e149487d57c182f64ee2489c9130ec55efe39a8780af7b1d8449157bb82c20214210842b095d5ee627e8510af6f034c25852278492489a91dc1e7247654babdac4270086013c076921caf674124784850d206d5ec67dc8fc50a1a3bf297ed2dd0c424bf2bd7c3af20bd5eb607982f6aa870a14aa157ab8d321be437b84e50f455ea627e850eaf4f061405057638a2e1434bb157a5830a1e8a42bc17b10ad5e8e22184d308e9421647a855b21095e863d887fd02d94b5e96b853aa41b1a649b88727241a474296bc16725ad477e26986bb23bd5e7e8aa8910af3b) (q (ReplayFast.packedGroup 6 0xe488386330c62245c45b889303020c5c3b485170a1e145438284fd09fe0ccc51492ac8ed30e243448291251a246443d970109725dec05081810e5e5e943b687690b911db61c481810d12159c9d18c3a8ed30a4425d81ed01410f0e86b83c307ce0fa41e681ed0b950e0e148838903021cbcbd2831709fa4a3448b8893070602842af81ed0b8a3f242e385170a22051c3b68f510a430564acb43838522060439797a50b0e146c92492c686df06045e2836f07060e2434485210ace160c9d18ba68a431c4496643838d7e44bc5db436f8e5e2f0a199c5210e96052428a418185220ccc1b78717152e0e0c63d833306de159c0c08389251a245c45b838905220ccc39a87692fb20284bb596d08ed30e24344829106660dbc2b387350e2e0ea48d992f502ce4ee42a7844717590e0e148873507120c5c34583d918f646b448c891712222474930887b112622dc888913d0f724b4465e91850cba196c22f846301c23be4b6883830ed21c3428793530a26146ca5883b49df30ccc815836e997b0e241488c7b235a2464930873525a2245c45b83330e320ea4aaa96d098f70ccc38b97c10e5e2ffa5d6d1ab17592a5e2b695ea91db15b45b248d387b21454868814929721db47a44809875246ca199c29106660e243448a9706de2024469856f251a245c45b8735075246cc8d58bf891a72024148833307121a2454b873517e61ad4445c3a925f520261b7856701a6202477c829106660e2438888d309b6472c65e8055089e112c06986c9094e08c411f8245080201dc019813b03be45840b38365111630ccb618bbc91a70dbc2b380d310123be4148877f0e5e5cd429285650f4643ea404c29106660dbc39a8389101202842b5976b2fc230ca404c29106660e24b31928d12324984b4d829107122efcbf092d118a50cce54b836f0e5e31ec90d836f0e5e0ccc62b86b1052215ac05087510712173cb3188ed11a62f0c454868b086e59b41be880886674fd4b0080d3048a5f8419982d107521bbc8414c7b8e5e30e254bcc7b05220e2438c969b2e1e4a3448b96f926e2059cb61916306661c643888a9711a60d6c5de89f7269a314ab7cc389251a5be448b570fa6f22dcab7cc2910e6a22dc46996d1a3562de2b4dc6890c564a34b22c6ad0e6a246448b8911119222dc88886d30e920eaca5e539da4aa46b29c9c9092e1d23b647691b0a7071aec25653018d32110c06984d32c8a55728fbc29d01be0a5a37fc6310e8a16442c980e509950dbe14891f707121a2439a93010f0a0dbc0508763122e22dc37f436f86de0a4439a91f726021e0435a930f0e2e3dbcb318bf2a6030e24b6891f785221cd463d83a926d2249445b91ab273a1cbc62b4c7b8e5e4de45bf4be5a3864c0219cc7310af20ce25acd6e5098f13d4bee436fa6f2131c3978b7f06de0ea414887350f0a249445b84c70e5e1c649ce961717ca2b6463d436f8e2e2d64a3a829101425cd4148873507521e1449288b70e960dbc1c4910b0c661884318861d272624a43db84c70e5e0c5c2c8859303ca47dc9fa8be4a3ef2494449892710f64984345977b27052d6614884c707121cbc38b8b610d1651d45c797352f822dbc8fb977a898f0e249468b592d360e2414884c7122e244445b911123e62de439a91ab8e32585a5acd37907120a4426387350e3251f49878b7916b246ac8d644c78e6a131ab4dc7192aa957aea3a80a0a3ef47dc890547dada247ca9ced1f311db2494469c8b711a60a441c487190e2223b4b4d92dc898f4a344889111098d4e4e39a9691272652029c1cb3714121ef491287e307b24d4c28a84ff02494c5e3d191de8dff1cd428d86ff260932d639a84c787521e12148ccb507120a44263928d122244f4888937916fa4c5c2b5933ca62f1c5c98b97c1186d4c5e61b8cb505220e24946871702f64c5c3448bfd123221ecbbd8bc0a67b0ea46475201a2f21e1a64cd28d0711131e2638c628673110c35d84e50d3212b42af94bb28950b0e33197d285230a449bc8b7c8523131c1c48cb50d120a441618c430672061464184fd0ec6246448b891110f6224c8e18c990ace15e48a28c2a993313f40f6972717de10dc1ec92632ec6143a19cccb507120ea49468911222244f464785670671323e3c387850cba4e7256dc1ed2c510ce665a8389251a244488891c31232498434483a923662b6c19c8c7911de308219cc3890e324fd430e85e52c0249b41998339191d2b6e14886bd196a0e24946891d0f720ea497a816709b62b6a647d07b17a7143478644a78cf6129c16d4adbac52034c8e581e10cf60edc16e82d6858732d426383890d120a4438b8715058632641d491b325ea323c0b393f50c3a50545e984472706153c56d856724021c1c99e42c3996a0e2438b82c307524bd4946816712224444a3e85670ae623045fe42c385221af426387310e2a1c440c295eb17de1a6427284470aa2524cbc4914d08ea09b416194bb0852582630d864aabd7131c14886bd196a0e2434483d9282a1d8c30e891910f657ac331827508be2bac25c9752abd70e242638cb50d1250543b189190c3a1d3c2e7871727ea32dc5e38c2b0d665be2263c4c70e2230dca4dc5812599131e2638cb507121a2438893a30ace4b32263cbfd0e22131a964c4e52591518632586fca6b705ec98b5347817a1394b4c855f2846) (ReplayFast.packedGroup 6 0x1764659948398b618843228e16a777044caa352e998b618847324de38e6e188497486089b93175c2ec86449afb378c6e483b11af94e960c287a4a73f10b4457539d96a22d143108b4aa6ff19bc33a86f6a43f10ac90f535fa74a245a8ccc6832345182e8f991990c154d5e0508c42a6a73f24878858d21fd4d367e490fb0b1e43c2994d04d216e0ebc7e45317928629047458a36a5f71cd42b5973517ca525a97ad7350e9543be9bf8762a1c71a3c311948323593bae8778eeb090a438a873cee309164372777d0f321ce121477752c78ad248ca961d1f316f1243e39b890ea4d31ad4bdf52278d7e1cecb7a51ab80d601bc295517b884210ac2564a97a3962a5c0c451638d0659143b150d184ea1a44bcf910ea0570104aca4c41988215ac61a4f6f8e6e5dd27a4c9dd13b600ca788d2c301893be62aa96c69d470224b734cbd828a4f1a64cc3af2105183e02a860e99271a943be4c7b897643c2633c6c3048a4d940e682da978f1e9cae84bada10e3c44286909297270ea4a26430b8d6209d4349830a966f029cb8a48499076212254bc41f0801298e084875b0cee114cb88454f8eb65c642a7421d8a02140c336821c94bf0e8cba14a2989fa23e24f3c5830f25234e05a847c8ccb1994b9848af8bb2175c32547718d1e5bc23b6d1ad24aa4dd23b4c27507522112398c6972bf51cbe4568929115e481499e47138c36185c1e383fc8dff09a4114428986260a248de46df82120f2a319c293199918563b893290da5026604c80328ae71b2c3d345518e1a1c141d48515a7765bb4ae68762895712ac16843ffae6a318a1e1c109008200fc1a34389a48e30ea10ec453088e0872162d01d0ee64112148c04b244d0426148810907fe0282084c10926aa5a14162829107121c64388851529360d0461983c32fc114562c382c502121cbc3888c390b021e42162c1092d920a4428d83890e5e185445b85510e6e15cc1628c570a2a18749ab96008ae718541488389062e15cc28d84fd1126143c1eb8511116e4904344928d29321d844888147117623a48e192570a6a14cc07281030cb604943f3886f099618ac36983b10e9918561c488a9122e5b94946857382121cbca5f8bfe8aa30a4428d88b70e960e2488586210c3a1d4c2e784fd11f2224c288810529020c5c2a885730e5e14522b9c51b09fa14440a492410ec222ecb9286fe8aa30e2439782c50a2b4fd462b44678d4e45ea1ffc1090e2257921e1d36527ea09140e98c668707108c1ff436f8d36574a1a0c7372ed50cf688392611212146c8858705256d0ce6344939f25190cce28a8474858b1a249d141818d321394223855108e90426389833305220ce4b9a80a1078604241c486890ec6245c45b874712324984b0782050e9a0d9444987050a22047c1a0836f0d321c5448d87b7220e2cdc12985e5079e0f5c162818108ce1b7c33e8433067a453448891c30ae64d7c1c1446786660ce414880a12e6a0f0c1c486890ec6246c3db810912324984883891711262cdc45b874d2c1e094c2f283cf07ae1d1c3828511040a0d9408f834106de0b1434c872f0f461c5438991010c2a19f423386f48c2b0ce4084872f0f460a44b9a83c32202060419983890d121d8c48b88b70e8e2464930960f040a1d341b288930e0a144408f834106de1a642f283cf0ce61b8c28ac1b308f10606199829106725cd405083c302120e243448763122e22dc3a3836f0d321cbc3d1873712361edc0c085150b2e12e437d86b718b1145619c82912e6a0f0c1c486890ec6042448b88b70a2a1d32162c72f0f461a6408487310cf60b1423a9101097256a49348596858b19ec39787a30d32052408481b308f212e42cb8515058a1bc419f8ea31de207c406e924a8a2b1cbc3d1852517250cf634c84d308862be40d9847486731cbc0c08c6503021cbcbd2871706de3dbc0c08c3b06660dbc19c84e507121a242c383170ec6157c0f683831f9243c484f89110ace039419e91c30a6a52c479444ffa73a441a1b7c3890d1204240c0941517890cce08481810522317c19997e118b21aac21f433399320f0a084c291071218ac0c08c5f03020c5c1c4829107860ccc27f851506de18cc31884fd235a245c44996df141e042228ac6330c4218c418b8be714c6297c084c3d909fa1a248d696c31232245c930887b11265b8c9f4936b24c6143c08480e102964ab2199c389052218840c08c590a2a0ccc2b9c18118750cce19985730c290cce38886b70c3a5bd493383c309fe0dbc0c0871706662f1c4f3960a8c2b0f0c27f836f03020ccc60045158e621c4435b861d0c2a52ec27f836f07120f0c3448291062e0f6405097350ec6245c44988b72792234c39787a289ff0e24148862b0302317c28a84ff07120f0c34482910c4218740c0872f0ed231f464987631222470cb72931718451da638886b70c3a499c34c851509fe0e241e182910c42060439787a323be1bd425c971705220e240509735251a246c3db975d07051456b3084ff07860e241488621030231f427e971f0a2a308c8a28567070514561c482910c4206043158cb30c3a06148ef44ff8e2e4d6a1e1c1810e5e3192199c38907b2115c344818105221cc439787172f4a4a3448c887b2e025dec0508333097215541e1433385220e24344928d123221ecb80843507b2118c070926126ea))) (q (ReplayFast.packedGroup 6 0x176438a89812d8e2b9c3ce86f31a621df49f781ad273a35f4a6693570a4a53ca6bed1eb02c63536a7a93569a635b1c22e89570e4e175c2ec8715036606bc9ab8349273a4a0490896ec95cf19a438a877703661dd24c0c35f08ba18344ab8cb30cd21c544c086f30eee1dd4afd819f03622b9c645d1eb02ae01ac0398e4095cf1874af5498186be175c2ed898107ce19dc33491c0930319dc2eb86690bb211e44c08dbd17bd26061af8cb30c3a19a433886f513021dcc9a2498199ce391c22d8e2e92af175c2ee94828c1b18741af8cb30ce219a437b860d12ae17641af845d15ce175c33485dd27de26024abc7730bb2175c2ed856312ad26069ce822d1a99255e6de83e707b237f2306c35f1966187433486710dee1e7439385d70e2a32b464589570c1a26043b981a9035e52641a492110a3638224c0c9570c1a0d7c33487150efa069c6eb8d87075e388a4abc5d706be117438e87270bba08a48ad826706b5183633886690c3a32cc1af86f70c1a366c3b98da68c1b11742eb8ae10c1a336c3b98ce68c1b0a4cb688dc286bf5e941af860d1cc90d7e4ab835f1966175c2ec85dd04de5424325939f1a6210bc4c0938f2a7a292c3938715035e203c6be498184de4e7c3388669130134c62eb85d904de49da530c2ad033629824c0d7a50df5255e2ee85d706be255c4c083731a6208a4197836f196534c61af895713020dcc30685d70bb234c474d939b1c2e192c9cf842926854d1666d8dfd08b638129a1c6770cd211e42eb85d91b36336c6fe8e0508b62aac1498dc32a7a386a74dc35f0c1a3a6cbd285d90e2a4d0c9de8e64a687175c2ec84272b06399274dc95706be26041b9860d0bae176474d92210f46399493bc4290c9548862eb85db29d60f9c2af95949d375e945254e418e3a1c9439387230e2a4aa416383629afb53a42e593569a63255c4c086790cd20e7c15f4a4ba9de34c24c0c35f0c1a19e433495072a12544c4c082bf057609ac8f5939b02c634bc72b850d2c8926061d38e1692af32cc38e8727270a49dc4c093e324e6255a4c0c71d0e4e49dc9c2835f0cf2175c99c934327c6541c4c08a4b1a9b08446d34a71999a35cc1498d6e8c6708a419782bc86bf39041af94990c6606cca6c4a61a70a0e9a319ca610e4e1c54720835f1a9a0d1ca4c86790cd20aec1d38e9b14e218cc6b983ad1af93a6e4ab93da9a9b52640d894d88c670ec43198d6e94ef354c6ab829319950d7e3068cb306be35324e3c0b3057d0d7e65982f114c20d7c3938715138e0e9c1e18347032e04ac0d6970e938f0d7c3068cb30cee175c9c2933927c63a6c53b8a4b09fe271a720ca611966503c1788e41244206449c252218e4e1c541d381a3068d3906659940f0c1a353670b86ef1c35343e8de83a694e336fc6cb829319ad29863068cb314e25004a7886710cd22982538ccb30bae1774b7c87270e2a29c41a2860d0cf2175c33485dd1c2e526c37f4a718c1a32cc33885d70cd21774a4b839f0dfe298637b87a329b6362c33886690dee16fc37c4a498b1a0eda306c61d1966343c524860d0bae32b430e8a612f4a53f2530c5d70c1a32cc30e8a4929ca05645308a7105ea4882538c6710cd210ac7204a6185e632ca306ccb314e20bcc2ec8d4d196e32cc30e8a4914c229c41af94e5268a19c433497a50dea57aca7d80fb02a618329a2d4972f4a386a720d7a50de935363108c6294e335346594a6194c218845384dbda68a2fba6a6c61d1a1f19a43388d0e95cf2bac3108ae6949318743348cb30ce22924687d7a50ded2926bd28a491966187433486710dea386ca4b8dab0bc638d4526c42529d52926659861d0cd219c4bd286f504d60b74b8885d70bb229245268ca3195a189c31497151c8218146de834f058e3534a648d0f15c2443c48e87b906ca386c9cd8d31020204fc09987f10f8603641dc57158e3a1c9c39185d90e2a107c95557118bae17646578cb90c423302b87d5e52549540ea818d6eadf309941788228addb54b46bc56e78cf219a417882baac9b593465748d38cee19a44695643863e3692b07c6ab0d5e308a977c6690e2a4bba659d64319660614b0756438f4e590ab71cd1b0a1a372ab68c7731bad5b1e3348715034e06a43be569b80ee01bc38e87250e4e1c8c38a81a503264aa2b21c5d70bb21914b218cb29bb736ac6ed829319d937ce6d58df3063e34c21c1c5d90bb60e0ab07d68f0bb2583ab22d4eb1c65590e2ec8e652c1f583c315861f196d583e2eb85d92c8632b2b05c6cf1bb557ae3938715068e175c2ec8e651b5637cc698831f2739579638e8727058e0d6aaa4c10b2549526e15e81a1293355246bc54978bae1774153948384ca08a2a07c6710cf253940e382d6a5d3362ca078d729b9308445744cb38bae17646e48645196537266e49483274a0c5c2eb8ca90bba1174574822d0422365c1b58c5a8f7709d417d83b1075a1eec94b4dc9969e525c6e48cb307464e92659c5d7195217649748cb2a907175c65485d91966520ca4c949aaba70bec13a8211252e4a2419055cd9b4e178c71755958cee175c33485db084a551e23d83e6a933175c65485d91966316c310949908ba0e8c8f6549b8bae32a42ec8cb3292e191462d86210bae32a433c86692936541c5a78da904222ba415d81b31cbd526e1d194998f425a3aa4bc5d71952) (q (ReplayFast.packedGroup 6 0xe0c6f280e701b6372c681950d1c51387e28f94fb1c3d38a61638db29c3f147c7158d7f070637940a480370ce219a43e1804d0096011c7148db31a06387c21084231c5a38cc16387451b961be43678c5a9c3f00dc28f8e2b1afe0e0c6f281490f860134af54d7f880e102caf5451f8706047c39387150a3e0d1ca008dcb1bca0eac70f451f8a3e38d46bf4ae781b2553a28fd3891ac2040c1c18de502922b9c09287e10fee19c433b85d90bb6526ca72851f2bca340c0e49103012205bc7188a97248d526ea4d8d9f2712358408183831bca052457381250fce1f3c6e594e719be0a4c9da549ba712358408183831bca052457381250fce1f3c08f85d70bba50041168dcb051a4ed466f82b31bf94ed604580df01552b9e9c48d61070637945738149023e00dc2eb85dd063e367c6fe940129e208b41a582b31b9638cc1468db319be037c02595310f9a58143e053899c6a526c6bf4e35870655246f24ae78bae1764123825b04ae38cc6e586f1085a19221c1c38314c35c3c6fe48af84b24fe2435c2bb074d147e2df8e34892b162c28f8114870722bc4358d7f2a9a48dc6b0849519be040c1c187e30ce219dc092805d029604fcad28e2d1a8255f422b842b2b124e2406984b6915f553491b8d61092a337c53088af1b95298606f93b52a6122be4358d7f062e057c8f5486b9ac2125466f83832a9a48dca99828d276a372c13580fb05ee1bcc71a44959ac2040cb2283832a9a1f8ca738d7f028e049418b95071b3e5c6424a825104aa372c4578e32892b0e0c6b081032a9a1f8c6bf8147024a0c5c6fe84951b96231c3798ae714c112566bf81471ac200dc07187c10fb254a401b8d7f028e038c3e08803007a0e0c08f87250e4e17742ed804f012e00cc08e815703a638c40f385870b1632947164383806e0e0c6d9804b29f621ac6e5824b29de35fc0a38e2b2df212543e087d928260a349da8dfd19be19dc334833303364eac6b09529aa9e340aa77c86b1b965534a7d923729de4ed4a988d612937064c71753b58bae17741468293276a367a435c86b2da235fa435d5291a0621ac66f80892a9a0e0c6d994fb009612547159237006e051ca4d8d9f03e209243e088030fb2031425d81e690d754a468183831b6653ec0258495006e175c2ee938f1b3e09246fe819b1ac202440d38d7f028e21aaa66c10329995b8e33b8669055a06cc23a93aaaa530e0c6d994fb2dc61254b688d7f028e54a2b87c19f1c5d54a66cf82492a515b8e027826b2a9a48dc2eb85dd0082541c114938f062e0a3466f93e52a6204fc6b093bb1a815b466fe81ab1c5d53ee71580e101ca53ea1c1c4951c560e0c07380db1b960b1c6814495880e5c3a1c1c383069e350409f9645006e12521c1c5d70bba5b443f887db2dc6372c1638d032b6a031c66f8481090a4e3c7148d9f0706095471956e38bae09446cf96e3069555363f696d12a995c7e3f6952eae3317642ed84072e1e34c4719840f2e2f1004714570f8bae1764b8747d78fae5c4606b95b4ae1f560ca9356f98bae176436586cf0c8a38caaa6cdb31036553411981f51b3e541cb71c32f1bf95536125824f1b96553471956d1869e54bc6a056c78096093c3de5645809601246d9834f1a8154a60258d9f2a5207d496a5605880e103caf5d3891c5150063938715292e0d14a0052ad82024ab2aa6c5d70bb254f471a550d84625432aa4c3ad1c3d54361b2871d0e4e0d6aa7dcd7f29df337ca73c1a71bf953360a38124a937255c14680aaa9070934119540f81b2038c67d49c78cf219a44e353e3aa9a37829dec263273d4e86310861f18b5346e69e810b1a354e76338867924454e5668e83b11a35043601f85dd0bb6027c0868032a6871c9c2eb85dd0e2a0f0c1a18345271e5522996cd3b1a9618146a152ef82ee465a8e0d1c11b014b7e96f841b0832390a96fd3951cad49de2eb85db29cd47c62eb85db0ab20f9a8e0cd710c0a362a74dc45707cd388e66f8dc999ca14346634dbd8b7214ba6d5d3e326e135f67328e350bc636aa659d5031b152d46b718dd495c332a46e48b4e915f175c2ec842d25bd18369ae96052899173620b84ce86bf0d7c65986690e2a2b842e687770eea06ac6be45cd99660d7c5708dbd0c1a388c457860d15c2388c2eb8cb30dda0d7c6de935708ba177437f85cd0ee6158c5a881a52dd92d4639385d70e2a0d24a849281168a2d4419e8b088b9b0d7c22e85d70bb6570c6598ae11b7a4d5c30686770cd21c543be93ef08ea0e74a8494d9032247c42e68e2e9c470d7c70b87731cbd2b86306835f08ba32cc33b85d70cd21c544ab8e230f3a1bbc379935723822bac570833d0a363a6c55551c19b52175c93b91c1195a08445a851c1a6ae175c8e08b450a360dac72b92111bdd470610891c0a4ef0e8c70b51c18cee19a438a833d0a362c2474dce57262257641994e238c1a0d7c33487150eea158c7114e41885e2602711c35f1c4619a438a87750ab6176c2eb83e726ae19a41af87150eee1174afd839d1c6a17362ec85cd07b22fbc5558be716121cdca2145cd8b9a175c2ec8ca3195a31d45cd8b450e6e1d4c27e82fb2742442a711d2ef06bd36f63ce86710cd21c546be950d0df522be217932d115d35f633886690dee1beca658d3184de4e7a4c0c26d115d18361af845d0c1a255c65985d70cd2) (ReplayFast.packedGroup 6 0x38f60e98362991b19a41bb93ef2e352d0ea7981e10ce219a42e58c430dea32347324811800e38d46c08811168538d604194ea9b0319dc2eb85dd0bb608a497f83e69687027c6808d5125be53cc0038b431a1a33f467b825b0072128c6b8c04d1b6634125a1c09f168635460a7814d1bd52d0e5a1809f1a024b7ca7980070cee175c33485db1ab235440ca95469adf00e401a8cce9ab3351404f4d51808e35ac6ac8d5304b600e42514b43813e3404a79953b1a1635146b48669000e387c33b8b4308f5351691f954e9a030394a9f4b4d806e00e468b4811813e20445a694f303c24d5c0e985c2969b013c00380430cd2387cb8991970e4e53acaca8725023a2d0e0cd93e3013d2046003809f0cee175c33485db07ce11ec0d693e2822735ac72596bf1a95027e003809f02262044a758b43034256525a4c5bf168f1bcc3d44b43808653ac6a29594962b2d34a8786230c42312a408c09f000e044c0d28810929317645a18b15274218ac5a34811809e010c2ee85db1692033c0194113813e044c68581ab1a01027e08980070bae176c67a95c3149a362c6c08d6f04aa00e402780431b06106404f95d91b0a25246b98e3501ce354440895851a6e042c8cb809714e20d3c6b89391062e45aa6a8c10d1aa21f346c385d70bb654841f38ccd08ae022cab249499b06175c2ed894901c239246664d7587522de24a4cd811ade0b1c6b8809f2bb236140868d8b1b06106412a8039009e010c2ee85db1292333404b803301fe042c69b81452f2925266b8804b1aa2362c6c184191ade095401c85d70bb6022c4a487bd246e0a9615283e6929357646c28151028a35d469b916b066235e204fcd8b1b06106468a915d199a03844a4809f0292052c6ba97b51b09027e6c08d6f058e35c40258d8b04aa00e402185d70bb61ef491b809f1aa23a6cad2409f858e35c402785dd0bb6027c9dd80331a6e03fcbca49499b06457466680e11a2a362c20c8d811ade095401c804f008619c433c866925d21be453882bb129238f49dd8d37027e175c2ed8e9b121938f64a48ccd1a2a3544a9887cd0f82052c71e515d8bb6175c724c3e708e6361a71ed5d91b0938d66ba8d8b0e8a38f26c0cd8b1c6a35d412d8a4d1b0610642eb85dd0bb657646c281510e8a38f49c78957199a0a341f394bb01c2115c6c0804d121938f6338866925d21be462d4e359b1629346c185d70bba176c13395072a3e08a418b832f1a2a57646c2814b1b96548401b828d083219e43348ccd057a03849f296c7058e35c26e5c67725fe387a6cfc26f22bd35162ee85db009e025c01987250e4e071c0e1811c9693013c39287271c56071c08e4b158bb22d245a149818ce2175c33485d90c8a260437d4113800e2c546e5800729d610942ec848122ce367c08985db0bae01bc1f380c1000e3514021871d0e4a1c9c39187151c560724954811d016a465a717ce4b090a38fa6e5c5d90902459c6c084851c5d2c5600385d7162a372ca5d8d809b97001c5268dca9c5705d49774dcb800e36cc6e581a71c01372e6d98dcb1c3d38a63e780aa9b9719dc33880c10962372a710c5d7297638da58ac0071c5638bc5268b151a8b06840d28e28962b4ae45268671018219e46938b1502be388407b82db00864544213834f1c8635149f687ed246e38ca710c0c10ce219e416b4b159c4219dc1f58671018212c46f48b150756374258acde91a4e392c39385d70bb21c54a008da3068e0c7c5888b0f0c422c52719c5d70bb60f9c723845708e607c467147dd903e1f72716c5d70bb238b2718c40d298138be5268d829c5b1bc48ae4e2b800e38ac6c380db0bae176c1f3845708e64f0c6664e2b800e19dc1f58671018212e425885d70bb638ac1f38dcb818238a48f895d90abe53acb4d84570e3a19c40e487952bbe372c1af4e2b8352069c7064e298cee175c33485db2a8d387e2eb85db07cd37f634491b29bcb3994b058e4e9b9733946718ce90b12533a6d9c5d729751f2e3e594ce822739242428e3c8133014408980989b3f12242458e369aff4f2c0554d6181ba557a6a0cc8d1885348e0279336991b175c2ec8c8c9a07042c8cb4cdf8dda1912003c0071c5d0436027810c94c305746524007800e348c0d88dfc8a3f48dca984383ae6a148a003c0070706379408f825704a6372ca008d9e800f147c1c18de50292001c6a081011a06337c6b0812529f629826b0c3831bca175c2ee8317063e367c6fe82b30459340e0038d410202012428f8e2b070637940a4811f006e175c2ee80e114c2049418b831f1b3e5004a78822d1b9638cca938db294c3012471583831bca052401b85d90bb61f9c3e1840708165c5a003c3831bca387c3f380071b3e559c5308d60813317742ed803d0131001e28f8e2b1c5235fc1c18de50292001c6818e1f0fce047c39387151c5a0c5c1a2812502065c3c6b04e2d8706047ca008dcb008e37940a480370bae1774a78822d1c6636ce146951a800f147c7158e291c3e1f9c6bf8051070637940a480370bae17747168dcb000e367c02093bb1ac2040c0928317069653c41168dfd1b6638cc14682b32d8e337c91b93b4800f387c3f38e2d1b96147c7158e291afe01441c18de5029200dc18f9567024a3584003800f27761ef401e800519be0a4c1094e2d8706379408f94011b3e559c0e68d609c53)))) (q (q (ReplayFast.packedGroup 6 0x6b416385dd0bae4e3c02f87f3103e36c40938d9a8133038c07287250e4e503c67d8dd1009e025c01e9197013204c46eb819d035e047204ccd3d01321c9c38a871d0e4a074c2a7804f007a025c8cb8d1b023e00041e78b511bae11bc2d693ab08ba1592089c5d70bb2337a04fc40b0f85001e20787c28003001caec80072572001c4089277013e07842eb85dd0456000412381131cae0a9412c950704523754197845d271e18941b785870f5253a2089c0071022175c2ed952100020f9c12781130456001c4089277013e18cc6db858f099118ce04f811300020f9c12a822b048e0964319805f000e204493b81e10bae17741a789c70b0e53a42c78da30452525c22e836f0f5118ce33c85d70cd217746ca86332a0d271e00382c70c4a345c6678d3919ee56d4896952e8c4b175c2ee8229292e0dbc9108d408993018c02f82470bae177468c8cd124de541c1148317051a4f949a043e7822634bc04f88110456000400392772a3a0f9ca83832f1c2d0f9e031805f013e49bc1a7923b1a95044e000822b000e204493b809f2a3e49bc0cc834f054a0f9ca8e811287cf547c937834f00be09546818d391aa6163caaf42a59cae09546d240018456001c408927725be027c02185d70bb600047218e5701ca0a9426495212a3e53ac1f38ce5033201f404184571ace0d84ad28d470fa6293444681b1138e133c36586cf05ee3752264c0011b9638e4152809f000e204493b8e4301ca395ca9d8d29006e4fe426442a5800e175ca5d822b06ca35446ac800119ca027c003881124ee390c07292df1b5a2d0c22b82a51ace321cad242a5800e204493b809f033e54b2000c09f0002079404f80010456001c408927725be372c6d68d6f029e175c2ed8625006e1ef491b83e7000e204493b809f0b1e39540a7845708e6338c15281f103a2341a312c09f0002163c1158007102249dc96f8dcb1b5a053c1b285d70bb654841f38d651ab2338c22b810f821e1ef2000c0070bae176c74d8007102249dc04f85d70bb6365c408800724ee4b7c1158d6f1b9600046d6809f029e0d946da8cd71ab233a43de8067246e2234ad286251a4a06646b14625a4ee344ca8f94eb1aca066403e8083099e12146a98cf30d961b3c6ab82f7058e0a343128d549a27349c6898485090633c40e88d2c99d336b404f814f06ca3564033888d114633a266bccd7000d36d6408800724ee4b7c1158dcb1b5a027c0a780370f82132640184c899d3027c0a7800724ee338c670958b19d233b42ce83828993079c04f40019b5a027c0a78365000e49dc2eb85db07ce11cca928d590f7a019c91b888d099238dc67180010159356601b8039006a35646634dad991a0d3ca7f4d97aa4254926b7c0070bae52ec04f8007102249dc72580e52a3a053c96f8e3f009a3544675803509453546003881119af175c2ed95208457001c40885d70bb608ac6a88cd72a4233aa66bc007102208ac6a8809f24ee175c2ed83e708e633946718cd70e8a163c2af8c4284571c7439385d70bba091c6da825904b609541278dbf1b2e36b411594972802014c1638d6f06b936d612385d70bba37bc12b824d04a637646dd8da900a60b1c1159497280253946b7c199268535466da809f1aa2001c408927725be35bc72b8e4b1bde027c06e8035000e175c2ed94eb07ce52ec03e808308ae38fc0268e31121a2224a6d828d099e36ce36582f69adf001c40892771ade37a46da809f01ba00d46a892df1b66379c02693f91112175c2ed94eb07ce01f40418457121a133c14682e50d960bdc6df4d6f9b6a027c06e80351aa2001c40885d70bb6373c6f58d2907ce52ec22b8e3927f21f346b74d659a4e06646b24deb8e8a310c00385d70bb6157c1f34dcf9b6a027c0538d51000e204493b92df1b66373c3a292211885373e70f8e389b6b027c6a88007102249dc96f85d72a3a36d4a8c8dcf1bd6387ca5d8e389c3f096c04f80dd006a001c02693f90f9a00d43de87e30bae17742ed94eb07ce020c22b80ad121a002414681250452590a6e7c09f000e204493b951d01ba00d46a880430b1e37a412d82a51b9638dc9fc87cd1c6653ac683806f277653926e5cdb3000d0a9604f8007102249dc06e95451c42022c01a85d70bb64fe43e682a49b6b027c06e80351aa2001c40892770bae176c1f394bb08ae0664aa2808b015a1f346da93f91c72163c71b4db59a06096caa04d81801608ca6b8c26f23cd35be05681f1011634240868d669ab3333ca8f8cd69a07096c12a8de92a3e368a526c0511a05204600385d70bb6570c0038a4d102133ee07180dd19a52d360a781411a8d204604f800729e64b7c71a8d81102234046da8b4d1a1233dc6b8814f00720954033888d1a0e38d46e585d70bb653ac03e841d07ce115c26784c90d960bdc67d4b4d813e001c02185d70cd217742ed8b4d029e54ec0a08d4702160144019971307cd2d366da809f000e38d46c088111a024b7ca7980431ab22d34937825500a638ac6a94b4d800e38d46c08b4d008e027ca7984a2969b00e45a68d6f032a354a6dac09f1022340400394f31a1a395c0a781e70ffe1f54a7580c7083a38ba67dc6cf19f612146e74c8d809a012c6da430b886e0ea41854b439c3e001a408c09f1022001c5a194eb010238d4a79935703c2170c334871d0ce21c9c64686f9058e) (q (ReplayFast.packedGroup 6 0x1314670874d06ca27dc9fa96010c9e55c434f89aa99c301d403b861d0c564fd451b840113690e6e1cd8a4a99bf2404285880a99af1a24348894299a30dac8384ccb88665baa4fdc08901ae35fcada487181a61b2416b82d10cf6091454b464984ea4a5a21fd2e30e99100602080430d3e19220c4c55f250906064388085031210042b396851356060421f864f27e927c6b43935c887f00742b3843f08862a5a21fc567199640b44f64181941a00f40218af9199627344f6856d030227c2200c18910e2021402080430ace5a146438a0d1356281c34f95710bf21874500840113ee19343589273087e443c49d44018d3e55c4020804328320ddcb00418990e2021400e8567031210044fd80d3089a2a5c9fa82450c76445c1688ccf84f60bda4fdcc87003a010402185672d0a57bc50689cd140e27dc35a8cd113f649cc34a893b2ae217e46678a0099a3321c50386b5097a438c5004ccf8c3a10fc88744018ace5a142008cd09997333c5064401990e159cb4280d3141a27b4503856b13e210049fa82450c76187416889fb05ba463a200c0d3003a01040218401152e49fc33686498c9a17e20c4c871010a00742b3968519961004506864919ae034c0c484330ace12bc25c89ed13ea27dc2b583d90d16518c4f8861f24fe27ea66bc6490ace5a14438808519a328344f68ccf8ade2732324c5672d0a21c40428ccb141a1d4400e84012f8e27344fa89f7086a0f64345864924e624ec6679465118a4b445004ccf84e209d4b7f898c8c9327dc4fa89cd08ae010c279864913f612f48644ccb803a159c9fa86c3220a0914af784a701a6445c8e582d104f61bc417b4cc987b2448a663c683236533161d491b0990f1cb4bbe4c6d87462d0a427c84f289931261d28a4a9687042418291e4949709ec352953490e3159cb4288711421271e02980510e521c7c1b148c780a6013c33d867305b521c602780510ace21c40ee89cf0ada07b44f9487180aa014c02785670d9250c416d41358bc604d4b84463381de18ca418c2931061204620e97508307060c18a93708c67107c24e84f28c23159c3c9452d8d16527a264c4c9218e121485f44c98916122485e43e780020f3c525410d89321892043c087002a04340d081af1b0d04360438015021a063c0ce8d86821b021c00a810d07ce06cc6bc43e7802a361a086c7250e4e04741f3808702c206a408680db0a5a391a086c10d0352342a1f3c08707ce06a404cce53013234aa1f3c01504550dbe6c2850d1a2908ae6c280991a29043601e85dd0bb6348a04cc50d0001021e00a8001079e026406f8087021a35cc6eb81a516a10436043809901ae0054000810d058e33d4684850d19e206946854087810e026407080df1ba2035c68382c7021b1c743938362810f0434043809901be035c00a8cf51ae60dbc00a82a5058e47046c5804f0856035400083cf0bae176462489f72a064874132940102ba487a086c099002a08ac08683e700020f3c33b866908fa16d42d98d8e87cf037c06b80150002175c2ec83e719ea35cc15282c723822ef41ec8c4887cf16fc2da8e60821b02640708015021908ae04c80e1002a5c54086c1ed1b0502666738015199a06ac66d408782c2329200ac0610002037406c80990456549466282a5058e33ac668836f19c20ef430280151992021c665810707e612d4a80408780020dbc67083bd021a331c02bc6112a5d005606e822b013254941528ceb01b233141638cd106de33843028057009e4eec00a40578002175c2ec8041146e178c6674015802a00fc526822b01ba03640678cc4802b03741158ccb0132036466282c719a254941528ceb06de3384302804f0002175c2ec913f292e333c2f18015146e04ec8cb40158456037404c80d9198a0b1c6688ccf03ea0004a9282a519d6331c081836f19c218141de805700c200ec0438015072321cc1f9422b81ca08ac04c80011a020f3cb718e048457177404c85d7271e036400082a50456343467b85e3072234241f3805309920d3c67e87451899132668481e10002143467894c703a90f9e11586710cf20b6a1c8c0d904565c54682800101320a9468685dd0bae4e3c67b85e3007a03542ec842b09920f9c67c860514760e42264c42b0002036411597151a0a0ef404c82a51a1a17742eb938f19ee00f403080d500a20564042825f19f2181402f887107e5017e0fa805f2ac50f9e0298391a43a53921b7c49d0c4908ae115804f007a025c0ba91968457013c01e8097232e026416382a50bba175c9c780570e3a1c9c2ec822b01a60e441f3862506de074c26492cd1b2636846ce835f0c0a35d21b7c0ff000219dc39287270bb234d408e8d391a76350c99681af03ea0ef4a158b790a9a0dbc40d46258bb2176c16c44c987ce034c04c81d32e2a1c74966835f0e4e1c54392854f0002178c16385d70bb213247098db11c0248ac3028c6c899300042f18097058e018406a81b3055a02fc22b84c910ca207c6dc8e3b03ea50aa264c00107b60ef471d43e78132025c115804f007a465c07f82c7054a17742eb938f00ba017c6a58dbb1b5229346978e650de60f9c09287e11032049a1f3c5dd0bae4e3ca7188c71c2d0dbe000803b0bae17640fa85e30f5a05ac63642a5885a38b2115c097009e00f48cb87250e4e04c408e822b01fe0174099422b8132) (ReplayFast.packedGroup 6 0x443c488911123861a448f98a550bb200f44de91cd143e0e5c4ef96d30d2a2904b309414872f1ad4ab696ff133100f601e804315f245344ef93a3143d0e4e00b8019031225348878911222201cc038807500ee1ab4a46861d27ea06048f98a54831300649398c5b0d061d8c00c927318b61a0c00b86ad04f601cc038807500ee246448888c9222206048f991ff14a900660c48393135617940c48393072e0e8403a807306ee005c39a8c8706d60ed41cd89430a1624d40c489470726005c01e8043130e24fc57c84a50ade2d6400c879d26ad142e00b807300e201d403b818128810ed61c985e503120e5c1d083b5189224ca1dad2cf002d0e866438017007a01044b7893112be09ec93986a705760e6c4b982dd0a1625721cbc393190e06242f28b43072e0e84499893513b6250a1c9c1890bca005c01e8041008629b44e0895104f649cca5486a70576299c16e83b512f64c941c98a45133a142e1d4943a876b005c3bf818912a249cc3d08a6d00e601c403a8077062e0dac1bb81810031062600b896114da1cd42f289c100e601c401f803d00ea01dc0c4899d259e0ea40c0897b26d20c14492892312560f0c45b88470f720d943a588e1076a5cd40b381e10abe06da0c4c961031225ec1ca8b428313005c4b085e5138229b43bf8073007e010c03a831706d60ddc0c48f0b20c6142c6f8897683131e8c0c487a092ef0dac00b87350ea201042869115120623dc99c831d1fb125862f289b112ee01d40398961062e0ddc1088041131a0dac7eb498d80820dac7ed87731fb125de4b08211002e26f44cb898d130e287c01e804304ea0bec1d4837f2bea158c4268c5b250a22b457c8c432dca277a4b0c961137a5b2c4bb49878d4600f402189cc92c325845a1895f130e47244ae4987802e1cd40398071007e00f403a8077075206043c28923108e23840b385630379258600b873500e601c403a807712c2257c1cb8987075206041828785078624941b288b70e924b744da496192c25b2c1ce895c92c31a342e7827513b6005c35187350ea201cc038803d008601d403b83a90ac606043c2847d124e10cc22188d70d6a25824edc30507860d9400b83a900ea01cc03880770302005c39a87852bfe249445b87490e964b7430e973527ea15749428a509363321c2f289b113b65b2c4b749db990e290400b92cf23de26524e6c4470aae11f24dac61d27ea26d24cbc073007e010402180771fbe3bfc2868fe11fc626462b0852e8bcb17945034969875257da2f2c07500e601c403b8181190e005c4cb8c6d13b647bc4b489cd00ea01cc03880770302473445488931156498427e80170e6a1d442e783d90d165f4496885e524c623e430e831d13d925a64b492cf132127b69fa897093b7321c5208977143e5f4410889ab989225324cbcc87002e01cc021807700363124636855b132e14bc4d59735219a0f644e6c995259e25ba4d5c041008629044a6897707b208447f3499798da01d4039807100ee06042bb855b190e01cc03a8377007e01040218fef1e4e434c83683d9063e25ba4c6c39d1331251652c894512e224de108979c91eb4484893926889570a141229116894b276c939893688031c148ee43418ada49a2118d2731479007622d81f080370a1447a4017802e283200cc073007e010c03b8f0b20c641cc286907120d6166429740179402588c00b93550d8e0074b4294bf225e57bc2bd81cf139a27dc00c92730f2e26344f68a0721a224ea00cc6b32e6a01cc03a87a9190e31b41bb83590462378c4fa4017a6aa2804b1180170f365cd4050807300ee14bc3cb927300e200fc020804300ea060400c83410d32006c4ce895114b21d542e8873708020c14a0c83c3148a192c1b286210d1a4bf43a58a231e451006039807508010d06b9a80a100e601dc2978041008601d41a08a5913821cdcbba8a450d2a5064200c377074e25ec1b5905686830d042004019ad0a4fd4882824500321bbc2554401a35a443c49a434181425cd448b891b116e1edc2c981e106820c141e183650e961cdc4fb4341807e00f41d381b480371cf403a807300e201dc0c096850f365cd493986c7007a0104021869915f200641a085f9283255c400d83770e32074c1ae4341807a010c66b87631222246c8e187b70b2212e423c8477086614fc8868a150682284a00dc699007a010c37686ef2c6611e200cc01d2bdd005eb11807300e200f4021807500ee26ac4cb96850302061429780a12e6a292c6438a67002e26e4200869f220a452c2528478802f006400b801b003a4c8c9198a1b0afa3d22525c755007e010c03a80770c9e28f49fa85cf14a21cdc310910b1e46433c511cf772162240c285837b11ed26aebd3807300e200f400e804300ea01dc2c389ab1152245c9fb8a4b0c9a193c64396850302441488e914b144613f48e68533138210ccb854a4b9356245c9fb88eb00e601dc2c3852f0a36292c31590f90f521dcc84b4a4b8b0e1d64038803d0082010c03b93f519c219fc34286870bf226c44a18a4508ba292ca02877309ee11da670c51b007a01046708c87146e4c5c31186ab04f61a94b8686d299c301d403b8a59148a1cdca438401098a27024d5c8b713561cdc311910a935726ac4fb807500ee4fd43278c87140d26ae03a807300e201dc0c0851b0d061d8c48d87b70b22))) (q (ReplayFast.packedGroup 6 0x36d673b8fb908b63efa6d5c26904de0d1a6d4c685098a5db26d2ca970cf6368e52c823f222d368625397cc9b3b0bec9b745f58c7617d26a1c2451a85365e19782269b2b0f141f241118a9a04440974d7f84d6099c15b4d758d2e1ae43cb86f49adf00d406f87c29acf051429192512bc1359607095a491eb15b447a438f871e50b4393831519e1358e2ad931a9ab303943a5874712de4c5232bc65b0cae58da552cd390ad62a926a9c56d0f0d1e162b58d390f0a1e1c45693629aa30c141a14d47806e051c07187b29a8b035c91f97109a871b04adf83fb01a60b6c1438283062200cc09d93649a7b107c24e93ea9a7334f42b5892926d2246c69c4d3d8ad624a49b4884d1a7a323c8e48b7c9a7b24a42b59369109a323c1ce8b7c87031c341c04d398f0e19443b18c609a6b4fd430e8c4d220e2f02697c2750d5a0b948b696349a5b5b242b78c58894f159cb4284a69a53146c958423d825a0d1a0bbc09b017d034611e864127cd02ce14080b302ee0342438c42d09f1129e2b5856718b2492439f86c12dea4fd4882824507f621c40699117094e12cc13d89308f7708443dd95d324f20ebc60688369a4f110ca5380ed124212c2692c7532f310f7e07d94c507be13da691c42509e5346e27692f09a0f00e401b8d069a2f5ce4aae4d158abe171a689c2fb007200dca828b929a1b13f4b6f4d09864a4a2414e4d07912620ecb6f870d0649341601c803b0bd1340e06f824b24964ed200bc0171c55293600b8a4c9a03005c90f4cfd802e4f6a531c01714c533ee00b95ce8c1f005c3074cf9802e4d1a10cc017043133de00b920c99eb005cbdd4cf3802e4212678c017267d33a600b91a08623005c1884c3d802e30f2673c0171f810a2e00b828a99cb005c8f04ce3802e5832670c0172485337e00b923099af005caeb4c87802e52aa184c017061131b600b921c9893005c8a04be1802e46e22a2c0170a892d6600b92a09687005c9544a6d802e4a92471c01711c5299e00b910894b3005c8da4a55802e467a528c017232d23fe00b88fe9497005c8a84a45802e454a520c017228d00ce00b8032810b005c0424a3d9d220a4c7f240a38146115232ec6550cba48043b14a37802e10ac9034221810611b4ab9822107d128a62c392fa84471dfc1114a238d0a5ba204fc04d013d287e3a98a28826b095409a429180720a4250dc68b2e010e262c38388858719541614a158d1a57ca270c4bd09c11c4e3398712830f061caa144a78d92129a3cfc68b0f3d284e3459664936304fc4d8430f8d8e0c3a506c4092b31049e124812680eb1e5c03a4a07821259a2500c109264d27de0849454868704241a1434982120d221a2c109068927d634c978c93e319ccb5d49ed8d2a412a483c109120d203e084880e93bf19b494c455382f6154a4edc68728e127563a9966e939b1cd4aff49c197c200024dec6852d4d26e600b842f04da48d24dad5770b1a48fa4d8c101024926ae1e295c2933b17bc4ccc613255517be08485ee813f039404f499788b6142a167c13f02020b3ca8b49519f620eb482d47678f6a211c17d8766861f0c3c141823f12a20b6a4cac0171b552636226955c930f0e74998497b888655724bbc3d9218925ce02a804f00a23aac2428f2e92e31a749f7496f829e05343a54961a39a519c883434782120d1a4afd23d07052576084916a92a35a1439e8e3c929b005c8b491ce928f005cad0410f806a043a4a2c0d91a890b3e3ed886d059d250e1288126927f00d407087be92770574ae4493582ba56aa499c0dd01ca3a62498c01722821bc432348f981a61b24935464fa846502423b82bb0be250f2306c7350e7231e22f2c3b1075a409a285c0dd2b49141e20884192181138621a86af0919132613a89f124ea0eac30644ab89563edc1d58fa089570ec4bd744a580724dda224d73516f90f0e4269205115a24749908538876b005c27092fe87433e7475a84851f350e6e00b805124a50e5e92e9640872700ac224971329c211f218ec19f209908c618f83b883135e448b996e480ef132476a8ed709063b4a03ac6970d721bda039c7350e9501c68bc93f680870f6400c4041a2261e1a01fc6ad0da500f6356919a8033443c92a9122802f00fc00b801900e601c403a8077030251f401e861d27ea27da01ec017003200f403a807300e201dc0c087350082245c45b891924c200fca3e85cf03120a343af87512c921d243a383650a0e23e417c961707862512020c019221e062201fc189051a005c00c803d0e6a1d7c3bf807300e200fc021807500ee443c48b8911116e44440c0969123e64da493483a9046218743a4874706d60eac28b831d00821e8417b97b280831a54020431d932a28dc25589d48083010402196fd283225c2118c04100864fd45288a370d2a17e20c4c93b003200f403a807724e608c418e86a70d4226e40c4864f09fe18849fa8a50863b49cc11880170efe00643af87a1007a1cd43a8807300e201d403b831d0312193c9468911222206049fa91f314a10c76039803f0082010c03a85f9264a18741bb897306d63c2c3a48df120c63f6c18e8cde8463005c00c803d00e601c403a80770d5a1a0c0c095e2831308c44a1403d8032005c039807100ea01dc0c4894d221e2444888913d030200f4142933d133100f61c98c5b0d7a005c00c8189129a) (q (ReplayFast.packedGroup 6 0x48d253fc31f052629fa91ad23528c14926a7b8bdc930319c433489810de9433e00083cf017a433a7d0c56b1f41490e39a83a905f65d0488a5125a89a44949b44fa189fa3e8291fc16323d548f6217842b0df112de35d84b6a46b10bc21586fc9c7f000420a84091c7d48c639b9114a44708ec1ac52218d62222a258c2cb096143ae90290ea8487090c019511f89fa447a90fd07121730eb485b5073a0e642e28c1c2f305ea0212489c68f0976244a894c7510e724b9c8f940cb81964d3a397c551075215ac3c2872f124614cc3da93209c971a648c14d8b89fa44a4b724d6b8eca24448e1911111dd352e43784ca99d72f9445c491f87522e4c89287848cbb1ad432e891e902f1ad43498275289a205c9028703255d0d8600083cf2a4e362c7258ceb1ad60d846a5521d8d0257b28f2d1e508f548360f893cb2e21481e36591f0a4033ae47df51f99cd25a8a8f8c6472ab647e429751e5888a5b3a839cfcb075a41ca8f0c3330ac9473e20580569dcf102c77351c186722b028dcc3bd08120fca8dac58d03cd46868ad839f0695467e2b49490a32f041ca80518f851a0e9a4dac0e513690e4e05a83929d47051c7514219873e08628c5c7532b6511663428458a30f09249e64215849208526cbc2671b2d26563938994929b38c44a6516d8d164b9230ac72d0c29193e350864e821f03740874ea381ba3a8a871c6ab21c5335e33d8cd6a2cf0574ade515da8f21daa86cc0f909ed199e333866f05a938862558e20987b58cc61e48c39186179a5eccbd921b1454e6318c370ade2ff28a8d187231600fa8a6d4af25f20d6a8a5c0e501c63d828a3c2ef05da021289fd4370da9439e340868715814366a958bdc9faf10ac89f4edf9dbe4362482d3ab120a02fa777cfd721ce3bba2fec21b0bf943ce2078d6ea10b42145604fc79f8e43cc3c9514183da149289fc0ef09e544e624195a28e031a0c38093f6a26311ac0df51218ffe44841d34edf89163b7a896c0d901ba39aa893c9fb1dc514161e28504a2430de493e511d88ee1a8c975847b088a0f925a1c7150e4e1c945a15109a21206e2889c6a7057944260db80bd074d43e63339744a0db5e04ae8906d025d43ce2bd8524a1db1a8c23d45418a821592869c6690cee11d2868c3ab1f0d433e334867708f9433613e88fea0b30eb482c50558a0e41542514fbd81063ef27e3d7d70a4901f603e80790a553ef603f852a9f273e4c7de4fa99f8e3ea2864c66d2655431e33395c497b318ac3118bd8a18b1a9c23d4ca38b9e174465150bd8d0251fca4050638d5a583a82eca5909612cfe36597850c562cfa82ac415081e42f27e3cfc720a93ece7d9906307620ebc82e428f851e27ea734c1b7055a06e2650d7d52ce632824bcc69d2c4908064bc8201218932ce7348cb29f8f0eb483c4e75a7f658f2734c0e31cd132ce73480e701be39d2538ccb314e22b027c9cf930d9e3f1a326c64d0c8a09a4a39450781ca079c40188050f82027c28350c58bba1caa860c17f006542fe0028216a0cf014c12f80849c57131426189a89c0338047154eb9a0ce0eb48554e35809e38d2740cf671d0a265c81b4e699cd203740728e809cd339c40708f8e9ccf39a475c80e101b6399a75cce7501ae3ae2734c0dd01ca03647345063a0160eb48145031809e03a40424aa384ca09ac1a346d9884a2a8a36bc6d90ca21b5a710d0131f2e0eb48184aa381ea418a54fce211546130c54f40cd819a03f2858c6c32de9425e326922701094216315861f15c5387e1498e1ea0db009c05f506b86e60e6a831d58d0a11001e0268006a0971a64bd14b1d963a2c9a808cd1113f633ba7fec6690cee11e2196c109065a1caa7fcc2a92cf53fce7fc8ff304b2092c7fe4ff39ff23fcc12790109ff3093412d82571ff1409e0ac860e9fdf096cb824fe7abc212d41fa4fe389fa28a27f0d1052bde4bdc0189624887f0dac21f876297a32ebc5e896e517953f7e8788e9f08b6435a7eccec5090a40f27ebceef0912120c76e4e979cd6121474b4f1d9d52121478e4a3d947a40927e0c26d14813e8632b865e9f3b109427c46d18d0a232443d845f2ece1b427cdc1090bb21cfca294f7782be03e44a34f4984f6175c350867c9a03013c6804f2f8836096c3a281149e4f07fc1134f23820e105c785d7351acd3bfe12d803702924fe2773c4850be650bc1f84ed7806e548a76ac0f5084a56b2769c58f2c0d3ad643987d29d5703ec378842d09e53a6e0fe82c900a610a42f8915b053e2954ac34e57820254026acc5911ab2164a72ac211252e49c49ba4e498d925eda71ec58f1ee938862628e209c6f163c7904e3581da0212719c6ad2e6538c6028805306b138be45c85929c5b014c131808489bb4224540909089af137426b8084963b2c742b58b1a9c5750448794e21897a2ac2465d3491196448a70fc5e3158138062c6858b21d937c60e681b49bdf19bc33392228f9716b4bc74389a48e1f2c1c48c6a9bd71aeca5a4de98e6a5f226f3c39d2859378e36491309bb30bec1bf4a6388a2298a489c9130b29132617d84c89bab22d445b85e70e9208141b283429b9f44e492b4dcb8d0a131436c4dbf89fa10dc1ec93752fa236ec466858910fa117a6ddc3d9256a4dd23bdc7790ef61c649be4db7a742230c77344598d5a09d417283a92ada34bc9df88e708b1) (ReplayFast.packedGroup 6 0xaeca788e178df25c6a66dc6710bae19a42ec86fb19b637963228da78402369a6e1c1b3035e388a6cdce390689260604089810c8d2f6e5ec8bda9a4309ac9cd4cdb8ce2175c33485d90df619146f294fd18b529fe39383452a223ff400083cf1b8634846cd8cdb268a29fc6f04e099ffa15925a1c71d0e46072c0e48b429b6300046cd85e31c2d2c0e9f18d78945b00042eb8a2d1605369e33c8669057600041e785d72811347600083b12a7234725a6cd93169a021c7298da71cbe352425287f12bc1357670f8dc29a6f09ac379963c9a07000401d8e091aba34dc66d8d9b1b8636c420982930096340a100c001079e1c7439287230bae1c54133832f0401387e00085d719b6366c70f8e169c470004704850d1a4137deaa58df69b93005400083cf1b5a364c4868e2294ef000401d8dad1b261ef491b8dc90162043c53b4dc99b9200026b9c0151ae6037c66654158a8206747fe533b80020f3c33b8669282947168e285649c7300041e786690bba099c99d4d83802a360c0738d7290d719e4334950710d5374619896b69b2738e40004d57a2d62d3400083cf1af24d1466d81731ab9334e4008d93246e334c6e889971aad34de6bc814f1c112d365a68d36a85f000401d84a29c87000420884131c85508e38e872300a60b1c1a78b42991354ec6445419a6720e9aa0ac77323c136161348342826b001442e81349a6f36140a28d369a77012c0248d3a9b2709441258d929a2f1b2468b44f980de01a427c54118a4a1b7aa07c41b2b0950266be8ddb15814f9e33886690dee34c437d530789864b928b0c73d22c138f6b59912a99e3102c1f89307099900a671e8f78804f00a400f8027050233c29f2c41f27994f6eb818774a6cf109427840a198b64d9c05053cd88de535271cc409082638e29e5c2b72d7a0af29e1d37f2b614eee1278006a32b58f404191949e3300dc01d8f1892935a3c6f98948a25b44b475d8e76a50b2e1c2b78b6a906720744194edfa50a3a7276dcedf0906122476d4a8795162a1c2b58a849e1f3c3c77b814b1f553c3e0a781471e1d49de73992771f0d4ec620b8522a72314947e250d9884a43629c4c5810f521e4a9bec2110d1a0a72974c58525d14cfe35a856f267d45be8b7948ea64f062c99352298e6a0dac17d83a928ee48a29bdc06d00d60ddc7184e2f97ca38ba9bbd377174e13145fd537789864dea9b7c2750eaa51929b1c61d27ea2fe29a7c4bb2e8d4d1e2b39690a6875da45a2534181a6485a996c1c92659230e34088c2a67f1cd40645337986a15bc5fd4f5d86c60d74a898a4a9cdf39bc7ae845b1ec14cb60e384b287f7135c25942438e7e5a0cabf83fb04854cae3158ac0a2df22b44949268a2531a5c3ce8774a17b081431590bca16311645564d438d3a1cb47f04cfd8ba244a267bd4590daa029c2199786994f12bc21192e6902f0a0c40b4ca1860a0d1a47dcca1194d186e08b963a87f318fc1fc43c38e7e42c46a143818aa20ea41e188fb22de0e02120c6c30482186a18cc8b70d0218ac18c936e81971b0c06540a3878e028a1c0c3812dad2ace67e8ab3118e33da993ccfd030647441449320a64b18ac9ae532188a611444638032a637097cb1e4ce98316528c6744da59a8636926d1c27b1b465baa566c92115990fe61fc9682a62f52243b25315875a3f2297ed2e708e948d691a86faa5f70ebc7df52f1875253743c352ef92a2420a974c38921414b9e33686730de94b9628d8bfca5bf035c9d84ebba25a035c75d518f806a1f0c3de87e7246e5b84a988317231d3ff600083cf1ff94b462a2854ca59b146c63052b984ce089a95ac72712ae0d22958c08100f213da957c51b17814aa628d8b22a2eb45d47d552a59afe0adc950c33506ed380670092a09c7b38f47ac52859cee163c74c4f499e9209eca6b4e019c024a12950ce011f894a6621296569efb3d642c58f7ca51319b433986f890e30c141a246f181f61bc44384675a18e50f2337c66f0cea1be2942cfcb0b123efa93ec14b02490a5608182952dc143467d190d11f31326664c9024a36f040c14a94cca2eb41ec1d69056a19b1d6c22690cd236d455e07280e3207d173643785cca137103429145fd8d4217f2725d04b1ae2392a7ddc4d909be457a7c2cf851f7536de212847c87bf0f7c2774a298212514a42bc6ab1b6d205e12082d481fb02dc07e477d8e6a50e43a446dfa6ae4724ae588170efa2e0436f877d16e62bcc5be878589fa0dac514477d90ae0ea48ab86a30efa042484d856b1a7222b427e87850a66248c33188471bb22c8c28d9092a2af1b7c1d4909b0ad634e445691cd17824b3c5804ecb85f63b2a84dcb1b259e30da6cec7551b39205e40b885787fe424a40bc85722ae205c99883cb0e2e55a48ba481790ae0ea41e58717021255a493e909b0ace4b3c5e08ac7102e2ff293fc17b0a99455e9988c930e2e55a493f915722eb2d945ab8b7716fa0d048ba9790a4ff455c1d48c930e2e55a49f8933124fa426c2b392cf178231345fe979122ea230293ecb0116462c2c47ac51b11e949de1498f7e8ed31a0c3568768a4eb1ac4939c6910ed1426e8498fad0b16426a935c4e909c6021292ec0812eed49567e490fb0b1643fa929c0f502ed4946077978ea36f1a6c8db524b8cda19cc37d4d419a825a3a258c6bb09a612c48fa52358d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c04382bb0362069415287771af228b470993570b1a3812152c7270e2a1c941a1871d010e06642a781a503620aec115836f14c22d1c152871d0ce21e341f3836104d63eec1c48e1287cf26046a0436f810e06bc1b74361a9fa260462142bb810e069404382bb035e0f9a15dc2bb010e0d0c11586690e2a459c0d8877702261e4215dc087034a0d8404382bb07cf06c45a886790cd20af46ae436185760dbc089836086df1c9c38a872506861c7404381990a9e08ac7044361857619e4334808703620af42ee85d70dfe17643228199045619c437d93bd14c2340a15dc1af010f0d0c115871d0ce2021c15d836108ba255c0d4855b0356064c95a846f25021e5458e8e1286c30aec04383e706de06ac0c9846f2802386c5a4836088df508c8d38be086df0f9c15d8087068608ac38e87250e4e1c541528ffd0326153c2b242bb86de19e433483e7057a138c1b786790cd20f9c15e80870e4e175c2ee86ff06920aec089949d14fd0aee1b787270cf219a41f382bd0bba175c37f83490bb21914043834304561c74392871527ce064c2a782ba87cf06a4043436f8356021a1b0cffd17b5021e2378cd304560d0c1b7890500020f3c38e86710cee1c9439385d7292e0f9c1a38ba9010e1dcc3c68e6306be35f46f98b350ad62caa043c36f292e1c9c1f38347010e0d821f3c08706de08ac1a1846f120a1c74393819f28460f9c1d18a7087cf1c7433887950f46323427483e6810f0dbca4b846f0456021c3918a2d2dce2522391c22b08ba19dc1a18725175200041e7866923c1021e22e828d06de525c237834304561c7433b87250e4e1c8c2ec871510d62ea40cf839f284648fcb90951324de32240438d3b0aca4aac22b8e3f121a372466649819cc6363c2c58e5890d70e7ca84446f83662c0c39387150e4a0d0c38e819d0a9e06cc1b7822b130211bc4358564930308ac1a1836f0366175c2ee938f0e4e0d248f581630f2104d609a87bc920b390415287919b124d5a1b7c6790cd226043c8836f057a138e2718d5c86df1e44a4c879113020d0c115871d0e4a19e43938715033a153c1b78a6d09c50dbe33c86690f220ae4338898106de1be423780f50e4e0d241a1822b0bb2544c48293cc86df0dbc1a1822b2d0a1e9a3c8c22b06860dbc3b9871d0f221e8a4c0c981138217742eb86790cd20af437f8994938326041a1822b0e3a1c9433c87270bae177438a819d0a9e270437f8a6d88ba47124e0c981132b5264393899493030dbc0898343045619dc3928ba926750dbe70d836f0366369ca65436f84560d0c1b786770e4a1c9c698939f1b5609a45d481b3057719e433482bb0ce21c743c68e631be6376c543436f8ce219a437d8d411cc6393c2c68d8e86870dbc1a1822b145a27044c04a2d8de62d1c22e856323f52606115852507cd21ae334871510d50d0e1a181a9034a064c5a1434386de29dc22e89570e4e26045368343145a45aca724a2d86de29dc22e8957130229b42b1822b0e4e0d0c9408a2d0a4a5bb2536c36f0bba176c64581af033229b2645c98114ee0dbc22e8563256a5c846458cd3802e06d2645c19d2756075253bca7713022c0a5edc001079e1c9c2eb83431b624d149248de094ef08ac1b7898114ee06bc0cc8cda94ef175c2ee8a77271e50540da4a778e4e0d2491f8e2293030dbc11586710cd229dc22e877313024d5ca7495bd0dea47c253bc36f045629dc0d89497033e322c393834719a62f6c17887a899a71c9c1a386710cd2334a645c5d70bb23904a9e94e926ad29de0cf81b306de06c4115942319160e7c53b8d0f191b09ac33886790cd21bd4b174a778bae1764720953d07cd29c6b90836290d7117469b877689d303ec2158c6c86df0dbc0d284e91bee35e22d8c26f273513a60d8836e89c71c9c2eb85dd1b3608b21b7c36f045614921b7ce2304560f9c68c8d1d021a364c0d981ab1ae632240cf8773000200ec33c87270bae1ea48de85b10aca115c27184e910d633b48d08ff3191a1ef491b8cdd06de00047cf850d272921ae6b98c8900020f3c33c85d70cd2080443582bb14e229dc1238375010933b633c87270cd20aec6764d1d8ee619c433486f90f51337666e95a51abd34661f387730456044c687c5b1267533b61a38bdb8cf21c9c68745b18b021e8a115c22b0b6216cc4e0c1b11c3516c611585ad0b660f9a115cd191ffa19c411585af0002175c33485d90b62390437a8e651c9e33b44e0845b17b516c668c8671045616bc2d886692836386ca6585d90bae379268cc22b0b5e06cc70d49498e4e0d1c4a4422b845616dc0d283e699b717742ed8a6d82b629b48f5422b845606c46e181990b0e17742ed8d5714db04ac01980cf14d92d46a8f9498845708ac711499586925422115cb51292e158439383e704560d1cb8d82f106c326541d3422b8bb2175c5a885611b86067c1f3953d292e32247218587284649bc1b09419062e08ac00a8cdb00963464a588d5499b70054a174361a92e508c9378c89000200ec1e7871d0e4e1c8c2ec8715073e5c84a8980871a760d84955905529d9334e37a894896a3067c6e1856119b61674669822b00020f3c68e8b5099a7336c70f86710cd217746cb8e170b0e175c2ec95830846334c1a781d899a736b400083cf29da360c6448e430076079c66984a29c3f19c433c8669073e) (ReplayFast.packedGroup 6 0x28ee06c80e5092128b6812962d2f5a3b349068e9094531e64bad49f784461e4a4edd7732285090eb418055048527361d18c2e93031ab434382751a5e0b9447089db07661b541db82530832053408749698aa22f0c3b3c9c1178a1d9c1d48a2c8ecf15445e1865d0ac227045e287670f3a2efc3568bc1297a249c464896916024fc44b88aa12cfe2eea4b4c551178619743b38bc10f3a2efc4e08bc5297a249445b883b0ac21cd41b597c9139a18745dd9181130e081493c8b568ecf1d9c2a891ef17851d9e4e08bc50aa22f0c32e8b5717825e042b08b012ba24bac5508969177515d61e296928aa3588c5ab865d13ee2f1451d8551177e1ab48a745518aa22c04b118b570cba27dc5e283a90aea2ef43588dfd24e62eeca248aa08aeb1974b118b570aea2edc4fb8bc507860914b7e8ba705a62f0435a856f271a578a2a8d62316ae19744fb8bc50aa20ea417d87670e1e248c39c8bbd0aea0f0c5db8c95174d19764e08bc517721e3c32e8bc314520e8c29292af20f5197632e937916ad197639783a9176e26045d387650ada19723c7c78f178a27069aa89c117811e3e580878f1786588c5ab82fb0752145451dc735178128b68f78b568f1f2c045e08a2d178a1b1c4e0878e945b2f041b58bb9135a28b45ab8cf31fc62eda516cbc1255e490a514c3a915ae2d5a500c56b1c5d27de5e0975b13831b1c4e08797225e088a4e0cbc30d8e52fcb42912f174e159c5db899d887613f44af4575935a15dc0bd8ce303da15540ed81d90a9619b433d8673133a45ac9f78575178526768fc96208aeb26045d38575178a1ad44d68ce3133a0e7c9398aa0933b15dc0bd81ed03b615540dd9619275526560bd8ef8930315fc4d6817b277211742818da492bf4a7c299495784661f74b88494d9682490c5ca49498c3a1012486cb0508b22d1230ac9db040a1852482c42f25ce45ea259c6bb096523ee97d90aa91a709547f24851982607621fdd69d0aaa15844288c3910a2158462e933910a215542af856111a62f0c5bf845907522b24393827b0ace486c88b80d30d9258a4af3823b047e05d409c8a5907f5234e428886b8ac23192428c5550abe21444358c7f17961a3c99c8b8707521dac8d9891118ee444489e83c3266e323a435c8510aaa4ce461d86ad27ee2444888891911921a0c5b983a9236221149c58c3290a3157c99c885118be2efc34791a3235a2fec4888b7b22220ea48d883c318a5214699c855f10a246644698b5710d62e9a469c85123321ab43419339086e46b4b61891902ce2324b148b6507525164663827123fe2fe2435d723070121462af8bc50aaa157c2b0878d26465b0c0b3962903b61e848a985c9097218cc871910518b1205e2b888510fa51e6e9aa859d2d091e461ca8a008f1b159c9914777976e13fc618472b82fa4302393d1cd115a24a4b4a472589b6497a391c3c31fc11c766b08e848e2b15e42258da48dff4a8c2a3467da89e1182013c2850bb5000600080268cf30004866432d80020cb2258c001096119de00092528ce30004514466980023a6a0bbc00102ed197e000894c853f000414f465980024f8232bc00123a1191600094048c4b0004959409b8002026a24bc001092d0b2e00082ca8237000408d45dd800256022edc0012949176600089f68baf00048b2454f800245a22a3c0010cf913a6000872a89c715bc8b744c78ade131c94144d581ca5952256c3bd07e511beb6c84cc88cb1af4ba9445d805600c422888fe886345e4934436d8e6e0db43148748880b4fd45bc43ff8e6a1d221f3c73526bd005e2088016876b4b448eb438f8b0e0ffa065c2ef01950dbe0538eba86c3035cb35435f8b5a29821a1c6c3102d0aee2329298854b4624be691dc845b478c61e422b8ac241b2100c14f12bd0436086865e8257135469341138eba0e3a086c6590cad03fe211899c818f157c1da4099873e33e2043c40d1fcd00060638525010e000404c81a31c19031e0f68000802f116c07095a72472133a00ac5e3147500069ce8001002a1492000c001079e021c06380150bae4d5ca7a80170bba361c729858b1cba043471d804d0a1a34ac86788d314a2293407f812b045a2d32063c087002a175c0008e53018e5cd41ec8c4c818f021c00a9357255e394a00bc087002e044c7304017802a021c6a64015a73a021c38a801522520aea00ac017002a16e41154015810e005c2ec85db1b0e005410082a52f9e021c72e86771cbe000472384110b0e19c43348e3b095a0ef424183430d961be42668cf1110a18143ea8db9058e031c6854343810e391c2418e5f00020f3c86985170b0e175c2ec88fb06862f641ec8c1b2fbe305a1a1c001077a175c62d8cf10c423062152c0870b463982100c0870bae1764720842f1bae560c1d88dec802f08ac152879b06be1b2c043800100760f3c33b87251b0e394c00a8413029e005c2d3811309b61bcc2a38e5d1cbe18946eb921b1c7653641d782590eca013470687bf1222080443091112b9a46c431a4017810e17642ed85c3002e15e42024017810e361c000822b054a161c1e786710cd2026400b815306861be421891828687021c2eb85d92a7a375c1d88ded0b62383200bc087002a3524aaf80171ad10aee04385d90bae191458a8e5e854b5c6c1154099810e0262115ce61010f4e7433487150456)) (q (ReplayFast.packedGroup 6 0x249c20085328e571ab434382e504ea55b469788e719ed1c761fd85c28b4b05cc8bb8f80894b095c12d86d286df22ac49388ee865b1ab41d4898123350ace2f889ab0659001e76680071d8e0acc6e88ea88567014475880071d8e01ac03685f7062e0dda0a1c9b10fd2237a003c0511d62001c0a185f71d51050e1598e6b006a015476e80250e3a0dbc0a1840f08123bc476c93dd2b863af42ef85a48287014c0288ec11d62050c25281071d66065c766471d834a3bb2159c1ad1d99001e011806d062e1c7475e8227000e0acc766400780da0c5c011871d1d7a089c02980511d820934758814300aa3b7419f8e6b006a1cac754952f0fe23b34153817301be35bc00384091de2554476c472b862e5ada38ec31f1d523b340d88eec8b4b014c76081f500a23ac42d28ea92d6e0c5caac880d1032520a2d2c31f0bed129612685a486770cd4a57431d80964b4a0b9c71d16a23e5c18e8ec502e641245d48e8501ba227c821833b1ece0744826904f0b16129469e846b206e104c10044a582e6412418e8ec506763d9c0e8904f16a23e5c2c58ba91d0a037438e8bbb20790cee18e8ec5113e410c0778b511f2e2ea474280dd006a1fcc91b817320921cac79b814100921c74083850b08ae34f481e840d2bc235843f8858b0f86413c250941719325aac2129051206e1434252824f1e123f5419d8ffa913f05cc824841716a23e5c2c78ba91d0a037438e82008fe71cac79b8b511f2e1fb43f9952f232e28f478447f396a23e5c74280dd0fda20040b990490e563cdc0a0831d1d8a079c2c5904f03a2465c7b3417396a23e5c3958f3702820c7476281730fe6410c2c6904f03a23d9c083889f0fda04ca44fc7f9246e1cac79b831d1d8a05cc5a88f970fe6410c2c6904f03a23d9c083851717523a140458d65132e23f40b747f396a20c7476287f31a02058c71041738e563cdc18e8ec50fe605cc8218d0102ba3c24a978b511f2e1fac3ff9025113e03745ed8e84913f1cac79b8b5129663e5a0b9cb511f2e1cac79b814101ca2e9c5a88f9701ca1cac79b8141063a3b1438e8173209e074449a81e7100248dc5ab8e8082e72d447cb8173177a3d9a0b9c15d16a23e5c3958f3702821c7444f8e8502e6116c49a9036913f1cac79b831d1d8a2d447cb87f301d240c43078427207a40dc09484b5232d1cae5a8872b1e1241345a18f968e572d447cb811f113e039406e90431d0a1cacbd98b511f2e1fcc0ac8b46913f227c18e8ec516a23e5c0a381d3209e1fcc0f38e210b1616340ab90491a02410a44fcb511f2e051c08f831d1d8a074c82781cd1ece1c74401889f17c24124bd9858b2e6a413484d903d2b5e115c23981731d092f8618e8ec516a23e5c0e9904f0fe61c740ac8d01208616349ab4bdb836641325dec19719310c765de8f6716a23e5c18e8c98977b2d447cb8ae70fb21fbc5de91971e6d0cee19d94af051a0acca998e84977b2ef45a8834f1c412ef606082d09777103410047f396a21fcc1b28e209773013401d840909451fce3f98ba9a09a06cc8124a3d832a3d9a395c71d1daa537c35d872a8fe71fcc8094495829e106c24a47f396a23e5c74280dd04ce3f5401c807b010601fc5258ffb03ea012c1379051048e1c7451e8f37028208cc40c881f0f661fcc20d84152a5e412481b89351e1128f6123807b010601fc52582671faa3fec0fa8b511f2e3a145dc8ec5039a3d9c5dd81471e1228f45d487cc947b3a14a998a3d036241325ddc24700f6020c03f8a4b04ce3f547fd81f516a23e5c5dc8ec5039a3d9c0e9904f01ba1c745d488030f9a079c285858b0b1a115c824904301a65e3a5dcc0dd1ff62ede04480c30fb22ea640e823296a340940d5904c969b0adc86390c91e911c7638e904c936b10b4716471d8e3a07b47cb471d8ac21c7479b8587136a07347b38b431e12051c0818c9903663a1406e808b2a1652c40f3828d062e44825a1c1b1193126d60f08ec517523d9c5a889b52086166c0ed49b5835e3a1438e8f3722d606c40488b430b32413c4da8489029a0d845a69012968712e474281e10e3a3cdc028858720920fec0a78ed30dfa05cc5a18a3c96a33b145d48f6701b2157c2c38f09028e079c3ff87d527322d4482184891fb2413cad785992f652d46240859b0b5a413cbd9848b16a12ea60cf8c988e3b07b48268f970282161c38e8f091cae1fac3ff81e701ba3a140d98c988e3b06640d7871d1ecd2e9e91d8f0896af06b464c4b51a5ee40f25a6c33514792d260ba9309037d2d1e07280d9208634047624b4388ae116c9d690368e5711b421296571bba03d423684250c4a1caa59ac0d927311cae0bb86952b7111e626c8ca687bf38dc79240c7818e0e640bc942c87bb3a8473b858b1d39031e063817d862a05f496d40c7a23202f41cc827f276e031c66b91c70d4e1d740bf8033060e19141ee8fc308f21c641ef40c78732335c8be827f11b2471c13280bd018e157c0f790f903760f743954b158d224e8a37dc6bd19c2460c37d4b0380ee3a9c2868822960349c48914aa18faa20646c080c285b3126416c4a878c46187c5cb4a7f8e6a2e4c98c97c894ef10ac6de4a7189123a8a14bc691221e57a414b4a6da912443a530c43713aa09c4b38498188b2260250dd1731435294634382e50c2b20ac4648614949b18ec93394af0b79) (q (ReplayFast.packedGroup 6 0x13c02a801f12f6115c022800700de07e4496401f854a00544fe84e70126007c4b44093812626a20fcc5632239060600a804f00d2014c0368181263e0bdc1684181808a00544fe818103f2120415289af1c5643c42ad8551138507e602a804f03f226344d441f9a63e1b0a0c0c2a5002a27f402a804f003e2634049c6850d5a01ac034805500da01bc4e984c500420b7436a88e72222060488291f313b10086029804f05a1007e22b801f051a011400a89fd0d0a013c00380551dde008421a84bd0ace393404983e323a9024e356875111d2239c46e9111012607e4b4a91f304720ea440e827887c7013c029893c803f011400a89fd009e001c034805500a6007c03682f7017e05cc1728d17127227ec33342a5808a005424989fd00d20154029804f00da189c1f182a505ee1d240b982e512d2345c49c91a510462502152c045002a124c31389fd07c60a942d548238aee3222152c555054a015402789cb14564c8c2b384af1dde27aa152c55500aa014c41182a52b7618748b18a0290471ab42aa8739229e208c907899290474c3c2b381ed2c7d0a9602a804f136e285c15291a50ace12bc4ec43e393fa0f8c41185610aaa29ec4e18a2712aa0b74497495580aa014c02791491a2e29744f18739098d208e1f189fd009e014c41195d1138624bc49ec2dd05a124be02a804f09ce278c77791d50ace239c88891f3220a29721f1c9fd00d2007c012806d00de0bdc05f817305ca25a44aa856125d60f8c7ef492d93c6231e906866690471d24ae88a7a8e9301a403682f712b60b940b946c380d20154027806d05ee05cc172897b1271199e02a804f1d2e3a62313c55f008a16ae0f691ab0b9513d62b1896889cf015402788c72ab9124e00a875900d2014c027806d05a2231c6f786c7199e151a00ac01509260154027867b2e9e273a00acdef118e195c022804f000e015427a85ab090200544d0906f0752139a2d5c04520de013c003805509ea3bbc24085ab03da15dcb5a81790c4e264c4d391ab234a4b244c44627875228422d5c5851bde4c9c50885a38752263a27ad0ab090a429a273ca7b002a27aa010c04f000e01540299003090a401200ac0450d2e57ec273806f004a0f94010806b025e013c0038055002a121478e90c30a1a43844c890e4802b1adc00a44e7abf6008c012914325d61cb41d285632cb10056012806f07ca3c6c8658fe900aa4374027800700a601b4037864b21ea0054242860520090e86aac93cf024d011602283a10ebe1e8c41187590f1638c4035806d06ee271c33843a19406282c022882300aa013c1d086970f2e4dec9f7855b0b0a231cba7449380a6013c35e82da8743208c1d0858104450e8602287a6828b13d4b724045927a199c0228c5b0f3a29ba022c8230af224f433381450742208c2ce802300da01141b28a0b07464fc44b882291aa105164f1879d13b9011636188230ace06148f98925116e1ce43a486c3104624f433384e70b56168c2c3805500a6011430e86290c4e124c4978f85125a05143e187f1026d24be02284a30282053c58144938d86208c2b3818523e6249c44186b10b56014c027892f01ca036424986051d7d24be0278e67062e015449685f71d4a0654b5a492d80a225cc79844e7925e1e7449643a18cce24f441186c3030a159c8f98925116e249c44186b10e7216ac2ce858700d60154022804f00da139c49789e312fa0ddc1b6836b2f922d5c88a83a10c4e05142518577147610ec51344e78bfe008c036879d12ea0dac96e84e7147d199e49e88230d8606142b391f3124a22dc39c8a030c46199cbe489648ccf167450586cb00d2014c027806d27e24fbc17b866689cf1a7439684e6927b208c3618185127a159cbde91f2927b159c8f989230f6a27bc887893d263e46b44d646c38d8627e2273d4c309cd1b0e02a80530d8656fa5f0d56d11ce00f25abc06b00aa013c028806d062e0dac1bb8f3b1e7212147564b0380aa013c0288f4d1d5e12147a5482396065f5c0278055095e273c41189ef02f6528a411c8230ad227ca581ca11185e2f845818a0b187a01540278a11234a15442af8b56960730f402a804f1916161c5ab8b03183228aa581c02500de15641f08b030ada2842581c06f00d6161c2938055009e014458181a50332075a645d35713de3226027805103da5d7a34fc69f28d530f60278055095e273a5f0cbe1187a32243cb8a109913013c02a84af139e1e9c9ab8c89104701ac0378055009e14bc4114c8980d601a4036806f212e322c4fe8a030986188c6444c8ba44e27e2644c055009e436c2458ee0987b2f84617c04f00aa12bc4e7935718330154035806f0a5e013c2b688239046304eb9a8a0297c301ac037852b0ac2435235bc05500a61adcadf4bdb8d6a49ca5decbbd18ca43dc84a877321f92ef63af97a521f92eee34797790ec52ea6357974c974f15a48a24b579db63baa5a8c1bb2e5206fa5a3c0f5017d2d0e31092dd06ca241a4ebc77f13ad0c26084830909d128f6810901d0b163e1a4d5c6c5226519e62c1877f13ae1e4a000c69b0eb6000433c48ff889a05ec2bf88fe930315fc81649358d5e10d425e849091fb1a3c35a856d235a246443d8883226e237e4fd9292831f3ed40c78e92913f17bc274480d89fa10dc97947f3873a5d523f4c84b124e323a200c56b1156) (ReplayFast.packedGroup 6 0xe415c82dd0da61b541db841901ca128c5219263137d0fa65ad92cf16090d762ad8d630e2e01dc3bf86cb28ea2f1a089c35d259e01dc35283a502261dfc05b8b7686bb1a941d2807702261dfc05b8b1e8227044c57983a904f64d82089c62b0d021cd4356836b04f65114a1a95ec816f01dc36583a513b6530a03bc0770226238c0ba8449074a152462d856127e257440c2878519261c5ca3a8b21259e168c942407791c6044c22483a50a9215849f894c32ba206143c28c930e2e51d40f680b7039e04e40e6916b2cea25a462d835d0a2e16e4a5b852b084e253425783d9248201dc603435d83da59d43138a81175902de47185490ac2530c1d28c9327e2177405b8195017a1c64388856106ba3d740b1951307d22eb22eec8e302ea0e942a4856119261c6438b871103da1d5c0df85dd06b9238e1d285490ac24fc464981ed037245ac0f6856103721c64388835d06c60984aa94785a2b21526089935688930e94bab935682271e142a4811326821122411c373043e3542224c8230b0e14941c783890b0a2ef20a2c5872e6a3dbc25392408227238c2c387850a4a15241d286a5028a112447f892d02260c1c4b4411391ea2dcc0898bf2925b0e942c3852511c615240a28449186e23fe2b590948893161c9078448828b1e142c3854910460ea447f8389125a4b94b9a88c1028a30da496c5490f0a208c2c388ff0712238c1d485870a4a42ba47fd3410f09238e3c2854911c5044e0bc827f0225238e411858726821612463c587089115263c288230b0e0e946b1855b02f61c5ca0885490396485a429c55b2d61208e1d295fc8f0b161c1d2878518b65cd42929099044620366b1855b02f6160438b85488f0b231c42988230ac6161c40684fd0f0a473447f47858f0a231c42988230ac622b44968bed11c634e2496c587014249023c2c8c7074a1e1247fc53319962f42471c3a9241e2d723c2c58718b61e9c9ac914316821e1465448c78b0e203461a48538b0e2034424c5871882317a411c587178d20362ad8bc68e931e9c922430f874a5b2c05e95d504f60c3c9db455d8bae04ba016c55d017a57541d293b7037606f401681ef025d1c76bb885ca8e2b1ab45f046fb87463752373c73507520bec1b59229248657dca3b86c3029e214c480820f07665f24071863128251b4621b84c50da10a5e13a82968dc307b426d85792c52472c0ba85aa8d870bec1d4884924f1086610c80c6826f050492781368b8312e488893470b811b062ce85b30b6e16bc31346b7912a242469443098f2e4d52003c0070611000600380008ccf001c47f4627800e1c72063c007018d186600386fa8b57001c38a43fb800e0fea22ec00708b916a60038f768b4f001c82e45a3800e368a1dac0070769166e0038e4a8aa3001c9354545800e460a29bc007228d08b6003822c89af001c26b4113800e044a297c0071ae113e60038a3689ef001c4dc44e7800e24c224fc007128d124e0038d9e87c7001c531438b800e33ea10ec0070439026600380988433001c10c433d800e33d2188c00706210a9600389de8517001c6734279800e27b211cc0070515089e0038ce483f3001c67141dd800e33820ebc007190d063e0038c6c8303001c6e240c5800e3122042c0070a8901be00391e680db001c4714069800e299a02ac00714b1014e0038a5480a3001c8af4033800e00ca027c0070109008e2c38537086e1972010c6ad227d00566758590800f001c0108023002a0084003804f00a216a40ea402383da013c02881d6803f1a8c3954007802a014c003801f23de01545188b7907524dec01196cb0ab626dc5528a1680ab001c00f801509721ac439c937b0046156c9ab8c1300aa44ec3c040558ad627ba029c06900aa014c03795bf0d6e1b0427b4007800e4dea035c7350a29001e062801f009e1dfc3d1800700da008400a806b00a23dcc7a38091194a42cc5059357131e1cbc65e40c5803e168c036c0210715008e0118014804b249445b92f48047297cb6593ef0dce13e2010c0150042008c2cd85a702f2263c00f83a9216d008e4f980210ace007c01191f302f6059c3bf8015097201540298585093e304c2c888bb114e009432d85372b7e285a012c7810e6a280a011c0210ace005425c89290f6e304c2c84021ac7e07840c68193004201540278051031e3c5485a8f45214a3b3c04480d7020204fc24593af0189008600f81790b45007e00f81850042007c00a802314ca1e9c02a80530dda1862011c02114ea28d400f801500a6013c3d187a70de61b84376972f00460094036806f12b606045279181257e089cb6583e083031cdc310833d2886272cb6589848043007c00a804f00a200842d385bf03b90086010801500d201bc27b86c50301008600a86f30041007e00f975b14210606029804f00da0b4416d827b2c79024e31283a6808b1a2c406401f942201a400a806f13ce13c400f8559279a01ac9ab852f13de01a400a806f09e2115c02780070972304c8cf95df1d39007ea9b8c1321f500562498a11054a011400a89fd00aa013c0c0801f12f6024c0fc823913a2274c397920f131508e600f8045002a27f40c0809303f202f40278457118e001a0fcc68300d201b417b86c302e60b948d189408127013c02a801f12f606041528045002a124c4fe8093017a1b0c2c28eee8127)))) (q (q (ReplayFast.packedGroup 6 0x1d4c02c8277221e0afc53c820d24b21ff413942bf830a4bb213bd107119a225cb0f88c5238659b427e844b12c24adc21b852d0b12105c07080352a621f343e08a6b12b2112427f8a7880b307dc88388cd112e498c090961f118a470cb36808b07b213f44b092b7086e14b42c4841701c200d434585cf0ea6016410687fd057e54c43e687d3111a1334243848302da236c1df82770f5d0afe3a985cf09fa10dc1ec868b2c3e25840fb852d220e231446692b7082e162444b91c32cda022c931812100b208343fe80e104e6162420b846e84e7470cb3684370ea60b0a106c0e1006a21bc3e784cd0156121c24188db077e09cc3d841f78bbe173c3a98b09130625fc21b83d90d1613f41768587074a159c0fb961f220e4adc29680e1118a233428b84170972470c44b966d24c6112c04581032dc21f843f387f710de1f3c3e180ab048e0a34106822f057e1334161c48702da09d446d42bf851a091c36582e10c4e5f2c7e9945d1f9d07de58482ed03ee246434591ad057e2d4a0fbc61d0d160f6421b926110f64dd422f936b04aa038420c844f011a0b0c9ef81f6889f0f64345887b26d610dc22f80e109720e942c3897f1306173c69289d50d52121c5a79259061e2d4c2258893122e1d8a225c4fd07b2498c0a5850e874b1a2c1ec843712fe260c2e791cd12c24904be888ab115222b430e8255083621ec449891b08be4dac93184b901c2052c3de800503ee34944ea86a9169e0c3c9468b52861f061434b86f483ef07dc161821285db0bb45848531163a4902176d73516450afe1ec84370ac206140f682810ace473492088ab0a2e21ecb5785ca850317142e385170972011213ec27505f60f646648e55119623141d58c0c846313f413a82fb070a21344568538816f02dcb4242238f2e088a05bc23116fe4d5405b879716f502de5be86cb26aa5a743d480b70afa1b2cb4e845709de3f1c10d84c50ab6231c874424191d622dcb9a874c84632ca4b42878d16e5086eb4e935683d3521488740a384fa59da03bd6a10a1d00b605186a5005a4fbc2b095fb0ae601da051c73d0d8e028a08dc1af0691028e3ab802d2d961a9413d92090a8e07a408d80a283d319c413d86fe81471b1422580a30f29046e140844f0a8d028e2c1845480ab2cfc591402da41e01dc36583a500aa00b4051855b0236450c1118c3682370154051855b0ac600b4257935700ee1b2c08d8bcd18e21a1426283d910ae1b1c63c934b08665984296411b8ab602de365908c81470e9401684af26ae015403b95d12986028c40686cb04462f3463884c507b2423c540908681470c3c016c02d0a3e015401680770d962f1c2ad80a3016e31d2051c0770d962f1c2ad8c6b0ac62f3c4598c8280ab14c403b86cb074a01540519143044602da051c5490b0e01dc36580a3023613d45e3411b8a920154051811b061e01dc53e8baa82371b1c9a5843300aa15242c3973509fa14c403b86cb0c56046c1b5874d1206229c299856713ed046e02a85490b0e5cd403b8a7d01461b2c1d294bf15fe046c5c287372179046e13d8aff162202f45c293b70e760904b6e93f4814701542a4802d00ee028c4598c508147152402a8077098a52fc53e8bf725ca011202ac231189a015430e854900ee0e94aea80b7257e1b1c1e7934b0866595c15d951312d21a14262845f10f622fc33e40558462152402a80a32baa25a2051c58700ee0e943ab8bdd0ac65ab4322909d18365314261908e80ab08c42a4807708ae10dc34284c5057e179c47488f110ee1edc230845f014e0f3c62683a50d4a4d4417782ed0a92161c29887570e5a02dc10d92bf0d8e1bc49a5864d0e7618f429b81e9023601542eb80a32209175e0da80511f51046e2eb811b036919362c392bf0de202dc1d2872d00ee1b2c32695130cfb3ea40f096c90b29179e2a4807704f6372c6d482dd0b47591c62a42318a9201dc1d286a50eae1a0411882bf040a36fc03b86810eae1a941d2802d0a9208c415f82050bce22d4475976f0bbe168cb568bef13562ec22d1c0772ede0d2c2c386cb074a1a943ab82dd2b6e1b4c36b86a90d5612e43c78563262219148f284770e2230842148616857f09ec03b83a50d4a236415f82b9014e0b744b48437098a19f46e542318d022c8c13d861d0c3e1b4410282bf0572168c05382dd086e1314230887910fe224c3dc84c519760114931858b04611b4630f861d0d02177c6df93f517b25ab432282dd18421776b728be91751168e13d88d927ea2f8a2a4c02d26ae147e2b081852ba112be2b087992ba1100636888aa86cf245469c435d8a3e2272089c3c31865043629a97a10a6500b60898b7d02262c8c1ae80770d5a0e9435282fb005a4d5c1b3856b095e10dc34284c5080221ec46484612e96029c16e82bd04e234943848703021912be03b877f0d962f1c2b18bc086cf01dc9ab877f0d960e9405b8bc70f4e31c42b18bc1098a0f6426e402d82260d7461b8b23005a15bc3bf83672752454a1b3c2fb0ac20e941d484fd0e1e1ce4a6180770d4a25a41d48367109622549b981670a9212bc931454998360f0c64f4367a4c2298469a8c9e805b0ea459183a50ac2530c2c382fb00ee1ab4352969525e21fa449289231256059c46488931076211c3dc8dd904e219540168367095f047c7a0436786460c941b38369040a) (q (ReplayFast.packedGroup 6 0x164b72968b167a28cc0b38211126e006455983d707a62e446ce82fb04ea05a493c816b064a47dc0a4823680b31a2448b88931a1a244489e91c31076246441584fd163227a460a8211126e00641eb83d3024605fc090805916e2367413a808d24f24df48fb808b046d05fe41d832505f6588c5b8412382461474288417d86d620dc447890128de143c2f1874c822b0844346817d201d01deb4f8077008605fc08a82e515950456593807715960bec021807702fe1a041bc84fd0bbe115c1088a150f761324ae98829105a18b430f862f06d222d4449883b0f6e341489183250a1a07dc08a80d503f628cc253859283ef157c0c28ff0822b115c2ef81f7022a1d243d241f7874e158c0fb932f208a45dc7f541f7845e0bdc7e8417f8bbe115c5a78ae915c229ac534868d02fa403c62d417d899209d417d84fd0b9e1d4c16f82e302a2232c9a483d707a620f441b81fb105644f4405812326fa0e1414c823102d21f3440e82ec82a30b8c16f84c90d1a0eac1b4944d03f6212c1eb90de822b177c0b98a2d22ee09b41358fe52146416c31585e30a260c7c591407780860454344815100ee4c2c9ab4077808602f401681150d1205443d28077180105463b18911227a470c48b8893017a1a9c0f6855f275206140a8811f036e059c046c08d2d160bec58c415189fa14442898517079e171423e85670866443208ac02d18c901de146848100ed0236b6a839680ef19140698cef06c2344202cc1791565010e021808d086e00b403b827f0732016408a83d911565a2443d9671137a1a6c65f4059808601dc0be839904fe00b4046843700b218742ef830d25b6059c0bf966d11565a24b388c2d0d36090cb268cbe822b5b34b364077811a07dc021802d00ee2e9402c89a3051a2694106408d80ee010c9078b6280ef010c02c80770bc20454488808d005a1d8c5f8408d822a2444447887500b201dc2f181f7041e178401c82fb00860a3421b91ad09fa4dac225850f08be038420d81510f7a48dca9880ab011a57020a8c02d14f1045615f81f700b2010c03b8277238659b40b5816905f6173c3a984fd1016473421b85e30412178401c828d022a01142878419112a224c43d891726d646b4070953114f21f3442c87af0f8e120c30083f4822b07dc02c82fb00ee17842f1804304ee470c8e685cf0ea613f440582bf086e1d0408a845f10f624648d68cc0822b016420d81f700ee083c01c82fb022a048c22581511132210419141158b12148c44d885b0ae212fc5398114857f00b40214277805a173c27e85e30bc22fc43b189171126143c17d875309fa202c3a08bee80ef07dc17d804300b2173c3a982770caa0b0c03b84fd101600b45f88763122e20ec15f4077858609dc331865503ee0bec021828d00b2173c3a984fd07b236fc50993750f3e202c03b88cd0e8221f444b845f089603841ae93b084ef13f413b82c3808623149ba91d9005a2fc213bc04300b209dc02c85cf0ea610dc34588db07b236fc9ba879f2fa236ec466841b10fa117c07086cd090e11ba13bc02d17e21a2430e93f517ce187c8aa8bed26822ed211bc25b05f61ef43d987ad103208da021c05903ee173c3a9962309fa010c4e489c515562d8c346821105f609d413b82c3252e47dc14e825903f608c405681230f9a0c94b1c881d107a20dc0b49261101617a41e982ed8f5e08de11b87c485870bec10884fd105220ec6ce82bf86421d0c5f741fb84ea0bec108868d09fa1f043d987cd10320a6409082bf053a20a441288b51b3a44f41c2816b046e17a40fd83d30f5508de3018236857f08c4056429984ea0bec108868d2c7234240b580ac84ef18c45f7423181161104118427384221a34684829d0a1a2c02021d62309fa01640fb84370d160f64139858704ee08440218cc90f3e5f446dd88cd006a02a42b3851710fa225c22f844b053212e415f4299974a29e417d8f2f119509de02c8aeb0c3a1884b62427395961a2c1088dbf04fa2e42106c3d90d1610dc3b196c31232245c930887b11264dd423193e90896083c045841901c2493202ccbc500b2587c4b084370a5a03842629107118a470cb3684bd041a205ca98420d83ee0164747820c846708cc40f893e841b13f44b092b7086e14b42628417220e233444b844b097a148cb01889a80b3083402c81f704e62fc4344827717de1d8c1b5891721de22dc38397c884ef07dc5f8868904ee143419c4277887e2fba139c58717da1a5c0c284490fe609da106c059041a09ca13bcaab09922d8a139c05904e62f5c4e289c909fa07dc13b8bf10d12515c946979d0672480c3b08917041e0f5c45d88930b2214440728123244909de4e289c909fa00b4555868d04224d7403b88c5119a233c1eb83d323861edc44b882f2dca14cc28886630882048c09085930b22039426592251112221c3d7923705fa1f14ad3824b053109ce5eb81f7041a09cc0168aab26ba49844848bef121e129a139c20d17e213f4946979d122e224c45b8511063e1d345f7420dae6a2fba02cc4fd03ee173c3a9843707b21a2cb0f8961220e4adc29688c5119a105c2c491c3112e59b4931844b0116048402c8a33041a22841c1405983ee441c466889724c60484b0f88c5238659b404583d909fa112c45a891712c24adc21b852d0b1212e420b85170ace038401a868b0b9e) (ReplayFast.packedGroup 6 0xd546618717022e07f407f8dff084626620fec1fd1c0608a607280db1aee071c67f41fd84c610b466f8d7701b20b1c67f40ff8186381c206804d01fe0d3c6ef805d198617542e781fd1bf619a46a88d9922d600e468f87bd063e42fa0fec0c31c0e1034026805d0ba6174401d839100cd03fe131834f1bbe0d5c1aa8cc3057e094c12b8717022e36646e081fd059203fc14f825d229a08a40a985eb018a0b1c94e85a70cbe151c10e92a2853f0a7c152963a8187056406182c3061e36bc1a78ddf10e2096c12982571c2a36646e0842f1c5a0bbca57430f858609341278ddf2b8e3852161c0c31a3e00dc0ac805d0baa17441618daf009608d440c87ff061e35dc18d8cff01b21ecc20385270b0e017461f431b861e35dc2ea85d1058636bc11a88190ffe056402e81d31c2209ccacb8e02861f17542e882c31b5e08d440d804b0186347c01b85d30382356c08187ad011633640d48e0a85db57246fd42c3869e377c6fa82c31aee07046ad81590ba617441d58dc101ee097c30784f9038e37fc7018ee719fd0b8e1d58dc0858737d41a783ad1bbd0afe661824d04b6094c6d78e151b320d541ab889e854f092c1278dc109ee385214cc5bb2805030e06191411aed030e0618ddf051f0eb46fa427381ca46d2061c15900ba0d3c8b58daf12760dcc19a804b00fa37ec3078d992b8e1494acb803b0492161c0f68e030a0e35da02ec5d50ba2018c02e8d77028e05340a08d1f1bbe34fc1a7916b1b5e4f442ea85cf062e0cd4061405d80ba34fc09f827284ff022c13bc1a119b105260c68d5a8187085c6cc405d80ba018c2ea85d10382071c6ad8cff012205246d782350fba030a0a4c34f1bbe0524139cd1f034a382a10fcaa305ed049e5e9907480470bc4277828d005a483c9ab80230f4a09cc13b8127173e2dac47e8b9c824f00b41788127197e309425d83a92155049e17882dd235a244448e913d0f72049c8888c2707524cf41d983b706ca163475c4127a35a246443d868f051a12ec63d9137014e087c163900521220a9c0d5819f1fd23efc7ba812727ae54ca13bc02d17d62fb45d78b5d07521ad42b690ad0f0d09ce907802d05ba09cc13b8919122224744649111227a1ee413f8b5516c21a0c5d4427f84fe1a0c5d48bb50d5a0ea499e8a490da909fe1218bf117660ea46a9427784e6483c01682f104ee4fdc5f88bb307524d3c8554277a7ee2d82139d20f005a09cc47488e70f6a220413b827f235a2dba13fc7b510ee1314342828d04fe3b8c4fd913684ff483c01680c1126a15b48d68ba484ef00b413988e90f6a09dc2628e4d1ca21a1414690ab04fe10d446e837d21223dd4156819f0322087c0e8935284ff1a141d4876b185909de342876b048509ce16e974b1b96598483142438d5a1abc6164023a6ae00b4178828d05ba4e240118bc317fe0b7462e84bb0d0a1abc5d488e911ce21dc4408c390ad2237cb784023805a4e2401189c1098a090c3578700848713149fb870112321aac4648bf92cc2372a011cbbf17f60a348d6868f1232244448d887b1106470c3db913713f630d434793d5226e10d425d92c70ad2008cbcd84910b2a123ca9986b31d6a12b210fd1271d3102ee29b827b0d4e444c15c80bb043e013a11bca1b291d08c63ba92eb0d4a2b02107c4350d5e1a1443d88831192235c2309293051e2ea2106c6c90a8d08267cd93f5220a0f0c1e483fc83f71aacaf641f7820e359a0bfc7e7001638a20bec503006505ae1d48275233905a6be492e323590546b9a8d8a811b2d149758b5280ef2e6c9758ba480b3177c02180770d3200642af8059289652ec0c284e50d32110cba786bb24f6477c25882c705e610a438d960880b30234021801900ee054402c81850bbe13942af869908ea597c0b4844524964b9c136816b02fa4b240d08bac82fb177caf794f882d70e9c0cd8ab282d3111434c855f072613943ce945b23220c3c92587170e32069c0d6819b04da517c2e5965d29f215141018159023a00ca02cc5df003201dc021808d02a20f3ca5d80590f3a13942af9191034e172cb2e86bd220a524c8d7978880b3157c272818500b22d4c58c8a8b162a43c424190e480b3061427e80590a1e145c0f692c882a3010c00c855f00ee177c0c289f4811b010c03b85df003200b4bd288e480b322544499261122e448c9468aec8033010c03b801900b21a64221865680b3311c04685df008601dc00c805909a6110ca288e490ace52ec57c80bd164e2e046328acb0f76480a046c5df008601dc00c8059008601dc269844309fa177ca2880d30ace55746328b27170252ec4af82fb15f2198c05380bd04e62b2a02cc56326010066021845700324d5c02c91ef164e084427e875302d22e9c45588a9011a20ac683836b14e62e8c0a8864882d327a44f28c2b022a2dc2046c2110b9e22ac45492611076448c193832124f21434383831b1745016601684fd15762a2c5758ba72e6a470c0be91ef1539006603b8043003201649468c2c80b3010c03b8019251a01dc27e85df00862d4c64d8ba7115649840468aed0d1a4d7430e93f51972462c13a96231749006627e89112386006464d8ba7185900662ef801902d22aec05e85df00b105a648891c32dca2b7c046c0bd00b30bc413d95b106960b4a00cc689122e224c6868911238620ec48c882b09fa))) (q (ReplayFast.packedGroup 6 0x19470380f508da109411093ad00a238546ef874513fd019607a842502ba08840274005803a37ec0738e07084e001401b80f11a3d001670181611aee03940738e07003a37ec02e85d3015e38442c680fb1a3e079c3ff8801100a21a4002886f2272019207dc01d1bf6039c49d8e0681e3057429540af81f6074405740659bfe0f0497b95af0902115c92d96fb00ca38549ee95c701e103ee0578e0300de34fc67f80fb1a3e040408b808919b2067470540fb8332382a057cd5b015e022c66c806f1a7e380c00e8dfb1c1611cc0d795af1a3e03ec6ff40af82c235dc0378d3f020e01242ea85d30f5a02ba0b0c0e71c0e05260b08129803a0bb207dc5d30ba2473a073c0e71aee380c07d8d1f00de34fc0948107029104a670180e71aee03ec68f8129031a09fc6ad412980de34fc02485d50ba657843f687ad006a09da08bc0db003a37ec0378d3f009203fc240848525ee37fa07fc5d50ba63c4207dc0fb1c2201bc69f8101006e01242ea85d32a5e1fb43d68e0b03523364044808b19fe07446ad40fb80de34fc08084170b12359c07f973481d700746fd805d10e6228c02f83831bfe157cad740e79c06163c0728417003a37ec02e81e70ffe21a402f8dff2b5e115c92d848125ed017e2e985d107e500762e985cf003a039c70384130a1a0f6c68f805f01ce381c705850d1a3e01bc69f85d10332356c08381a51aee03ec6ff80eb0b0e06bc0fe955e81f7578425a91b881d703ac00e80e71c0e143468f85d30b9e104c1ed84571c1601bc69f81991ab6041c01d80490baa34f49f28cff19b2024407bc7ad0fad03ae00e80e71c0e143468f85d30b9e104c1ed84571c1606946bb806f1a7e06646ad81070ba212040438dff1a7a4ecc67f40e781ce380c21580eb053235da078cddf042e3662075c0e71c0603ac2d68e0a81d7039c701842b051e4b846ef40e7803a174c2e7841107b6382c22d8cd901ce06746ad40e7803a174c2e7841107b6382c22d8cd9035235dc072806f1a7e14942c3955e815f1fb48cb40678332356a02fce0308b633640d78e0a803b219442f881f0faa007420380650826104420a8e071c06385407b8d1f00be03bc07a8cff2e22336202fc5d50ba2057471682351b5d00760578d7710be1fac0378d3f022e347c00e80eb232e356a00ec1171a3e00ec43380e71c0e01bc69f804900ba019c123801d1b82095c1288ddf1b320cd48b8401d80de34fc024805d10ce00ec033824701ce381c08b8d1f02ba217427c8e03003a33fc71a842f1c2a5b1c078401d81ce381c08b8d1f02ba218c3e6885f10d200ec07d8dff00be03cc00e8cd881f7174c2e880fa822f217c07bc7eb01ed03ee24283f081ef01bca978d3e81e30b1c6d740e781ce045a075c0dd032a3362073c85f007601bc69f80490baa174c70581991ab6041c3d5808b035e3362057c85f007602bc703850d0342347a057c865103e08a443187cd10ce217c01d806f1a7e012402e85d50ba6577470180e701aa03dc07580f100ce370467f8cd9054e095c12880af011236bc6ef8d99051a1eac19d81011a3d039eaee8e0302c2219440f822910be21a401d805f1bfe04a407d8e1080bf219c432806f1a7e012402e85d10842183c123806701ce370483382651b5e017c6cc42298ba2104c20884150812381c7018e151bfe058407c89b5205636bc8c38d98834301bc69f80490baa174c0d0818d19b2356c04581070f5503ee0378d3f009217542e981c50396356c67f810701f5045e2868d1e81ff382c2db8e1881f702443d540c384d603ea037c05d0186381c07f8daf022e055c12e8dfb0452091c127824b1c2a370403780c501ee03b40798e031aee33fc66c858f1a8908a61248d1f006e09746fd811701fe36bc02580c31c0e01742ea85d1046a207c14f8267054a370407d8e03082e08a43df40fb884a03ec1cd42a5822e0a7c13385d50ba203fc6d782351032092468f803704ba37ec6fa804b0186381c02e959f1c06109466f83af1aed0a7e2ea85d101fe36bc11a881b000a09746fd811702ae030c70385cf1b320854146829f082e106c7018e15018a09bc6e086d90526336214fc5d50ba203fc6d78235103600142e78d99042a045c1a6824906922084458881f1a3e00dc12e8dfb02ae012c02e87bf01aa14bc70a863505ce5c846e04249822e03fc6d785d50ba2173c085916b2bb60c5c6cc824927a5097608b80ff1b5e0a7c68f810b04ba0924aed8d98853f030c2868e06822f030c703829f1a3e045c2868dfa822f377c07f8daf049a17542e882351036001414f8d1f042e366443880c31c0e208445881171c2a10a42f8955100620f9210bc5d50b9e0c7c10b429f8186381c6ef85d50ba203fc6d7824d046a208445881171c2a330c12e8dfb22d610a46a882b304d217c419b425d8baa174407f8daf046a206402580c31c0e017401d84130f66382c0d281af1aee07f606e8cd8822f17442e7874504b6106c31b40ff9bea0d3c6ef83550186381c02e85d10b9e03fc70a874504b6106c31b88b110c2210c1b883ad07560c5c6bb8dc122d6055407b825f1a3e013c18f8d9904ba0aa466c850d1bf610742128dff1c06013449f40ff9bea0d3c6ef82e31bea0d3c6ef835706aa030c7038cc301fe13a433885ef22d6366468f831f075a35dc70c92a926ae16dc70540ff86ae) (q (ReplayFast.packedGroup 6 0xac789909f261a000c7a195af08ae11cc748806d00de3dc404e87cd00b902760018f4300563c4c3f7952e80df0404ad2922f2bc101b60158067261a426484f95af08d642447d8855f01cd019e0018f4300563c4c09f85250b0e45047d88067247501760f8805c80cb11ac03284f080c342640018f43020e428424495932bc100ae03080031e863ec40368f710056161c033955e80573ec4037806d1ee2427c0018f432132050402481af1d2200d406e808b26ae4a9c0159197278e1fb43f88531246e1f0c2859533048e115c14682df0aca40948a1963d0de21cc4851917711a501be03785250b32427a037cfb12142027c0018f431f62019caaf8f7100db066484f403b80ce3ec2001c09d1f6201b485080030b1a162c06c909080074d5c001909929720274001909900da036c84885c72116102c026809d1f62019c0ac806f0a5657242179089214600ec1de80af094605340a3905b1e260d3c085895d200256ec2af81af2bb6181474885fb19e2116c5ec40af84b6093c05740db800603662909098815f02bc82d406781ca019c848400380de02747d8806d0a2e053c9ab85c90b8a0fec03384ed09d6136c06d813903ce100c02788052116091c206800280df036404e848100da428403781cd1d9a122424590912116107c20180db0b5a427a06dc5c507f604e406881dc80df036404e80db090201b485080eb01da16b498681b50abe4bdc037908b09163b32076c09d037103ae04e80d900da428484885c9090652e484540d981b6120404e806d214203640da81b901d64244241848921163b3497b80e9261a4cbc81340eb9daa4f34215930c81b31204036817b0f264ba2033ce1d01c6037406c90251d223b34033806e81cf039420b820081b7036c0a9848122d6039c04e806d21421e4c9ab85c92e5a17141fd915309da13ac0ee906b1aa209a496540e7a2d6054c04e806d214252e48458483091642447668d0106e64bba06dc09d1f6201b4850809f8b1a162c848909f06be426204ec1c11ee2027484c806d2142071c19f8ecd00c23c4c01b814b213e07b404f9091018703e498682bb084a11ac7ce84f12b5e12da04fc589082e036c244939903521f643ef8e910f8222341b08247099a0a3417086cb2f96409204ec1ed00da07040e3809d00c23c4a04ec09d1ee2040c08f8ecd01221e4c8508e9103d606f404f924725d205bc816845d0ffa1f2cacd87db1dde567204fd32f067902760d4909e80db07247d8806d013a161c04f9099254e427c01592ef039e3dc484181d302ae053c76683af204a030c0629089214600ecaa787d9063a02be1a79000813f503404ec09f211652e404e409f813e416c04e81cf1ee202bc7898fb1028e056403694b103ce4a1c3ff88030faa3bfcabe90a3212210bc13485f3009e0ec476680ed2049027e04e81cf1ee202bc7898fb1028e00dc03681e70ffe20143ea957d2b8e424485185f3013e4eec12c8ecd20020b1c81240afa10625441a7916b1276400418b83352112571c7f290a30bc60e8204ecfb100da42640a781cf1ee2079c3ff87d503a62b9c766402fa0b6094c0178fe480db03640e98ecc8057104c20d840d0056162c84490a321164284235881109320b6437895f909dd01960378e91093a422c024810702661fc4036905b09021274845810702661fc44368a0d2112420c04e86f12146103c1f783bb00c902761d5817280db16a403690a302e60964879408987f61712037c08901a64eac34d8633211601bc0b98097056a3f9412880e91a463f5c27780af211102269d5827b00de05cc0748e1d0572125c0449089013a428ca6482590c663f5c277908b015f42642c381ed1f62038c0a78bb8813b01bc0b9842d04d20e2c8188fb10762416c0b1815b261902262128d23299218942f8958680df4eac146809701d238747fc82a305623f9424b8eab05e20b1c8518d230c664004844908b03ea55d49e7942a80cf11a423882ca805f416c70e824d04ae096c8009025005e428a032c42507c101860d2909e80bf064c7b8405d83863b32028c4e70de21914a62402b881a104c84583c12111007613485f1284e4f72002c0050b0e00ac703806f1a7e019468f81012bc21fac3ff87f500ba07b46bb8e0b03ce0184075400580de34fc0328d1f020200ac70395e10fda00746fd80050ba2014424080871bfe019ca148cd880a3174c2ea806f1a7e019468f810100a201243d6801d1bf600142128ed519b202247058cff08d64faa015c05f00ca347c0a48d770056336406e806f1a7e01742c3923a80bf0194002814900be02bc67f802b003a37ec898925080bf02746ff806f1a7e019468f85d30ba2120402f83f6815f174c2ea806f1a7e019468f810100a201240158cd9011203da04ec02b19b200746fd83c12b36019e0378d3f00ca347c0808051000a0124240849d19fe035c04480fe8057019468f806f1a7e00ac02fc8730fea54ba015c01d1bf60014a148dff0bda00ac0338e15081e017a033c005003a37ec284828d01ea019468f806f1a7e02746cc806710261f9c4d8831f1bbe058c24f406780ca347c2ea85cf042a4e046d78a451bbd0196032815d02510196002801d1bf601bc69f8e071c1650946ff840d00be06944398d770fea465c033402fa7ba00bc3344051803a37ec00280371a3e00e46cc803519b2) (ReplayFast.packedGroup 6 0x1ee483284b903e234bc13a870b065a029c21990ed1365063e1d496cb16b505c622c8b7682bf2b5c08cc68705ca1ab439a879d0d825f5c8f7818f02320b94356873502be0d942a94119823205c20c7c2e50d5a1e7436097d7025e05c4315967d007a1c5457788c915ea598c1b78b0a82e32bdc00f890c825f1a1c17286ad0e6a04661b592cf03e257b206cc7350d5a18ac9929441116a49842b388eb2725027e343861481272b3c9958ad0802300442ce8172802300442d981728023097413281ed002206640cf819d039a406c7c390211d8639ec04f8f00802309940f682570abe1b2c2c38119002256bc06c814f01263d947b0914b04e6105c402817110de39bc26740938aaa09940f6813b00224db408c858704ae1b2c2af95af01b204e40498dd32066063c338812f0a1a3c120c7c3531f65024e2aa826503da04ec008936d0232161c12b86cb0abe56bc06c814f027203b42b080e5082e079c4008805246e21bc266848102e2076c129809306ae1cfca05866f23b5024e240813b26da19c4428809307fa502c1e38613031e0d6c1c381a4812704ec9b6867110a219bc944962b0125094e1a783530ce2544cac892670805076e6e6899719a906961ad830510a20e9c146950b1cfa0eb473c41718272076c9d580e90d360b4c35e81a50df1036681f9157206a3d8c9cb80d9099e116c74181b320390366443888d246e201c4cb81e71d06051c0d78f06802304640f682570d96161c1318011208e40fc81d848308161334446880703ce051c78381b1203900460f6811904c6095c07686cb0b0e053c0f387ff100a1fdc437801120823d9420b84cd099e40bc06c81710752061206cc561030a12048d280d8802307b408c82630b0e053c0f3880510de095c36580111ec23d7c20b8483099900462c3814f03ce201443787ff0fee200c13281ed04ae03b42aa86cb04a6004420b84cd0902120c8a985e5201240641a781b103663fdc7818e7f006e040ca588ed301160c740c28a7f02d900460f680ed207210340c2902907521fdc43481710ade0fbc006801102d9098e0728cb30366406a08cc1ed01da157c12b86cb0b0e3e547c88f8f1eaa105c1318f8b2b5e3e3424181850232133465981b31f0d0466ad78f8d1f1e3e54444888510b21fdc08c800d002205b41d48f8884c73d547c78269035e098c73842698a1a3bd2132c1ed0b0e07640cf819d19663e1c09b8f3484c7022c00b425d8b5e05ca12bc6c102e5094ebeb8172849b275c3d0424984ea10ec3a8944d0e1648144918664846b10dc27e83970ec6059c48c891710f6224c2308b370a2108b635790648453434482983af200d08861cd8362842f5cd41064215975222bcbb7420d8e6a15ac03384fd1fc60be45f28365068a223cb334201a8be45dc37b41fd8c561ab49928211118a170446141f79582016456a41f18c3a2a1c20240eb84e21d5c0f88aa901d62ada0f8c2710eae09d45af8b6d01d71a8c07541c380b232b20e0cee514ad06f6292838f1ed9010e0218cac834b098c52041a1ac4e32820cac7a70005063e36d86e50a8d052602784931b0904fe09f8148831b4d349ab416186e60dd4027415f8c5648720a5c5ab239505260248037255904a6269897a822f08141a441018d964ac207fcc7f00b232a207dc27b057a19ac5a640f9ae6a43ea07bc699084e10bc97e40f587f6172a078c3e917b903be0218bde81db172c06d85c881d7110c10640e7ae6a25b2070c5ad0b6a0fea06dc79b01ab036c06a886a81b7036c06a859d2eb603842af8567264626745da40e18aaa03542bd8c3a81ab15542af859f0b3216742b380d501c20fec3928969186e2fcc21891ac81c3155406a85611871035606a80db8b3e16742cc872507f5035606a856101b32ffc2718c6081ab157c2b3932312d1030e1d3800280bf02f402f40af8496255a04fc58d14e102763658678810f22d418c406f8eaa51a2036c15b2549019e3a98fa080cb1d6c1164061995e0164642405f8d4e014c6db92fe80bb417c8598745217500ee217818e805f06dc19881ba800700bc01d802f01aa019c0018f4300563c4c09f909f261a064c0d48f711d22038406b90911d9a16d42128064805f019c84c80031e8600ac789810100ba00bc766805f21224a9c84f819303523dc474895e10fda1fc491b87db1aca12ecace405f805e01742c38067213200ac030805f00ba161c25c8067213200ac789930d0a1a109476a909f08d613c426e80f9228615040da405f805e3b340018f4300563c4c240805f00da0b3c845406d805e01742c38067213200ac24c8061a142162c7d880c3213d017e030805c805f019c84c805d00be42842c4909101de162c7d880031e8600ac7898101027e00dc02495e10fe201843e1930d084a00ba030c0670a32426202fc05d00ce018402f402f848e00bc0af804e80c303bc250858700ce00ac84f930d08d64d9a02fc1cb254d0176033909900063d0c0158f1300ba1fbc9f6405d80563c4c0018f43027e200c444805d03ce3ec202ec06721320174845840d00563c4c84f80031e86040402f90910b6a3c2a02fd09f00be019c84c909f00063d0c030859f1e450186033909900ba422c206802b261a000c7a18f13020204fc01b80492142018424181f71d9a1334af080870fe2188c3e190a3284200ba02ec0672132))))) (q (q (q (ReplayFast.packedGroup 6 0x31642e887371d161acc88a8c5f12120a2cb3c865c80fb01f491492430752162c892940680fb1cd4b9a9115120244441a08b6480ef007c9ab40758e6e027a022c01f0e5a4bac52687a68087010c8f78b89170601145c6801f06d6020c01686970f2e1ae4549820104223f6cb9a92111fd901161b58735005a095c5494043808630c4264861d008a4fd403a8c7902e2320a03ac61d06124fd49d08c78808b010c61884c90c3a1eec108868d1d1e403c310922905ba5b6c03a93f518ed010e0168abc803f28a40229757003e46442b0802d0086076c0f685cb0b8e2d442bc807d16b207ec11540458ac200b402181db034a007c0f685cb008a596c7de896922e23f7c03b97ad1c4101de3ab869704a659ec35e809a80ab0b1c0ea4045803e4af438c87170d46010c2b081ed0b9600b40d281db0eae01f47de822f22e2388417b89f52cba5e2c30c81ad0c960564101819b023a075402982ca808747bc01681db01260694021805918a1010e02184db09ca12e404981a500aa01dc0228b5b267e2da2022c1a500861394022407796be2e5c11b8b6c80ab010c26d84e50972076c04981a5075201545918077010e2aa45d8868d0d6a0922043c27d046e2ada03bcbdd158205ac60d405583b6010c26d84e5034a015456092cf03be03c202ac1a5008b2a042b0801f258a25a2021c1db003e06940498561008a1c4402184d10a6201dc07f8c5b0e6a015457d8b9504ba046203bc09309fa076c00f81a50ac20114388804309a212e43af90e700ee023404a8735010e2b045b482e50ade0082043c73509fa1d4c315974911d623a404388a7291e2bc204acb2315362e5cb25809516f102360d290e709a21a8c22b809303b6158425c858707521cac560943316462adc17d843b01d61c3ca2c82dd04e2067203bd0e70a621d4c02c81f700ee30741728275012a10ec35786d51946587202ac3a9259e38cc5898b41151210ec3468275277d010e54080550086435a02ac4b901de03c402a90e701b209942dd8b5f15de07f4546405598b62d749678b06808714c41ec804301fe316c0468b4080872b04172817323da4654ad4963d20e21b24880825f0c2e01540f8836b08b2010a022c56103b6007c2c38779008a45ac0cb81a3035a3f2474f8f511ac23dea06cc0ef01e2099406c408da59e2e52022c01f0ac21de41ce81a5012614c40ed85612252007c3ba86a5257a1d7c022805901fe07dc021808d05ca0dac0b991ed20e101160d2809303b6007c95e856122521dd43528a811e32098c2dd85a10a2e011462d894d05022a9c4dd8b5d022a2c1a022c1a50126076c25c801f257a15843ba86a504c616ec2d08517025e09940228459046109961d480f128662c8cafa8aa8825f007c3ba86a50cfe4af40ed8093034a04bc14080d995de2a3406c8b5e825f2e5c57b812f0461098e0d2801f257a2a042b0956e84a71a5c91a408384a62e2203dc08300f613ca0fdc15d0e39077e57b816b161d024e00f92bb0126077c5c681a518ea007c016978103da2b5459982110f7607ec63f82e50b4907ee04981df171a069463a801f2f022ccc0168ad5099218742b091290d7a320c04a949304fa18845e440938126077e00f8561073a05e43bd40958e3207b49fa926d26ca5804bed80ed1a3604e424f4093803e4aec0ed80930d6a1ab40d2809503f609945978c6f143a28643734095803e15840f6973d18122d9c9678b0c8127007cbc082630752069404a82650e6a46144928923116e211c0ef802d01262cac5978a850c561c52049c7352f922e4c0494265834a007c95d83a9005a2c8c62d8c712bea2b4204ac263034a007c04a81df005a2b445918c71099209f430e978b1799025600f92bb07521cd48c28923108e069400f92cf005a2cac542896b12ce15840f682750d1a2384b9e837f277e2c341808303012a2cb2131c1a503b6077c57a8b83005a2a4c5c4873504bb0dac12bd443287e25220fdc1df03f6094e57a8b83170e3a3c0168a9283f72e240efc01f2575076e00f9780834b007cbc1409f8c4607ea00fc185013e0e7400f419d8e72591c57140eb9582253c4a590e707520de4356819d04e203ac2b787e911921b4c8ff9084833b0ea435688550f0651641db83b311ce10ec252814d0da61b5431684d4813f472400fc79d013e316c0ce86c116fa116400f8968833b027c0c7c02d158d027e3ce86c1013e063c1d4907c831f00b404f91c9031d027e1d1802d033a027c9678a82833b0e74016818f813e2a4208cc02d1531027e8f7809f0f3a2dec08c87570412027c3ce818f18a504ee2bc86c901a658a40ef85bf027616ac996418f875246c4491884711c2059c08c8adb062e027c3ce975902bf05ac5fd4119813e1e74590811923de027c0af81718752213a0afc79d16f504668f7809f0f3a161c5908b7b06d61cd41d49229248629fc68986c324ca038c0a7841b0c3a082c25193f514a5029e1b5877c813f1e7436080a726620e743ce86c1014e4cc434382e50d5a1cd408c94bd22a2249c30e8623013e09d42024119814e1cb434e868705ca0a341d4811902be1c8c5bc415f8e6a188c65888eb116e5f2457941198f3a1b044b880a78d0e1cd408c8305014e18ac01e86fb11d5029e0af81190d0e0b9435687350ea21e743608171031e52f48a88927124624ac41588c9108e) (q (ReplayFast.packedGroup 6 0x1adc45e8a511ab1013600c96cb16150056b9a84fd1fc6138c39a856b00ce28045f28015029a223c48084b901ca024cb6f851122160f3c2088105024a096c8f487e712c61f0a021c0052d96010a002c01f000a006c02183a300ee14945b9804d186e000c1118c3b075241ea03bc00526f2010e00d8b1b0036006461b4005a3de1d9c03b800500862a941d4808c8087001407f8094800b01dc07f876700862e041d1800504ea0c140848693003e13f43a9801b079614941c78c63022e000c0a284a7245a1dbc39b808e822f13f421b85331152224c455882b0d265cd46e78093223e116c08f81170539046639b92f4822b08245bc404389fa1d5c552856b2e6e0ea44568209008503fe00f93570e7a1d9c07f94bf11a22ff462d856903124a0c3578401189903feb40830900322c841d1801b0446000a078c4c50036373c111861081df15ac67e40eb80b22d1206cc0592685028604591b6811f5da4bb0882920f6149413a837b037a06640c98349011e5bda04fc4c30922123410a849a81374074047c3af1f55021e8688229075a0ec480a404d8036007cb9a8c36804b15a461b401b813600940478077010e214c00f84ef0cba4ddc016855b00364fbc4b8866d24fe55ac4bb804d1581006e4298087004a007c32e802d0036027c8588b64813f006c046801f0cba021c03b856d004a214c04793770ea20ea4330820f0fd1009600d8025011e2dea012c09f011e009204fc08f010e214c04f815f12d1027e04383a9011e01dc42984572eb22fec5c9856d1821026e00f808f010e1dfc3d386a30aae111c0bd93da811f021c3bf801f139a023c429809b00322ff204dc8531615023e04d8087075201dc2b688c11246211c04f88f5011e25a204fcb231726063a04dc01b010e1dfc00f89cd0119023e0bd828a811b2bcc00c8b7c810f007c9ab817b011e0a2c0bd855b011e1a8c22393db010e0232047c08710a630042ad801b005a021c429801f15962e0432e82750d261d5425d8435011e1a5c9f7809598c60064593408f89de317c72286af2c3a08b2046c01f0f4d020e13a87550d5e130c17290650d0e23a44798847104e1c2c3dc88e106fe58d421a8439087a0edc18183010f92142a03ec3a9071d013603e804d0d960934001407d809a1dfc365801f032901d62629356809b023402682e50d0e1ab403a8d2f0e2a55b422c885528b200d430e88e707660edc04793f520ca1294072814d015a10643e692371fde4fe418e8801147209cc305407581060a3403a807c811b01d4146807d0752020e03a839d15ee00645cb40758746023403a8083297a32aa046c07507520e545cc408392561ee44918847124e2324415807507460e54523832d173101d63af828d00ea01f6b1183a680eb0e543b48b76809b013413a86ad00ea2e640f8948c80eb09c4b15404d84ea0e745bb404392524b0a00cd1ef009a010c5bd802d00862a440218e8f16ee00b400c804305ca0dac343807516f21afc18b873b2f2e1874a5f807d003e2d94172836b0d0e09045d4407d8086007c5ba404d86120062021c01f003201f41b580430e760c5c146804d241652fc2928083014202346a1961a8107007c00c852500fa0dac021873b062e0a34026920b05ca020c16291ed011b415c3b990688107007cb9a404d8e762342021c043003e14941b5807d00320bec02682dd01060c849a482050526025439b8309014244544818847289a023434e872d2c62555c82b8e891f3d02561848c9d0d3a1cb48c0964f23521b1c168963108524b6488181d32445020e02180191082242c04187330e6e2344629408386d6007c97a404d80860dac00c807d2ba60234396804d040a020a046c73d11a2312a041c04300fa006400f946f201e2104349890b0cba158c89580a12462314a026c0192302593c30e8429079e01342c0906102f6156cb2b854a809b01dc03e804306d60064a5f82fb0106174439b806f2f922424481890b11aa20e43dc832306420ee401b820b040e051c0f2804d061213f4603404d8e6e1acc3038609009a0fb496a4083803e0c2463b8151183d010e1b5807d00ee0064a5f827505f60b943438e8f251601d410296850b02010c396808280870c5c0218a7d182d020e365801f0a4a1a748c0963104de09b49fd900d260e402a03ec01f26ae0064a5f802d00fa020c55e80878b0205ec2ad91fc810729f4556407d80320c24012c02d1589006600c92cf00320dac016807d003e00948f78a931fc62a52012c0190e6a47bc12e801f00fa00648f7941d06d600943be94470d621ad45bc83c327ea2da431d8b6a804b007c03e801923de50741b587350c3a4fd45bc802523e5006600c836b005a0c5c00f808326ae5cd497a874d0e661cdc30e9181257e0814a5783cf23de007cb9a807d010e2e345bc8d8b2afe2dc2043c07d003e51bc41f96db112e024a041c083120620e404683cf1122007c0438093ae6a5ea2046c01906d6593c1028320810f0c5c48180190e5a1a74016807d23de2e343aa872318fa174439b977f11ed020e1b5801f0e0e4bd4481889105f61c3400c872d005a0c5c00f97350a1e0f3c4bc8b8102f2379a00cc07d062e010c00f801918a101f600d8077003e00b4429807d170201dc00f802d10a601f45658077003e00b4429807d071e09d400f87550ab605ec4298c012426) (ReplayFast.packedGroup 6 0x3cf4004800b00323f7402a832b1e1a050c0bf89b080ab0d2402a80ad20f2104420b9075127641ea02ac34902b6101c0848149210208c420784150b7a41dca5d907480170c5c19a8f0d13621f843f58e571e1900260a0804900063a346fc80e302120c5c005833506520024786825905be092c4d890811ffe1f9c1a887cf046213a405886ed08ae44d41e2957880173a3400c8fdd04a2002a023cfa30006038c18b8087027e015415b80191fba023402380fd20f6053c148810c81fb08c411f8524811b101c0469079015a0582046c417081641eca5c907680ab021c7d18003027e099c19a80550012101c046839b015a37c407e4009866a3c340a38e8d01c60024146800a827f092c086408d84ce101c1cd808d015b08c427686ed2ab6420420d907a811b41e420c84112102007483a40098012000a02ac04b0219011e7d1800301c60c5c043805500320cd4786813f1e7a00240238df11d9100260718317066a3c3409f8f3d028e3a3401a81091a8e35bc3e088190fce1f340928009001e02b422b808d20f6049c00e95af210241dca15810d869e3ffa046c45702ae37e453b91350aea196202ac0031d1a038c086800b03c6053c046907b0b5e41f2005c035062e01543df8ed7001620547868213066a3f72153c68f04690a962b79268853f443c11f428385060a1c003429d8ad65c1c3978923258508fe11f8185053d08fe56381f9053a0a920fcc17b0aaa15dc2a586730cf651d428181f9205a07b42a9823f2c22476c16d95db23f10a9639a86e1155e1ad48a7962315250a8eb4e8aca853f5a745658ac72c461d944889111122e22dc39a801f060a2a441d491b12c2e2b0a14ec73522361b84556429984624d5214bcb89174615bc5b6428f81d627ec74f41fda51a4b8c487402d840a0a5a00ac1fd2c462df400a8c63005a0a243b48c5a85130a240fe802d002a318cb118b7d24e61ac4147428983fa00b400a8c632c462df462683a917b637f41448bfc805b2b1c0fe802d0532316c9fb8919119209ec00a8c632c462df40fe86830d5a0ea48d991ff18a90a66b118b7d002a318c0fe8b2305323134344827b05e20ea48d985a285330054631962316fa0ea4b118b7d002a318c0fe82fb0a2a1ce4147d6fd18a900b6563839f000608c434d839f03fa09eca2482f1060e313415c8969040a1db200ac28f2fae00540168c36802b0a3c0fe97d7188652fc5fe8531002a2672147c28f058230da147c1fd13ce2ff4bad8c430eca5d94488428987863152140d6e5037905e6390817926e109fe464882b05ca198c32d843b088258d483296ef233509f639a8917124a4c0a121c237000505f62178163009d00be0bd802e800f1d6c0be8006814b0a1c0524005800a090a030c00500c109de002971a84e700149d2409d800a0272135c005259909a6002918e84cb00141c64263800a150212fc0052211097600297aa84b70014bd24257800a4a3a129c0051df5093600292948493001490d4241800a278211bc0050f4508c6002824c845f00143d2422b800a296a114c0051449088e0028a20842f00145044215800a2812108c00516dd081e0028bfe8407001458b4201800a30a20fec00518c107ee0028ba083ef001463441f1800a2dfa0efc00515f9076e002899e83ab00144cd41c3800a32020e0c005171506f60028c38834b001459d419d800a32420c9c0051935063e0028b8e831300146224171800a33020afc00518ad05460028c64829b00145d24145800a32e2097c00518b904760028c2c822f0014576410d800a254a082c005181503fe00283a681ef00145a940f1800a2c92077c005166103ae002856481b300145d940c3800a2b4a04ac0051591023e0028ab8811b001456e4077800a2b92034c00518e5019e0028c4e80ab037c926405380d20a241da91bd08a2114c18a8032809b00149c44045800a3c7c632403b89b212ca016c0050b022ce2012c1471289007e00280c280371a6427284750d7a5e2417982f52926139434c81ed01da03dc01d861902720d6411f805502ea014a00ccfdd202a0a4c7464015804a2ff2002c015000a00b400d801f157a2afc0228ac500322a0cb65896901e22b1a00cc005005a0062022c005005a00543cb87311506006600c8ac6802b00b400f8005157e006c55e8015158e006454183a3042d010e1b49696802b00140168aca800b010c00f9357000a158c00a80451c7a316c34382e5297e17745fe4045800a5b2c00a8b230086007c0228c630bfe4d5c27e856b01de05c48f982ff05fa249c492892311aa341c45381c10219011602180052d960054591801f26ae158c02281c3123e588c5be4045964600b44c3804d00ce1cfc0224067996e2de417d8066809b00b4399804518a9005600296cb0ac6010c00f93570d4600b400c8015009a1ccc39b807701d601145a54077a97e001400f93570086158cb6580192e6a01dc5908a7d161501de00f97c2809b006400f804d1206229c44896e501260f3c03b96cb297e00645854077ad96158c00f80eb16324bac82587a6809b5b2c03b804d2d92025203bd10b0c3a007cb9a80192d9613f453e96e5233e22a425c80d91aea2c82026c01f2d96158c3518457009a110c03b888f1172024cb5c925680ef007cb9a801909fa470c29986630cb652fc075897f13060364396933125d6))) (q (ReplayFast.packedGroup 6 0xca07ec6bd006503ee35d803281e71ae401940df8d3200ca06cc69500650356365864681630bc401940af8de600ca056c4e5006502ae26f8032811b1364019408789a600ca03dc4db006501b637c803280c71bd4019405b8dfa00ca02bc51b0419015635d8904807711e401d404dad3a0132018c15b0061014e137817c80971ddc0de40358d6a14a2019c033025e00d4025829900a631fc3b28911222244f4424933c80a704bc01a829900661cbc62f404b806a012c0198c5f025e00d43b2891122220ea4b9f91b118a60f0c5fd404b8b0e0132019c03302ce4e145bd4033809600d42c3804d045e000c5bd80350b0e0134117955503060c4c990818b1ee6003467480850afe00d42c381ab26b606cc7ac84ef030e0eb401480331ed20f34970404b825e00d42c3804b170e1d944889111005631fc6208c7f050a47cc6299385061a319a025c12f2d8613f401a8b7b0eba1d9448891c30a6a2e9cb2085670ad610cc8dd8bed184e45fc8e588f90c8a4c6a01ad357006a012c0298555132a05ec11c812f16f60ea48d9921318a5014e097805500a6015c5678c0717b6588c5c3405780ae04ba029c12f00aa014c02bd1a317f5014e907828d04ee014a02ad66303da04bc61a89692e465b0a025d357006a07b4025857900aa157c26882770b8d0156097868f0ca219549998765241e24445ae83a90f05012e097868f26ae00d4025855f0aaa0152025c12f0d1e4d5c02594a112d1012e097868f26ae00d402a8277009501560978bcb1ad62eba025c12f0d224d5c01a804b216d014e0018acf170e0e7c59792cf18b5012e09783a9009635ac5678219170d012e55a920f16d500d6097969d00aa012c02986530d1e2fb4a508c3b006a1d942b391d28097157c2aa804a80a75a7402a818503da015c0298c7e80af5a7402a8c27025e14c49d18567006901560c2812f03da26542bc8c3b0112145c02a85c7097213441538bec80ab07b4001819f2c5100d6b4e8185006a43fa029c57702f652842e285c7085601ec113404b825e31fc5f680352645012607981b6808f1a9c86290d908f900d699b8c5e805705e4118920a802f1cd41444013831e0ea40c94011898a130c06c400f8d7613644828e00801b062c02940098012021c00981630136056c1ba813d00fe003c0088f871e5a3bdc0018231001a0a3493b8f27295e476a006c0491ce6037ca97850d0fda1fc47d29237015602c400684572b5e3e9c2068d6f00ae096412885ff1f5e563c7bf40138022021c0098017036a00c493b4017801e00440da8e731f0e3cb47ab80df0056041c9da82310f9a1f4436587ef106a04cc03182ea8027003c00880871ce63e1c796801705263dfc133801306ed005e0088f87000608c43658e7301be021c00b95132a2a0ddc525824704ce3e0c7bf894310660baa00bc011001e3cb418b85f71dee06647d64013862e0cd42fb8ef6801f004c0da80111ce6005c00880131dee021c7c380031ce6037c6bd815705260b7c7bf826706ee0c5c084834f0cb23e0c0e68eb7241a2a8405784570fc2003c0df81250a863c3c2d780ea802700447c3800304621b2c0438e7302ae004c00b82931efe00c613392a0802f27ec0e68eb68027042c7398f570116037c0098f7f04a220c2009c1b502ae507a008c087002e00241d7801102ae5644811834f1fea093c0258e7b01ba00d4009837704ce4a6c0fa8031008e594c04d849503a64082023c009075e39ec0088087002e0d3c0ab959120463fd4127837704ce4a6c0fa8df100630ebc7fa80dd176e3b0a00bc01100120ebc73d80dd010e3cd40a0801703ce1ffc3f580470062408a023d59102b654bc7804031828200241d78e7b01ba004400b81e7100a200c01a8003010e00c404d940f2ac2093c7e68ff501f652ba018c14103ce200c02491710462091c06884a327f2105480c8921202d005e1d780870b0e005c908901c802f161c00183af0a2e163c51e901b203e00c47ad80472046106c00b40478dda08c2018c3af03323c04286901708d6098a00bc1410092037401a83af002e1f3cab087c300b63f34127828d295e3fd200bc7f1232d004600483af002e004480f4019829e079c2e68804802f4d5c0048003046208dc08483af1b8e39ec04381e3281a026c51e858f0f16406c80f86ed2046106c00b815b066a0cac0cc929b09d23d6c12a853d01d6115c2a8810f04c2012c7fa401780120ebc18b81b51e02073c2fb8f3480133e8c0438009202a000c00b80191afe45c483d82b7008e3a3401a823100da1b2c34d946d03fe534c2ef80550062420202ac14f01c6096420d97350c71006600b8009010e0064908907a808f012c0248fff069e3cf200cc0170006002404395132a2a08dc39e80470032501c9ab4047a95e099c97c8220802f3e8c80a80031d1a0024043801700aa16cc36085af20f241ec20b814f008e08fc00c82df295e4ae47ff81f3009608ca023c06d0cea1a6c018d3cb024d005e0048087011a011cb4e85871d1a000c2d986c10b5e035483c86cb0abe41eca89803120ea049c00b819901163daa018d07f20f2595c1f095af006241dc9c192b909060064047408d8006021c15b80550abe16cc36085af0cea41ec9d6806d024d01560438009008f2d240dd400980124052005c26b26ad002618b8fa3010e038c7468003008e) (q (ReplayFast.packedGroup 6 0x25a49ab81ed1a290136003823f009a30ec9fb89112386246446480250d0609cc985968b02ce0adc01593570d064e8c2b384fd03da022428b915d023e050c4b484bd23aa08d407088fa809b001c0128d6b007b588c5b993f71232232435786830752222c422827123fe1832015c2a315bd0096003823f004a30ec9fb8911222200f4015804d07520f0cb11941d2585013634191b3022500f6003802517e500ae003823f004a30ec356868300564fdc48c88c92c462d9c1d48845236609c48ff8c0480570094003823f18761ab42bc81ed0092579c33d802b23950096012803d009a08fc341966312d21dac48884370e9e01241e18271278a3162026c23f180200f60129623007a09ec024804d0ace1d84356868301090136012803d04f60124b1181ed0142076409c80cb00e20132050c025007a09ec02496230d5a1a0c0b393f3010b23a449191ff009b2d946628bf8809307b42bc823b2c5100f6b118025007a059c0ba86ad03da01242bc95e7029600ae11682d1005501262c386830ec65b0c1cb8919070209fc547403dac4600940f69629155a1da45b2402b89721c02012d6230d064d5c3b58919119208fc2b9802b003e09ec01286ad23fe0a72012c23f004a2e02015d357004a08fc0ca839f17021a0c3b5891911920a749fa861d007a0f0c5474025847e06542b9800706f200ac02482b7003e01340698075010a06cc0cd81a7035a3bb47bd8fc9004a3ca2042c28f01d63bb2026c049009a00aa03ac0bd20221912026c72f047e15cc1bc801f032a034c1e1973b05ba0abc156804d0d563162026c6830ed62464464974b0e0225a425c8acd12f5012611f8195073e4d5c3978acb0d0608fc2b9802b26ae1dac48c882b0e5e0b9413a8173053608fc2b98195073e034c0039207071e43ec77480eb08ae577a015c23f032a00ac1cf8049182a1da45584049847e0122015c23f0ae60de400f827b005601263978c0080574fdc48c88c90d06305435683a923fe46cc607402383c2163c8ba4007809a008c0fc817b0ae606541cf802b17ea001c25c804902e601d40d39328809305ec042839f03f201240d180a11b664cbc0c640a183f2556c0c64049843e07ac02440858e421ca41f1854c80eb12e436782e5153e11dc34f83cf2381001e015817b17ea07e42b98023032a0e7c042935b205a1ca400381cb03d6068c0d381ff043e0192003d35b0a021c7c0bd8bf5073e07e403a802f065e02d4b08800680eb38841289200805707e42b98023032a0c5c0bd85310ab206ac0d981b1005601d4af882cc80eb3dd47df8e9901423c82015c55912d207e403a402383f200ac023896900ea07e402681950ae600ac023828d02f614c401182e9010a06ac0d981b102023dd49ff8e98820307e4023810105990a867be8f78820305ecaf8408583f205ec5fa82d6804705cc15082af0e02011c0fc875b0d52151c2268022805700ac0a4801e805707e40bd8531005615cc0ca82b719d215fc042800d26b606ac0d981b112d21d941668a9f12323a647df8f211eea21ec4648a2327f9011e98f8bd5084a02f422385590eb605ec0fc935b13021c5c38f8d95008e04040eb82a6855303fc83d423babce445c0ba814b045b08ec09c84d6816f1e24765892280230544b4e818912d25a7404e801105b65a142c082d90ace02dc15489690d0a5dbc30e91d505ba1b1c2c0809d059a0044116809504f60b2407582bf075e3e4a154c68511d2239c43b888109c224d41f5910502be06f49b782a885b7027410342d9886a10dc08242d7859a43c2169c2cd002242aa168c2dd07a10b3e06d80ea8597037c23d42c983960b5a131c8ed170100460088262858f08dc03142c5802e5aa20fcc57703da07e40bd81d884b3052412c852a83f31554162814903f10b162e385210b890b0e0df84a902fd0b06b9a8592857f03ac16690a88287157c05e81b6827f050c09f804e857b4d5c9728913255d0aee079912e857306dc734967a831b03b40c640cb84f644149fa861301963f0423f42b7851a0ad6b11801e856711649068d2e85630dac41d88b706421c1c88a42a993f65bc2153c55d036d01ae17d83a900d508fe0a4935480571b2c01540478d96011a019c23f0065003e007803283f307e4019429f853e00ca00bc0170065006e00d80328533119401940898d960222094c129006503d636580f4832b1b2c0ca421f8d96087a070c6cb01c109ce365827285274d0401942918dc200ca000c001006500ee01d8032804f009c019405580aa00ca145c72500650136365804c85134f0c019428587f200ca13cd451006509de6f5803284df166c0194267a42a00ca132c5510065098e365826484c35b04019425d8a8a00ca12cd23d006509463658e7481a30344019424f8bea00ca125c64f006508e6b95803284674dfc0194231a99200ca117d1df0065026604c8032844309740194219a59200ca109d78b00650836bc9803283ff1b2c4f841f5acba00ca0f9d7270065079e145803283bb09e401941cdadfa00ca0dfc6250065062e0ee80328303060401941878bb600ca0c1d1f5006505fe90b803282fb18ec01941798c8600ca0a4c6cb0461050e3208032827f18fc019413d85ea00ca099c6ef006504be3768032824f1bac01941258dd200ca087c6e500650436371803282171b7401941078db6) (ReplayFast.packedGroup 6 0x51c11b80670a624f0414a828d00d30c5c15a4067859e115c90640619e9e00d6011856726ae161429893c104d60e3c97280170069017e0d98f508017008c00580578356090a024c0230b09002e0118585038a159c0054047804601f4463400b804614940f08237000a079c87d82bd0015010e3ad80d9043a151a020c38b044d00060bd857f000100fe4908332807b1a3ca454023802a008c454821b007a001415d8281297e081a011c21b116e008c002969d007a52fc4499735007e0a3415d81bd040e085410b80f109fa039c6c588a5233e0dac158812303ca10443a682550269008e01f839f043622dc002969d007a52fcb9a82bb008214940de820701ce008c8cf4041ad3a5cd41b2874d0232187401e8042807f086c01e80052d3a0aeca5f826b037a005410380e72dca22948cf88a912d222dc020803f06ca1d3408c861d00874fd40af4041a97e00f400280f3040e086c15d81bd04d6467c26091030ace005421d911f2dca22a4b4e80e703c607940f09623042e085404a852501fe0aa4078802301360ac4090972104164b0479f403f8bb2042425c800501be5a74292873d04360aec3ac91610046153c30d8505066500f6b4e9357297e588c00a803d000a0aec5f9803d007e13f4002969d2e6a0c5c0798765122e244448d91031126470c3db85670126144429a91cd05821644a6681e50822352c3f3403f802a00f4b4e8765122e22dc58592e506d61d3408c9362807b005401e969d2e6a5b24002923312d2037c15d87651222470cb7988b7112604242ec84fb228a00fc619873703fa34a4618403f8eb2082201ed6c9133a5b2401e80052d3a0aecb9a8b1b24660bec4b496f306d60ac406f8893107622dc3a693c9040a1874a6883cf0bf230c201ec00505761d94b798911116e470c01e8705228a2dca01ec8c7222a2bca015c91312d10086002827880271494008c0050521001e1cf8a06800b0084015823f000e00140c9801326f20e7c00896990d4e02f4b46855f02ea028c02f80ba802708fc002802b000e064c0fc8c3b09fa008407b80610d42483c0a68011017a4ea42af81710026051412291050e7e1c4c64b40138ba2188c39b806e800b00849078013000e03c400280210056001c0f8818903f206f40f683a90d5a00f49d48969007e46141e18256807f1a141cf8927124a248c43d88c91126229c01f966d0c3a059c99a916d00cd00f6103843b0ade13f464a8727124625a4453853b2c29004e0158007002607e40c440138042483c003801303824b3c0e140138042483c18b86ad000a00ac00384fd002606240f6824901060ea417d8727008233f4978896906ca057c0b3855f04be0914b2840138056001c0c48021241e001c9d489690d0a10dc0f8945904e20122002c021241e09ec01e82dd005608fc0038de32c8e00142b98193031e004c0ce81a51c4a0b4c39c91b105f6011c4928a1f03ed0016010920f000e0014021804d875207c2021c00507560ebc11f81f9049a07b4010827b05ba591c907803d000e09cc0a6801101ee051461d8d8d08ce0bec27e8042800b08fc0fc824d03da008413d82dd2c8e483c01e8007000a09cc0a6801101ee051461d8e250956119c17d84fd06ca010e1029279106e202c39b8170800b001c010827b05ba591c12b81f9047e378c002920f007a06f40f8824901e213f405b403d847e00841cf819500420b740039379073e00f4b568010807b07e401082dd073e4de4003827b00925ab40de81f1049225a41d48726804305240158007007a010c9ab81ed011201342b38057012a12e4172868702e6008406293f504ad015e003823f02a101360f680f48087001c06a817305ca025201ec03d01060de41d4801f1c4e001c10483a90d5a095c8c28927124624ac41588d51192211c3dc80431dca0cb404a404392561ee44918847124e2324415822b065a01da01ec007047e045c01e814d26f20ada01ec23f000e045c28b8379003e0c140b8926d1d160512015c007047e161c2b9808306f200f4015801f022e14940b897351d16396c10481448057001c0418379007a004411f80471876010c015811c808729f40b8403d8106161c00383a9013a028412996951246229c4238071009a5b9401e86550d0a1a046ec896900d2075c077403d81060ea42c3809d000e028412996951246229c11f8573124e01c402696e5108e249441d88c911061ab43aa8ba905ba00f4b568084807b2ea41748223073e00f407782fb0086027c9b9404d8b0e094c1d4810500ea0134101839f00ae0802038c3a90b0e094cb4a892b0f72248c42388a7124e2324415808f05ca1a1c19680710481023e04796e50185028604183a9047e161c2b980070142034c76882b301290286015809d01060ea40038969154a06f204ec0830752001c0bd809d0afe2fd4be0898108ba1c5c4b48459012a02cc33396a512d24f642fe8067145e005204ec083075208fc2c38573000e42dc2ac82d2810b130c2c38969059a39341074083800e588c0f8407589fa15ac1b340718bba088c11480830185013632d866305f60ea4875837e807b198c21d8dd901dd00ae14680d3013a598c2b98074804b09240a84007804a00ac34191a300560094003803c805701349fb891911920094357823f000e1a0c61d827326164e8c0018567073e00ac8c697c50972)))) (q (q (ReplayFast.packedGroup 6 0x588c069802e807f001402193790016034c14983c3007e25a4018808f012900fe00280fb01be060c1178087025200fc095826d140e2902021c00b000a0004b11801f000a5f04280871f0e5215fc0bd8bf5089a000407d875b01a609dc1418a97030e010c1a182d50cce456c04280a480a700e4025910f1222444402982a5002300445854053800a588c01c804b15ea2f6c1488b0c8073588c0294037806e00e419340538096014c0ef81fb038201b44b4800500621cd4048406d800a0dac018873503b607540e080df015a03f414882110d6a15bc21d92690efa249c492892b0c3a220c45b87b900da101488a82dd0c520ee451d822481230a4410880898d6a15bc0644053809603c401892cf0029006600280e50031012e0258053037901369bc804d0061020e041803080a7001402580312c4600440298017098e020a029c04b040e4b5c018404b800a026c9bc804b0126443c48c926101120a440294089800a0a44048404b800a026c044830503ba001404c8a071046062c14c861d0095026e030800503da022404d803301321d944b48919122e244421b887b1126470c88696c302ce45b418281dd052648aa04dd6230136443c04f891081370a3400a809b000a0ea4146829f122244f447081670275027e002801722225f741488b648113018400a800501120e7c1ca8291013b0014019910f122244441528b650137001439a8033221e244488882a5122e22dc93a83052c2e2fe2044c011073e024c1ca8091221e24649308053806a014c5b980050e6a1a4444581cd0111014e01a8b730e6a1a444458bdb0112300c9fa961300a5025e01a926926d20ea45b34093800a00ca048c03517122b445ed8c08811f06f40f8830b02bd02361f391ac810b06cc08d408387520842029c061000a187427f89690d12177c097805d0abe020c02982cb08ee1114ae14053800a01742af8305026604bc05c880f010a0dd4029813f0b8618342b3949504de022635a86b1180902166a881ad1941020e002861d09fe25a402e855f060a04cc0978107021e4a3419c8911079e470c23b84750172203c219910d0ace170c029823d04b101d600280d901f602340bc807480fb0014109407783da086201fc443007e25ea012c0050131008e011802480eb008c163407180460a5a02cc02300b101be011838e80cf008c8a9406580460882030c02304b5017e011898280bb008c11b405780462e02028c02318b101260118b26808b008c6114035804630ea018c02302a100ae0118b9a801b008c628400b8a4a008c11b800d001600149ab802b21f90036011800d001608dc9ab9247071240b44b48525008a00548d68243122e22dc018856d0e6a4b9498b92f52c4618741b2826307520172018c023205a25a48d6891b0f6e1a3c00a817b1802283c1c784bb177643ec7bc859707aa06c404580dd03c63c9467493fd04d246dc13182df0416403a013c0291ea10036011800d046e005429280f8801b008c006800b046e4d5c01381a9035e3bf42928e011f8a3b542868fb8804f008c11b80571ced0036011800b046e4d5c0f0800d004e00d47508e6d07ba16340ac8ca51d31009e01181e1001608dc9ab935324aa10ac74f94d5004e55ec7a940278046002c8168388801b008c11b800d004e090a014c5f71e51009e0cf819b1d3d003609881e103b2002e0118029004e008c014858502f6002c00685250ace08dc0029357048606cc0158f791e4a3a74032971e8057008c135838f25ca1d948bc82c48017008c29280290016159c11b93571f8a161413592e50ab200aa014c0230b0a008c014800b046e4d5c0bd81b70a4a4d3476a956e8053008c0058029046e3f22017c17f003d00a60118029035a002ca084029804608dc014800b0376487c00285b11a4200bc119962a805f001419885b100623484144801e8053008c0cb8242801b008c11b8029001a073c77981991ea100360118029046e00347798f51004f06c4121400d8046002c11b8049001a009c0db81530b0a487c0dd81b7000a00bc2d88d2104720442013c023001a08dc2929357008e06c478b8d331e4a009c1ef40478046090a006c023046e002c2928fb71f8a3bf400681b126ae46fc023400d804608dc00585251f8a3edc9ab8585001a011a024c023046e002c2928035009206b4794404980461b7a01ac02300bd00a601182370052014402481d31dda00d402fc1b3048500d6011823703a6002c00285251dd23acc081912d006a39aa024c023046e00a4028800b000a3ccc7588f2b0206012402f8e6d0a4a0374030405f9a9e047c04b80e900be079c0dc80bf0a7e06fa032c08b020648dc3f187f92a6653340b6828d062e0de400f4051839e07447584029804608dc01481cf1ea2067c12140298046047c0058243005214942c2802303664d5c11b934d000a01440f3925c80a3008c3ad9357046e4d34060800500ce0144085806480cf008c006875b26ae08dc9a680c1000a019c93f872900de08cc133406f800a39a408681270cee007c551826480cf114c22382b9047100a62928023001608dc060912d000a00a47ac8e771f8a040c01a40298046047c00581b7046e4d5c0338f731ada00a40138f7880cf008c11b80c1001644b49ab806719de3a5474e8edf004f0ebc0b98585000a4d5c29f8027008d019e01181030122) (q (ReplayFast.packedGroup 6 0xb401c807d003a006a00cc00901e2003e00081f900020014005815d02c6056428b8019140e012c1cf8033004e005c00a8a6d0c3a003c07e806301b20682013c019140e002c1828035002a0004002839f02c608f4084815d0a2e0a7c48b88b7004e187400e89070e8e003439b824f00a1009e0028001009605740ac81ef042625a4991800f0ace171c0cf81d8803300240248005001200040058b230a2e1cd400c8969004e00cc0298a6d0c3a01f2013c001000a00644b480ad0abe037c04080bd23ca02c41254019800a0004004800b16461cd428b868f235a244498b91110c3a0064148803680330024000800b0a2e2c8c39a91ad122e22dc3a58911222207bc00c856701b64c549b44019800207bc005815902ba003c001807f0102171c0cf8040801f000400485b90b5a009a005c005000200240f7800b1646003c00c80ed043201ec4b481f90d1e46b4488911100521cd401d8b0d24d2588c017403b801246b44889111054a2c2a014c0090016012200cc00500120004005800f164600644b481f90d1e46b44889111005201ec0978185006f002400280010e6a014c019920f27ea00dc0179268806f00245789221162100be004856f0d6a222c57a4029800a0024000800b1646003c00c81f90052036c0c2805300660014000896903de01fc04082990c3a02341b2804103320592014c001001200140058b23001e00644b491ad122244f488881f903de170c2b3806100a649a499e80332c460a4c578401980120004002800b1646003c0f7855f015a170c2b3802d01be5c4c030873504fa014c45b8033274e111418896170419003e000800f03f200e2007c001001200140058b2300621cd40f780ed043201ec4b481f904060224077400b800207bc096837502c900260028001003e0c5cb118009016203fc0f6800f015e002c22b855f20fa3eb48479059003248fc849400b800a0004004800f024a0c5cb1180b101fe04f407e81ed001602fc0bb971d01b6383a007c005001202c4034400b800225a40c280050002007c0fc80390d1e0c5cb118009016246b448891c3222244f40078917116e20ec48c88d5006607b407f829100162e4c2028ee50e7247cc038836b011a07a41b68e871f3200dc20d814f0152128a007c0050002002405881f9007200cc0f69623062e03fc00593f5052247ac0ad81b502ce4c7402b803b11de2dca004c00103f2002401c802f030900260008005001603f4014800f2c4607b418b823100b603fc5a38008805f0014000800b01fa00a44b4962327ea0a44347802f1ad600ee5b2880917f100be0008005001603f401489690d1e588c9fa81f916e620246194029800a0192010c7371a5a0112005c00103f200a430e800b0062008c10386b5014e0052005c015000200840f6856700160004002836b0c3a0c5c6f4808d00d6240c4b487b50abe02b40f9829f251a04cc06380bd04962dda005c00103da159c18b803500160014000861d02fa014439b816912d206140f9402180021874010801506d600fc0c24021800207b400083170042036c017802b002a51ec668402f8c3a25a43478763122e244445b91c3002a05a46f48705243200d2010c001000a00a430e831703e625a40178eab01da145c010402f803e3f2c0b9929101c656440ab81371ea500b60fc80008057001403b800080530014148800080430054347843e803f161c000400f800a0a1c067826680030174000400b80b20032000c0152c460014017800b01f64d5c007801f0052098430e818312d246b448b88b70042000401a910b0e6e3682014c005001e02c400f400f800a002c01580ab0052011c0d981ab019a00140158079001e0972015c00f02c200ac0278029008e06c40d5852502c900ae014804703620c140d58aa31c41003e0028029005e4d5c023876512361edc48b88b7036206ac1cf8021001601d4142800f00a2159c18293570e6e2d0c0158ac105824bd41b283b1005a0d1a014c047000a0c5c005848126ae0e7c01e8e9f0052068c0c88f291ef6040c0218155038e3bb406b939903d607243ec90b700761f94a01816124fa09749c34043862e17dc7a84029a6ae002c18b839f007a3a7c2408fc900863d440a080291ef64b7c0698eec80533d440cb8028808700140059357005e0c5c1cf803d0eca245c44980210086073c007957b24a9010e0db811f17ea00d403797b8807b12040d381ad03363f247948f7b299a1f843ea87eb232e3d4401e93ab166a3bb201ec005030608bc0438443017206040ac934c8043002c2409357008e010c2b580210346069c0c881ab1e523a7c7bd808b020605bc3fd87fd0fde1f6ca97959d1ea2071c7764021800a00bc9ab800b004208bc4b491ad122e22dc021803d1f92162c03990b91f9100f6002802f26ae002c010822f12d246b448b88b7008615ac2b380470e6a067c0d881b32e6a01cc9c8896f0a4a0a841ee8f2501160dac14a40218086159c39a800b005e187401089692e6a00f2021c735005e010c32890ad0f01010e0179357008607849824043808600bc005806d000a1d8c48b88b70c3a0ffc488911126d244f4af186b1267a0eb48398d910586588c08a801e80db00bcb1195e30d62101401787631222444465a4043805e1d8c48b88b706ca1cd497a403f87fe1df44818651262500be005803f000a) (ReplayFast.packedGroup 3 0x16b40c5845f0ee2464c12380d1079e0f5400680212f620364a56896f01ba128c084805e802300040098969234a5b0c0b393230ace001c00a96230022000c00c839f013a003e0008005001d0066004800103da58a458540118002002402580108027002400280010016012c0c28b231ad6014c58593a90065003e0f6807b05160154295400b80020014003855f005607d42954007801605740b180190f22001c00d8969005a003c0188013003a04140e0816b01850076002802d0016003c00980230032006c4b48031002e013456c40078012003c00380f08037000400c802500020014005816302ba0064650855f001e))) (q (ReplayFast.packedGroup 2 0x140068039001625a40188007002e131c0088ad90ace003c011401180020014b118291010500360008009003e00440c28003002625a499185672d861d9448b88931a1a22dc48c887b09fa001c0f6800f0556019c0d881b3001a03b428b95c90a2236d449994b0801b0004002801f00124c8c21b868f0972) (q (ReplayFast.packedGroup 1 0x1c00696230522001400491ad122244443478035002e000c5918b0d005e025a001c005000200d40258003073e00cc5f9816b16e500360de80078002) (ReplayFast.packedGroup 0 0x207e40008009000e000c4b4800b00962c6a001c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38813 : (runProg 6 (evenMask 217) (s38813,get4 s38813 0) p38813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R (R Z7596 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4610 u43 43) u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R (R Z5724 u43 43) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2621,(R Z6542 u30 30),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z172 68),Z3680,(R (R Z7739 u30 30) u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z5077,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R Z5835 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R (R Z7851 u46 46) u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z5354 u43 43) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),(R Z6062 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2919 57),(R Z7108 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4310,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1470 u30 30),(R (R Z5558 u43 43) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u79 Z2443 79),Z6322,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3232 u64 64),(R Z7410 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7649 u30 30),(R u65 Z25 65)⟩,⟨Z903,Z4641,Z903,Z903⟩,⟨(R u68 Z1853 68),(R Z5744 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z6578 u95 95),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3729,(R (R Z7767 u30 30) u64 64),(R u65 Z214 65)⟩,⟨Z1104,(R (R Z5129 u43 43) u107 107),Z1104,Z1104⟩,⟨Z2012,Z5855,Z2012,Z2012⟩,⟨(R u117 Z2786 117),(R Z6882 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u42 Z450 42),Z3881,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5386 u43 43) u107 107),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u42 Z2258 42),(R Z6130 u30 30),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2938 121),(R Z7162 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4416,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1544,(R Z5584 u124 124),Z1544,Z1544⟩,⟨Z2485,Z6374,Z2485,Z2485⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7443 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,Z7675,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z956 87),(R Z4682 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1891 53),(R (R Z5798 u43 43) u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,(R Z6650 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z281,Z3762,Z7801,Z281⟩,⟨Z1128,(R (R Z5159 u43 43) u107 107),Z1128,Z1128⟩,⟨Z2035,(R Z5872 u124 124),Z2035,Z2035⟩,⟨(R u117 Z2844 117),(R Z6970 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4160,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z5404,Z1335,Z1335⟩,⟨Z2325,Z6202,Z2325,Z2325⟩,⟨Z3060,(R (R Z7253 u30 30) u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z732 79),Z4506,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),(R (R (R Z5677 u43 43) u107 107) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,(R Z6453 u30 30),Z2501,Z2501⟩,⟨Z3353,(R Z7479 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R Z7708 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R (R (R Z5814 u43 43) u107 107) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3806,(R Z7826 u64 64),(R u4 Z347 4)⟩,⟨Z1195,Z5182,Z1195,Z1195⟩,⟨Z2067,Z6002,Z2067,Z2067⟩,⟨Z2893,Z7025,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z590 68),Z4270,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5530,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u78 Z2390 78),Z6262,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z7337,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4547,Z758,Z758⟩,⟨(R Z1760 u106 106),Z5698,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2573,(R Z6494 u30 30),Z2573,Z2573⟩,⟨Z3412,(R Z7526 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3477,Z7636,(R u1 Z12 1)⟩,⟨Z873,(R (R Z4615 u43 43) u107 107),Z873,Z873⟩,⟨(R u4 Z1822 4),(R Z5729 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z6550 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3691,(R (R Z7747 u30 30) u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z5084,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z5839,Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6834,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3862,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5362,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2140 42),Z6082,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2926 57),(R Z7117 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4376,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1495 u95 95),(R Z5563 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2459,Z6338,Z2459,Z2459⟩,⟨Z3237,(R Z7425 u95 95),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,(R Z7654 u95 95),(R u65 Z29 65)⟩,⟨Z913,Z4647,Z913,Z913⟩,⟨(R u68 Z1860 68),(R Z5750 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z6602,Z2675,Z2675⟩⟩,⟨⟨Z244,Z3737,(R (R Z7783 u46 46) u95 95),Z244⟩,⟨Z1114,(R Z5135 u124 124),Z1114,Z1114⟩,⟨Z2018,Z5859,Z2018,Z2018⟩,⟨Z2806,(R Z6900 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z6150,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2944 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4472,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1557 32),Z5656,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2489,Z6394,Z2489,Z2489⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7447 u30 30),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7681 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4689,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R Z5802 u43 43) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z6662,Z2715,Z2715⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3778,Z7806,(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1162 87),(R (R Z5163 u43 43) u107 107),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2052,Z5962,Z2052,Z2052⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z6992 u30 30) u95 95),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4175,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z5409 u124 124),Z1339,Z1339⟩,⟨Z2344,(R Z6218 u46 46),Z2344,Z2344⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7271 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4511,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1700 65),Z5682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z6458 u95 95),Z2505,Z2505⟩,⟨Z3372,(R (R Z7485 u46 46) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7723 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4717,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R Z7833 u46 46),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),Z5189,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2072,Z6018,Z2072,Z2072⟩,⟨Z2900,(R Z7030 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z618,Z4282,Z618,Z618⟩,⟨(R u32 Z1406 32),Z5536,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2403,(R Z6278 u46 46),Z2403,Z2403⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z7352 u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4551,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1764 u106 106),(R Z5702 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2585 u58 58),Z6510,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3418,(R Z7556 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7641,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4620 u43 43) u107 107),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z5735 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z6557 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z186 1),Z3708,(R (R Z7758 u30 30) u64 64),(R u1 Z186 1)⟩,⟨Z1082,(R (R Z5106 u43 43) u107 107),Z1082,Z1082⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨(R u53 Z2762 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5368,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6100 u64 64),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2930 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4390,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1499 u95 95),Z5571,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6348 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R Z3260 u95 95),Z7429,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R (R Z7659 u64 64) u95 95),(R u65 Z33 65)⟩,⟨Z917,Z4656,Z917,Z917⟩,⟨Z1865,(R (R Z5790 u43 43) u107 107),Z1865,Z1865⟩,⟨Z2680,Z6618,Z2680,Z2680⟩⟩,⟨⟨(R Z254 u14 14),Z3750,(R Z7789 u95 95),(R Z254 u14 14)⟩,⟨Z1118,Z5141,Z1118,Z1118⟩,⟨Z2026,Z5864,Z2026,Z2026⟩,⟨(R u53 Z2817 53),(R Z6916 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,⟨Z1326,Z5395,Z1326,Z1326⟩,⟨Z2295,(R Z6166 u64 64),Z2295,Z2295⟩,⟨(R u121 Z2981 121),Z7196,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4490,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1623 32),(R Z5660 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2493,(R Z6410 u30 30),Z2493,Z2493⟩,⟨Z3323,(R (R Z7452 u30 30) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,(R Z7687 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R (R Z5806 u43 43) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z6671 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3784,(R Z7811 u64 64),(R u79 Z322 79)⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z5169 u124 124),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z2058,Z5978,Z2058,Z2058⟩,⟨(R Z2880 u64 64),(R (R Z7008 u64 64) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1376 91),(R Z5416 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2376,Z6234,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7289 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u42 Z1717 42),Z5689,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6470,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R Z7508 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R (R Z7729 u46 46) u64 64),(R u68 Z164 68)⟩,⟨Z1023,(R Z4726 u124 124),Z1023,Z1023⟩,⟨Z1966,(R Z5825 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6781,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3831,(R (R Z7839 u46 46) u64 64),(R u68 Z371 68)⟩,⟨(R u87 Z1212 87),Z5329,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2078,Z6030,Z2078,Z2078⟩,⟨Z2904,(R Z7036 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4294,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1418 u27 27),Z5541,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6298,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3199,(R (R Z7361 u30 30) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4594 u43 43) u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1788,Z5707,Z1788,Z1788⟩,⟨Z2602,(R Z6529 u64 64),Z2602,Z2602⟩,⟨Z3427,(R (R Z7563 u46 46) u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7645 u30 30),(R u65 Z21 65)⟩,⟨Z895,Z4633,Z895,Z895⟩,⟨(R u4 Z1837 4),Z5739,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,(R (R Z6565 u30 30) u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z206 65),Z3715,(R (R Z7762 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1099,Z5111,Z1099,Z1099⟩,⟨Z2008,(R Z5851 u124 124),Z2008,Z2008⟩,⟨(R u117 Z2782 117),(R Z6873 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1290,Z5372,Z1290,Z1290⟩,⟨(R u42 Z2253 42),Z6118,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2934 121),(R Z7151 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4410 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1534 78),Z5575,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2481,(R Z6361 u30 30),Z2481,Z2481⟩,⟨Z3293,(R Z7434 u30 30),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3564,Z7667,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z943 u23 23) u27 27),Z4675,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u53 Z1883 53),(R (R Z5794 u43 43) u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2692,Z6634,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z269 78),Z3758,(R (R Z7795 u64 64) u95 95),(R u78 Z269 78)⟩,⟨Z1124,Z5146,Z1124,Z1124⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6940,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4148,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1330,Z5399,Z1330,Z1330⟩,⟨(R Z2320 u46 46),Z6178,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3010 57),Z7241,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4498,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5673 u43 43) u107 107),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2497,(R Z6434 u46 46),Z2497,Z2497⟩,⟨Z3339,(R Z7467 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,(R (R Z7693 u30 30) u46 46),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,(R (R Z5810 u43 43) u107 107),Z1928,Z1928⟩,⟨(R u53 Z2727 53),(R Z6686 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R Z7819 u46 46),(R u4 Z339 4)⟩,⟨(R (R u87 Z1180 87) u95 95),Z5174,(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨Z2062,(R Z5989 u30 30),Z2062,Z2062⟩,⟨(R Z2885 u64 64),(R Z7015 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4187,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5524,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u78 Z2383 78),Z6250,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4536,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u42 Z1729 42),Z5693,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7518 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,(R (R Z7735 u30 30) u95 95),(R u68 Z168 68)⟩,⟨(R Z1044 u23 23),Z4731,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1973,(R Z5829 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6818,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3837,(R Z7844 u46 46),(R u68 Z378 68)⟩,⟨Z1235,Z5335,Z1235,Z1235⟩,⟨Z2082,Z6050,Z2082,Z2082⟩,⟨Z2908,Z7075,Z2908,Z2908⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4303 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1447,(R (R Z5554 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u79 Z2436 79),(R Z6310 u30 30),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3207,(R Z7391 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4604 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5720 u43 43) u107 107),Z1797,Z1797⟩,⟨Z2609,(R (R Z6536 u30 30) u95 95),Z2609,Z2609⟩,⟨Z3443,Z7576,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7617 u64 64),(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z4612 u43 43) u107 107) u124 124),Z859,Z859⟩,⟨(R Z1816 u107 107),Z5726,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2622,(R Z6545 u30 30),Z2622,Z2622⟩⟩,⟨⟨(R u68 Z173 68),Z3684,(R (R (R Z7740 u30 30) u64 64) u95 95),(R u68 Z173 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5079 u43 43) u107 107),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1982,(R Z5836 u124 124),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6824,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5356,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z7111,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4311,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1471 u30 30),Z5560,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u79 Z2447 79),Z6326,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3233 u64 64),(R Z7413 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7650 u30 30),(R u65 Z26 65)⟩,⟨Z905,Z4642,Z905,Z905⟩,⟨(R u68 Z1854 68),Z5746,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R (R Z6586 u46 46) u95 95),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3732,(R (R Z7768 u30 30) u64 64),(R u65 Z219 65)⟩,⟨Z1105,Z5131,Z1105,Z1105⟩,⟨Z2013,Z5856,Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R Z6883 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3882,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5387 u43 43) u107 107) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2267 u43 43),Z6138,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 Z2939 121),Z7165,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4417,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),(R Z5585 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2486,Z6378,Z2486,Z2486⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7444 u30 30) u95 95),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3587,(R Z7677 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),(R Z4683 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),(R (R (R Z5799 u43 43) u107 107) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2704,Z6654,Z2704,Z2704⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3763,(R Z7802 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1156 87),(R (R Z5160 u43 43) u107 107),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2038,(R Z5914 u30 30),Z2038,Z2038⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6972 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4166,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z5405 u124 124),Z1336,Z1336⟩,⟨Z2328,Z6206,Z2328,Z2328⟩,⟨Z3061,(R (R Z7256 u30 30) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u79 Z733 79),Z4508,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),(R (R Z5678 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,(R Z6454 u30 30),Z2502,Z2502⟩,⟨Z3355,Z7481,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7711 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),Z4707,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z5815 u43 43) u107 107) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6706 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R Z7827 u46 46),(R u4 Z351 4)⟩,⟨(R u32 Z1196 32),(R Z5184 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,Z6006,Z2068,Z2068⟩,⟨Z2895,(R Z7026 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),Z4271,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5531,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u78 Z2394 78),Z6266,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),Z7338,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4548,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1761,(R Z5699 u124 124),Z1761,Z1761⟩,⟨Z2576,(R Z6498 u95 95),Z2576,Z2576⟩,⟨Z3413,(R (R Z7527 u30 30) u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3481,Z7637,(R u1 Z13 1)⟩,⟨Z875,(R (R Z4616 u43 43) u107 107),Z875,Z875⟩,⟨(R u4 Z1825 4),Z5730,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R (R Z6553 u30 30) u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3692,(R (R Z7753 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z5087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5842,Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R Z6835 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3864,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z5364 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2145 42),(R Z6086 u46 46),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2927 57),(R Z7127 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4380,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1496 u95 95),Z5564,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2461,Z6342,Z2461,Z2461⟩,⟨Z3243,Z7426,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7655 u95 95),(R u65 Z30 65)⟩,⟨Z914,Z4648,Z914,Z914⟩,⟨(R u68 Z1862 68),(R Z5751 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z6606,Z2677,Z2677⟩⟩,⟨⟨(R Z249 u14 14),Z3738,(R (R Z7786 u64 64) u95 95),(R Z249 u14 14)⟩,⟨Z1115,Z5137,Z1115,Z1115⟩,⟨Z2021,(R Z5860 u124 124),Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3886,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1317,Z5391,Z1317,Z1317⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6154 u46 46),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2945 121),(R Z7187 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4478 u43 43) u107 107),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1611 32),Z5657,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2490,(R Z6398 u64 64),Z2490,Z2490⟩,⟨Z3317,(R Z7448 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7683 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4690,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R (R Z5803 u43 43) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2716 u124 124),Z6666,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3780,(R Z7807 u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1165 87),(R (R Z5164 u43 43) u107 107),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2053,Z5966,Z2053,Z2053⟩,⟨Z2859,(R Z6996 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),(R Z4177 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,Z5411,Z1340,Z1340⟩,⟨Z2345,Z6226,Z2345,Z2345⟩,⟨(R (R Z3075 u58 58) u64 64),Z7273,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4512,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1703 65),Z5683,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2506,Z6462,Z2506,Z2506⟩,⟨Z3373,(R Z7487 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,(R Z7726 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5822,Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R Z6730 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3828,Z7834,(R u68 Z365 68)⟩,⟨(R Z1205 u23 23),(R Z5191 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2073,Z6022,Z2073,Z2073⟩,⟨Z2901,(R Z7031 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z619,Z4283,Z619,Z619⟩,⟨(R u32 Z1407 32),Z5538,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2404,Z6286,Z2404,Z2404⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R Z7353 u30 30) u95 95),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4552,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨Z2599,Z6514,Z2599,Z2599⟩,⟨Z3422,(R Z7557 u46 46),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R Z7642 u64 64),(R u1 Z17 1)⟩,⟨Z885,Z4626,Z885,Z885⟩,⟨(R u4 Z1833 4),Z5736,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z6558 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z187 1),Z3710,(R (R Z7759 u30 30) u46 46),(R u1 Z187 1)⟩,⟨Z1088,Z5107,Z1088,Z1088⟩,⟨Z2002,Z5846,Z2002,Z2002⟩,⟨(R u53 Z2763 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5369,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6106,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2931 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4392,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1531,Z5572,Z1531,Z1531⟩,⟨(R (R Z2477 u46 46) u64 64),Z6350,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R Z3261 u95 95),(R Z7430 u46 46),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7661,(R u65 Z34 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z4671,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1871,(R (R Z5791 u43 43) u107 107),Z1871,Z1871⟩,⟨Z2681,Z6622,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z262 78),Z3754,(R (R Z7790 u64 64) u95 95),(R u78 Z262 78)⟩,⟨Z1119,Z5142,Z1119,Z1119⟩,⟨Z2027,Z5865,Z2027,Z2027⟩,⟨(R u53 Z2818 53),(R Z6931 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4134,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1327,Z5396,Z1327,Z1327⟩,⟨(R Z2316 u46 46),(R Z6168 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z2999,(R Z7201 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),Z4491,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5661,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2494,Z6418,Z2494,Z2494⟩,⟨Z3327,(R Z7455 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3614,(R (R Z7688 u30 30) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4695,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R (R Z5807 u43 43) u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),(R Z6674 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3787,(R Z7812 u46 46),(R u87 (R u79 Z327 79) 87)⟩,⟨(R (R u87 Z1177 87) u95 95),Z5170,(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨Z2059,Z5982,Z2059,Z2059⟩,⟨(R Z2881 u64 64),Z7009,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4183,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1377 91),Z5417,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2377,Z6238,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7291 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4528,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z1720 42),(R Z5690 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6472,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z7510,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R Z7731 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z4727 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R Z6783 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3832,(R Z7841 u64 64),(R u68 Z372 68)⟩,⟨(R u87 Z1215 87),(R (R Z5331 u43 43) u107 107),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2079,Z6038,Z2079,Z2079⟩,⟨Z2905,(R Z7052 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4298,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u91 Z1422 91),(R (R Z5551 u43 43) u107 107),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6302,Z2429,Z2429⟩,⟨Z3200,(R (R Z7369 u64 64) u95 95),Z3200,Z3200⟩⟩,⟨⟨Z811,(R (R Z4596 u43 43) u107 107),Z811,Z811⟩,⟨(R Z1789 u43 43),(R (R Z5717 u43 43) u107 107),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2606,(R Z6530 u64 64),Z2606,Z2606⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z7646 u30 30),(R u65 Z22 65)⟩,⟨Z897,Z4634,Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z5740 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z6566 u30 30) u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3725,(R (R Z7763 u30 30) u46 46),(R u65 Z207 65)⟩,⟨(R Z1100 u30 30),(R Z5112 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2009,Z5852,Z2009,Z2009⟩,⟨(R u117 Z2783 117),(R Z6874 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1291,(R (R Z5382 u43 43) u107 107),Z1291,Z1291⟩,⟨(R u42 Z2254 42),Z6122,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2935 121),Z7155,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4413,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1535,Z5576,Z1535,Z1535⟩,⟨Z2482,(R Z6362 u30 30),Z2482,Z2482⟩,⟨Z3298,Z7437,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,Z7668,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 (R u87 Z948 87) 91),Z4676,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u53 Z1885 53),(R (R Z5795 u43 43) u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2693,(R Z6638 u46 46),Z2693,Z2693⟩⟩,⟨⟨Z270,Z3759,(R (R Z7796 u64 64) u95 95),Z270⟩,⟨Z1125,Z5147,Z1125,Z1125⟩,⟨Z2032,(R Z5869 u124 124),Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R Z6945 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4154 u43 43) u107 107),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨Z2321,Z6182,Z2321,Z2321⟩,⟨(R u121 Z3036 121),Z7242,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4499,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1659,(R (R Z5674 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2498,Z6442,Z2498,Z2498⟩,⟨Z3341,Z7469,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3621,(R (R Z7696 u30 30) u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z990 4),Z4703,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R (R (R Z5811 u43 43) u107 107) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z6688 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7821,(R u4 Z341 4)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5175 u124 124),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2064,(R Z5990 u30 30),Z2064,Z2064⟩,⟨Z2890,(R Z7018 u46 46),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z586 68),Z4188,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5526,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u78 Z2384 78),(R Z6253 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7333 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4538,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1735,Z5694,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7521 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,(R (R Z7736 u30 30) u95 95),(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4732,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1974,Z5830,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z6819 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3839,(R (R Z7845 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5336,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨Z2909,Z7076,Z2909,Z2909⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4306,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1459,(R (R Z5555 u43 43) u107 107),Z1459,Z1459⟩,⟨(R u79 Z2437 79),(R Z6312 u30 30),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3208,(R (R Z7394 u46 46) u64 64),Z3208,Z3208⟩⟩,⟨⟨Z833,(R (R Z4606 u43 43) u107 107),Z833,Z833⟩,⟨Z1803,(R (R Z5721 u43 43) u107 107),Z1803,Z1803⟩,⟨Z2610,(R Z6537 u30 30),Z2610,Z2610⟩,⟨Z3445,(R Z7577 u64 64),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R Z7622 u64 64),(R u1 Z8 1)⟩,⟨Z864,(R (R Z4613 u43 43) u107 107),Z864,Z864⟩,⟨(R Z1817 u107 107),Z5727,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,(R Z6546 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3689,(R Z7742 u30 30),(R u68 Z174 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5080,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1984,Z5837,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5357,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6074,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2921 57),Z7112,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4312,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1472 u30 30),Z5561,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2448 u107 107),Z6330,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R Z3234 u64 64),Z7418,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,(R (R Z7651 u30 30) u64 64),(R u65 Z27 65)⟩,⟨Z908,Z4643,Z908,Z908⟩,⟨(R u68 Z1857 68),Z5748,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R (R Z6597 u64 64) u95 95),Z2672,Z2672⟩⟩,⟨⟨Z225,Z3733,(R (R Z7778 u46 46) u95 95),Z225⟩,⟨Z1108,Z5133,Z1108,Z1108⟩,⟨Z2014,(R Z5857 u124 124),Z2014,Z2014⟩,⟨(R u117 Z2788 117),Z6886,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3883,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5388 u43 43) u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6142,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2942 121),(R Z7166 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4419,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1546 78),Z5586,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2487,Z6382,Z2487,Z2487⟩,⟨(R Z3314 u96 96),(R Z7445 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7678 u46 46),Z88⟩,⟨(R u91 (R u87 Z961 87) 91),Z4686,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R u117 Z1903 117),(R (R Z5800 u43 43) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2713 u124 124),(R Z6657 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3775,(R Z7804 u46 46),(R Z303 u15 15)⟩,⟨(R u87 Z1158 87),(R (R Z5161 u43 43) u107 107),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨(R u117 Z2846 117),(R Z6981 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4170,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨Z2334,Z6210,Z2334,Z2334⟩,⟨Z3072,(R (R Z7261 u46 46) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z735 79),Z4509,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1694 65),(R (R Z5679 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,(R Z6455 u30 30),Z2503,Z2503⟩,⟨Z3357,(R Z7482 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R Z7719 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1951,(R (R Z5816 u43 43) u107 107),Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R Z6710 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R (R Z7829 u46 46) u64 64),(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),Z5185,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2070,Z6010,Z2070,Z2070⟩,⟨Z2896,(R Z7027 u46 46),Z2896,Z2896⟩⟩,⟨⟨Z595,(R (R Z4280 u43 43) u107 107),Z595,Z595⟩,⟨Z1394,(R (R Z5533 u43 43) u107 107),Z1394,Z1394⟩,⟨(R Z2395 u106 106),Z6270,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z7340,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4549,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1762 u106 106),Z5700,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2581 u58 58),Z6502,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3415,(R (R Z7530 u30 30) u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7638,(R u1 Z14 1)⟩,⟨Z877,(R (R Z4618 u43 43) u107 107),Z877,Z877⟩,⟨(R u4 Z1827 4),Z5732,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R (R Z6554 u30 30) u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z181 1),Z3696,(R Z7754 u30 30),(R u1 Z181 1)⟩,⟨Z1076,Z5103,Z1076,Z1076⟩,⟨Z1998,Z5843,Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R (R Z6839 u30 30) u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5365,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2151 42),Z6094,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2928 57),(R (R Z7128 u30 30) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4386 u43 43) u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1497 u95 95),Z5565,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2463,(R Z6345 u64 64),Z2463,Z2463⟩,⟨Z3258,Z7427,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R (R Z7656 u46 46) u95 95),(R u65 Z31 65)⟩,⟨Z915,Z4653,Z915,Z915⟩,⟨(R u68 Z1863 68),Z5752,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,Z6610,Z2678,Z2678⟩⟩,⟨⟨(R Z250 u14 14),Z3739,(R (R Z7787 u46 46) u95 95),(R Z250 u14 14)⟩,⟨Z1116,(R (R Z5139 u43 43) u107 107),Z1116,Z1116⟩,⟨Z2024,(R Z5861 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2808 53),Z6906,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3958,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨(R (R Z2293 u107 107) u124 124),Z6158,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u121 Z2977 121),(R Z7192 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4480 u43 43) u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1612 32),Z5658,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2491,Z6406,Z2491,Z2491⟩,⟨Z3319,(R (R Z7449 u30 30) u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4691,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R (R (R Z5804 u43 43) u107 107) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2717 u124 124),(R Z6669 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u87 Z317 87),Z3782,(R Z7808 u46 46),(R u87 Z317 87)⟩,⟨(R u87 Z1167 87),Z5166,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2055,Z5970,Z2055,Z2055⟩,⟨Z2865,(R (R Z7000 u30 30) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z563 4),(R Z4178 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1370 91),(R Z5412 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2346,(R Z6230 u64 64),Z2346,Z2346⟩,⟨(R (R Z3078 u58 58) u64 64),Z7278,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4518 u43 43) u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1706,(R Z5684 u124 124),Z1706,Z1706⟩,⟨Z2507,Z6464,Z2507,Z2507⟩,⟨Z3375,(R Z7502 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,(R Z7727 u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4722 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z5823,Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R Z6763 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R Z7836 u64 64),(R u68 Z366 68)⟩,⟨(R u87 Z1209 87),Z5192,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2076,(R Z6026 u64 64),Z2076,Z2076⟩,⟨Z2902,(R (R Z7033 u46 46) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4284,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1412 32),(R Z5539 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2409,(R Z6292 u64 64),Z2409,Z2409⟩,⟨Z3196,(R Z7357 u30 30),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4590 u43 43) u107 107),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1771,Z5704,Z1771,Z1771⟩,⟨Z2600,(R Z6518 u46 46),Z2600,Z2600⟩,⟨Z3424,(R Z7560 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z7643 u30 30) u95 95),(R u1 Z18 1)⟩,⟨Z887,Z4630,Z887,Z887⟩,⟨(R u4 Z1834 4),Z5737,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z6561 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),Z3712,(R Z7760 u30 30),(R u1 Z193 1)⟩,⟨Z1095,Z5108,Z1095,Z1095⟩,⟨Z2004,(R Z5847 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R (R Z6855 u64 64) u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5370 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6110,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2932 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4398,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z5573,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6354,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R Z3263 u95 95),Z7431,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,Z7662,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z941 u27 27),Z4672,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),(R (R Z5792 u43 43) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2689,(R Z6626 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z263 78),Z3756,(R (R Z7791 u46 46) u95 95),(R u78 Z263 78)⟩,⟨Z1121,Z5144,Z1121,Z1121⟩,⟨Z2028,(R Z5866 u124 124),Z2028,Z2028⟩,⟨(R u53 Z2820 53),Z6935,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4142,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1328,Z5397,Z1328,Z1328⟩,⟨(R Z2318 u46 46),Z6170,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7228 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4494,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5662,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2495,Z6422,Z2495,Z2495⟩,⟨Z3331,(R (R Z7457 u46 46) u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3615,(R Z7691 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4698 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1919,(R (R (R Z5808 u43 43) u107 107) u124 124),Z1919,Z1919⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3789,(R Z7813 u46 46),Z334⟩,⟨(R u87 Z1178 87),Z5171,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,Z5984,Z2060,Z2060⟩,⟨(R Z2883 u64 64),Z7010,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4184,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1381 91),Z5521,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2378 78),Z6242,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7295,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4530,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u42 Z1723 42),Z5691,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6474,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z7511 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R (R Z7733 u30 30) u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4728 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z5827,Z1971,Z1971⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3833,(R Z7842 u64 64),(R u68 Z373 68)⟩,⟨(R u87 Z1218 87),Z5332,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2080,Z6042,Z2080,Z2080⟩,⟨Z2906,Z7070,Z2906,Z2906⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4300,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u91 Z1423 91),(R (R Z5552 u43 43) u107 107),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6306,Z2430,Z2430⟩,⟨Z3205,(R Z7387 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4598 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R (R Z5718 u43 43) u107 107),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2607,(R (R Z6533 u30 30) u95 95),Z2607,Z2607⟩,⟨Z3430,(R Z7568 u30 30),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7647 u30 30),(R u65 Z23 65)⟩,⟨Z899,Z4635,Z899,Z899⟩,⟨(R u68 Z1848 68),Z5742,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R (R Z6568 u30 30) u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3726,(R (R Z7764 u30 30) u46 46),(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),Z5114,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2010,Z5853,Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R Z6877 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨Z1296,(R (R Z5383 u43 43) u107 107),Z1296,Z1296⟩,⟨(R u42 Z2255 42),Z6126,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2936 121),(R Z7157 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4414,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),Z5582,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2483,(R Z6366 u95 95),Z2483,Z2483⟩,⟨Z3304,Z7438,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,(R Z7672 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z952 91),Z4678,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1887 53),(R (R Z5796 u43 43) u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2695,Z6642,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z274 78),Z3760,Z7797,(R u78 Z274 78)⟩,⟨Z1126,(R (R Z5157 u43 43) u107 107),Z1126,Z1126⟩,⟨Z2033,(R Z5870 u124 124),Z2033,Z2033⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6958 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z546,(R (R Z4156 u43 43) u107 107),Z546,Z546⟩,⟨Z1333,Z5402,Z1333,Z1333⟩,⟨Z2322,Z6186,Z2322,Z2322⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7248 u30 30) u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4502 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),(R (R Z5675 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2499,(R Z6446 u64 64),Z2499,Z2499⟩,⟨Z3351,(R Z7475 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3629,(R Z7699 u95 95),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4704,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1943,(R (R Z5812 u43 43) u107 107),Z1943,Z1943⟩,⟨(R u53 Z2729 53),(R Z6690 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3803,(R Z7822 u64 64),(R u4 Z345 4)⟩,⟨Z1182,Z5176,Z1182,Z1182⟩,⟨Z2065,(R Z5994 u95 95),Z2065,Z2065⟩,⟨Z2891,(R Z7021 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),Z4258,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5528,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2388,(R Z6254 u30 30),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7335,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4540,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1744,(R Z5695 u124 124),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,(R (R Z7522 u30 30) u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3677,(R (R (R Z7737 u30 30) u46 46) u95 95),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z5831,Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R Z6820 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z384,Z3841,(R Z7847 u64 64),Z384⟩,⟨(R u57 Z1244 57),Z5338,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6058,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2910,(R Z7081 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z631 78),Z4308,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1461,(R (R (R Z5556 u43 43) u107 107) u124 124),Z1461,Z1461⟩,⟨Z2441,(R Z6314 u95 95),Z2441,Z2441⟩,⟨Z3209,(R Z7396 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4608 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5722 u43 43) u107 107) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2611,(R Z6538 u30 30),Z2611,Z2611⟩,⟨Z3446,Z7586,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R Z7633 u30 30),(R u1 Z9 1)⟩,⟨Z869,(R (R Z4614 u43 43) u107 107),Z869,Z869⟩,⟨Z1818,Z5728,Z1818,Z1818⟩,⟨Z2634,(R Z6549 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z175,Z3690,(R (R Z7744 u30 30) u46 46),Z175⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5081,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1985,Z5838,Z1985,Z1985⟩,⟨(R u53 Z2757 53),(R Z6829 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5359,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2138 42),Z6078,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2922 57),Z7113,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4374,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1478,Z5562,Z1478,Z1478⟩,⟨Z2454,(R Z6334 u46 46),Z2454,Z2454⟩,⟨(R Z3235 u64 64),(R Z7424 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7653 u95 95),(R u65 Z28 65)⟩,⟨Z911,Z4644,Z911,Z911⟩,⟨(R u68 Z1859 68),Z5749,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2674,(R (R Z6600 u64 64) u95 95),Z2674,Z2674⟩⟩,⟨⟨Z228,Z3735,(R (R Z7781 u64 64) u95 95),Z228⟩,⟨Z1113,Z5134,Z1113,Z1113⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R u117 Z2789 117),Z6898,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3884,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5389 u43 43) u107 107),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2290 u106 106) u107 107),Z6146,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u121 Z2943 121),(R Z7167 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4420,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1548 u96 96),(R (R Z5654 u43 43) u107 107),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2488,(R Z6386 u46 46),Z2488,Z2488⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7446 u30 30),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7679,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4687,Z970,Z970⟩,⟨(R u117 Z1905 117),(R (R Z5801 u43 43) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2714 u124 124),(R Z6658 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3776,Z7805,(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1161 87),(R (R (R Z5162 u43 43) u107 107) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2046,Z5958,Z2046,Z2046⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6991 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4174,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5408,Z1338,Z1338⟩,⟨Z2342,Z6214,Z2342,Z2342⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7264 u64 64) u95 95),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4510,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,(R Z6456 u30 30),Z2504,Z2504⟩,⟨Z3359,(R Z7484 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R Z7722 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4714,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,Z5818,Z1952,Z1952⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3826,(R Z7831 u64 64),(R u4 Z353 4)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z2071,(R Z6014 u46 46),Z2071,Z2071⟩,⟨Z2899,Z7028,Z2899,Z2899⟩⟩,⟨⟨Z599,Z4281,Z599,Z599⟩,⟨(R u32 Z1405 32),Z5534,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2401,Z6274,Z2401,Z2401⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7342 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4550,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1763 u106 106),Z5701,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2582 u58 58),Z6506,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3417,(R Z7542 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7639 u46 46),(R u1 Z15 1)⟩,⟨Z879,(R (R Z4619 u43 43) u107 107),Z879,Z879⟩,⟨(R u4 Z1828 4),Z5733,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,(R (R Z6556 u30 30) u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z182 1),Z3707,(R (R Z7755 u30 30) u46 46),(R u1 Z182 1)⟩,⟨Z1079,Z5104,Z1079,Z1079⟩,⟨Z1999,(R Z5844 u124 124),Z1999,Z1999⟩,⟨(R u53 Z2761 53),(R Z6843 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5367,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6098 u64 64),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7132 u30 30),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4388 u43 43) u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,Z5570,Z1498,Z1498⟩,⟨Z2472,(R Z6346 u64 64),Z2472,Z2472⟩,⟨(R Z3259 u95 95),Z7428,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7657 u95 95),(R u65 Z32 65)⟩,⟨Z916,Z4655,Z916,Z916⟩,⟨(R u68 Z1864 68),(R (R Z5789 u43 43) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R Z6614 u46 46),Z2679,Z2679⟩⟩,⟨⟨Z251,Z3741,(R Z7788 u95 95),Z251⟩,⟨Z1117,Z5140,Z1117,Z1117⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z6912,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3966,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,Z5393,Z1325,Z1325⟩,⟨(R (R Z2294 u106 106) u124 124),Z6162,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2979 121),Z7195,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4488,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),Z5659,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2492,(R Z6409 u30 30),Z2492,Z2492⟩,⟨Z3321,(R Z7451 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7686 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R (R Z5805 u43 43) u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2718 u124 124),(R Z6670 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3783,Z7810,(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1174 87),Z5168,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨Z2878,(R (R Z7005 u46 46) u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),(R Z4179 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1375 91),Z5414,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,(R Z6232 u64 64),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4520 u43 43) u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6466,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z7504,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R Z7728 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z4724 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,Z5824,Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6767,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R Z7837 u46 46),(R u68 Z367 68)⟩,⟨(R u87 Z1211 87),Z5328,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2077,(R Z6028 u64 64),Z2077,Z2077⟩,⟨Z2903,(R Z7035 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4290,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1413 32),Z5540,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,Z6294,Z2415,Z2415⟩,⟨Z3198,(R (R Z7358 u30 30) u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4592 u43 43) u107 107),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u43 43),(R Z5706 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2601,Z6526,Z2601,Z2601⟩,⟨Z3425,(R Z7561 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7644 u30 30),(R u65 Z20 65)⟩,⟨Z888,Z4632,Z888,Z888⟩,⟨(R u4 Z1836 4),Z5738,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R Z6562 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R Z7761 u30 30),(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),Z5109,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2007,Z5848,Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R Z6868 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R (R Z7144 u64 64) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4406,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R Z5574 u124 124),Z1533,Z1533⟩,⟨(R (R Z2480 u46 46) u64 64),Z6358,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3292,(R Z7433 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3563,(R Z7666 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z942 u23 23) u27 27),Z4674,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u53 Z1879 53),(R (R (R Z5793 u43 43) u107 107) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,Z6630,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z268 78),Z3757,(R (R (R Z7793 u46 46) u64 64) u95 95),(R u78 Z268 78)⟩,⟨Z1123,(R Z5145 u124 124),Z1123,Z1123⟩,⟨Z2029,(R Z5867 u124 124),Z2029,Z2029⟩,⟨(R u117 Z2833 117),(R Z6936 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),Z4146,(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨Z1329,Z5398,Z1329,Z1329⟩,⟨(R Z2319 u46 46),Z6174,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3001 57),(R Z7237 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4496,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5672 u43 43) u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2496,Z6426,Z2496,Z2496⟩,⟨Z3337,(R (R Z7460 u64 64) u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3619,(R Z7692 u30 30),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R Z4699 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R (R Z5809 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3799,(R (R Z7814 u46 46) u64 64),(R u4 Z335 4)⟩,⟨(R (R u87 Z1179 87) u95 95),Z5172,(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨Z2061,Z5986,Z2061,Z2061⟩,⟨(R Z2884 u64 64),Z7013,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1387 91),(R (R Z5523 u43 43) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7297 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4532,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z1726 42),Z5692,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,(R Z7512 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3672,(R (R Z7734 u30 30) u95 95),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1972,Z5828,Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R Z6792 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3835,(R Z7843 u46 46),(R u68 Z377 68)⟩,⟨(R Z1234 u96 96),Z5334,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2081,Z6046,Z2081,Z2081⟩,⟨Z2907,(R Z7072 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4302 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5553 u43 43) u107 107),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u79 Z2431 79),(R Z6309 u30 30),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3206,Z7390,Z3206,Z3206⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4602 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R (R Z5719 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2608,(R (R Z6534 u30 30) u95 95),Z2608,Z2608⟩,⟨Z3441,Z7571,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7648 u30 30) u46 46),(R u65 Z24 65)⟩,⟨Z901,(R Z4638 u124 124),Z901,Z901⟩,⟨(R u68 Z1851 68),Z5743,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z6570 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3727,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z212 65)⟩,⟨Z1103,Z5127,Z1103,Z1103⟩,⟨Z2011,(R Z5854 u124 124),Z2011,Z2011⟩,⟨(R u117 Z2785 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨Z1302,(R (R Z5384 u43 43) u107 107),Z1302,Z1302⟩,⟨(R u42 Z2256 42),(R Z6129 u30 30),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4415,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1543 78),Z5583,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2484,Z6370,Z2484,Z2484⟩,⟨(R Z3311 u124 124),Z7439,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3569,Z7673,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 (R u87 Z954 87) 91),Z4680,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u53 Z1888 53),(R (R Z5797 u43 43) u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2698,Z6646,Z2698,Z2698⟩⟩,⟨⟨Z277,Z3761,Z7800,Z277⟩,⟨Z1127,(R (R Z5158 u43 43) u107 107),Z1127,Z1127⟩,⟨Z2034,Z5871,Z2034,Z2034⟩,⟨(R u117 Z2843 117),Z6965,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4158,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,Z5403,Z1334,Z1334⟩,⟨Z2323,(R Z6193 u30 30),Z2323,Z2323⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7252 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4503 u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1680,(R (R Z5676 u43 43) u107 107),Z1680,Z1680⟩,⟨Z2500,Z6450,Z2500,Z2500⟩,⟨Z3352,(R Z7478 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R (R Z7704 u64 64) u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4705,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),(R (R Z5813 u43 43) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R Z6694 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3805,Z7824,(R u4 Z346 4)⟩,⟨(R u32 Z1193 32),Z5177,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2066,Z5998,Z2066,Z2066⟩,⟨Z2892,(R Z7023 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),Z4266,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1391 91),(R Z5529 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u78 Z2389 78),(R Z6258 u95 95),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3158,Z7336,Z3158,Z3158⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4542 u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1750,Z5697,Z1750,Z1750⟩,⟨Z2560,(R Z6493 u30 30),Z2560,Z2560⟩,⟨Z3390,(R Z7523 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3679,(R (R Z7738 u30 30) u95 95),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),Z5076,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z5834,Z1976,Z1976⟩,⟨Z2753,Z6822,Z2753,Z2753⟩⟩,⟨⟨Z387,Z3854,(R (R Z7850 u46 46) u64 64),Z387⟩,⟨(R u57 Z1245 57),Z5352,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6061 u30 30),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2911,(R Z7085 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),Z4309,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1469 u30 30),(R (R Z5557 u43 43) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u79 Z2442 79),Z6318,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3211,(R Z7401 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4609 u43 43) u107 107) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5723 u43 43) u107 107),Z1814,Z1814⟩,⟨Z2613,(R Z6541 u30 30),Z2613,Z2613⟩,⟨Z3469,(R (R Z7588 u30 30) u95 95),Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38813 ok38813)
