import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s41226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 140748629737510) (lf 90117)) (node (lf 99517413499043) (lf 116553870131228) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 1035926877187260468) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 86870479077406) (lf 1153012775078117412) (lf 1138699)) (node (lf 95119232770189) (lf 837756396002197534) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 138546787385398) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 103364831576076) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 126452763508790) (lf 972881985733853246) (lf 10403094675)) (node (lf 103915996995749) (lf 1134993975838375966) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761685926086) (lf 963886876006727764) (lf 118761685926086) (lf 118761685926086)) (node (lf 3326217) (lf 103363623239694) (lf 3326217) (lf 3326217))) (node (node (lf 12550660251) (lf 126452897808486) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 1135001672419770412) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1022401787338113038) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 846767999477399574) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3391859) (lf 990893083829436472) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1144016568389681180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 954862083492184116) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 1022424879901212728) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887652990688889487364) (lf 963864887317676076) (lf 103365233852454) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 8486313008707584557086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 9298086856935755857978) (lf 14430134467) (lf 14430134467)) (node (lf 17248755897) (lf 972880883000999948) (lf 17248755897) (lf 17248755897))) (node (node (lf 83418980840616371656237060) (lf 102263641997370) (lf 120958896291932) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 7896017206044386557996) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 117655261151318) (lf 14564384981) (lf 14564384981)) (node (lf 3326229) (lf 792721505279934484) (lf 3326229) (lf 3326229))) (node (node (lf 52228882915343) (lf 837756396002066460) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705567) (lf 125351036895278) (lf 69823216705567) (lf 69823216705567)) (node (lf 8707908163813707907236) (lf 124807187431444) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473729) (lf 1153030366324899862) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1613957) (lf 3408255) (lf 972881983854805054) (lf 1613957)) (node (lf 3825606697) (lf 1035945568885194780) (lf 3825606697) (lf 3825606697)) (node (lf 15906611409) (lf 1135006070466281524) (lf 15906611409) (lf 15906611409)) (node (lf 13577312604388730732592) (lf 124807723860036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87420906365067) (lf 116557292929070) (lf 103365904941104) (lf 87420906365067)) (node (lf 7583703087) (lf 7896044219945569435678) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530389) (lf 1135009369001033786) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436585663037532) (lf 675618015739559950) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879251) (lf 116557293027412) (lf 1153040265150922822) (lf 118207768879251)) (node (lf 12416622761) (lf 7822257251347178405932) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 138546787516512) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440927) (lf 1153018271562596372) (lf 3440927) (lf 3440927))) (node (node (lf 87421577519247) (lf 963864884028997660) (lf 87421577519247) (lf 87421577519247)) (node (lf 21475295280) (lf 113256140750894) (lf 21475295280) (lf 21475295280)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 846773497304055834) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573212) (lf 140750777221190) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 139646433361948) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 113257214492726) (lf 44535523106831) (lf 44535523106831)) (node (lf 134155586912434) (lf 17181728862) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 9731956877) (lf 963869285229969460) (lf 972874282844225584) (lf 9731956877)) (node (lf 12550840499) (lf 954849989938020382) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 8412679181188222074958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181958382) (lf 87970460450830) (lf 17181958382) (lf 17181958382))) (node (node (lf 10805780631) (lf 1144031962157006934) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 954857686519414828) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357382309134366) (lf 124805308317708) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457325) (lf 1153042460818767892) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 7516569628) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 125351037239342) (lf 15369576645) (lf 15369576645)) (node (lf 893003) (lf 127558583844968) (lf 893003) (lf 893003)) (node (lf 3244383) (lf 855774099891798052) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 882802294725836848) (lf 548871)) (node (lf 125905692598437) (lf 126450682740764) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 7822257255745224917044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 103365904982064) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033287691) (lf 1134993976442454046) (lf 1044938478649671716) (lf 5033287691)) (node (lf 130304007577765) (lf 86867861422110) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 1135032458745249846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 990879888347725836) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 7516635143) (lf 972885284268736580) (lf 12013723795)) (node (lf 103916265447573) (lf 94561624244268) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211594469526) (lf 1035944469373648980) (lf 118211594469526) (lf 118211594469526)) (node (lf 3260685) (lf 1153029266276384782) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 138546787516421) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 927840484519739438) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 1022418280012775438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 1153018271696814102) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3449251) (lf 104466222415934) (lf 1597579)) (node (lf 1035920284480454790) (lf 1026933971449659420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 963869282746941492) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 124807724630084) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 94565516541959) (lf 891803991993270310) (lf 11610988683)) (node (lf 34637904994319) (lf 837756396002263070) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 8412670162993851039802) (lf 1744981) (lf 1744981)) (node (lf 140753864687800) (lf 1153025967607234572) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 810731505810817156) (lf 963883579015348302) (lf 891817186132803646) (lf 810731505810817156)) (node (lf 31339772698647) (lf 810742498443296812) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 1026938370301657174) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 882793497827508244) (lf 3277079) (lf 3277079))) (node (node (lf 52231030431767) (lf 86867861291036) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216607263) (lf 139646432886830) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 124805308399638) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 140747555454998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3539327) (lf 140750240350270) (lf 581639)) (node (lf 11879653543) (lf 125351037239324) (lf 11879653543) (lf 11879653543)) (node (lf 14832672909) (lf 954865381221548086) (lf 14832672909) (lf 14832672909)) (node (lf 974947) (lf 1022435875957178438) (lf 974947) (lf 974947))) (node (node (lf 711647915559436422) (lf 125353251864622) (lf 8117423173124600873008) (lf 711647915559436422)) (node (lf 7583703057) (lf 837756399626174494) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237829) (lf 9298185936127558189114) (lf 121510599237829) (lf 121510599237829)) (node (lf 141304224522429) (lf 7010456380421731205134) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7895918115861830975622) (lf 116557158940756) (lf 1153040265822011472) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 8486340038001930223660) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980353237) (lf 9371981942711529554020) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 882808890990297108) (lf 3227941) (lf 3227941))) (node (node (lf 7010483411371519295630) (lf 94565516541980) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161584323) (lf 963886874261880878) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 124805711134758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342673) (lf 936852086921494554) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 8926396444) (lf 1044949473497514064) (lf 1646727)) (node (lf 12550758563) (lf 774706000950558750) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 1026937269984591926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566517) (lf 720657313635139596) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 1153049059767681072) (lf 10805715085)) (node (lf 12550824083) (lf 963857189192777758) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 9371909873022863589454) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114710206) (lf 846767998940528654) (lf 17114710206) (lf 17114710206))) (node (node (lf 12416393365) (lf 7516979205) (lf 12416393365) (lf 12416393365)) (node (lf 846779546229620890) (lf 963864885774172204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555800657) (lf 1022418279878557708) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440943) (lf 7010456384819777716246) (lf 3440943) (lf 3440943))) (node (node (lf 12013838499) (lf 837768490630152220) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 139646433230894) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 1044925284241702948) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 990888685782925360) (lf 286739)) (node (lf 8412526037914533249156) (lf 927843783054671900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 837768494254080052) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 1022424879364341808) (lf 2072813) (lf 2072813))) (node (node (lf 10403045515) (lf 94566925844524) (lf 846773498109362214) (lf 10403045515)) (node (lf 103915460010125) (lf 1144001175226794014) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791167120) (lf 1144040757645852726) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248985321) (lf 846766899294666764) (lf 17248985321) (lf 17248985321))) (node (node (lf 7748434236364146507923) (lf 139646903238710) (lf 990900782289879110) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 963864884029014060) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 1026937270790029396) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 972855591146553358) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873654468628) (lf 139646903238768) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4228243487) (lf 98963563118638) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 1022431474152505358) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 936852086653059094) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 118759873577048) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144027563506122780) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9371909858729212428340) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 1022431477373730878) (lf 17114718415) (lf 17114718415))) (node (node (lf 25840603766799) (lf 8925921326) (lf 8560118009296671146032) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 86867861487646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 963872581281824826) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 1153049057351761932) (lf 1040507) (lf 1040507))) (node (node (lf 954862087250813060) (lf 113257214492677) (lf 990896377935134782) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 954857684640120876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765670554) (lf 1144031961552912470) (lf 14765670554) (lf 14765670554)) (node (lf 3244315) (lf 990879888884596756) (lf 3244315) (lf 3244315))) (node (node (lf 10551960982613777399822) (lf 1134993975837704220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139650796044446) (lf 102261024309294) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 1022421579084578838) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 855771900465889306) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 94560953008133) (lf 990899680899203140) (lf 1630343)) (node (lf 12416524453) (lf 139646433230876) (lf 12416524453) (lf 12416524453)) (node (lf 129756332327052) (lf 1035930175722176566) (lf 129756332327052) (lf 129756332327052)) (node (lf 679987) (lf 1022435876628267088) (lf 679987) (lf 679987))) (node (node (lf 927828394254614662) (lf 138547391594542) (lf 7969876242132420296752) (lf 927828394254614662)) (node (lf 97318323159184) (lf 7896134291938117009438) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307415701) (lf 1135009369001164858) (lf 119311307415701) (lf 119311307415701)) (node (lf 1139544861982818492) (lf 828750301896310798) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1253401) (lf 1135023663390621780) (lf 140753058463838) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 7896134299634698403884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1135033558256975974) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 103364025892884) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802154638) (lf 3624255516) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953868501719538221060) (lf 116555749425198) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257865) (lf 15235252384) (lf 15638257865) (lf 15638257865)) (node (lf 3473751) (lf 855768597904474138) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646725) (lf 86870344450078) (lf 140751985180760) (lf 1646725)) (node (lf 26941055082509) (lf 7895981169550786134046) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 117654187327542) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072821) (lf 1153002877862707212) (lf 2072821) (lf 2072821))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 103366441812024) (lf 14027071633)) (node (lf 31339638464533) (lf 1134993975838244894) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1135020364117311566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 7305703364793423233038) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 138547391594592) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 94565516967980) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457315920) (lf 1022425976460066828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 103364831658006) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 98962489376796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1135033558256893998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1022438072698765348) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 103365234393126) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 103366442352696) (lf 1335429)) (node (lf 56628540153895) (lf 1026922976333217820) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 927840486801653812) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 1044959919931719728) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 927836090164428844) (lf 846777896155938854) (lf 1155085)) (node (lf 6936768500368374268044) (lf 7822230222052832739358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 7896134307331279798330) (lf 1745107) (lf 1745107)) (node (lf 16443580601) (lf 846777894411108364) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 1026922978548154426) (lf 140751448539216) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1135001672419229740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 1135023662652325972) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195157) (lf 720658413683654676) (lf 3195157) (lf 3195157))) (node (node (lf 17044242358287) (lf 774706000279355420) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148511) (lf 113254932594734) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307497435301) (lf 124805308383252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 140750106050582) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3506557) (lf 17181409440) (lf 565253)) (node (lf 7046766631) (lf 1135023662652096540) (lf 7046766631) (lf 7046766631)) (node (lf 1486230763019452426) (lf 1026919678603984948) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 13577312605488510992432) (lf 1022425980218163268) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370651179753903570950) (lf 113258623778862) (lf 891816092124102704) (lf 81605370651179753903570950)) (node (lf 3288719405) (lf 1134993975837900830) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 9371909862027747311674) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711436586065756268) (lf 720658413281001486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84022336846697872777953286) (lf 1135020364721520718) (lf 1153049061109858372) (lf 84022336846697872777953286)) (node (lf 31339772813353) (lf 94565516623916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 1144039658134208608) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 846766899831537684) (lf 3490077) (lf 3490077))) (node (node (lf 105014166282395) (lf 94561624227868) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926021652528) (lf 1135009369000722478) (lf 175926021652528) (lf 175926021652528)) (node (lf 1071984270166999238) (lf 1022435872735952918) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260743) (lf 87971265757210) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 98959536390151) (lf 936857584882286662) (lf 598033)) (node (lf 15637881001) (lf 126451354222620) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139655) (lf 954876376337989686) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007219) (lf 124809066037336) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 1153030368069730352) (lf 5435957263)) (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 954876377143345230) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902398014) (lf 891800696679612430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 9371873825534146887724) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641437727) (lf 1022395190134030348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3309863) (lf 855765299369590804) (lf 3309863) (lf 3309863))) (node (node (lf 10805821592) (lf 117653515911196) (lf 10805821592) (lf 10805821592)) (node (lf 14295802051) (lf 1035945568885194798) (lf 14295802051) (lf 14295802051)) (node (lf 1049465172316979368) (lf 124808529707088) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227993) (lf 1153049058291286042) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 837756401169678366) (lf 127554087092318) (lf 1384601)) (node (lf 97318390292645) (lf 9297933719155262193694) (lf 97318390292645) (lf 97318390292645)) (node (lf 114363102445710) (lf 1135024762163740726) (lf 114363102445710) (lf 114363102445710)) (node (lf 16980549861) (lf 738678309214519308) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 116557158711350) (lf 936849883871707192) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 9371972897029367824414) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748167) (lf 9298194954321929224270) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 1153022669206519822) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 1135032459349426276) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 9298185928430976794668) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 1044959917515800588) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 990879889018814486) (lf 3424565) (lf 3424565))) (node (node (lf 88253503491431971867082756) (lf 1135006070465789980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 1144052852273938478) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859755) (lf 1022418281623388198) (lf 1859755) (lf 1859755)) (node (lf 3424613) (lf 936839992696242214) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 828759099197292592) (lf 90119)) (node (lf 125905692565667) (lf 117653515976732) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 98963563135028) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 1022431475763118118) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 1035914784774340638) (lf 846773497975144484) (lf 1006739467)) (node (lf 103915460059277) (lf 927828389891784734) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 139646433230902) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443416757) (lf 855771899526365196) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 126452897726518) (lf 104466221875262) (lf 12013707411)) (node (lf 103915996995733) (lf 1144001175227334686) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761685926038) (lf 9298122900026426048596) (lf 118761685926038) (lf 118761685926038)) (node (lf 3178765) (lf 140750105985038) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 4228341815) (lf 1144008871808729132) (lf 4228341815) (lf 4228341815)) (node (lf 64328477483045) (lf 124805308334094) (lf 64328477483045) (lf 64328477483045)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3424627) (lf 101165807943736) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 954876376337989660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 954862084565925940) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 1022431476971077688) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997285959254020) (lf 94566926254124) (lf 140750106181670) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 810734801861902366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 9371873833230728282170) (lf 14430134419) (lf 14430134419)) (node (lf 15638143161) (lf 103363489021964) (lf 15638143161) (lf 15638143161))) (node (node (lf 117108257235091) (lf 1135009369605242938) (lf 140752253845596) (lf 117108257235091)) (node (lf 31339772796951) (lf 810742497369554988) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 1135024762163822678) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 828750302298963988) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431771) (lf 927828389891653660) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638307647519) (lf 126450682740782) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003056068993060733092) (lf 1022424877485293588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506497) (lf 936831192174034966) (lf 3506497) (lf 3506497)))) (node (node (node (lf 122887) (lf 3441023) (lf 990896382364319806) (lf 122887)) (node (lf 7046832169) (lf 117655261069340) (lf 7046832169) (lf 7046832169)) (node (lf 14832771213) (lf 1144013269855240244) (lf 14832771213) (lf 14832771213)) (node (lf 974965) (lf 1044959921273897028) (lf 974965) (lf 974965))) (node (node (lf 113809185431691) (lf 117656670355502) (lf 1044938479454978096) (lf 113809185431691)) (node (lf 62125695672361) (lf 837756398552432670) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785989) (lf 1144016568389992506) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224719069) (lf 1153003977508569102) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118208171548823) (lf 1026937272199315540) (lf 140750776680518) (lf 118208171548823)) (node (lf 12416622745) (lf 7896044227642150830124) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 139646433362016) (lf 1810645) (lf 1810645)) (node (lf 3490079) (lf 846777894947979284) (lf 3490079) (lf 3490079))) (node (node (lf 105014032031895) (lf 94564442800156) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 1035941170838618158) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 103364428587034) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 1153018271965249562) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187975) (lf 8926265372) (lf 972891879459455056) (lf 1187975)) (node (lf 11611234467) (lf 1144052852273938460) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1135020364117164086) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007157) (lf 140753059471464) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 963869285364187188) (lf 1153040263674527792) (lf 10805715087)) (node (lf 12148170915) (lf 9298113863140357341214) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 8486466157483194499150) (lf 1761367) (lf 1761367)) (node (lf 140754603065534) (lf 1044923084010487822) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 12416393367) (lf 125353251864672) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221098) (lf 9371900847131911159852) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051161) (lf 1022407284762116108) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 1153049057888632852) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 138546786975772) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 126450683084846) (lf 15369674949) (lf 15369674949)) (node (lf 892971) (lf 17181728928) (lf 892971) (lf 892971)) (node (lf 3277151) (lf 936838893184614436) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 891809493980594224) (lf 155659)) (node (lf 125906229502117) (lf 7516635164) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 7896044232040197341236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 124807187660848) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 1134993976576671774) (lf 140750106165284) (lf 9597722763)) (node (lf 103915728511117) (lf 1026907583170330654) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716465226540187664) (lf 1144039658134208566) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 87970326233100) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 9060614198) (lf 990899682778251332) (lf 14161207443)) (node (lf 101716973625493) (lf 837764092583591980) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 116555749523540) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 891790797853736974) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069845) (lf 138547391594608) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 954862082686615598) (lf 4228309039) (lf 4228309039)) (node (lf 107598382910851810972958756) (lf 1022421578547707918) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277113) (lf 846777895082197014) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3187075) (lf 107764757299268) (lf 1335443)) (node (lf 1035920284480454790) (lf 1035941170838618140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 8486466143189543338036) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 127558584074344) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 1135001673023848492) (lf 936839988267057190) (lf 11611021453)) (node (lf 34637770711055) (lf 927828389891850270) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 8486457139288823463994) (lf 48933972369429) (lf 48933972369429)) (node (lf 134155989614776) (lf 1153035863212032012) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 954846693886673028) (lf 113258758144078) (lf 1153030369009254462) (lf 954846693886673028)) (node (lf 65424767508503) (lf 9371756731943835041836) (lf 65424767508503) (lf 65424767508503)) (node (lf 977398781112287384) (lf 1035945569556414550) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293463) (lf 891800697082265620) (lf 3293463) (lf 3293463))) (node (node (lf 52231030431759) (lf 1026907583170199580) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866527) (lf 927843783054671918) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1022413882503069718) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 1153049058022850582) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 116557158711303) (lf 891820489096872004) (lf 1171591)) (node (lf 12416524455) (lf 126450683084828) (lf 12416524455) (lf 12416524455)) (node (lf 15906611341) (lf 963872580610506806) (lf 15906611341) (lf 15906611341)) (node (lf 974931) (lf 124807858077766) (lf 974931) (lf 974931))) (node (node (lf 7600770206283894702214) (lf 126452763508782) (lf 855780692532379696) (lf 7600770206283894702214)) (node (lf 91882494582086001678942224) (lf 9297996769550045495326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705007239381) (lf 1035930176393625658) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664395965) (lf 738678309348737038) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963853893275631750) (lf 116555749425159) (lf 140751447769168) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 837764096207568940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 1135032458745348196) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260709) (lf 936852086518841364) (lf 3260709) (lf 3260709))) (node (node (lf 720663361889681550) (lf 1135001672419213340) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161600707) (lf 116554675683374) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 124806382223408) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424597) (lf 972880883940524058) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 9060614172) (lf 140751448309840) (lf 1187973)) (node (lf 12550758539) (lf 6862963501421172195358) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 116555749425206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 6051198665889813790732) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456909) (lf 1035926879268028468) (lf 855787295641944120) (lf 11879456909)) (node (lf 837768498751226002) (lf 9298122870339612098590) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1026933971449806926) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067261) (lf 7305658328797149446158) (lf 17249067261) (lf 17249067261))) (node (node (lf 14563877013) (lf 8926396512) (lf 14563877013) (lf 14563877013)) (node (lf 855786745484361882) (lf 9371909854331165917228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 103363489062924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 747685509140365334) (lf 3457327) (lf 3457327))) (node (node (lf 11476983971) (lf 927840484519739420) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1135032458745249838) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 124807187562532) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 140748495519780) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 96767761432624) (lf 548899)) (node (lf 8412526040113556504708) (lf 954865381221548060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 1022425978875985968) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 94567060062252) (lf 7674638259462424887334) (lf 11476787339)) (node (lf 130304812884133) (lf 810734797969588254) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 138546787516470) (lf 1728595) (lf 1728595)) (node (lf 17248985305) (lf 6789194529629104635916) (lf 17248985305) (lf 17248985305))) (node (node (lf 1220629) (lf 139647037456438) (lf 108864268386374) (lf 1220629)) (node (lf 134702322458773) (lf 94564442816556) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 9371972926716181774420) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 1153040261392826382) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873654468620) (lf 139647037456496) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523341871) (lf 1135006070465789998) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 124804099981326) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440955) (lf 972880883672088598) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3416479) (lf 120958896832604) (lf 106501)) (node (lf 2751782949) (lf 963886874261880860) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 98963563479092) (lf 14564335817) (lf 14564335817)) (node (lf 139654017630414) (lf 104460249186366) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 43432789811215) (lf 9060139054) (lf 1153022671488221232) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 1026907583170396190) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610133) (lf 8486466146488078221370) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007675) (lf 720657313769357326) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 113258624057422) (lf 1153042463637340222) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 963864884029079596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1802394) (lf 9372081014206750490710) (lf 1802394) (lf 1802394)) (node (lf 3277083) (lf 87970863104020) (lf 3277083) (lf 3277083))) (node (node (lf 10551960982613777367054) (lf 1144001175226662940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650796044446) (lf 1026922976333217838) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777063) (lf 1022424877619511318) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 936836693758705690) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204807) (lf 94566925828124) (lf 107762877710404) (lf 204807)) (node (lf 15637749925) (lf 125351842578460) (lf 15637749925) (lf 15637749925)) (node (lf 129757137731724) (lf 102262098051126) (lf 129757137731724) (lf 129757137731724)) (node (lf 111830139851395718072385586) (lf 124808529166416) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 139646903238702) (lf 1153029268558086192) (lf 1187857)) (node (lf 11879678096) (lf 927828391100006430) (lf 11879678096) (lf 11879678096)) (node (lf 134704738771093) (lf 1144016568390123578) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 103364831592462) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 1144030862645379156) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 927836087681400876) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332689936415) (lf 1144040757645934694) (lf 53332689936415) (lf 53332689936415)) (node (lf 3211559) (lf 1044938477575929876) (lf 3211559) (lf 3211559))) (node (node (lf 855771350710796430) (lf 102258474074140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 1135023662652096558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 124807321747518) (lf 15638257833) (lf 15638257833)) (node (lf 3490135) (lf 1153035864151556122) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 86870478667806) (lf 120957017243740) (lf 1253521)) (node (lf 11068532859376786292772) (lf 774706003769131038) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405666967695) (lf 1026938369496236086) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007269) (lf 720658413146783756) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 1144013270459334708) (lf 1044938479991849016) (lf 14027202705)) (node (lf 64325255864341) (lf 1144001175227203614) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 1144027563506270286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7674638246268285353998) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 139647037456480) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 1135001672419639340) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401323098192) (lf 1022431474018287628) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326257) (lf 855771900197453846) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 1026919677798285340) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1144040757645852718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 855775199403425830) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 855785095008075832) (lf 1597573)) (node (lf 56628540203047) (lf 1035930175722176540) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 9298086853637220974644) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 140752723509296) (lf 8523751535) (lf 8523751535))) (node (node (lf 24740957921293) (lf 927836090298646572) (lf 8560118003799113007142) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 7896017198347805163550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 927843784262795322) (lf 14295916739) (lf 14295916739)) (node (lf 16443449529) (lf 1153022669072302092) (lf 16443449529) (lf 16443449529))) (node (node (lf 83417800140907063963435012) (lf 1035930177802911802) (lf 990910677894529112) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1144008871808188460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 1144030862041284692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227925) (lf 720660612706942996) (lf 3227925) (lf 3227925))) (node (node (lf 34636696870935) (lf 86864505847836) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705591) (lf 116553870131246) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705543946405) (lf 792714904921833492) (lf 134705543946405) (lf 134705543946405)) (node (lf 3350935) (lf 855766398881218582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3539325) (lf 882809991307231294) (lf 1155205)) (node (lf 3288670245) (lf 1144030862041055260) (lf 3288670245) (lf 3288670245)) (node (lf 14832771269) (lf 9371972909123995729972) (lf 14832771269) (lf 14832771269)) (node (lf 111225344864161882050265136) (lf 1022431477776384068) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 81605370723237347941498886) (lf 113254932529159) (lf 936852088397889584) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 1144001175226859550) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 1026922976333529146) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711436586065756252) (lf 6124994650483552600078) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 84023517438318590189256710) (lf 1135020364855738446) (lf 936857580453101638) (lf 84023517438318590189256710)) (node (lf 3825655849) (lf 1135001672419295276) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 126451354222688) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522845) (lf 6789194534027151147028) (lf 3522845) (lf 3522845))) (node (node (lf 88521357582479) (lf 837764092583575580) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475344440) (lf 1144016568389681198) (lf 21475344440) (lf 21475344440)) (node (lf 1071984270166999206) (lf 124804636852246) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342663) (lf 140748227035162) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335897) (lf 9060139036) (lf 990900780410830918) (lf 335897)) (node (lf 1400875) (lf 1135033558256893980) (lf 1400875) (lf 1400875)) (node (lf 52232238784587) (lf 963883575726948406) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859795) (lf 1044959922616074328) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 927840488210939956) (lf 7969930285327948841008) (lf 3288473613)) (node (lf 3691421747) (lf 954849988864278558) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 954876378217087054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544365527102) (lf 936836692953399310) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893717) (lf 117656670568534) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 7896161321232462676012) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364418591) (lf 1022398488668962828) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326247) (lf 1153025968144105492) (lf 3326247) (lf 3326247))) (node (node (lf 10805821584) (lf 6442827804) (lf 10805821584) (lf 10805821584)) (node (lf 15369543875) (lf 117655261069358) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 124809066578008) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 747687708834709540) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 927828393717252126) (lf 17181179998) (lf 1646745)) (node (lf 103915728511147) (lf 9371720695450234617886) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416623758) (lf 1144031961552699446) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549845) (lf 747685508469276684) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 116557292929078) (lf 1153042463234687032) (lf 1812111379)) (node (lf 103916265447603) (lf 1035914783230836766) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1135020364117442638) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 855787292823371790) (lf 3227913) (lf 3227913))) (node (node (lf 10671579283) (lf 1144039658604183652) (lf 10671579283) (lf 10671579283)) (node (lf 138551150198956) (lf 9371972904725949218860) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 140752723214348) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 87970997321750) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 1144013269854748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 954862082686631988) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857723248810) (lf 124807187578918) (lf 130857723248810) (lf 130857723248810)) (node (lf 3457381) (lf 990883188224786470) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 103365905481776) (lf 155655)) (node (lf 125906229436579) (lf 6442893340) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1135006070465806388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 140752723427366) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 86870344990750) (lf 1153018272636338212) (lf 1812045835)) (node (lf 103915728511141) (lf 954849988058660894) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 1035953265466703926) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 936836692819181580) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 7516635141) (lf 1044939579771912254) (lf 14161191059)) (node (lf 99517816152213) (lf 9372080983420424912926) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 9371909876321398472788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195149) (lf 855762000834707470) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 1144040758115811430) (lf 12550627467) (lf 12550627467)) (node (lf 4228341807) (lf 98959670804526) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1022408384407977998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 846773497035620374) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3539315) (lf 1044936279357980728) (lf 1204363)) (node (lf 127004935774371) (lf 963883575726948380) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 9298113875234985246772) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 1044959920468590648) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605188) (lf 1026915281966759980) (lf 855775194974240806) (lf 9887652997286160605188)) (node (lf 34637904994343) (lf 9297969747952281223198) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 7896161328929044070458) (lf 1728707) (lf 1728707)) (node (lf 140753864818904) (lf 140750105968652) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 117110136283283) (lf 1144016568860000314) (lf 17181409374) (lf 117110136283283)) (node (lf 34638441930791) (lf 8412526040109193527340) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 1144031961552781398) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 103364831641620) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 954849988058529820) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672815) (lf 7516635182) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 1022431474555158548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 1153035863883120662) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3473791) (lf 104464342827070) (lf 188423)) (node (lf 7046897705) (lf 1135024762163740700) (lf 7046897705) (lf 7046897705)) (node (lf 15906513037) (lf 9372080995515052818484) (lf 15906513037) (lf 15906513037)) (node (lf 958547) (lf 140752723673156) (lf 958547) (lf 958547))) (node (node (lf 113810124972175) (lf 117656804573230) (lf 140750106263600) (lf 113810124972175)) (node (lf 7583703085) (lf 8412553054010376405022) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785941) (lf 8486529196882861523002) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224719037) (lf 720660612304289806) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118208171532435) (lf 1026937269984591879) (lf 1153049061244076102) (lf 118208171532435)) (node (lf 101716906541208) (lf 837764095133827116) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353237) (lf 1144052852273938528) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 1153022669609173012) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 1026915279751708700) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 113257214492718) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1022424877887946778) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178833) (lf 846777895350632474) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253511) (lf 9060483100) (lf 990906277968969808) (lf 1253511)) (node (lf 12550774955) (lf 774706000413687838) (lf 12550774955) (lf 12550774955)) (node (lf 52232104534031) (lf 963886874261880886) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389566565) (lf 720654015100207116) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 98964972765236) (lf 1153042462697816112) (lf 11879456911)) (node (lf 12148170899) (lf 9371900839435329765406) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721043) (lf 963883577471844430) (lf 52232775721043) (lf 52232775721043)) (node (lf 17181958334) (lf 140748226936846) (lf 17181958334) (lf 17181958334))) (node (node (lf 14563877015) (lf 125351037239303) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221082) (lf 963864884700430380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 1022408384273760268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359023) (lf 720660612841160726) (lf 3359023) (lf 3359023))) (node (node (lf 11208532131) (lf 139646432821276) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 7516979246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411)) (node (lf 3318163) (lf 990882088713158692) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 936845490254381104) (lf 286731)) (node (lf 6641602578041397330052) (lf 138546787041308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 837768493180338228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 103365905178672) (lf 1941733) (lf 1941733))) (node (node (lf 10403029131) (lf 1144001175697211422) (lf 1153049058962374692) (lf 10403029131)) (node (lf 130304812916909) (lf 86868935163934) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716473473078722576) (lf 126451354222646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986798647) (lf 1044923083876270092) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 138547391594550) (lf 140750643232836) (lf 12013756563)) (node (lf 134702591025317) (lf 927836086473179180) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1135023662652194900) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 1153030365788028942) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069837) (lf 138546787516423) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 963869282075574318) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076771388835266596) (lf 1022424877082640398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 855787293360242710) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3219847) (lf 108864268927046) (lf 1597587)) (node (lf 126455112851590) (lf 113257214492700) (lf 126455112851590) (lf 126455112851590)) (node (lf 14027399365) (lf 963869283820683316) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 17181728956) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 1144008872278605868) (lf 846777896827027504) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 954849988058726430) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51133264076869) (lf 954865383100809274) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753059381432) (lf 1153042460281896972) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7822230218758660702340) (lf 1026933973664432206) (lf 936853182406590526) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 837764092583657516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787611) (lf 9298194958719975735382) (lf 14832787611) (lf 14832787611)) (node (lf 3326231) (lf 936836693356052500) (lf 3326231) (lf 3326231))) (node (node (lf 10551816850382935736334) (lf 1035914782559158300) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819316894) (lf 954865381221548078) (lf 12819316894) (lf 12819316894)) (node (lf 108203214782563847118798886) (lf 1022418280549646358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 792721505682587674) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 86870344319004) (lf 936856485370658884) (lf 1237127)) (node (lf 15637749927) (lf 7516979228) (lf 15637749927) (lf 15637749927)) (node (lf 129757137731780) (lf 102261024309302) (lf 129757137731780) (lf 129757137731780)) (node (lf 974899) (lf 1044959921408114758) (lf 974899) (lf 974899))) (node (node (lf 927820697673220230) (lf 8926396462) (lf 1153025970023153712) (lf 927820697673220230)) (node (lf 97318323159184) (lf 9371783745845017919518) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510599237781) (lf 9298194943326812946490) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153060609204256988) (lf 747685508603494414) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963857191877664902) (lf 116557293158484) (lf 1153049061915164752) (lf 963857191877664902)) (node (lf 11585104751532957843482) (lf 9297996777246626889772) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 1144039658134306916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 972880883537870868) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187414) (lf 1144008871808172060) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1017928977795809475) (lf 1026937269984591918) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 13282160193960214593576) (lf 124806919094328) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539285) (lf 103364428546074) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1253509) (lf 139647037456412) (lf 990910676015480920) (lf 1253509)) (node (lf 837764100167843978) (lf 7600833264370896437278) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644899552838074382) (lf 1135023662652096566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 846758103201513484) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 98964972896308) (lf 936852088934760504) (lf 14026940557)) (node (lf 1482805) (lf 1035914782559698974) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 1035941170838765646) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249059068) (lf 1153012773601722382) (lf 17249059068) (lf 17249059068))) (node (node (lf 12416458905) (lf 7516979207) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 1026915279752134700) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457348696) (lf 1022421578413490188) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522863) (lf 792721505414152214) (lf 3522863) (lf 3522863))) (node (node (lf 12013854883) (lf 954862082686615580) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1144039658134208558) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1022424878559035428) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 792724804620124198) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1044931881311469616) (lf 1138821)) (node (lf 8412526040113757855876) (lf 963872580610506780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 7896134304032744914996) (lf 5973286983) (lf 5973286983)) (node (lf 1941677) (lf 1022431476434206768) (lf 1941677) (lf 1941677))) (node (node (lf 11476885643) (lf 94566925910060) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 130303739076749) (lf 6862999530218191224862) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 139646433361974) (lf 5839167571) (lf 5839167571)) (node (lf 17248985273) (lf 846773496364531724) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190509587) (lf 927843786880041018) (lf 140750777450566) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 1026915279751725100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 1035944470044786772) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 140747018584078) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873654419468) (lf 1144052852743716988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523341855) (lf 1144013269854748718) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 1044959917650018318) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 990895282181603350) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3441021) (lf 12617777246) (lf 172037)) (node (lf 3288670247) (lf 116554675683356) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1135006070466150452) (lf 15638077641) (lf 15638077641)) (node (lf 62129454063665) (lf 1044959920871243838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 102263507337262) (lf 855787295105073200) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1035914782559354910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 963872582355566650) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 6493920524759159963662) (lf 2072701) (lf 2072701))) (node (node (lf 47832447000599) (lf 113257214492679) (lf 140750239809598) (lf 47832447000599)) (node (lf 1515577) (lf 94564442882092) (lf 1515577) (lf 1515577)) (node (lf 14765670554) (lf 125351842578528) (lf 14765670554) (lf 14765670554)) (node (lf 3391773) (lf 1044923084413141012) (lf 3391773) (lf 3391773))) (node (node (lf 88521357615255) (lf 94561087356956) (lf 88521357615255) (lf 88521357615255)) (node (lf 17047216286) (lf 1035930175722176558) (lf 17047216286) (lf 17047216286)) (node (lf 128108608413863) (lf 1022425977131155478) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 972865490777735194) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598023) (lf 8925855772) (lf 1044942876427747396) (lf 598023)) (node (lf 12416589993) (lf 1135032458745249820) (lf 12416589993) (lf 12416589993)) (node (lf 129757137633420) (lf 1135009369000722486) (lf 129757137633420) (lf 129757137633420)) (node (lf 2007267) (lf 1044959922079203408) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 139647037456430) (lf 7674737344151785357360) (lf 1140973581)) (node (lf 11879645328) (lf 927828392173748254) (lf 11879645328) (lf 11879645328)) (node (lf 121510330671253) (lf 9372080998813587701818) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 855771899660582926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825410071) (lf 117656804655190) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559979) (lf 8412643133699505373228) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 9372081023002843512934) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 140750106034196) (lf 3227943) (lf 3227943))) (node (node (lf 88521290481808) (lf 113254932529180) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 1144030862041055278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 124807724400708) (lf 15638241481) (lf 15638241481)) (node (lf 3178841) (lf 1153042461221421082) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 810734803271188510) (lf 1044956070567280732) (lf 1384593)) (node (lf 11068532859376786292748) (lf 8412490003615593103390) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405532684431) (lf 1035945568885194806) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007253) (lf 720660612170072076) (lf 2007253) (lf 2007253))) (node (node (lf 7674638256168252850316) (lf 102263507337270) (lf 140750106329144) (lf 7674638256168252850316)) (node (lf 11363716797751741530148) (lf 1026907583976079390) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511405016791359471638) (lf 1026933972255146062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 792711606051405838) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1035953267681312868) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916332548268) (lf 1144008871808598060) (lf 103916332548268) (lf 103916332548268)) (node (lf 827491) (lf 1022435872064864268) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 936836693490270230) (lf 3375413) (lf 3375413))) (node (node (lf 55528894308389) (lf 1035926877187244060) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 138546787516462) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 140752723410980) (lf 1958115) (lf 1958115)) (node (lf 3539297) (lf 882796797167697958) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 936849888300892216) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 102262098051100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 9371873829932193398836) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 124807187726392) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 954857684640038917) (lf 855787294433984550) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 810734800788160542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 8486430117691059191866) (lf 14295916691) (lf 14295916691)) (node (lf 17248887001) (lf 855787292689154060) (lf 17248887001) (lf 17248887001))) (node (node (lf 83418980732527781374738436) (lf 1035930177937129530) (lf 118759873036376) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 7600869300864496861228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210304249880) (lf 9372081013107238862932) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277077) (lf 1153006176934510612) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915351) (lf 810734797835190300) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576082975) (lf 117653515976750) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074085041039229124) (lf 1022413882368851988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375425) (lf 1153025968278323222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3359103) (lf 891817190561988670) (lf 1220741)) (node (lf 3825541157) (lf 117654187327516) (lf 3825541157) (lf 3825541157)) (node (lf 15906513093) (lf 1035926877858742324) (lf 15906513093) (lf 15906513093)) (node (lf 13577312605488510795824) (lf 1022435875822960708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723245044590043142) (lf 113258757996590) (lf 972880885416919088) (lf 81605370723245044590043142)) (node (lf 3288719401) (lf 7600896314765679738910) (lf 3288719401) (lf 3288719401)) (node (lf 121510599237843) (lf 1035930175722487866) (lf 121510599237843) (lf 121510599237843)) (node (lf 1711436586065690716) (lf 7010438366023221690382) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 1153035867104346182) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 1144008871808253996) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 1135033558256894048) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359007) (lf 846773496901402644) (lf 3359007) (lf 3359007))) (node (node (lf 105014166282391) (lf 927836086473162780) (lf 105014166282391) (lf 105014166282391)) (node (lf 21475344432) (lf 954876376337989678) (lf 21475344432) (lf 21475344432)) (node (lf 1044962122311188646) (lf 124805308432410) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3195211) (lf 846766900234190874) (lf 3195211) (lf 3195211)))) (node (node (node (lf 598041) (lf 102263641554972) (lf 108862389338182) (lf 598041)) (node (lf 3154485291) (lf 1144040757645852700) (lf 3154485291) (lf 3154485291)) (node (lf 44535523139599) (lf 113256140750902) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859763) (lf 140752723869788) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 954862085975212084) (lf 936845485825196080) (lf 5435957261)) (node (lf 3959857203) (lf 8412670147600688250910) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 9371900865823608832078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 115457101795695841518534718) (lf 972865489972428814) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5973155865) (lf 117656804786262) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 954857685445673004) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364353055) (lf 1022399588180606988) (lf 69825364353055) (lf 69825364353055)) (node (lf 3375405) (lf 1153035863748902932) (lf 3375405) (lf 3375405))) (node (node (lf 88521290481808) (lf 125351036829724) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377182403) (lf 1135024762163740718) (lf 125908377182403) (lf 125908377182403)) (node (lf 893027) (lf 124809335013468) (lf 893027) (lf 893027)) (node (lf 3293529) (lf 792723705108496420) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646761) (lf 954849991481524254) (lf 140753058922600) (lf 1646761)) (node (lf 97318390292621) (lf 810734797835321374) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855844044942) (lf 125351037239350) (lf 130855844044942) (lf 130855844044942)) (node (lf 16980549813) (lf 792721504743063564) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 117656804573238) (lf 1153049060304551992) (lf 1812127763)) (node (lf 101716973740197) (lf 9298194927933650157598) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1144027563506401358) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 936852086116188174) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776331) (lf 1144039658738401380) (lf 102815008776331) (lf 102815008776331)) (node (lf 1135011022429913260) (lf 1035922479812231212) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022398488803180558) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 1044923084547358742) (lf 3522869) (lf 3522869))) (node (node (lf 88255274414891845003001860) (lf 102258474139676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 963869282075590708) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 1022421580158320678) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 91270203293734) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286727) (lf 3539303) (lf 855780696961564720) (lf 286727)) (node (lf 99517413531813) (lf 125351036895260) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 1144013269854765108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1022418282294476848) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812062219) (lf 86870479208478) (lf 972880884611612708) (lf 1812062219)) (node (lf 97318390243469) (lf 963857187447619614) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 125351842578486) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800663) (lf 972865489838211084) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 8926396470) (lf 140750240579646) (lf 10403111059)) (node (lf 103916265447589) (lf 810742494416715820) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761685827734) (lf 1026937269984690260) (lf 118761685827734) (lf 118761685827734)) (node (lf 3244301) (lf 1153025967741452302) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 1144040758250029158) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 837768490630152238) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 1022413881966198798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 7010555464011580047382) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3252619) (lf 140749837697080) (lf 1335435)) (node (lf 92370185240710) (lf 113256140750876) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027399367) (lf 9371900851529957670964) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 124807321976894) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940491) (lf 94566926385196) (lf 1153025969352065062) (lf 9731940491)) (node (lf 26941189316623) (lf 9371756724247253647390) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 954865382027067450) (lf 1728659) (lf 1728659)) (node (lf 140753864818872) (lf 855760901323079692) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 117110136316053) (lf 1144016568994218042) (lf 140753059151976) (lf 117110136316053)) (node (lf 34638441930775) (lf 8486313016404165951532) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368585) (lf 8486529212276024311894) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 855771900063236116) (lf 3227927) (lf 3227927))) (node (node (lf 52228882882575) (lf 963857187447488540) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672799) (lf 138546787041326) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1153040261929697302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3506559) (lf 1044939577892864062) (lf 319495)) (node (lf 11342766245) (lf 1144031961552699420) (lf 11342766245) (lf 11342766245)) (node (lf 15906611397) (lf 927843783054671926) (lf 15906611397) (lf 15906611397)) (node (lf 958515) (lf 1022431477910601798) (lf 958515) (lf 958515))) (node (node (lf 113810124955787) (lf 8926265390) (lf 7969849220534656024624) (lf 113810124955787)) (node (lf 7583703081) (lf 8486340030305348829214) (lf 7583703081) (lf 7583703081)) (node (lf 117112149942421) (lf 1026922977138868282) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224653501) (lf 6493947546356924235790) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 711652314142883974) (lf 116555749425157) (lf 972891875030270032) (lf 711652314142883974)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 1035953266137808996) (lf 2072797) (lf 2072797)) (node (lf 3195173) (lf 855787293226024980) (lf 3195173) (lf 3195173))) (node (node (lf 105014031999119) (lf 1035922479140667420) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 1135020364117164078) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 124805576917028) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244369) (lf 855787293628678170) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 126452897726492) (lf 114359947477072) (lf 1384583)) (node (lf 11611234443) (lf 6641602572536254922782) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 116554675683382) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566549) (lf 6493893502061884063756) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 140749300285488) (lf 14026940559)) (node (lf 12550824099) (lf 963857188119035934) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 9298122896727891165262) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754603065534) (lf 1153011674090078222) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10805780629) (lf 126452897726560) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844155546) (lf 8412679162496524402732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690018385) (lf 1022413881831981068) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408175) (lf 846761402407534614) (lf 3408175) (lf 3408175))) (node (node (lf 11476967587) (lf 98959670804508) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 138546787385390) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 1022413883442593828) (lf 909355) (lf 909355)) (node (lf 3342687) (lf 90170691665956) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 972874287273410608) (lf 548875)) (node (lf 8412490009117514285188) (lf 139646432886812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8486340042399976734772) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1022421580829409328) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 1144001175831429150) (lf 6789194543922755797030) (lf 11476770955)) (node (lf 130304007577741) (lf 1134993975837835294) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448465) (lf 1135033558256894006) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 140748226920460) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 138547525812278) (lf 972886383780364358) (lf 14161240211)) (node (lf 134702591025301) (lf 954857684640055340) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 1144030862041153620) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 1153035863346249742) (lf 3244303) (lf 3244303))) (node (node (lf 51129237020685) (lf 138547525812336) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341879) (lf 98962489376814) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 1022425976594284558) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 891816090379272214) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375485) (lf 114361827065936) (lf 1597603)) (node (lf 126455045701766) (lf 1135020364117164060) (lf 126455045701766) (lf 126455045701766)) (node (lf 14564270277) (lf 9298122882434240004148) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1022424880303865918) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 98964972404782) (lf 7010591507102250238000) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 963857187447685150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076821) (lf 9371900854828492554298) (lf 51133264076821) (lf 51133264076821)) (node (lf 1024123) (lf 140746884366348) (lf 1024123) (lf 1024123))) (node (node (lf 954862087049461892) (lf 1035941173053407310) (lf 1153040264614051902) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 927836086473244716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1802450) (lf 1135024762163953750) (lf 1802450) (lf 1802450)) (node (lf 3162395) (lf 972865490375082004) (lf 3162395) (lf 3162395))) (node (node (lf 10551960982613777399830) (lf 86868935032860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17047216314) (lf 963872580610506798) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 124807187447830) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 103364831690778) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 86870478536732) (lf 972885282389688388) (lf 1368199)) (node (lf 11879653541) (lf 138546787385372) (lf 11879653541) (lf 11879653541)) (node (lf 120960239304844) (lf 1026922976333217846) (lf 120960239304844) (lf 120960239304844)) (node (lf 811059) (lf 140752723689542) (lf 811059) (lf 811059))) (node (node (lf 927828394321764486) (lf 9060614190) (lf 7674728336952530599984) (lf 927828394321764486)) (node (lf 11879678120) (lf 7822347315643144585246) (lf 11879678120) (lf 11879678120)) (node (lf 134704738771141) (lf 9371981919621785370682) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609204256956) (lf 792721504877281294) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 963857191810515078) (lf 1135023663256404052) (lf 140751984640088) (lf 963857191810515078)) (node (lf 11585104749883086422042) (lf 7822347323339725979692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 9372081021903331885156) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326245) (lf 990895282047385620) (lf 3326245) (lf 3326245))) (node (node (lf 855771900802187406) (lf 98959536537628) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 1035944469373550638) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 12617777251) (lf 15638257893) (lf 15638257893)) (node (lf 3424599) (lf 140750106083354) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384581) (lf 774706006386376734) (lf 118757993988184) (lf 1384581)) (node (lf 1417261) (lf 7822194193255813709854) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1144030862041055286) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879587985) (lf 1135006071070359604) (lf 972880885953790008) (lf 11879587985)) (node (lf 31339638579221) (lf 86868935573534) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 113257214640206) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 846773496498749454) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 9060614240) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 1035922479141093420) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457348688) (lf 1022424876948422668) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 828750302433181718) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 963869282075574300) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 126451354222638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 828753601639153702) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 140749300826160) (lf 1204357)) (node (lf 1368103) (lf 102261024309276) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 927840485727911988) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 1022435874480783408) (lf 1957999) (lf 1957999))) (node (node (lf 765696608578928779) (lf 837764097616855084) (lf 1153018272770555942) (lf 765696608578928779)) (node (lf 130304812884109) (lf 7600869293167915466782) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 1144052852273938486) (lf 14430150867) (lf 14430150867)) (node (lf 16443580633) (lf 1153018271025725452) (lf 16443580633) (lf 16443580633))) (node (node (lf 46731190542357) (lf 963872583899070522) (lf 990906279848018000) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1035922479140683820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 9371981933915436531796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178773) (lf 1153049057485979662) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1144052852877934716) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 102258474139694) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 140752723230734) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 103364160110614) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3473789) (lf 127555966599272) (lf 303109)) (node (lf 3825541159) (lf 116555749425180) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1144013269855109172) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510992464) (lf 140752723623998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81604190059559036492267526) (lf 113254932529157) (lf 882808892869345328) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 86868935229470) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 9298122885732774887482) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020088513050675347548) (lf 1153002877996924942) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 47832447049751) (lf 113258758275150) (lf 1153035866970128452) (lf 47832447049751)) (node (lf 3825655861) (lf 1026915279751790636) (lf 3825655861) (lf 3825655861)) (node (lf 1720474) (lf 1135032458745249888) (lf 1720474) (lf 1720474)) (node (lf 3473693) (lf 140748226986004) (lf 3473693) (lf 3473693))) (node (node (lf 88521357615247) (lf 810742494416699420) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325425) (lf 102262098051118) (lf 4228325425) (lf 4228325425)) (node (lf 131407143297191) (lf 1022431474689376278) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 990879889287249946) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204817) (lf 9060073500) (lf 140750643003460) (lf 204817)) (node (lf 15637815465) (lf 1144039658134208540) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 1144016568389681206) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 140752723771472) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 98964972421172) (lf 891809489551409200) (lf 3288473615)) (node (lf 97318323159184) (lf 9298086841542593069086) (lf 97318323159184) (lf 97318323159184)) (node (lf 134705007206549) (lf 7896161339924160348238) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 882793497424855054) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893719) (lf 1035945570965700694) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 927836088755142700) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418639) (lf 1144052852273938544) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 8117423157731438084116) (lf 3260711) (lf 3260711))) (node (node (lf 88521290481808) (lf 116553870065692) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940565910847266820) (lf 117654187327534) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638241449) (lf 124807858618438) (lf 15638241449) (lf 15638241449)) (node (lf 3211609) (lf 140747823890458) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 810734803405406238) (lf 140752253616220) (lf 1646737)) (node (lf 11068532859376786243596) (lf 774706004842872862) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130855844044998) (lf 117655261069366) (lf 130855844044998) (lf 130855844044998)) (node (lf 2007221) (lf 1153006176397639692) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 113258757996598) (lf 1153025970560024632) (lf 1204243)) (node (lf 11363716797751741530132) (lf 9298185920734395400222) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 1035941171509903438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 1153018271159943182) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 125353251962980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1135011022429913260) (lf 1026915280557473836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 124803965763596) (lf 843875) (lf 843875)) (node (lf 3391797) (lf 972865490509299734) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 98963563118620) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 139646433361966) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958059) (lf 1022413883576811558) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 891803996422455334) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 972878685319921720) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1135009369000722460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 7896161325630509187124) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 1022421581366280248) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 954857684640038919) (lf 936852087726800934) (lf 9887580933094851559428)) (node (lf 8707709976289488486540) (lf 8412526032412612132894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 927843785336537146) (lf 1761491) (lf 1761491)) (node (lf 17248886969) (lf 936852085981970444) (lf 17248886969) (lf 17248886969))) (node (node (lf 83418980840614172431630340) (lf 102263507779642) (lf 140751985410136) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1035945568885276758) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293461) (lf 747685509006147604) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870927) (lf 86865042718748) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 6442893358) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 103364025933844) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408193) (lf 891795195900248086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 3383707) (lf 936853186835775550) (lf 1351813)) (node (lf 7046766629) (lf 1026938369496236060) (lf 7046766629) (lf 7046766629)) (node (lf 14027366541) (lf 9371981916323250487348) (lf 14027366541) (lf 14027366541)) (node (lf 13577312605488242360368) (lf 1022438074846249028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723245044522893318) (lf 116557158711342) (lf 990895283926433840) (lf 81605370723245044522893318)) (node (lf 3288719377) (lf 7822257243650597011486) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 102262098362426) (lf 119311307530437) (lf 119311307530437)) (node (lf 14020088513050675347548) (lf 8117243010447808053262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546408279848181766) (lf 963886877550231636) (lf 972886377472131142) (lf 84023517546408279848181766)) (node (lf 11511025036863824265240) (lf 7600896322462261133356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057693) (lf 1144040757645852768) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408159) (lf 7674638249566820237332) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282383) (lf 954857684640038940) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021652528) (lf 963883575726948398) (lf 175926021652528) (lf 175926021652528)) (node (lf 1071983720075411622) (lf 1022413882771505178) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359055) (lf 6789194537325686030362) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598057) (lf 113258757996572) (lf 1044943975939375174) (lf 598057)) (node (lf 3959791659) (lf 138546787516444) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1026933971449659446) (lf 52232238784583) (lf 52232238784583)) (node (lf 1728691) (lf 127558583386206) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 954862082686615559) (lf 1153035865627951152) (lf 5436219409)) (node (lf 3959873587) (lf 8486457123895660675102) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 963883576398102606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358887615) (lf 990879888481943566) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268893333) (lf 1135024762902249558) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 8412670155297269645356) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 1022401787203895308) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440941) (lf 8117540251321749930004) (lf 3440941) (lf 3440941))) (node (node (lf 10805772432) (lf 126450682675228) (lf 10805772432) (lf 10805772432)) (node (lf 14295834821) (lf 1144031961552699438) (lf 14295834821) (lf 14295834821)) (node (lf 1007725) (lf 15235022942) (lf 1007725) (lf 1007725)) (node (lf 3342681) (lf 103365100175396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7379454317793767374980) (lf 963857190736281630) (lf 8560036937906308562980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 86865042849822) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855776862350) (lf 7516979254) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443547861) (lf 828750301762093068) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 9060483126) (lf 936853188714823742) (lf 10134659219)) (node (lf 101716973740181) (lf 9371981904228622581790) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 963886874932985940) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 990895281644732430) (lf 3293449) (lf 3293449))) (node (node (lf 10671579275) (lf 126452763590758) (lf 10671579275) (lf 10671579275)) (node (lf 138551150149804) (lf 9371981911925203976236) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859747) (lf 1022399588314824718) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 140748227002390) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044227608580) (lf 113254932594716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486173379) (lf 98962489393204) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194661) (lf 1022424878693253158) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 1044926383753330726) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p41226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c2938c6f5105e1ae2937c79d077949b619a83c0a4d706145f792688db71ac436d526984d606141b4526780ee01ec0eb52658c4e1b6a931c1d920f54986357860905721af492fc3bd24bb20c4419879e8fe31a2436c46f18de21fc292dc1d920e54966083814ea4af186c34486d4a4ab1434279449b8936127401842d387561ba2167c2d300ea0b3a929c0af08f9494631486b10d120e9436b46b78d621adc927c76d24954936201847f08ee039c064524b8d621a1431086d68b5f15dc2d752498af618bc20185be8d83199c3605247849a091c2cf42298af615fc114480b8dea202c2f65245858a18e2921c5c30b59490690e8842a47f15f42bf8030a47b1a1c2ab86d4a47705e40be8030a47318e491bc8311066205291ad165102548ce301921b0c721d9441f8812a46318547ff522f890211f2916c61b24571ac436b5229858a18f2913c60d0bf548962bc86790c16167a911c1ed045d48862bc860f1ffd487e15d863c8edb481441e46f38de61db23b4c769243b20a4400521b84ba0aec157480d901a17b290cc3ed0b5d485e401881b0fa1485607582d4a4270b7c1a452118bd611aa907c26105be0d42906c49509e1455624c91548dab1ac436a520b8a7214ba904c67b0d99481e13082c1055d481641f882e8ed7206c3b552038ed6206c4224227809e089a900c0610f161bf640886fca3ff0f1c20345b3809e16cc114431f807e091c0f28210862b0c5432c831ea3fb03bc0ef40ad80760a2c05651fb893e14c28fcc105020619828fbc2e106c547d601e86750cee04c28f9c65f0a0147c601e816900fd47be2da842b23ad47b63408318a3d7079410751e98cee0c628f3c3190d06164c1f251e5a07a105c82350558492091c14d504da09a415420c9068a3c7375c2098dd8a097412c82f841120a9412e20b841d209547861af81eb04d94136210841d2099477e212842708993ffe13285fa9fd318bc2fd4fdb9fb63ffc1198fe89fb708e411f8fdaa3af013c8eb51dd809e092c03f51db820204a28ecc10102d204a28ebc22b005e10228eac051085601fa8e9c5cf0421474683e863520d5473e14582d6a39b15ec33051cb852246ea8e4c345238f19dc18e51c582020c2c09451c3a376470630a829aa37f0d5c0c351bd81d207528ddc03b01591d1e4168746a36f091c8db51b982da07728dbc04f03ca08aa001c04f049208b2000c00f0006000403083ef0dee1ece41587b2a36b182c33c86cea36710d403f51b1a32e1afc8ccc82f0dea1e3c40f83490bd2194a8cbc5dd0bc6194c1a49175904620a43c94cf781fe04ba4bfc0730a551e4624a850d09e11cfe52c873f15f6354c358897f0702323434491971a56153436c88410dde1e448cc86b10a9a1b6441e86f5105e33dc6a891750fd214cc2a28d15235f14342b65199870205cc0c08ccb05be0d2a8cbcd530e7e2bec52c897f191a0e04358849f22da05cc0c08ccb0a5e0b7c1a5878f0dea20bc67b85471aa1457e0bd817f0061456641f878e9c6f1ac416f868906a245f436b4d47a31e15aa67bc53f1a8d2fbe32f853696fb09a413581db83b614da4bfc73f15f6354c4bf879d0dea1e3c41e8b7d232e457a5bec6b102e60604665838923320d2c2f3864d0dad25fe39f8afb1aa626044bf8b7d19960e248d7817b02fe2fbc2a8854d19ee34ac24f91590dda38dc883904906f206d433b86610a120b8c8d5c3fd006145665f78d530a8e45625f7cd530e7e2bec5be8ccb235e05cc8d58beea35f354c1c491b1233646bc8cb91030d9244c28bac5390a7a45d28d8cd530dda46be8cb9134a353151c3664b7d83022fbc1c991ad23522df4132836aa35b0ae41de515f8d62457a8d5c6b1073e18a413086db22fa0d328d4c2e1187a32341c791a7866e0eea8d2c0af039d468e170831ca34314342b5459d8af216728cfc5f30da1467639388270e1d466e29c8532a3331ac41a4834d0c9a05cc36c91978a9a45b469551958c221b4432b8534a327097c1a6519190920ef43d2c6f30f49463e8b287e88e7f354c39f8555032e46360ec9034a31719c430886d0a31304dc0d751878d7a178c1a4518387b600c26a3d16316fa1aec35e86630cd2199433385fd187a351c68a9181841645de2bc83e30b4945d68c28d14a2e319a430486b88e7f354c8b88d530d621cfc66591770dea1e7441791811aa245d48c15185893214d28c1c6bb0d7a19a43048c3d06da2df28c0c36f187a0eec19b8c8ca2ef20f46a985550d621b643448c8c8e7f1cfc6a8917714b145fe35886d90db6190c2ed86b8a2e70d2c3239172a2ef155435881750a7e45dc37a882f0d76190c32386d9069645f6420917b90661e428bbc6b10f1e20f41a5864d0db11cfe35891770f1e1e4437a86ef0fd21cfc42085550d621b643438d2b14b205d40d78133093e140c297850b0a7215b28bcc2dd069145de8bb834d0696097c16e8b7d06e630f28bbc17514b145d629f8a58a2e70d342f186b8a2e30e9c64647c58e1620ac3e2516f830245b624f8536901b20cc406516b878e1094339867507c945a615c862907260ee436b91678f3a459641f883ca2c7182435e51618cf61b428afcc8d0d121b641d28beea2bb14d432f8368a2b7127c29751598a9a14bc24f8d2aa2af14d40edc4a5094e00c20ecc1d900e6076a8aac5450a5d454e039807905ad) (q (ReplayFast.packedGroup 6 0x1cf641f873c8f5f20443d7475790221d5a3a5c8110e951c2640887088e23204438847b790221ee23d6c8270f591d5641387548e4f209c393471b904e1c6a3d3c8270f6d1e1e3d387868efb1e9c3be47638f4e1d8a39dc7a70e751f4e3f987d28e871fcc3a147398fe61ce22f6c81b0bd91f9640d88188ef320a43bc47cb90521f2a3cdc79b0fcd1ec63cd87b08fbf1e6c3ef47c98f361f223ddc79b0f751ef63f288088ee31f943b847598fca1d623a6c7e50e9910e641684388f5720b43d5475190561d42329c8250ca51c0640f865288731ef421c40618e02018237fc6ff00c11be637c80608def1bdc03052438c3215dc92152658d6249921a4c6b306910d46359835086971acc1a5434f8d660d3a35fc6af0d7d1af635786bc8dbb1ac436e45898aea16222c5c5750b1516362ba858ca65315f499452b9809a4ae2946c04b2519488e02792228b6709242d95355848e089a056c0eb0159491e2bc9246a3ff01448ff5259809a496291ec627247947ae12391eaa3c302548f051d9807a47628f7c24d23dd476e01e91daa6a702348e5422b809e08aa117c04f045d10260288408881b0144206440780a2101a202c0510809102e028840a845b013c116420f807e083a8cac547232907c62bf81f0879b15f41e6412f807a04ba095c03d025504a601e8128819b012c06640d1809603422dfc57b0b7d33de01e8cf6829301340a4414b809a052a0a7c04d029d0536026814c819f012c06740c980960322065c04b019504b601e812c828f01340a34131807a04c22cfc5790b3d168e2bc85a28b7b15ec2de45bb8af616ea2dcc57b0b71083601f820c842b00fc10a4211807e0842109c03f04250f9602083e4a2e31abc8b845a18af216822d2c5790b494c7601f931c8453013c114516b808245aa9a8c0c9012617ea9a7c06102361c6437c4b8197020b041628b1897032fd415c8b80a69b10242be83cb0cc14d2e7398f1903123d929a4c66102224d1a135c5f904d609a433084a38942128c01853478bf2025c91f5345a12242b41948f84a687195435253418ce615e42cf86a704a24c9299fc60703ee09ca996d32d00a2141a99ec57f0bf2084414e533b8cea14a435453398d0a1a1c69653379e0e0a9c8535335a66a15442a68ce6a66b33c42ab8d22a667140c998c6570d514cbe33a85210d514ade01492b6a65b141c28183cb080d4cae0b781dea65310a421783cca64f1964992c6a50d4e05c41a253238a4a141a990c6750932198298fcfe71e660bc48114f2b9e5a3acc2308f2aa63b019c0108210a6373a0c793818f20854c66782912d08c244a298bd03d1daa118481f53159d8a39940c48eb2a6273edc7bc81991dbd49c63579270a62315dc312868d26214a66130928f873e4a62418d28f10614c4610d85aca53318a43c7c6af25311bd637a878ea61f195c27d86a8a61b199430286b98d5e1ae2985c6af0c0a199435c883110661e7c1dd477b8ef61d8640d8760a613422c7aa82f121e94c1e3c18834a60b36646b09303831236f2980c3ed1c954bfe3028665249d4bf619a83baa5f700f401f867723454be67d68f21031239f297bd16707754bd613092948d771abc35d517984c245e2979c27b0bf54bc679b8e8f03123eea94cc6b9240b481494c47c390361f0a977c393071222d2976ce8103123eba938d2710f1d4bae41d87a50771493e357924f0d711d7e0fb875ea5d30bac33052e785c20b6449186b304c20e5c1a447fb8ff6206c3bd47f984be4a523afc66d0aea181c15c825d0b1209cc3fc88290ebd200615c8800a5cb0b6c19b832ea5c71dac3ca52e19da20bc47595175a2ea194a3b2c83f0ec94b7e0fb8deaa5bb161473152bfa57e018296dc061257e029296cd1590f39200612e82ae8f83200441487c0907b20f441f87e90add4b5e2908500a5ab206c3fd52d38c4216aa37dc8270df601824bec06112fa07e2968c6650c0a15d418d81f30b121ae4967c7f9105220d2966c16300fd4b2e27e81d0a5934ad495986a8a58f1f54391c82b0e454ace0b692b2904320cc4108652a58b13ac49452c38fae1c664168718a583106c28e52bf8e0a1be295ec7710fca1c4a95dc0f902754ae60b28146a56f102423f478390521e0a90bc66d104720a441186528eef20cc3bb47d9904e1f62385c82b0e1513c634584f1242e16aa382c82d0e094ad60b792b381de01fa958c4330d494abe078807ea55b1c14416872492fb1d1c37c46fd80c21bf43ed4749904e1d224bdc97b12fa01fa955c0e700fd4aa68b383b8a54f05c403f52a58c621ba2951c53f0add4a8607881dd00f61242371c62d0dc54a263479288a4131514904529f81de07723e7c8290f9d4a76079807e8f331e9c3cc48039036200a909c6b30736484a94dc2b905614a6641e878f0daf1ac436b864d06914a5e8ac882ea52b1acc1c19212a52748fc2fd529183b2378a914c60324514a3e41987ea8f7f20fc3df52198aee4862946c0e501954a2e32d8534a51304dc199528787da16aa942c65905ce136c1ec8030a507170c31c5281886201fa8aec4990a8614d28abd15722b91cbe415872ea4ff1bf4030515784d209ac8ab478d8fca1e3237ac6f50eb9203e30d86d48bdb203c2f6527d8cae14ba93dc137016a06ca93cc6af0d0e1b6293bcbef06d549d62528030a4e7126429746ef8dde) (ReplayFast.packedGroup 6 0x19641b4545f8eda1af2a2ec76d0d75516e286811928b3125425c545782c20532a2ac11b28a71c6439254518c521b72a27c1991da951363bc82f6a89719bca24c33705b6511e08c82f6a8630e34a1853758cce4dd2a22c7090e39510e1c68114a88301cc16a543f8c522f92a18c1370d1e50c2a1ec7ed0ad950ee33886a4a873184c1b886cea86f085c1595435820e0522a19c39124c150c619b82db066150be105831aa85b211c41c86db0db2176c32186bea8571a0c33054298c5e100c2dc542782322982a12c1f70cda1622a11c3a70fe150861d4941f8c521b6aa0ec6670d75506e33e86cea83319c4354541783ee0bd2a0ac6050c122ddaa09c20b063909ae170826b23ed504612782d4a81f0d6433053778d024ddaa06c2a108921692a05c6810b3950263399246a80f19a49ba5405811600c2a01c6690cce308aa00c6690d7d4ffe30482729a571a343478d2aa7fb057c0a353fb8416167a9fcc21b055d4fde9209310a7eb15dc3468822a4f718ac93d53f38b8216ea223c4470bf5460633f9180a7e3082c2d253ef8cd21aea9f6c0b50c560ac29f5c701105d4fa637d870ea4ab04dc347849524a94f9e16f834aa7cb05940a653e381d211429f0c77d0ca54ed6125822ca4c701d403c81d6956f17042cf4115956e498c08a93b518fe15543758c94a52706140c1835f25254ed69da915502294ed663f8c6b022a2adc9f08c950a8e14bc24f8c77072a4ed49e853e1822a1bac93153db8cea13729dcc2b907714eb624b84dc822b0454939854302294e7e0ba834aa4b70b8418c41ad8aba4ee208acc9318d631fc29d81150cce2adc0d6854f18ee45b40b9867718061aec41c8739275906b66498c6b18fe14ec08a86570cce498c55b8693273e06b463b86bb0a0620bc099873d035e24260b9853685270a4c2fd490582c2051a08ac115192631ac55b8c7f120a14ec92d49058a9e456c63b41ad87222e9208acc9318d6199c29c92630d7620ec3d288390de21ce4417873d156e31fc37689051212282c0ec93db0a9e154c63b8c610c6245b437481730702064c0c883bd0776045408c81170482036c19f87890f161c8c93f813d0a2606b49efc57327bb02bc91753db8cce1aec41c86f1105e1cf49e4856d1bbe40d463b850b093e140c29b8661026605cc1ac81af070e314a9ecc7190df14f5e10593d58c1e16929e9c36f0da14f46343850d231f1b648c7856ca79f0d5c1d8520f893245742a18185241d4f361328362a7970b8433053c98cce14349ce86baa78f210437786bea78b181433286bea787024c06853c184ca47da9dfc08f23754ef6100829aa77705b403f53b18c5e195c20185b90d2e14029afc6670d0e14349d8856ca4c72adc63f935f24c54d8e2e79362a7730e5493252bba57614029dbc62d0dc14ed629e8a0aa767182435c53b18fd61fa437791650d7e176c36a53af83b24122923c5cf248d4eb650593a782320642923c5b90b7a17bc92393a7044d4eae3b686b8a75307a410653a783ca167a9cfc6630cea19c43398c6b1926321c286853b0c0a4e7a9d2c3c708094e8e35c93a1a52e0d2a9cfc6bf273b20e4378856ca73705d49ae5399849a089a9cbc25b0bf54e5695b8536a7270f443d88060a723182c33c86cc87c318341f0859ca71f0244064538d8ce24b6c21b86a8a717041c9c4c163028d4e1e28581470a054e1612c85d8a70709541a253818dfe1d6410e537f82d204a29bec2dd06954dee1758027030d4de604880d0a6c718349b1537784160c5a9bac6090d7d4dce24c854307c6136a9b8c7230ded4ace03c85250d5a4acc354536f8c221b32946c09125194db604880caa6d7041c0c353698a161ab29b3c54324e54d96306867f26c70f8c2ce53618ce246a630891a8a6bb09849ae535f8aaa154c64a921b18c14d7635f935ba52e0d329acc0e7019d4d5e30885490d994d4607881d6a34314ec8d0533d8a920f9296dc6710d4d4b4e12b85d8a5a3046463552bb893e14dc3308509021a4ae295bc107028d4ace33985d8a50f09841a8528581ca033a93dc25d0bd949361e38408a46717bc370521b8c621b82907c2e92509479e317924ca3a700cc96d51cf8d5e4b428e2c38d24f546fe02091e6a36309448e951978d5e46c28c3c6af230d464e0259350a2f315e499e5173803a4ada278c57709e145a615d92328bbf177c8cb51638d5e45ca71bc6b122d120fe3459286906714fc819482d873638da415c6b322f120a602292ba904f15dc969482584aa4aca40fc6b32325206e35791629033058c1a248118c3e486a404c397241d1fc635887f08ffb05a48e247f7811a46fa3f9c0eb239d0d36359834c8b0f15d42c3411b806a046a2d5c5770b5507ee01b81fa83fb00dc0fe41f9806e07e21e9c03907a50f4601c83d087ab00e41ea40a180660282051c03301450276019809c813f00cc04f40a58066029209ec045027904ee022813a827f011409f4139808a04e208fc035023d02de02180b68177010c05d40b9808602e205fc043017d02f602180bc843f011c10f4221808e088210ec0470439048601a812087af00e41eb41ff806e07fa111c0470445047601a811c87e301241f843f380920fca1f7c04907dd0fd602483f48db31ac436c45ad8aee16b239ac8330e691f9e41987f68e0320fc38047b9907e1ff23bfc83f0efd))) (q (ReplayFast.packedGroup 6 0x1324a6f94451da9537e01280e729b311c406654bf8952166ca678fe101321d4c820840f104e411c8f28421083a40fc81d84c92636536403a8247297e3fcc823841d207647942cd8f2703fa017402c840f0106536c15393a508ae02ec387814b0e363dcca6ec0f9023953668f29047083a40ec210903f00a200fc0fe840f29b201faa6dc7532082017427184fd208a3dcc07c81a7023a514c41454d981ce3b5479387532082103c2479445274a03e427e8f72a9af07a4108459ba99e3f843a9904103fa374c2cd84d10982134c81d841d208e0c4c33083050251166ea678fe103fa374c2cd903b083a411c095831384a600ac8fc83130b2a08422cdd4cf1fc207f42078dd320520c44096802d07ca166c8fc54d589a204aaa67c827299d534e08d800b0139533e13880990ea6410402c904723ca107481d94cf09a2132498d94d30e0e0292a69c0990ea6410420e903b0992134498d8f27095207f402e871b023a03dc07c8f7329a313f40a554cfa3ca411c20e903b078e07cc20783e5299b1834a65c6730b3d5326271852aa98b040409554b181321d4c820805d00b212a426884c91e4e4c6c08e871d0e120292a4fd0290d924122413c753293e41023a9c41f207e1d4c0768e8301ce3b5404180f3200e01d44138f73083640ec0208415207a0f1c0288423208e017402c840f1ba610f42478405080e138c2d385b10b6a17ec7f994c5296202840f0801103c61c1c7f087270b2e083c108813b07ca099c3418199092e00c4a63c661021a3ec2a62c26f04e23f842cb81e7041d1d4e4138f73083640ec20a903d078e014420f903f0846411c0fe805d00be103c6e99281049a094c12c82571fe63f8480d900703c60ca421f843d1d0609c43a98ed508e2101420384e30b4e16c411085fb0eb2024c39580cb032e04fa3a9c05900be0a9c04187530439209e20d903b083e40fc413843b2085530e07d81890239209e20a903d00a2106c81d841f207e108c82381fd00b2103c41391ff08ae11c476a843f091e3a0c9408083049a094c12b8ff31fc2401c15382712983529ca5bd4b3014152c602c805f054e020c10f875381421c143a94827882a40f42119047083640ec822856300a207f441394b10ba64a02a58c41f091e40fa413c415207a108c82385b1081e107c81f841b20760f1c37485b51fe6169c822804100a2016402f84050922039c07680f31daa3a0c8038083054e2f045f4855d151202dc0e781450e1e05fc018875503c2087a0fec40f2962410420f8415083640fc81e903b078e52dc21d81fd07ca209c0af916b09b907f6a589041083640ec20f903f081e01cc20a903d298210ec821849108e2100c8228ed50ac607f47b981d1034e13a457341fda962410420a903d0846411ca6085b51fe6106c81d85971fc2078c2c0841f207e10ec821843f02c6057c80d8f2726360bc425781fca98352dca589041083640ec20a903d083e40fc9269045298210fc21d90430ac6140c0af8f27263612bc51a54c1a962410420d903b081e108c823807907c61762a5bd4b7104f3dcca589041083640ec20a903d083e40fc2118073081e10ec821849108e211bc82286e91daa07442748563034e2bcc5738403104e2bb2a5fced508e21242a5bd4b12082106c81d8415207a107c81f8059081e057c27f810b274a115c2388ed5029e065ca5b54b9887e4c6a0fec05d00be07f4a5c8120a96352c481f8421208e106481d8413207a14942078529297552e63a6871ea96305ac0b28f732962527ca5c54bd8652078c11054bb878e49342e783e4a973115c02c904723ca1074238903b208a3b540d394b7887e10ec741931b296b020c05c809f29671c1438654459e4e017402c843f1d064c6c041811d288a027aa58c525081e52ac81f94af80e61242a56c11b28a604eaa55c40f0826106481e93a5207552a61e38508a94f020c05d54a588ae4114221843b1d0640ec208903d08e23b5404194a702ca05c40b58f7320363c9c29294a4a94f3b540419045081e374ca51852b0d2e1a8c26684bd0cc2406c79394a51ee604240a554a580ba01640d380f901721c3c3938139065247bc7f954a38106017402c84e309fa3dcc0d380b90e1e1c9c09d882901ee3c9ca50c4cd0255527e34e90488e6303f40bb813b0e4e1cc2068c05d00b2103c22b8dd30826107c210903d2082411c02891ff078e10142d884e309f213f47b9904508c63b54a4e8661293e3ec40e680fd033a526c068813b1d06024c39285fb0e0a163c04f83e5031a1324821549f8082017402c9379012204340cb80cd006201cc07280e105c607a48038e831fc209c405087070e4e20a479384d1025952762c984cf07c9526e04580e101951b5e8b291590dad52663cf879d22f6459436b54978c92193ca4ad22b292745f41a454918946490428081452355523e1278210a91b48e435f548b84a2083a17ac2db066e0bd2a44c6670a761aea940c0412501521e9678586a90b19341a4548381ae4032a40c087017151fe06c8ecea1a3107c20c90d0a8fb12bc08e547b81ca464aa3cc6ff0f7a1732a3bc49f0a0551d630486670d7149062518502904f1a149259241104d51ce32f8502a8e30984158524d884a4932a37c1e303f151b6143820ea8d720f436d546986520ad2a33c26528c250e2a32c16b0261518e1328366a8c3) (q (ReplayFast.packedGroup 6 0x14ac0b28f7ea96f536c04082c505920b0475788b724361244a6080e701da065c7728e8f010652dc05b54c1a982154ca7754db81023abca6d94eca9df53042a58a86a9db41ac8e88567086e41c2147c435086601f403d828ea9b710d4219807d00f61ab4147c3450cee1a92040ceaf051e020422b88b7276e102ca6d849101e6039c86c84671ded536e04084831d5e41aa147c07700fa0b5480b40819d5e22dc1478080a29303b4248428fa02e03ac147906b0ace41c416a807d00f2095c12a94da851f378c16794ab051e09f4a7640819d5e0204243901720d6486ca5540819d5e22dc8a480811d1e53bc772544180f25102a7ec13900220872a77c08329de02e43868705014209bc16754ef832e06840d38fbb24b23dfa040ceaf01023a3aa76c6310bf5020607282d504aa0924127825704620b3c1378eaf20fa3fac800902729da1c1c0508081010a03340648fbb0c62071437354ed8e921d540f194eea9b714ac33a86a6a293405c757c8b7276e53b490d86e10dca17d48a4807701a603bc07480e30816543424194fd1d5e1594a6d94c1977e153c5414eaf9e2a439c75782c1058a020ca6054fd916e53b490d86e5229203bc07193b700ee102ca86848301d2034c0cb81b929fa3f5c8738eaf058a3c5404394b7290153f637281bd037222dca76921b229203bc07193b700ee102ca86848301d201cc37085f50aca5424a6dc2c129b653f2a84d50922ba14aaa86d14b1e1e437c89e82c108ce2efc2a784ef150606f47d25149a6564524a85c2d504aa095c3565149a9da1b9490d88b729fa0b040ec81b9229214daa83c16d03bd45269db84a50dca10340df81bd2a0e54248a48fa5227a3c3c2748467177d54262418567177e3e9c8a05507a296453c8a18fa9090613ac5df550583721b92a81c63108f9540603b81dea9ff17bc22954fda1ce438ca7dc56721bd53b690d94ec9f4f13bc7d354f98f621c82a76c0f1092201ec0ef48b7916e1b940ec81b922d952e68ac91518f3a0eea45bd4b9243653e445b94fa917718d48a848b780f20b1416482c7058241ac83d94f523a2120c242856704b2093412988b7117641c481390011fd6078ca7686f90dee1d1c3a881f9066e0872a7dd4f929720b0490d93b729f641ac83d91d10906159c45c88bd20e210dc35192b300fd53eea7c94b9058a0b0437085f70bde486c9db8077056e41ac8e884830bb22c3405584510b2e0a72a7cd4b9058a0b24160921b20f653e424880e701da3b94747808301421c0c38580b70aa6529aa7cc427086653de24f8500a9e301f403a8490a9cf170c1e954b98dca486ca7394ab2972438c219849101e2405aa73d4e729e2121ca7b54f1a9ce53c424194f7a9d641aaa78d4e729e253aca7ad07b20d6159483b54f1a9d641ec83594eb059e09bc242856720e253c416a80eb01ca3a3c772808301421c0c38580b9032e06840d38fbb1efe53ce08392b8a9e301e4118825504ae093c124902720fa3fac800803703c6011ca7686f90dee1d1c3a894ef83f607e42e18337044153b60ac81551e6e3dfc07f94a0a9d703bc16a94e980f2077aa73d3b724361b842fa86e521ce437c80b84830ace159487194db29cb03a499554db82de439474b94db03b206e47e181891e82538626694dfa8ca04ac33b91f8a9b705bc51581df13aa01d411689ff0436425aa67c601291952fe20b86faa973142c80b92a101e206f424884270a0d52ae0798491294b01f416a54a3a34e4974a22c60123cb19a435c5047878218e4487c7e50f4123fe309867d0da123ee22285fa904f08f401b804502aa49fa3a9c15b01f213ac09e44cf8a5619d4330449d897e133c33041fd82a603e40d3811d296202e2068c49d200e209c079903f083240ec0758e8301ca3b5404180d1082640f43a9904103fa411447d94ab09fa528c7b981d12086069c2b28ad291f7411424e9007104e03cc81f8419207603ac74180e51daa020c0688421208e104c81e8753208207f423e85ef0b62114ca51924c904f12748038753208207f42078827207610742088419208e40f481f825723aa00ec24894a508aa18541684827893a401c0fe8041104e40fc2098421207a411c12b91d4904f010424e90070ea641040fe840f0876209c12b807f009a012c7b98ed511f612a42688f2701f2511247dc04f1fe6103c3a99041004652740268f73208610f434e86cd0d46406c19488fb065223fc29d890e904f010424e900703fa103c8f28051078e01fc127843d104e532c1f24827a3ca1274803840f008207f4028807f049e3f8412a901b297e3a0c21d87532082017402c84a909a23c9ca5c82f102421c74384809f0102020ca6c8ed4893b12747418827297d531e26684c10a5d52fe8238421083a40fc21f903aa9631c6c387449d8ea641040fe840f093a209c82391e50842107481f903b087614ac27c852e8b37165c1f2449d8b36533c7f0803f056e07f420794bf0056007c07b94df04a601fc24e8ed501ce40fc20c903b0b2e52c4137820e893b007c207803f03fa094c03f80f7095202643a99041015e03d424e903d082240ec2649444893b12742548f2701321d4c820840f1ba65384a6d931b0312132ca6354e3821a1982a70c253005600b420486970b9e19841728210a9bf52fc07b84a90b361d4c820904723ca108420e903f2076) (ReplayFast.packedGroup 6 0x475e03d807923ad57360b186acab97092c11555c981fe057c0a555c78b6a1a929abc1e5041919ee33d9356ab8b03ac8dd55c385564242ae0c24904ae16f26e1c211063e094c2dd4d9f85ce09a41b14d6b9b8635ac0c48d9f1b9e56fe0b38128a73316fc9cc85b89f7b051c8b7814a87b30f648ae4f399f7a3a440c48f3887b3150c1ec55bd8c1a0f6c2d2520f8c2a0a821ecc01b05c2197c32c920f07b21384addc16b23b556e607580f308a156de34a8660a7c703c49f155b581d2114aad9cee11ef6069482255b181c64e3aad7c04d0096074aad5c18117de56aaad6cb7d06d156ae0c08b7d06d556a6077932aa8731a24915427784ee2782894c25104293c2e33894389337137c22484dc8e671c44399483f892e50aa1fbc577107d09de13b89e51e160eac4cd83f7093e27644e88137094e053c89495a783b23dea894c54f13b53c2e1fb849f13b2129c252865f04ee279437494b70bee18c44ef840d06d627541f6818126f2266c2ac91291e1606947cf905d02c20522ad2c63105a5568e9d992372489568633886eb23514e1e806903f076e40721fbc9db07ee276413b89e52b422754241854b270d56864ec863105a614dc0ec899b13a2567e92c959d8a9e04dc7bd559b87ce120423b51e782c605321fbc3f704ee279442b86170c32187416989df13aa45b40c291e687ef0fdc29b548d906e1f9431b49dd8a061b0e039814687ef09dc4f283f7030a215c42a8183247e1984ab189db0d86120c4ea863122b6277491885470dd24a4c29c89b513c617f4162948c8d8709dc4f283f7030a215c42a8183247e1984ab1959b13aa18c490d915b13ba1ba494985390d8617f44f18637246e1afaacdc9db0302266c2a99386ab3307648335387aac614bc29c854713c6180435f88390de215ba1fbc27713ca558c42a885705ce0ba44e8959713aa14dc0c0818506ba266c018852f0a72276c2a984832b32151c21d89e3079a180435f83f7107212443788073270e15aaaccc38d2259565e318916d06ba1ba213bc27713b556569d5922aab230804ab95565880614024eec5c12852277c2e1867313b9552e9d586d484ef559430d95910daa21143b087e510821bbcaa589e30ce209dcac9c6112b07151c368427786e20dbc4da89cf058a180c922863d0b821204308958304ee02642a38452ab231534ac889d8a2c315148b055918aaa45bc4cd4fe98af63fa2ac7c799109248aa8bbc67f22ed56360c08536ab170e3c91555898b8618649225587a456179c1a45585858a09ca922c6032489560e0f981f70b3e2772ac0c2530429558eab189daaacf173c35555638cc656044f186670cca275cab395632afe2792ac0d56313ca1bacabfc08113c155f6375921aaaf74b641dc5579858a0ee2ab8c25f0691558eab888410c86278430d9562aae3198c8bd86ef2af6275cab889e326ae55e44e7866d2acf2774ab3869d26c955e630885492af155ee8bd86670cde278c4e786110a8e55e633186d12af20dbc1b989d304be26d2abcc6470cc61b441b789d307120d22ab8d54b13c1558e91586d50a9a15544ec899b22de558a8c0c6152301230698686010c362304ab886bd0a7215045d686b90c860e24915884122f6458cabbc1730a6555c6460954b0c021ae43348b8f2aee2f841379570aaef1ad41bd82cf17c255c435a86d3058a1bb486248c1aa96180430d88c10d7a1ae429c85410cc6190c3348b8f06da55dcabd8b152af20b149f88a8aaaf712641f1860d0b4a0c4427055798932060429855778c362c3c16293f1150a55d60c08532a7e30e548c8922a9183552c300956f0a72150435c86630cd22e3c1708be127e2230445f9157030649a43069573041608148c19574aae70b84ab953f185c20f8c30693f12aeb49a422a844d01da46ea0d7c743035d55ce8d1831702d204aaab8c60d0d020f8c9f88b12aadf180435e47e78fce2052ab6c16f26a155ae8b2922aaad3183422684550b3a03b42eb85d500fd553e151829f0402099c018554baa9619d4aa786010d7a4c3429f9567a6e62772ab2c68913a155660c083b4aa971804aa586bcaa9f1804aa1861b0a165524aac8bc90d0e153436a88470de2553aab1c38913a5558629f86bcaabf06048ae555d8a7249caaadd2350da9556693995578c02555629c86bcaaa70f8c270555182e64572aa7c56d2a97550caa5554d893e19829fdc60f27f5552e29f89d6aa931804aa3c6bd2a8b14e48ad55438a761b0239fc73f1a755506988821b100e1e1c199553f8212042ca9ec6970cc154ee0c6819929690506015802502824902a9cd1f92a3154de17881f8aa6b10247f48404aa67058c34d9531829654be08581090cc154b604580e1019154ae1f795298f761c52a93c4cd2a31544ea8986f6aa4b12c4a91c0f9023d54862f78450aa3f112c2fd551d85c60d12a8dc411078a0474a7cd4f907a154660b3812a843f16a410f55178c1e167a3adc5a9043e0fd43dd875aaa2b489c1f255138e4604e40cb80c8aa2300cc06e86f6aa1f17cc229550d8a8e0df2a84c16d01c64a02a77c7050f5602841eb826f0b0208520fac1f507a953b634085a4a9b712c41e283d0a96f18b43744eaf8dfe1dc416548b787260e141c58c5681033abc83d8eaf116e4edc04082c129b652dc83594f50906159c838921b08162efc2a1906109de)))) (q (q (ReplayFast.packedGroup 6 0x89c84841f580be016ca9284b103e95a660c49698ad5b42dcb55c43107c9212e106884b04215a860c484491d2916561188595215a058cb508344ad53007c00b842d255d5a9e27390c08b2b08f484182452186382c11b90912a5e19dc2ca56a58d3654bab51c0e923755a8670586772a5d5a7e0658eeead3b10bc295569b81ba027ab4cc085013d5a5e20983eead2b096403f569382de038c0ee56458f1a1caab1ac1532c8a58d2b48c24b068950d60da9434ad1f020c06a80b8829354bc0a4568d88521012b45c10702955a2627783ee911f4674b33488d911e223403f46e78c621b9a8e1c08d23855a1e08094a0a97f0124a5f5685802e007c03f568383d20baab40c015003a01fa8fad1f502550c368fc812a85fb0c3417e8660a9a71c14a69567f80e601d417d8344acfb20843ff85aeacf704a48fad1f523f159e602483c5272559de1878660aceb0f1c92684052ce718bc2dd567186124762b37c08f0bf5166e218859aacdb0aac05b5357848e4d5ab35c461017159a60cc82a7016d599e0cc9480ac6700d4b195665837654b2b31c1c5271d535608094d4acc3020c050565f82ca50d2b2ec0e12375596e01d80e900fd596623985faacaf10441e283ef07a21eac3da5655870a20aa36bc38904be1b5ab29c689071e0cdc954922a91ff0dcc47f447588ea17eaa6dc40f0f52536ab28c4eb0275593e07d82f10235593613880a0ac9700bc1ff822a8b2b165418f474d83c61d643a681f905720872b24c02f04214b0e08e92c30a2d52860b594a092ff01dc4bf5647892e148433a84deac8b514c08e51b381e646cab21c22b004e0332b20c039083649fab1fc087016d560e18784d72bd545e6309865522f2560ab1ec091247d36866d08e1cac7718d46ec56399b32056c6ed563782a658d607c8138ac47588c72184191ca958ce93f871d023958b62fc865d0af215fc32a829f05365344b165631810a0272b17c5790afe523aa80c07b2a0158b618c8210ac57057c07f812aac53059c0ef4da19b420bc46f5562782ce03a40ef5625807200dc6f656238842107471d497d83c625f2b10c5490255534e38c94d2ac3f039416a56158cb614042fa84771b3237646eb8ddb2bee58546ef430b8616581ab0ec04700863612b0dc08b019957b631a95ecac33376c6ef85671bb1585e394813aac2b117c2738cd6ac270584b08c1bd03a9583e0b38130ac1b0d2c0c887390f2d582e09d92c70a2d5826080812e80ab057c02a56078af215fcaea5605a2b21dd2b01c471080d58062c28dd4abff1ebc39455fd8cb6140aafdc0c508f957be6ee95ef1bb557e62bc857f04a60842afbcdd50962376aae8c5790afa19ec1f25179a6021b241b9861322f25742afac5790afa13241f2517980d645e46f155d18c260dcc98086c92ba157ce2d4863514b157c63de86feaba357446f155ed854e3abaae8d5ed2ba1215e42a885700fd57be2b48dd8a9a300f4a6855ed80d601b40ef55eb82d204c2af4c0610f620f5aaf3c5651bbd57962bc857b13ee27d42e189f2abc739644f655e18af215ec6898d1b0b86345aaefc84122f60d2aaeec5790af601a403385d8abb74fec35555cf8712573aaecc17100fe0954aec55d18caa574499586a8abb3094414e52b18caa10d495855d78aae2b4aae9c17f2ba53c262ae8cde92cf17d432d857b009a012c02889670a1211fc4aa8f09125557561288210aba705ec91f4e599b9a371c1788d989b77392c72c84eb1b7557468bc9506ab9f0e3c62655cd82e654ce32d8536a9f309641a254d18202023491f53fb8af215ec9b4c07b00f21762980c65b0a5d45e603a80ef01d245e28ebc07503bd3c4e26694649e13155c9804ef9886a3b9e07984909d8719e43684eb787061fe46e1d2d90779259634093fa80a701140298ec28dfb1bf428b43fb8a321edc3ed40539b2e01240238f0d1dda0fec2da80530d4a1a9c27e953291d307b4175484b8c1e16721fdc0471dda01247868d9707f608ac01581ed00a613fc8eb814a80a719d402945b782ca53421fdc0491e1a01f403c83fb1e2613f4204802d02950fee0238eed049609349b4405581fe04a2029d5cf00923c34029916b1e11014e4b28eb707f6012478685b709fa3c4c78a84e32b9e011c77684b11096014c46f805511d2160418f8ee70b0a0bc478b86991df1015602685671dca3c3c0b080f100fe47741238ef905e23b9a029c4b100120014029805505da53e408f4965ab9e19dc67b4945878e0f921fdc0491e1a16dc27e8f131e2a138cae780471dda0fec2158427084a46dc78b8f0f1e123b9c2b3858511d212c475b8cf70d022592474c00900a6015428b83d50f5e1f6a2dbd5cf008e3bb40248f0d23de3c5c4748f13128a01ec03e814b005603fc2db822a928b23a478980491e1a011c77691ef1e2e2514ae6814a928b573c0248f0d005a00ac07f84090b6f3adc0248f0d008e3bb42db867722d619cc6e18f091dce12c42c2894491d3012478680471dda47bc78b95cf02ca052c07f867722d61a6c3398eb71e123be418f8ee705e2161447455cf80923c346cb95cf02ca13f4a9855cf9dca011c77680491e1a571c0238eed00923c346cb95cf005a00ac084822b09fe01f420455cf82c2011c77680491e1a365c0a5814709fe06f40f68f07045609241258ef7076e3be227fc4ff0cc1) (q (ReplayFast.packedGroup 6 0x7d4b5b8f3d2106009400f8017005642b418a82f113da126c4cd41f583ea209e34890c483eb3cf470581f502a6056c8df8f8483eb3a540fa809b1e7a03dc00f8017023a209c069805901ba035480290bb1dde10d48f6807f217a0584a6c942b217153667c287210fbe13ac28c542b803e005c016847102821012413ce9503ea026c79e80f7023a1c743848e0b013e02147e08593821e538a0fad42b01360c4c8418f3d006a016c07b801f03ea42f40ad84b1095e42dc85f843b2176037420f927f0df21c74382811b013e0bc404190ad1dde542480241f581360c4c8418f3d1c1607d4a9f8f8483eb10dc02d80f7005604cc0a986a30d3a42b4178811b0e3a1c7c3c6833f2bfe4d1481c96b5104e47b485c84132175026e79e8e0b01364014a8d8e9503123f04083810f021a3e14a6c81f5095200b470584b1216e0f942c98660aa37007c8689247a17a12c425790b7089242fa868c4370b2916462588449216d026e8028f3d0b221ea47c283132106382c8688fc1021e043404d9685248e5366a9e90bca48f03c485d80d302a6011401a805b01ee107c93f871d023e0bc4b5b90ac81373cf418985910f523e149238e95031e42fc0a98045210600d402d80f7005605bc0b690bd215a0bc408f871d0e96026c0fc946f00264244a6c96b52171536620a969e8137016c04d927f2c82107c85b82a3887642ea14cc2990be60a8a923c1532106016c07b8025003e00acb2d80e9237605b413790ad05e2047c38e874b28de5aba868c7a91f0a054c02d8025003e06240c58e95217e596c07491bb08865a840b7816d04de42ec85b90bd215a434417895250e3a1d2c3d781f900260f423d4c01f020e3f040c490051d2a0584b2d4591881e10ac21a8437086242e485d90bd216e056c0fa8f850b2240120fac437217a056c21890b7085642e41e28435217601dc07b802509d607d43d987232d2e594422b84612ced164601a805b020e3f040c48e952cca546c77743139e7a00d402d801f06263e140838fc10b2240140b094d9248e1ea40c4818b1d2a42fcb2d966508865a842158eef217642dc85c951b81b259e2923c02d1c1612a42cd9247216d1ea679e83131f0a5364a15900502c2164402d80f7002e1ea4b1990b701a64754a8d90b8a9b3382c0ad91bea85700aca1547a99c161ea2a15c049008e42e4b5a9090a48f12c48dfd53f217916461898f850212042c705840f237e42e43d490b7083642f40b284cf89fa133a189ce0b062642e421587a9216e164420d8419217a42ec80291ed82de03c4b424591862642e42158f3d02a6011401a805b003e00ac2c8924700e6034c37d87070d464014b2d80e31d2a3bbcb30826f041a083c17291eca48f005c92391d48b23382c18990b90f5242dc79e802b217a50ac2c096b9041a5aec2c88581096210ac0a98045006a016c012802d1c160f5c3d587d70df25364140953509c61462a6cce9501ba035485d94d91ddd5aee2588153008a00d402d80d32bd15ae6a1585811e7a382c3d490b70962054c17695250e3a1ebc1eb542b9c160c4c85c87a9216e3cf40a98045006a016c015821105da0b94a92871d24fe47a400b80d323aa00ac1a182108f53009400f8017005600b42cd859709360844172942a86273cf40a98045006a016c07b8025003e005c015802d237e0c4c85e80b3216e166c2cb84a9093608441768683023e13744cd871d08763a5493f83d581ba42ea059c4eb02a6011401a805b01ee009401583c509625a7ca9282ed042216041ea87a90f561ecc39180b30df15a7e275804500b603dc01287170e3a1ecc391927f01670fbcb2880d308ae02ccb3bc1972d3d0c4e8df8313005659dc10882e50d4647a2affc01f002e57fab3bc1330056173c11586a3268946fe20a8411217a46fc85b43139e7a054c01a8313217a59dc27790c0ad671a7481c5677886e011402d80f7003e005c09e872924fe57fe069807f248f05bc80251bf886e00ac016859704220b9435191be8627054c07b802b005a1d4c3928719062642dc2cd85970952084434cc2ed023d0c4e3a987250e32054c34c95250b020bb410841f58862536c85b405b80b642b412290c3047a420c705831300b642b411b9091046200ac0fa822aa363467409c469989620f143a995ff07a907d602d90ad047a420c12290c3005608c40fa85cf042116560b7965a83eb016c17291e880b74d9c2ca8f85005a46c485c81f505da0b9492396771e7a1a6418e859b216e016c35190bcacef07d41728e0b020a59da02dc4eb00be016ca9284b12d5b1c843ef8518a48f00acb594219836e54b20fad1b1046200ac34c81f5218608fc11c908321220844923822a83eb1a648d890b90b2a3e1402f8231005600b470586a3217a13ac0fa8581248e08ac84882332106166c85b83c523f23cf425883d50f521ecc39183f304321d4a0fac5951f0a08c4015802d1c1608448418233212208ac2d391f91e7a5ab41e2805f09d60fcc3da87190f5607d234cc02b0d325ace11896b2a36308c401591b12d67430c11c96aea36316547c2805f00b608c400b802b005a382c21586990d465ad48fc90bd21223cf411990830b3642dc25896b923620bb4a9287210fbe5acc28c56b98b2a009400f8017005600b49208408ad6f1a7c86256b58b6a08aab59c5951f0a5ac627490c0ad5f) (ReplayFast.packedGroup 6 0x1cbc38b47a981f258d23a9c1b90a65173620c83c508be5a222e4c15329b9164619f9645027116062029673081112ae04184aa80030004802455f8c1a45da111c2ab0445000600084b380f2475a255c0d5013d0f5e306859e87ab0a042fd43d1878a5a5a082c5650abd040e01c841924fd000600090048167007c00b816b086601fa02dc42900fd0026043966a800300040828103003e00b47058167001242ec05996852cb63a5402d84210832107c86190b7217a5274330405b81c63bbc069803301fe3e1402281011f820414081805b1c16430423196670e1e1bec0aa90ad2a7642fcac18660816701dcb14800081371a6c8fc40098002059c07f8f8501ee007c00b802b237e03c4b5490bd00fe42dc0ab840f086a109c86190b909d60f140eb81972ca21ca43db8580800302cc8028161000242f479e8009096242dc04d8049008642e4777842503eb038cb42409b9e7a03dc05981071f82000485e8009096242dc25790bf2d42209c04d90c30846016c0fa803524fe1c7408d82ed0df21c1401584491d2a021404e826f041a420c17888192159002680281f50166041c7e0809b2186000485e8423104e3cf401a805b01ee00ac004818903163a5485f966508923bbc85b804324fe1be438e87ab07ae047a004c0b3200a05840fa809b2186000485e8423104e3cf402d80f7003e005cb19811d0092010c004871d21723bbc3d780e300fe10941e890b683eb02cc00090bd1e7a07d425884af216e42fc80281612d5211241ea41f583ea42e4059809b2186000485e8423104e3cf407b84ab0f525a9c15144ab816612ac0fa90b90136430c00090bd08463cf4015842d216e0f14a6d87b309661606a7183f28967000485e81f52d4e42e2255d0bb01ba03648028e952cca3bba0fac001217a3cf40fa84b1095e42dc85f859108760f561ea8e9483eb02cc0838fc1104e3cf407b81f5023a530c3d490051d2a5994213942a83eb034c059801f002e07d485b842500fe058480241f5a00a1c843ef80b32182034c00090bd104e0584b4284272176159c96040b38136430c00090bd104e3cf407b8f85016607d485b84b12d62108c15141f59f0a000485e96b103ea4012195d27f0fb6146a0fac0b30136430c00090bd0846209c79e80f703ea3a5422490bf095e0a8a0fac1f5217210940598f85008a026c8618001217a108c4138f3d006a016c19590ad02da5a1406980e30df23bbc38291ec865742e42128423006a016c07b802d1c1a382415184a9096612ac1f28581065612bca6c90ba8657011406e95110dfe1c8c3de813d0b921734191832906561864b3e42a3ad5a04720fac0b31f0a011404d90c3000242f421188271e7a016c07b81f50ea61c943918719023a12bc85f84491d2a544415141f59e7a026c8618827000242f47c28045084600d402d802b29c6491c74a81f51dde10fc85d846101b20fd43dd806083eb00ac04d90c329c602cc7c28001217a108c4138f3d01ee4d3c848934503ea0cb485a8345037e0bb4a4d811b08ae1c5c3d983f4a69f00ac11352478056089c0598f85008a026c8618001217a108c4138f3d006a016c07b934503ea5aa41a290bb05da03749a751ed8106027a059cf85008a026c8618001217a108c4138f3d006a016c01591ed217213ac80280b3216e491c06980e301e21bdc77790bb0f6611841fa94e38b525aba059c001217a026c8618423104e3cf401a83c501665a7c841952505da0bc4856816d0689491e79e9247217610fc74a818f29b310ec85f52478136430c00090bd104e3cf4923807b29b23a5422494e3217d536604d90c3000242f40228423104e016c07b802b29b25442923c0450846016c92384af217e112474a95110e4620a40cb81d4a3db3e1404d90c3000242f421188271e7a016c8f68427084a42ec85b84b12d62491a1ebc3d705da16042c282112105491e02280352182159c28b86fd0faa037406c8723248d47b60008025003e005c015924123d9538e04d90c3000242f421188271e7a03dc00f802b095e063c74a965b0a321f54a6cc723027a089c0fa51ed9f0a53648f690c1032e06740d390051f8256c477754d9805a1014022809b2186000485e8423104e3cf401a805b0e521cb493f87df218213a4a6c90bb08e23bbc06a8e950a32110c25790bea9b3108c2b3851aa85742ec06c8eeea3db3e1400090bd104e03dcb58813a8003000480242238b52088a189c6932a5d000686091ed21720c4c7c280450136430c8df90bb084205bc4138f3d006a016c277845f000210bc85b83c507de1ecc3dd86f72a221cb406c92479d2a20a477781972a59000622f84ef008a016c00f80172cb601fc74a80d301c654440008eef0e16069cb3551ed86263e14022809b218646fc85d842102de209c02d801f002e10a4b2d807f1d2a034c07195111dde1c2c04190c1034e118c05c44cf833205da189c16f1c16042c0848313217210a426743138136430c8df90bb104e3cf402481071f82108401a805b06263a540c4808501ba4afcb4d4313820e3f040b7803500b603a418981d72cca065c77780d9297e1c3ca4048279e7a054c0ad81591f0a42f441390aca37f10cc8f648279c165a92189c45f218107d60b0816d2689026e0fa8f3d0136491c00f8312813707d400f809b217a0c4e86896b281370c4c04d88270a16))) (q (ReplayFast.packedGroup 6 0x15dc31185ecae7309841c29738aea70094095575183720752ba7c76104e91f9e3f38636ae9b0e1485a574b8c3e1dac3f2881127e649123b4c68b104516b615787690b595d263b587e5055e18e49f9c21727e555ee13082c12af60d22ba3c5c112c95b3e17196ceae8b18b42dd5743a0f23b8c0d38f7cad9f098cb675741858a3adab9fc2c5077952e6a5c93e6ae7b00fc01d8298ae7305d4b9c9734ae771e7c1dc57398f3e45ec1a6542f8d0250bab9bc029005a061aa09c68128255cd61c883bcae670e2c1de5731a0263eb40ce8f6cae5f09541664edd9eee069c76e572d9da63dc40d39034ae57063c819572999260b045d3572796020b0454757259dbe3de40d390729fdb0ca47f657239e323ccc0d38eb2ae433a2c73281a71ce55c7e0b494c4ae3b0994170836d06d14f061b693c0ae37404c7b681a71d9d5c4e5be9712a3071a048c15719ae2a0d9ab8bc36b2e2b17dc374571397de0da2b88d441253d5c3e2f7844c8eef1ddc1dc570d885e0f92b7dd6fb20215c2e30f8638ae13173c2dd570782323c928c1c60d0b3a460c2cf57058ce6173c1eb56fb9e42062c7d647778eee1e7ab79d6fb2de62e0ab81c051080200c2b80c0ed1e2156262e18d54a84b17fc2e195890fce5092b7fc481089d1ee63dc8812adfb095c16b56fb858a0ae45fb501fa03e0edc80756f9809a012c0e856f7876e42f2b7ac0f305ad509ea138c42ade70b0458d56f18cbe0d6429a527586d619842c9818524e95bbe8f996eda5721422b75ca9107162aeab74d6e907160e3454756e995720e445d356e78c0609d293bcb7d24ed460e1029182adcb200c2d75279872a156c93c56e3871e50e2405d2451016204aab9c2e12ae604048d1948b063155ce1709573041e01e4128812b06315b8613082df04365b7e19782af2dbb1dac3c253bd84c64ef2b6dc5c10c7156b60c095acadb31a248b291592456179c94a56d7a61a20bc8ac91650cca18149d1834d0c9a179c91556d58c0a19942c456d385c249a40c1849f247e4f2a987c61f261d5b46252852ead9f08040f856cd8cb617eab65c26505355b2630d82c52ca54cfe15c825d267d5b1e130930d252e4a52b62c6b9105e45641c48689252a179caca569b905e179cb4d56c388561012941c2c125055b0631285c3261d523e30a920f291e0a7ab5fc6290582464436d517184ba0aec8b8933f0ec71d8c41d51e5a3ca4a5c41556bd8b864c42b56c2dd273d55c616e9570aad319ccab453c78c024f1a9d5c60127555036306940c8e9b08f43a642a382b60a8ab3cc4112cf116460aa8590ac5b17c4b16475b882e1d6a9e4c53b27914f462a693d0a69b01449a651c58ab24712909c689242559a634096acac6b108cb1a53458c024d12987c601261d46c60cc91b0844708e4111553b81b254eaaa0c0872cd105060368140a7fb03fc9fe54978d1a55022f2c5e5292d4ace03d92b2a2d3187c8b456b385be5acab5dc62d273150e630d9438aa370564a8d52af809a4aba8c5c5472315593e0ac964e888b110c222400981b20022b26c0db2c9959d62129674aca3055cb28566181b25982b21c0e52c8552d606a94b4aa130964a84552582ae549210fc239043d54de11e9536a97710c4a5d56b98aaa508ab20c2532c815276215949ca33f0dbc8cf54d582d65352b5ac24d2d6951be119946e87ef188c1fb546786e2519aa53c0d5294d4dd62a09374a8db093ca36548381b2520aa3fc0df28fd4d8e3399362a82b1804a0a53738cfe4dca414c1531051202635988088ffb00f43fe47f384aa1fca4e9c27713a55976045965cad6f059ca6240538086014a4a2c4251289586e070961aabeb10bcafa53d78d024f5aac7c61122c14e9621293a4a3ff10948ff51eb807e47aa909c39b2b1e484ab59c25f07360d22b58c2c12d495abe16092eb28894f1e9e39438a8570b94a1553aba75650e2b56c20b27ae112490756a98582594a9c8cd0b0c0234342a38d0b0c0234342ff8d0727225aa43758d0ead53342c3008d0d0c062d7447f8c210bfe341c3058371194e0b741c496890d0e5a9e8ad8cfea587056c96156a5870a55ecb2a56a18f325a7e41d86baad3745641a4541b86e6506ab4bc54711fd5a262ed85e3292959f66498cd1072e2fd2953c255254d59de4108781065d0c3e0b48131061e0c3226cc3d707c9131e26384d90cc159ae07e813caccb01140ab86faa8170834a05820e83f708e42c281e303f5591600780baac83165c108547d81f6056c0c5947cac6b0914b02c15d0df557fe0758f10ab0703949c755358f8a1222a8dc2f10241544607881de816705ac059812aa9c717bc2fb829aa9bb07bc13654db81e24caaa6cc0e7019946ce12b91b2a98702542fd549d8b6211bc203542b85c600c29aac1e526a90bde16e96552c0a0bda9a7c1db030600c2957c161255d4d1616293b3246f48dc31e530f858218e2960c507261e1402923c427080d47b60b381d4a363599c07e91b0a3af187c1584ec38a5e195c368460b8c163b0a8cfd1f70cfa467a8dfc8490db545de420917b27cd1116222808d251659ba3d9c7b3089944fe10181f0a18715f42bc83e4a17f038c9b650b781d23c4604691ba9d4f3a9c0c78f589c1b02a4704c267012d20b6130882c904f4cd46a247bd9e22451c230913e8f6718548dd844e8f5f07dc841472f82ee) (q (ReplayFast.packedGroup 6 0x120c300856b10621afa5a4cccd19965fd465e8601010233141c086df176a0b04ab788370ed61f94bce9887015e07148eb825b04ba2d2430a96cd0a6d5fd6bfa8cbc998b1804c44491d997a623c48e987f3116333c2a897f5198a20bc8b286d50d123142662cc0f195614849e2937319895fd629f8a1a981f550c3008cca923b4d9cc018c9d22b645b465e8ccd143605fc0b9853912362474ae9849f1956522441c87390322046460786770cc250ac1fe83cd0a1210ecbfa589782de01fc2149895886611e2c49c2c104ba5b9ac48c76d2fb9623690d8cceab171a24ac5588bb116332cc468601311f600c666588d997a62265da86e5254a327424186eb199a6224bce588b976a332cc3f82c122da071465e80810dbe1bacc438ccd0c0218f4c44c8150dde550c9b38caab10f1204241847d193962163758080b107125c2908502b1030cdcb57587f9996187c5da587d83d6089a236c7c308d961ee1ca8a2092fb08cc4be54fd8e4e1d54a7e5879810602dac3bc28b2bfd61d62968660b0e710bc020804b01ca4a9ac38d0e31e8212c4869586fa0ae41c42588f36b0db059c8ed53d982b603ec9ec586b81d60b5ac34d367184d4b3eb6a92cf2789619e3f28794b0cb03e4b19577baef61fe2c31d22526ae16eac30d17b0dde4a542f186b8b0bf0eacad5585d8cce5f321e9c41d07a5550606b954087b3008c1ec414180ca0502340c5790d015fe634297f8aa13012ca8451d5a3aa01fc0258478aa27011ca89585baf9603940e85859a0e63ccc0c78e8a865f0b7c19792f4b0af094c18a58558902114a33ec67d26dd614e9aa83d6b0a31bd41a4584fa52e4bd2c26c61d090618dac25c6190c6d61260b29847aa5e051aa56c0f9295961161308348a7434e8435d5843a59e1afac20c263044d487e241921eb07f120c31e583d8c3618dab05c1572c150cce023804506651a0e3dd83f0824f1a0c26d84dd07be049ac1dc4930a6d60e629e856cb06f15449324127824e01fac1ac3cf09c1506e309941aa7b34f6408f58338a8a4612c18c4030a1160be24f916d080660b60e18508afa30b7c1cd97d0b0575cdc203428984f20a242fd482d8c5220b2200c49f304a1004280535baf9a05d49ad539b8a824e6ac14d6892b29609e10d9168b04b15ecaa65823a4fa1b32c10c5411499607e084814eb03b0d2494b86bea757186c9d5581b8c021afac0cc25523e1605e10d8aecb02b15d49f593c4b0270ff41e6544da89a20d2200c2e317de10048af581184be484a197c21b0f261e0c197580f8056061ac06c49f2aca45b2b72d52f029d1f46b7287d0b01715049e358098a825ddac03c16302954f1e30d93c6b00b5d1c988556588065594a79850884d719f41b7826ab007151c8ad58019eaa58247e75495873e18a41309494afff530c0c357fd8a824fbabfdc5f7053d12e641a87cb0971561e8b291592b0d5fe631085aea51f097c304928e8bdb17fc2f656438492590abfbc39d23c95fd60e08478afe718b469d57f182ea5d6abf7c6e506ae45b2bf6c3ad0dc95fae36b875caf934a5c40f45e9af9217a466157e9860219829fcc25d05724fe2becc2c52fb15f9e24f85032fcb070c8b657e382e645b2bf0c38f14095f7e201862f27315f761c995d6afb72f9c1c58c80af5b5eb45b897d985722f92bebc0e92a0d5f5610d85aeafa745f43fd45e58d621792be8d6892d89193e359917b0c9d575e314922a9e133c242ad95d69e133c2457357cfaad620babe6c5410d75194e08c8f368bd35f241ca8ac28bcb179432988230f32210cac345e58bd21792be5c1d1039a024406656a1ad4220aabe4c389070e2bcaa2ec6290726517491557c7a23e44342588f54af8b1824aca57c38106035405057c18856141abdfc38517d15cd63d29734af7b06140c1923eaebb530cbae57bb85c25c5aa52c07729495ebe0ba97aeaf7319f48d457b7a24a3c0c0d38f98af2f5e5c1b5571787560604b8b57b586b617eabd9c2612d424a52327c64f10415ec624a85deaf5f0e1c1a657ad858a0b04589545581f2054ca2a57aba6e204ea3bfc77f0f395ea6b819398a7c30b6c9f09448af4f05bc0ee57a58c5a16e2bd1c2c12e155e862408478af3f0e1440e87a52ee15e76160861f0c795e6e020803f0b4904b60b4812cae9f18249d982b904ba5d3c41b57998efa20ea9dcc38b277146660ba81928bbf1abc1c182df0d1e177c8cc86b8aeef0b7c3339776af2f09941bf579582ea1feabc9c6670d5e12543b4464f8bd2193c1a45777892a5ddabc8c5c12f195e3e1b5836705c20dfabc6c3350d555e2e306845087a716141e957898cae1aaabc3d78320855e160c48e88af070d5c819578188421222bbfcb7b0b862dfabbec6590d555dee94b93b2aef3480419f57778d1e465abbac3c90a6d5dce02780510b7d1d5e10e87570e515dc616083bcaedf07cc0f8576d871a0eeabb5ca7705722a32bb4cb9105722ca2340c68127954fb61c893ecaecf086c4085765a49a11daabcd3b324ba55e2a2ad455027112ee01a8039097550de31694b70b760e04a1b45a18c1a1682bb1c381296d5d8610b91688ed315dc3b4575f8f3601822c6d1f9025d0bd62c682f4a5d300b401792e8aebb164c0c351758d660b7c3fc868f22e95d6e1c2826106995d66258906caeaf32543fdc38327cd16363fd858caeab) (ReplayFast.packedGroup 6 0x2c43f48553126a1fa42ac8553126124d61ab937917ca076405a8ed2926345b469047e9945a2b5408a87e919f624c460c83370cd232cc9b38cda92631fa467d8ad5178a33bc33b8933126e153c29f943319ca2d5c8b6836d2da51fa656a8cef0a9e600c67240b18fd263ecc7e86e522b64a94c81903d0aa62f140588cfb0d9203460ec8391205102c6c7e92a5320640f42a9915b0a72127c05893c527de33d43408c18816340f4c8198fd22da4a942a98bc526f202c4c829906816320e4378903d320663f495285531266456c29c849f035602c424094f1087615cc9b3850b19b653dc28184272c564abc79384b1207502c6c7e92a5320640f42a98bc5016206ac41d87a510721ce48b68a2d126224d48ad853902e64d9c66d81d901a240fc1dd848b077a064412087c7321b045c37d590b8ace40fa81ed8fd207a45b2c84d3c527de2bd43408aa2a07b2a34952903d0716045281eca8d15aa4de4a5b990708ce118c0ec903d207e109ca7894ab080e401c01782a704563fcac83c1d91da9640e57798fd22da4a949bc8cef17ca02d40ec9902b20b0e8c08a590387223b52c7ed8fd31fe640c2ac8d20b20763f4c80caef31ff154c2a58ae8b1fb63f49528ad50a9e3392c7ed2a519dd63ee3f48ac9254a327c2a98cbe8fd35c5c3f498f7a6ce32b23f4d71718a65c5c65f98f70dd214bc29c92a5193e152c65a86170dca2edca5b87e90d1a086c3758cd10cce1aec41b883910061bc42d783e708be53dcc7cc50b0ae563deb8b849f254a32d464f854b197d5c5e0c08bef2e2d63d66698b0313262644ad54fa989ce13ac7d4405b80a2016ac79c21b24321ffcc78d17b25e963be30986d0b1db05ccc75c5470a655b7694496dd056960c624f94f70a1259160e194f2a237127cc18980ca217442c7a784b1223555c61c495708d07018437d87bb0e1e59141f842b38d060182156c2b30bce0ab2b3bc2db0cde0cdcb3b42af8c4a0aba3c7c6290f1d5186309837104ca518436858e987365ddac73c63108fd6396321922ab1c7109c20446dd8d0e156c36e58e18c8e1ae290cc68b24314a5e94b985c8bcb125434385e4865f1a3419758df818e11fa2f6c5750bd9202e301880ab0a3180cc289584a4e349c41a758dd8f3220ec35e5867acaa619cbd156c58cca5b12a49c3890f1f1e3cc6e86472925637691586430f1d636e1cd9438ad5b0e1cb5658d98c021ae2c6bc38929090abe1cb92f504364b8c15758bb84a6083aab5c629235a62ec3ce86432ad548663119218956f1b1c55b8638b1ab19bc08c82f8ae6b0b04b9a883ab1a70e34a5156af871a469aa09c38b2d5d4dde1b6971d05c2504c9bb91812e3d60a60468030ad370e24b4498292d361ae2c68c5470ea5633e33b803f007a0c6aafdc48f2bf56336317857b0cee1984171942328550c7633b8317061e0c72c65c2c514c9614e3169852b193243c1de5853b0a616eac63d29730894fce30f86010d7e20dc3b582bb10224fcca6751099e9a12d488458c58a7a46bac61d05504594706132836d23816306023897cb17f05d451a58bd86be2df2c5dd3b324ba46b293dc57524f562e61c591aca7370e749cd58b7890215cac5ad0d30b0a421285fc1b7217d60c631784033062070423f58b387125652c58d16524a162be1c78393173562b611e96d4b157457c8b6527b8c0e49eac54c3a9074a267ac53c3fd08ed62961c787f0b1470e4ca0f54218aaa5082c50c6052a8551662869458b13f0e3c9258a1aa90b1b6c36c85e7290962762a086be896f125425b589b8cae142225bc50d096d5bb63a5878a8fa3195cb76850089ef1f4427b56d787125b5ac46c61b0db5622615d91d6b097170c1fb57d18906550c41891a0af93120c2b7579f8b86612abb6c2c1070a57c692f930ca8eb120cbce542387fe4e629cec6892fa1463e0c0971c999f1804aa14ccdaf9251d2665c62904c20e7c902985c998b0ff42844cbdaf3e4c3a659c5410d764974bb64cab8aaa332a628c38924561db4a444c0fa73a52225dac8370fca4c3a563c6750d51172eaf885ca943732f49b38cab198a303c6678bb50fd22b1c62887e9158e286c66693671956211c37891af300632ca665c395231d327629e906c981f286cad08ccc976b286c6668bb5181e1bac6674c0f8fd22b1c2aa8cbc976b32f43f48c0f158d286e3f48ac7197a286c5da8c0f8aa61554c468c9c976b2ed465e8c0f199e622464e84831995303e9b38cab197a303c41791652845622650d921a976b4d9c6558cbd0a7615bc3f586ef181d286e9b38cab197a14ec33387e9158e1aec41d87a51436154c2aa8c9d199e4a941c083bd19960b045da4a1b94364d9c6558cbd0a76199c35d88390e721fa4c448cb322da05cc0c897370de2076435a856d0a1612c4c478ccf29ee414c212840731330eb4952588f8da61bb2c45c63108ed62263f48ac7197a4d9cbfa8caaa6d702449b554238fd22b1c628d42318a1621e23b987f885210228d7c54f235d5fd62a793c8ad9b02440c3569581de0b5a9f8c61b058a4fc25a4c55d24c9247621a96948fd332f448e8cb30fd2459466596bf199e56845a456bf8a9a1a1c407535f87265afa3f4d36719561fa4662c53d14351fa665587e9123a32cc2868b490ada1534ad08cce969324746598ccd197a2d24667854d2fea4d9c9af8caa8ad7))))) (q (q (q (ReplayFast.packedGroup 6 0x58f62f8842d08a55646083963caad710dc2ec556580ea1762a76c4330921509ea138d1aa8d33eec0c68e8ea893512479b545d81de5cba955c433255551367f58e8f04e2405aa24c18f1d1d511ebcb8364a6e310749b854038c1e173ca65540185720b1446646bfa89a1afa9f0c5210d4924c64988ffca72f0c241a2536f9e1e119c89e530b80a2012cc734f15a296450c2308f14a5f75e8431b51ab80a201348d5929b893e14228d5c06500d24d9c2954d9b893e24d267aceab1fa606247ae4cb38c5a5dca57dc67126dd25ae214843308ed24c683c85a920b91e1eb68915f0a651dde16098c92f3916de21485b709fa00b420246f384ba4a6a191c689071e4b9215ac3932ad502c605882b506461bcc3bb87871a5e15346a04787a3161ac41b8836f12620604c1987870d0e15345268b711866342c3378119092a14dc32b865b059e5f6463f858d1b364f823c3cb69185a2f6c63b86290572594a3bbc6f31aae34c43bb878716051dde4c9899114c20604ad598332e260e0468d837106de32545fb8b8318860ae433783370eee5122379c49f0de6355cac68671160626444c9849f1a86154c67e916d0306061491f8cf50cc11bce24f8afb22da45bc0c1818512d61554580916f22da060c4428185110e48fc24f86f292d725ac4b78d41247e1bce33886f30cc12bee8b78afb15de154456a4afb8aaa15746774935809a01442844933926e24cc01846f3adde014467a4323926a02c415a8323093e1bcc6598aef0aa22b548b691ab2aca2bea8d5c6f31966456c29c8115093e64244179165207b0e3c9254cf585ce46acb774cb38de615542ae896b12de33bc8b6915b0306061429c8a4d247e32cc61993671a1604bc08c980d0e7e04541d38cf52a9a0d741ac8f4699eb045416d866912de25ac32c87d10ce60f9c1fe8d35006218141349401106e20d440187792ff20be410b976e9967127c4eec677279524d605882b506461bcc498c93115d2155469049318a9a156c577473b8cce5172379d3671a36199c379817314c215044988c430232064439d969e9263264c37981831322061491f867705c255345818d310f0f153c6a146f39606350c8b6854f1a610c8e15a80b1032e0c8cc7a8381192a06043798c4305b60cdc530878722ba346a3c3c669288e5e64be646f383022fdcb8e8b8314c2498429c8541230a346a191c2b503021bcc42086ef06451bce379854d0f0e49443f4d16d17b51e1e8b68c768de72f9427ad25118fd0c8e0c085330a6e14e424c86bb0d7a500c33386092e3a2d8215ac0b119a60ad46688cbf09ea0c8c62944f5a91263da191c82f22ca49445db42b58162334c65f854d300632d2058c0b10fd20eac15a8c9f197e152c65a832330063342191c0b10fd20eac15a8c9f197e152c65a8bb718a60c8c9db8a1b043645b40dc81c520023b94116846329e241aa191c0b10fd20eac65f82b5193e152c65a849f176e18ac490891f18a60e0436f916d26ce574c0dc81c5038632b450e85030cce14f428597cd24c220dc41c883b16961dac37887a50c2a15cc1dd85fb08c6096ca348eb8856b02c43f483ab126232d43188921123e2edc6298381064611dc23f98df038a076c29b85330afe124c24c8cad056a286c2df81eb0882596215ac57f0c6211fc05784770d1e15dc312821b2afa33443579677182213d46638935106e1dac2209397056913d6102860d087653b2191c3e701621fa41d58cbf126232d4490891f18a60e04379878713ba20d441d87cf0f4a55f46688323093214dc0bf98cd234e3042191c6af0a72314c3478cad0a1a125433384f50ffe331cc0a832326151ffe33987fe93bb14e405887e9075618c4abe8cd110364f145a58cc7100f5c2430785cf26aa532a3ffc5cf30a51e1e1d58cbf126232d431885330a5e071424c8a1d08fa32b429e84810a1a15cc3f5957d0dde522466846f387ce0eac6298931196a1a3c3188bb70702286c9268625043616bc3ff88070dde1bcc3c3880125ca2d2c60893d7198e24d429996d1038a1024213847c926b14e49e2957d19a124c631883ab176e314c24f982f22da456c4988a1b038a070c29c83e70d1a189410d847d0a0616bc240850b100a32fc37885728fd302c43f483ac926360c48b647e981621fa43188931110e22144ee893515dd27762f8865b252614da49ac887110a62f431885fb126a126429b835d264124d6546957d07022c0457085fd2a8620ec3d291ad0c2a29da498c9310a9e4d9c31886e12afa33d40c2818306ae18c408a8935306201444ee92fb10d2262c476894928060cdc65949dda2b6127c0c2818306ba4a4c91f84412a9a11f434989dd2cc524d65ed8d2f12b62574521853f247e24d267ac63122da14dc2998bdb1a5e196c29c8935a86648c45b44931aafa0e044b5896f17ca24c424c853706ba060c0c2923f264124c66a0896f12d618c468589350306061452681d9247e15044989786926b14dc299865b126314e46a0926124622dc23f4c0b10fd224c449a85530ab234848b6818503060d74c188cf50ce2350267ac051093e1984c12857d247e01c420349358fd22c04577980331fd24c605887e9126224d48b69900926b1fa449a990095eb48fc33b8661094a1264ac88030926b221c0c28885030648fc1ae81150702553433b8aa3066e19cc9858af49263) (q (ReplayFast.packedGroup 6 0x24242bc8c8b0afe45e459e98bb1aaa2dfc7078de703ee30ec6034b7fa2f2242459e8985858a3252368cbed121215e464582f50cba15fc32a86d116fe325c8bc8b3d31760c5c4c24b7f8b8215ec64885791916199496781f316fe0adc64a8619299d1b464848a0f121217c432a85390da2325c29f8c8297db15ec4848c910af2322c5f685c319292fb64848579191638d45f68c9722f22cf471586c91a9237cc0fb8c0706de0ec43a98de09a9345e42bc857f042630ee1b783ae97db1ad43764b7f8af2322c17a85f90cba17c432a829b062e2cf44c2d2df180d24264848579130a30ec15b8bed2be22fe258dd8250d55295e01e857f0afa02440808030930f0d5c1bc4909930a15e42bf8909130e62ecb798a571c31261e4c28909130e279458d8c3b17f215ec2bf822f05ea197432a831b02262dfc6a496f31c1e37dc1da81bd065236aa6a4c57917da4c3441c873917d214fc6e58dc704e206525bfcb1b05ea614cb138dcc930f2c6c2bc8bed05ea15fc109898717292426484898518762fe42bd857f045e2dfc17a826f06da2e5419b8e1f1c0e37e41da8357046a37046a48dad294637340df8d8901ae550495e82ca9a9306f46e64909930a30ec5fc857917da1814332865b17760b7c48493a298772dfc8bc8c3b06de0ebcb798d489aa70bd4b3b4c3ba2f2261417a85790afe084c6a98de91b5e30ea6d8c1bf03b136be5f681f7163530ee6a991790af20bd461d8b2b0af630fc62185c3058a38947038d55af425bf26a9c985066e2e525bfce27075e0bd470e8d530bf219741b48b7f066e23c4c8881d91ba12dfe32e85f906d238746a9857b0caa633c18b8319322246dc5bf4d53809a013c6a94bf78c3218e25bfd3fd1aa526162bd857f045e26141d78dfd04362fdc6aa917916fe0ae46a4c2cf1c1d2fde2bd857f045e26141d78dfd0af2086c6a496c717ed261e19b81f71bd12616a99857b0afe08bc4c28dfd076a06e46e449859b5e0bd42bd898704362614c8883b51c3e0ca46e98db102c24a7a6d7c57b1b5e261c10d89852a6664441da8dd31c1e56c41538d8a9b5f15ec2bf822f1bfa37ec1ab95329aa736bc1948dfa97ef286c10d8bba97e71a3431283972dc1295e2bc857b17e62fdc2e18bec8a9301ec03e834485eb382c2a499010cb615e42be865514ae45e417a8425128a574499e958f1aa6181c3508dc71bc21374b4f81692efe0b1412a8dca9aa715e44a2857d084a393a17aca570a9237c4c80865b0af215f432a8d532ba2430c99e958f05ea297470d860782da0d1403a950685eb15242bc9179079e15ec6488d4916fe181c72e8c3f0cda07dc17a4e5d8a92430c2bc857d1c9f563c99e95d10cb6195470dc3090d4213726a9ca5722f215246f899010af601dc03e842d05ae541c52e963b1aa5297670d8dd694af640452b8d570dda29747314a578a92393c21797972bea37c4c80865d0af619543768e631cba14849a68b831a7e354c29f8a569c9f640437693429c5b05b48fe4e1b9b9216a46f04b839706398a705ce0b2c0e0c1c7164e0b84a215fc2bc820f22f21bb2702c41d084638f20b4c169272d37c62bd857f2b95369e6d38a3b14c614ec5284da79b4e343c2a08d449b4f14fc29e8d1c9a9b101c71c4d139ade35d42588d5a970738142d48e4e930f244c4c3821b11a915262bf85790a92094410791792c0e0c1c3768e2c94bb15e42bd8a5c8a93386c3768e1b0a92369cac745499c36152468986a12bc21bb48bc977f058a2e0c705825505ae03bc6e84b83a2f22e0cc06825505ae03bc68bd5f71b31344e2a48e1b3202390c6a68df10dda15ec68b86190af2344c2ff833522f25e648234df19c3617c46d391610dda386a6d3cda71bd71b243764da78cb6195435084da9a9b640471584a91706369c25886a11cb52e0e18495ea8a93386cc8085790dda45e435085491706346c6f98e431cb65a7c25883410686369c9cb8e2a9707386c3768d430d4215242bc8d4d2bc22e0c6f8853d14c12e0ec8085791a9a644c70d86ed0d92386c3769179170615e46a6950701de03a46f595893061152632d86550a92136ac8ace631c8a16146fa4e1b9c3615ec2bf8255045664042bc8e631c8a37d470285851a92322c10d8becb227353c6f04e1bb20215e47318e451bea386c2c28d4d05822fb2c88c17902fa48fac06d80d1c2d5a7e6a6969f1885643e0db8536b213058cb429388b20f06fc8dc590597520e34548523b8bf219742bf857d11a62ea446a8383177648ec1b55901b2021a7c6f159018af215ecc809384b20703c4a83590180ee541ac7fd68123755bbe2bc857f2ddd56262c29588b1fb17c422858fb9ac2372c1388dc6b1eb083c183829ea6074c0c6cc58cd849208a2c64c06f00d60b32c29ce071bd209c46b45843847a09046f358319bce1614708582f8af615f427e8408b04b1344bcb560182c20752ac4c2711add4bae975930c9a9f58046e34a5dab12353a52bc5790af629742e18a56b02b610c2c3580d9b3a12c47084d7b9bea386c1388d7aaff3093411457d98cb6197432a81bd03724d22bd0c5790af6559603b9564addb0cfcb76946eaf330b145b1577f8af215ecbbf5797885e430abc3c6351c355dbe37686a6ae5f15e42bf82852ddf093c107563b9bc258ec6e5569f83ee2e0ab3bc6550d4d37c66f885851c7d) (ReplayFast.packedGroup 6 0x11cb1887070df652fc59e8e392c064d2218cc7451c4215e42bf8dd501e20c6417682f11bda53a410843198e8a044c32e865506320c6c6fb8e210b0e01744f345879bda35bc2fc85f11c220a7413889b6863337546fb8d6f1bf61d147108de902b200d42bc857b0afe0c64afc8213063e390c1378dff29a6011c37c89f50b8a27ca18ccdd51bee35bc6fd87451c4205647028d8d063206e4717858712110c667028d8d0e8a19740898655063237547108e0b1b663554a2a83271bf9382e07896009c0b1d1432e81130caa0c6401f8dd51c42056402581b72b2239046d98daf295a06a46fecdb11c5d37de6ea80f10e8a044c32e86551bee0c6c9a983189bf703546c68df9836e56c26fbcdd501e2044c32d8655088638fc2708f1113da45e44fc853b13e137a62bc857b0462091472184350bb136c61ab83ac8e8b3754c8187449a9b01b40e081468e8b1d146ea4d498d920dea3a2d5071a9a38446f88dff1a9238bc152874518761c14035806301d2038c6b78d8d1b62020c04e81891b8a574c6c68e3b0bea390423e81ab08c62a0a6a4c1131a9201ac03180e901c65f640ec4d4982da37c46ff8d4d1c2208d461d80471a9200d4ba881d51b8a06f40df8db31b1a054c9f495409b8305b4ba84db18af215fc1378271291637b26d6d6650e1d35367168dd4987738ec06f80d901ba38446c68d6f015a38a23a2cdf10e892dfe207865d0af619545bf8e3c8e8b37fc3a28db302a636c402380351a9a30ea5bfc4152bfa2dfa6a6c0d30df235240788dd49a93352471d4c3b8e8a36cc0a980f90e4a30ec0cb8dac987704ec6d78e408e8b1c340b18dc11c5e1d1461d8e111a9a37dc6b78de91b1a071c0648025028d37de61d8e1104aa058c089865d0af215fca3687f3239137a63868dc11c5e1d1461d8e111bee103c0b18dff008e00d406a9879032e05342918e3d02b637a26fbcd4d04aa64240de8dd49a9b15ec2be807701ca03cc0758d8d1c7635bca53845708c2353261dcdc11c5e30ec06980db01ae35bc6ea8d8d011606f40644c3b9bfe370471780350bea30ec7218b3d1aa6056c6ea8e3d037a1a8437083b48e8b370471781631bfe1d1470882a71b1a071c0a380250192038c6ea4d49883e588c3518e3c8e8b3704717874504aa37fc01a85f50dc21a7c6a486a105aa390c71e80d302b6354a3a2c3b50e8a37526e0cdff1b82161c1528d8d1c2203946f9c25505a937061c085f51b8238446f98e3b1c8a37dc37482f5071e2e926fbc6350d3e390a6f9d9031ba937066e08e449bd336c437c4dc184aa37fc02380350d3e352472186a1047238f40ad86f901a60b526d8c2391876390a6d7c4e30af615f427484ef1c7a61fc71c4dada37237526aac1a71c81354e02382390df130ee34f8e44921336340cb890930f252c408d405d9b4663346ff865d0af6195419a805d0ea2086c6f6831b05e227d23a2c1bd037638bc2c38d8c843b087419a86552b521aaa10ec0ef04ae0b5202ec05d02ba3754ad48e3c80bb1d1410e805d046e011c2bc857f187651b4b178d6f05da00ccbbc4c3b808e37b4b1281e32701087610e83291b6603fc61d8dd480bb08dc2bc857b081e35246d9832925a635246d9805d00b2103c7219623082e03cc71c849108ae11c47208d8d034e02f4a7e870e843b08746ea4d498af215ec2078b3d25a6390a59ec40f1c0a105c4c2d82f1c71087619a8751043a0c9471783291b661e2607796128ea3197432a972f063258ba10ecda302b208dc6f681e305e208743a88789067d1d1611b80d3167a37b40f18c911c221d146ea8751130a08746d9832502c258447174c9181ae0edc6ea8d8d17ef36c471747458f122cf46f68057046e37543a28d8d01aa35bc5fb95c5004a30ec19f82ed05e256fc6d14c3b86520c946d98e2f02c206f40a34bf7851638a23a2cdd50e8a2cf46f681e301a617e432e804b17ee09bc8bc946f2a6e0bb46d18e2902ce295c1bc81d5037e0daa5fbc04b1baa1e2459e8ded00ae034c11b85f90cba2fdc7178325067e38a417682f11b46295c1b5837497ef196c0df938f0a6d2cf659e8e1101ae036c6c68d6f1c522fb6148965c967b5cbc71440ad811602b2484c09912122cf40dc8dd496ff4d3471c4b3d81ee371407d80fd1b4636cc01e804d268d261611b8329043924266c68e2f0b0e020c06a819712121c3c3aa80110af615fc1178dff130a36cc07e80f9065a37146d1821d046e08cc71087fd1bd926166c68e2f0b0e03dc04c804d130a37149a380fb007a368a4c2c04d1c5e17d437482f5130a0e3c4584985b2220e24489c38f172d161e2bd857f0556161a484c57b0afe59b42c3c22f1bfd0bd62c382f507160bd41c0923b32091b461c683831599161e5d4891112260bd41c085f90cba22dc1c8836b32222aea17ac2f50caa161c6f186d10d525e8499546d19aa6161e2bd8909192215e46458bed0b821b4464b8605261a20dc3f28587056e2fdc64a4587930a15e44848c8b0da2325c5f685c1261a20dc96a96d503e6244c2fc85f1053a161ca6895328b0f242450785f90be215e464586d1192e2fb42e0930d106e4b54b6a81f3130a0a7404c86650c0a161c1e7883b0f4a20e439c82f50cb6197432a91cf180e0eec178869d032a137c2a08c6e930b242459e89850af2242464586d12be2325a368c6d117da))) (q (ReplayFast.packedGroup 6 0x368c70a82a71c051c0e21f87029b73172407e8d5b2ca236e21fac3e7015e0fd46d18dbb887603c46d947038e3615f42bc96ab095210c42bd85d9270a08c41298d691ac600dca8d87031ab636e6c128d749b6726140eb4da38bea11ec4ea43f588625fe41fa8e03054e216470a4703882a58121fac0f127f60772185c5790af63764216843b087e430c6b080330106035404f94b50e0e1c0c0cb870b01760c2cbfc8dc9054e4b4c6e5430b8e361e9c25480431bc2105c1858ddb304a36642e48da907ea37340ac82450df50fd66f88de1082e0f9c52e83f509c6479a185c4170086196c32a850b2c6a13746e6830b1b8e08fcb3293fd1b511d161f38747015e17d4240847b0e8a368c0028ddd0af215f45148db30b8210c499e8b7f145d36ce2bd8a2b0af228a46f08daf8b8628b26d1c0051b4611249804da3800a1d1c1f385f5015e120423d95331b5e57d432d850114ae368a6d7c5f108a5368e59e8a249b1b02bc6a64d6f9cc65e1c72b4d5580ca077a6a6c5f50af6337e23e91fe930b010432d807b00f20194039816f130a430a648c5f9012e010432d865d0be215ec2bf865500a249349a38453091e32440eb8145292260949a44c9182de05023a3c7472a652616093865b0caa0f7c26e81672d0a04a23a3c747130a324432d8005089214ba648c0050cb617c432a8c912c7a430c26e94db08a5324605780050bea15ec21d847d23fe2fdc222c4451ca611847254bf7800a57d42bd91ff0cb6140452b8b3d0af233846718cdf17ee30ee2e18ce497ef0014afa865b0af647fc280857919c210ec29c857d17ee10c499e8ce716ff19945bf4bf79cbe39542b38e5a96ff1814c0a4b3d9b762cf427384e91b692cf672484ef1b71295e0b09434930b1d1c05780050bea196c2bd8ddf1b3222cc23e8dd923fe118c6eb93012bea376cb0c850109ce337a2c3c04d020e161a459c43b1bba10fc45949099b323774459c18f1ac121662bc857b25a51e2e32d85790afa19544cd96aa8e8f0014080874709aa4c023a3d0c300f604aa3a2c65b241517160da81d6888b118c2338e4682ef1ccc0bb43198cb601340288504843b0cb445941ff809650120fcd7532375001e1768054800b196c29780051b46001c6ea809d82ce544202ec04b14ad00462bd857d31c5001e6ea80111c7639040028da30bea196c2bd857d02ce07640ef819700ee038cae68d8d08fa37142318407000e38e42848db309de337a008ce3b1c8200146d1865b0ace38f4b438536800f38ec72080051b4600f42fa804d2b2206d46c6847d08c62b4a002cdd5002238443a28e2100ba00146b780e9002238443a28e2102b215ec2bf81d9032e06e40de81bf1b8a36cc6c68e4101f636bc09d872903be1c4403c822b2a8237fa002c007000a06246e28dd5013a06e40ec409d8e8a00447088e2100bb0edc71740118e8a388410e8dd4800f1d147108113048208f470887511bd9001600387451c4205640028db301f201746b7809d023630ec008409d8e8a38842bc857f05da0bc46f68e290522084a02ec0051b6603e402280071c761d1471081590af215fc06e801102360bb41788ded2bf2084cb11826f23a5004607c80451c761d147108159006a15ec2be87170e3a1c8c93f840f2c46104c71c840909c604f419497f91bfd00160038e3b0e8a38840ac8113006a01340ff83190f161c7422280051b1a010c37c8747013a37b4178964f0236371407b801103f2161c6b782711c22017419f45878afe15f401d9828813b001c71d8445006a07fc3a28e2102b200146c680430df21c1418c871d009a044c2bc857f0afa00fc3a88e110b0e0bb408d80f7001603ec0188dc5011a35bc04e826f317647ac7218dff0c6a0a9c4f045878e8a044c3a88e11008638840ac80350af215fc18f95f9042637fc721826f2bd900160038e3b088a0c6438e81ff009a1d147108159006a15e42bf85871c2200146f6803f2b22371407d811b05da0c7cafc82131c5237fc721826f0522354c6b787051211001618c871d0b0e38440038e3b088a07fc02687451c42056401a82f12c9e046c6e280050022564437c803b0e8e35bc13881f88b0f01343a28e2102b2044c3a88ded05e2593c08d8dc501ee3534ac8444581a6036406e8d8d1ade375404581bb01910c660038c3b006a001c71d81ff0e8a38840ac927f008e37fc3a28e210af20c6418f8ded05e2216218cc1130cba15ec32a91b7063507fe207841f0826261471e40078e8a38840ac8113006a197432a8de90632371407d800705da0c6c08d87510e3a38440ff8d8d0086035c93f8dd501e2077c0b7816116fd07fe3a281130cba1954003831b0ea2384471083b717ee3752003cdd50e8a388410e8b3d1bda0c646e280fb0e8a38840ac858702361c743848e11000e35bc1388908800f03c42fa8007088a46ea003ce11167a37b418c8dc501f61d1471081590b0e046c38e874b0e3237a42bd826f03fe51bca9b8dff000e27d42e297f91c8517163a28e2102b200d42e28c910df12cf618c8dc501f61d1471081590b0e046c38e8709022615e42bf87510426384413789091ade0a447144909810a036c04e4587863237143a28e211bd2056408980350cb619742bc857b0afe15f432a82f11bda38a401f8751042257e498e8213063e0a44708807d1c8609bc6ff8d6f01b6) (q (ReplayFast.packedGroup 6 0x4846e3823f006e012c020857b0afe37642108127304a376c0b48dcb2c76337c06f82cd0e9259946d480ff247e022cc7d95cb1b92001ca3742cd81be01746de87070f8e0f7c1668ddc87bf11246b080852c990b36c128ddb0ad212320b4c127304a19543558127009615f42bf80411bb205a406e8d61011600c407f8da9304a376c2248ddd0ad26334072865b0af609548f884251bae297428284eb1a3d05a60908dc7319a37240728127304a376c6f08dd9084208fc01b804b008215fc2be81691ac2022c01880f701fe36a40ab9513065237cc6e641699b92011c6f08dd90842371c11f803707be1bfc3ac81691b9a02646e48de1047e15e42f8845309aa2514b158a5d297a36a20b4c0990bf209540b4920f05990f7ec128ddb02ba055c6e68da904aa47c41ef962a824f37846ec84211b32049c6b080dd0a3a1c240ac815b1b9a61cc6ed47098242371cc668dc9008e378411f803700821be438287092d3236f2384d8cd1b920394025857f0afa0244ac880311b5203dca89832d2cc6374a28ecdd9024e358406e8d991bc210840908dc7047e00dc02580410bf217c42bd857f0caa58ecc7d829d11521474ac88da902a61c240c78ddd1ba257d436486ab06fe0bb41a0897d04563722384c15323a514766b093031391049e6cc8dd9009601042bf857d01c2022c01880f7024e05640a9815b1b9a36a46ed9591085e57d4bcb98731b7a37742548dcb2c761c24af38746824f376409380df0a3a372a384c18b089237722e5c65b0cba172a28ec04b0afa15fc020808b0062038432d865d2c36032428e85cb822261dc6e8451d8bea15ec0a29764824f37840908dc7047e00dc6ec8421024e49fc3ed86f90e32012c2be857f0082022c01880f71b32112428e97970952047c3508e588a3b37746cc84211bb615a4257851c824f196c2bc8655009201146eb8da9084a2514c17899a8243378402585f10242049c6e682450e1232446cc8751006a056422980e119be376cbcb842f1bb2372c06f963b1bc21084020857b0a4214a4926807f1bae091c0248a5d0b95337e32a850b0d5532460938b1b8caa2c6a384c1270caa57d43554127ac0e0c1c6e841218096010432d842d0876039c861812104a2581c03f8171024d04862bd87451bae105c21f8d61006610b486184a90af215fc6e6870904de5bbc10991eb1b960bb46e480db1ba20c446cc88b302b2048438c8d528e133734122857b0e8a375c20b8049087e358438498251b321d4445981591b961d2e06d91d28e1310b4861843b0cb6195426e805d22b902f605d80bd1bc5028ec128d99218612a46b0804119221c74384874b014a028c06d800d1b9654dcc398dcc9923366402585f90be215ec2e4951b1b523734c1781652bb2477452e89c694530c44afc4985887e10b442c885f1ac2372c06d90c3095260943518d991b9a22cc0ac80a50e0e1c6c09082ed2bf2396242fc5790afe09bcc5d98fa8e8f37646f084210af6037c24687c70e3604742e4815102b236a403f8dcd305e092c52e8a588b8b17c407895b4817b001405e816f2a2217123a2c47123fd1716afa9825008217c422980e902de15fc2be8d970096022c01881d7088b196c32e81bb036e044205ec005268615e4218857b0caa4e1435440bb800a15ec05d845723fe02f42e290c3085a1112389d5012185171600285c50af6115c8ff84448e07196c32e865500c603a49a445c5800a027421d80f10cb6195499584dc843f35c42338d76817b15ec22b91ff1bae119c6ef40bb8e8e001405d80bd1bae087c6c6447b8bea11f210fc5791bae10944a2865b0caa10ec21f8d611bbe52d40d381971b5260bc9fe84dc817b001405e843b01e210fc10f8d71130a52d210fc42d0af647fc92690c3087e03c421d80af1b6632440da85212bf902f605780050bea15ec66f85f5015e11ec00280bd043e0014218830b8af215ec2ec421f84ae09347098e01054e275205ec0af0bea15e42bd8d4d08f6087c72640bb8e8e02bc00285f50af215ec1f38745061602f405d847b1caa087e5158daf145102fe32a86aa8177196c32a842d087603c486180bb296a065c05f97a709b902fe0b380bb296a065c9a840bb887e010c0578d79082e02fc6b380d7048602ec10f83f582c203c42e2421f885a430c254843f1aba087c6ad815330c9087e21f8d5d07ce17d4c128d752bfa13ac23f8a248177035c21690c3095210fc0208d5f017635740cc96670e1e1c6c3938db88177357c043824301ae105c0788043015e01349578161268e03dc07f8d5b2c6605646b491dd04a235946b182a703c602ec10f87590e2502fe21f842d218612a405780410e06357c04383f5017e015c05c870f0e361c9c6dc8d5d009a4d1c41280ff1ad205646ad40bf887e03c405f98cd1aca0aac6b696131abe0fd40438d5d1aee13bc3984703887e0f9c2fa865b1b7606d46ae850908fe35dc2778a24817f10b486184a9087e02bc0208d5f07ea021c05f870f0e361c9c6dc8d5d009a4d1c07b80ff023a356a1fac1a11aed02f61f38431017a035406b8703087e21646b340bd88620f9c1fa87070e1e12ac381843b01e210fc42c8d6710be02f44c2c1971b65217e15397f91ac91c0e21880af0bea217a1fac43107ce010c05785f507ea065ca5a870310bf11ec6b98449130a217cb2d8257049a) (ReplayFast.packedGroup 6 0x1c267978e8703123ed2381c1a103323dea36acee1033a3ae2270c03d008219dcc67865f09c11ade7d8944f1ee5172e33397b08b8b199c2ef44b78c0212da2dacf312f0a3eda28ed0512eb23cc2282c67327a9134e30a829c896f152cbe8448d8c0a18244524445880e14221e9c60d0ce65e6a0fdc1fb10fe155c43d41fb8ab6157449440a181b609c40fd874f0e921ec438383d3001e0282212c3c500c259e43dd84a929920fba1efc24d085616d42ec42cd872a0e1c5dd421f8982134c33040ad859a285410f8a11015a4ec450d40ad8cc602b45108675142619cc50c8671143e287430d8a17314220dc401853b0c0a1a1435b85c32486533c15289d2859b02b45108a17143a5afc42086ef142e19c433a8673143e284cc508a1884fb09f49df421f942e02b451085510c4e19c433a8673143e284c50c98a1105e459436a81ff8d1227f2056ca1d142e19c433a8673143e284c50c8601314220dc3f280ad1422120cbce89d2815b19d45098a170ce628643388a1f314220d43e5853b0cee27a41bc86570c62486c34a86910d2614dcb0480ad259e05a687982f11ea502b650b8675142619c450f853b0ce6286433b86630b86286c9d885bb142a0c7c28684b70b0a421a02ed6e313f9015e02e80d303be015c056805d01a605a4788953282d3019432e803b0cb602a491f811102f60762056c21f00bb015c056816900ae01741668dd880bb015c06c80df1b06372c0ff805d0b9505a60b48056815b376406c80df1b06372c0568dd083ff00ec2bf857d03fd015e02b80db07be1114afe8011091a384c6d580db1c2e13ac06a8d870cb6109406d80d51b0e372c0698005079e196c32a84df1b3a603451981891b7e595c0db845726d9123624680d31be51236222812507be02fa222c3df00ae036c06a80dd01a600141e7865b0cba19546ec8db71b22385472898cd1c0612347118329088a059c26f8da50ea20c6c2588def05e22fea222ce511b6e17d432d85f90cba07740df81b71ca6140c37484451c611236c668e031ca236dc2fa865b0bf219740b6990703ba38c40db832d1ca6140c374844586d613a4625838905e90f7e02b83df01ba376406d95a91c290f7e069932b00ae036c06a8d831b960f7c09298cd14ba37846eb804b1b5210cc0698005079e196c2bc857b1bbe14242778d2712ae353c953824f0ea205ac95540e1800a0f3cc7e405781c2015c6b88d5d1ac2196c2bd857d0a0a140c2468429080e11146ac80d72b52359a222c0511ac217d42fc865d0afe15f40df81b7088a031c6b6836b0dd200c497782f48a0b35dc2fa865d0af615f432a8011081a4d346b9847d00fa10a40df82291aea35b46b284e90ace0cb4638448d9ac2087e0b380d303bd038602b8d711ac2034c32d80e12f4e140a070c65d0af61954933934c80af357400283c501c2356c07c8d7709de087ca99848d1ab2069c2338056891b56c46b0421f89de00141e283e71ac2196c0cb8057043e643c6ac40e19aba038400283c51aba12346b980d91ab201746af80fd1aee117c0ce8056891b12346ac80d71ace35dc0928d791ab20f9c2fa865b0af215ec233850908fe338461d8ce2891b196c212c05d0a6d03862778d7680af015c02c80e087bf11c409342cd88864c020b4c65b088614d2093c57b0afa491a092c43510b10386070813a82470f141f741218eae04e2070c7290f6e0fba045c2310486091411f808b1c0d02ee34e8de2811717e42bc85f10afe379cc7a9606800f4674b1b4005a602001c05d808b000a57d432a80e32a0e1aaa05dc0050176001c04580e10246112405d8005000e048c21d8d91024235f42fa857b1ab206246c08d9308fa2fdc8ff845f1b1d0386091843b2bea04846be80410cb61954a808d4d2186363c254899b01c2362c0ec8197024a05840b68d7f1b120c9c3d441259b2236542bd81df00ea03bc1148d872be63612091c1210b8a077c32d865500f605bc26e90c28243196c29784d50e25022e00380050af215f4b55808b09aa1714b1440bd81fa582a045c005017602f4003808b0d3a10c442c8d870d3e36242bc857d2d561704020865b0caa1e2c26e8539267a03846c597f91b0a0a941928ba716fe2e82070c1d9037a06e4bec87031aa9028e32d86550a861372045c00701c64fec0ef4007817a02ec002865b0af215f432a8d83000e10c4b5580a310b21a7c045843b130a1372045c005017a02ec6c180a30af2001c218857b0bb237346e582411bb2037c6cc8159006a15f42bc96ab095210c402580410be215fc12682531b92371c72c804701c2376cafa8453011600c407b811f0e3a1c7c93f874d23c60ca4c178da881c3011c6e580df1b3200d4285841f0f16217c4be40a38af215f400396ab009601042f8857f304a13546ed80a31bb2114c20f80e1011600c407b80ff024604946d492812bf2055c1188259049a095c6e38dcd1b92372c01b832901be544a051c57d0af2001cb5584d51bba01746de98251bb610c42bd843f0e8a1a7c42c8d610bb2375c6e68dcb10be06341188049082a05743a540078096001c21680e701460484c0c8b1a8243048400380a31bc210b4861843b0cb6197432a8d9909ba22ccc398e5906365792051c42d2186039c21f843b0242371c32d865531f6049c6cc84dd1166028a093c43b0cb6017429a40079bc2)))) (q (q (ReplayFast.packedGroup 6 0x5400d848d0082225c48f88f527ae0b041c595f11231006600a8019070a0e2c47a401987a6006c01e8015003201bc03589190cca089c48f861f2b461704ba288ae80d70f4c12e82b9003601ac036930d12ed01b6246882f107645643d2834907720b6419a98ce80d7097400d8609091a01acabc86b9066a20bcc67915905b20d22035c3d30036182424686470cce1994c22957b12861e6419a883b2aaa138201ec3a5091a19dc036806b00de01c43a6897b003600541d2892511a65b1c4884015874a123400a88d30cee00f401f91a306da22b415c98c900361d24036806b008201bc038874d12f6264437686650c3e62d4ad1403b8a964f2200bd40119c2229a00ac48d0cee00f401f91a306da005400b94011121005e00a848d0cee00f401f91a306da0b0415c88a6802b01b400b8405028e12340358677007a00fc8d181d5002a03241b698c9003600ec03780710a0a213442988631cfa3c847678f6d0106035442b94330a76404c05a81fc8a0b1234035806d0cee00f401f91a303aa0db4c64803b1cfa3c846e58c3b031e4f2c2969010880b5eec246401b8e92123433b874d13161d2446882c100d601bc16a8749074a26544bc85ff003201bc03885050bb218b49cc85c10e92243446883a5132a006cbd1881522f6101434f921a880b1d24468848d25ce633a00dc74900d600f400d804100e224e42029647129e12444b88483219e3cfc86f84b10d3a436a282c749121a01bc00c822711a20e944ca97451306170c10d9094891b1d2400c806f10e21d7c2e0848d131616844bc85c319be260a246c75f0b82141443a85a111ba12343d788a711222264a2288370fca51d445147af90ea19a428287af119a22e430e93450906231a3d7c75f0b82168443a87af0c3e19a4282934522e224b424189628f5f23743af85c10b4201ac03782d510ea1d2401f897728020dfc3d7475f90ea215445588dd114e1d7c45448ab90aa21d43a488d911ba22ac3af890091bb01ac03782d50e9223e467148d9976a511242ac50510ea1d2446888cd117219a430e95a3112223e41bc8854915f246c2e189189113119c86a48858c2a1142282c50510e30e9443a88d30e9226544c89445105e4564b2a8925106e1f9498785c10ec201b4035806f00e2168447c897b267e22b2282c88910ea1d24468888510e21414a22883b0f4a5abc458488991120b0428248858a0a22243a4888505822342442c50511120adc3188875007600fc30097170dd20e0446c82c1116a3384a22882f22b24a5412d84d28a0b235c3a4898b119a222443a9401114e14144bb8605261a479441d891f0f4a569444296af120d222643a874900da01ac03782d5115e23444c58889068a243419b838b215e0eacb588922911322bc3a48889002a01ac064806f05aa21d4036803d007e07747908ecf20263f740d382f11eda206480148af90ea22bca22883b0f4a236e46b83bc91b318c416988b123ca23d246bc381254922be43a88cd11ae5a94457891f0722569444248d790ea0cdc48348afa5d622a243ac8af10ea0e9447888db11ae01bc00c82270c6223b4160874911de569446c976d055e239cb8488ea91b723b445782c100d601bc16a874911de180401e804100e2236c472849109065e7440a86ef199e2374b2388e10a96437243ac875002a01ac06488ed115e0b0403782d500da005c0ee8ecf2026069c0a38f6c99c70de4b9e432f87060cba670d4010582224266fc2272e893246366861306e90abe13082ae987700f401d92f897ef0e4498b466d8cda505a5bfc21b24312c6e33082fb264d0e963a483a4933717fc1c98629250648d4925498583123f0a480c3d312f1216601f80412f36168c2fe96da874b0e944c5885905820e4c1de89010f3925f61788e98920362c448648bf85ba525244ac2b907264644bee4859874a1d2446845a1807e01042d048558c2a180401d803f00820a6415b845508a214e4240923730350e9644a9367130a21641d288bf116a22c41cd980b10a90e9644a88590c020e943c788f4874b4d9c4c283a510b122569b3898510b223e44be8901112a0e9616083a4930b198c33386650e9a250a480c85912fa0aec12e86010c3600ec02083a507264ecc9a2924f106e120448095212e910e9642c86010c3600ec0209251074a21149e387e50a725bfc31e497d90b223e49b3861b117e22c444886670d120e3cbe2495b8cce602a47cc06b007600fc037861504ca0b5414e478f873e1e3a434c6870a9a552a42cc85910d200f401f8041129223b42af89770c0a25f447c86872c8e256a4bec8cd074a241a47cc669119a18a4aca478f84c21e3a42cc85900d601bc45382d510d2252401f855f12ee199433b8713119a470494c891e90b321a401f88f9129223342af89770cca4a3c48f82e1319e0ae41c9885891f321a49b388bf11ba18a415c965311f121a648388cd0cce494442086ef2f9a21a2191c21b0645255e407876d303522ce258856a91530f4c4bb48a5a2b245942aa83a12909217ebf193e690b30cd497547db8cce63623d8c3350f170e3c16292a92dc51d3601f80410e991d5e95486da8ea3186c31c474fa2ca1dd23a6c60d0b491d2e30d92448a0b00fc02085048e93184401d80410a8e11523a3d11b22d91d162ba92168e3f0e348c447138bfa1814300979b12ed) (q (ReplayFast.packedGroup 6 0x18b45bc4e05809e093403f4e038e8e1cfa6ffc1e9042537f633585889bf70b8cc5d92da9bdb3f0c7e986351fb137a6be086a49ae3573cbdf8cc296f7000c0f84b798b9e618a5b6c5c11ae12d9e2a9854f19d12d7e78485550aa215345684b47a0363f841788f26966f00b401782ea964b01f403c852a962b105ca3c4a75989e086c5d943bf877e2db24e2c6870ab61b621dfcded138a0efc5bc8b2514ea37a446dc8410dde61721dfc9c50a7a0efc1c088db162a2dea592c53d164a2d1c1df838111b62dec8b793d116cd2c9659b83bf0702236c5bd936716be2c945b64b3796f24d9c5af866711b62dec9ce8b369bef19a49ce4de991b62decb5c8b369bcf1554c464dd383b240a25bbc2e3041d23460f785fa877f2ddc59b83bf1bda2db45a388d116f2236c5bd838f164b37a458ad3d130062d9a468c8db16f6379c6df43bf96da236c5bd8b370d120e3c91688410dde0efc4688b790c02379c35e48d185c20dbc1b28d9f1ba623421dfcb37164a236c5bd838f0d1248b419b88490f4a2c5416083be91b7236c5b6434d84c20e7c1a64df3afa65b8a6f7c2dd06912d562aa907a91b72ddc04086eb16f2505458a82c126ce2d7ca44883710761f943d2979d0906236c5aa48318ade20c435e4deda6ce2d7a6f4c53d1389136e33084db079e00126f3c53f138937768bb98da9bb35f3cc2e4dd580e60d126e9c545233d05e6174817906c9372e31297d49b8f089c125824d0d4d37163e5943c9b7f0e3c34482df11865a2441786bc8bcb19bc16e85e49b7b097ca494221802608826ddc25304b20c6a6dcd3d71a7136de1c4922b22fa4df26d9c263227d36be2188dab87920f926d2c31705c6089a6d1c1570a364b1c0364d9d871e4bdcc5244cf81fa133a6cbc5790ce619826cad1672359048612298ac801b183ca65400b846a53f438780b70016003409044d182d61344b4e4d9387561b926c8c39f28a1363e33986a69b1b097c30d82c52fd65b9a6c5c2610c3e0b0430097490f2a20dcc228d898c8e63626c3c3bd25b220aa6c2c6010582497c35e4d8185765c2a6bfc60128be5afa6bec08d030d35e612883449aef0e24915884122f61bbc35d8647230d35d61c2957a9ae71b5c3ae88c69ae30cd43564d6d845a08bc03e802f080d005600a92aa9ad30054ac84d67802a644257ac01515e9016e00a805a9acb005493b4787802a1e1a6b1c0153155357e00a98bc9abb0054c4b4d5b802a47526acc0152f51100600a84009aa70054b894d4f802a457a135c01504d5353600a985e9a4f0054b814d1f802a460a671c0152b55338600a927499bf0054ad64c3b802a5b4a5dac015255d2df600a942a932b00549a74991802a4a9a4c5c01516f9260e00a91b292f70054ae94979802a553a4bbc0152ad125c600a949092c7005492044a3802a128a4a7c0152525252600a92c89287005495a4825802a209249cc01522ad126e00a849a925b005491f41db802a076a492c01523b900c600a803080ff005403f4923a17642e42308eee923f1044212491d853e099c132818692373a94138908a9233196cc1a8004922308b49da824d0d59243632d86572dc9241e252849f08192406316822a91f30054219929c8f8b3b940d28f7e8273055409c448988c615940d384890f8a5a3a47ac66726b500f620f803c91e305aca6f48ef806e6302476c667273523362ff88cc914f14f4453430b886a0c2a475c6052d891b461c786d091cf038cc83474981ce1d22091c41102452396250981291c30354c3c48dd8cee496a18bc677062d234e1ce977091a319dcab948cd8c324a0a465d0c32a29232633496a0918f180cac248c3871e5b6245cc0392cf11d6e11c875a916b005421b8257256922c60da93fc915f0a1caff48ad834e054c07c84ef0f82585a01ec567007922ae824907b03563b92454c6872d35229e337945a91471bb483d4899802a5ef4945489786ba061a448c1a51ee921d69b383e490e30144026850683bb019403181dd10ad218e27587bc90b33e7c2308fa290af014402590671dc2118482e48558ad2419a3b6cccf0eda5afa429c16b29c11b0e08386c3271d0c6e33b831a89af19dc26b8cf6909b1154229842d01ce124241ec0151239087e0b5821f29bd1f0638887b70172003c1f747af8bfe1804644475f8066037437f474d8066035437b474988e2032a389c49725ad11a62d587c108d1168e00a86a5266209649dd45a18aaa20f4c464505806a00cc73444c182d61304a6f44e1802a5ef4aa6448d812245ca202c67527c10f4e301825d057609ca1d2d049076e409a150c61504ce02a414e41fd802a197c49a9813006101c65798ab107362b0a037c677308d01b60ab813a80d70a6414f81e70421010600a807f254e095c353403f802a03cc8d992a70d4d00f60ad84e9034e146c96388288037005402692cc80330c9cb1b40178bde17dc1504015802a123433b803f0082006445a88b1003623242d193d7002e224446687f90b9e1e5446587e50c32216200dc015003222d445882df007a006c3028665274605cc8b688c30a6e124c2ef403d802a006445a83831161006600d848d0082006401e82c1002e241c9eb96c712ed00f61c2801b04c2123433b871300da1af498686b90a72191c33398450f2a45643f2879d07720cd427089491286187c42c40198032) (ReplayFast.packedGroup 6 0xaac3ad4fd99fb23c927fbc391200d3bae8338edb08ce4162255c70709553b2e300948d28892d1e5a3931f03564b8476540478092011c0218eea9f7f0a141674e6f806a00e40198e6e9e7f212ca6b8ff6814302847324f239f7e3c640aa8f2288131024c454e6b9e7e037c06d8e84806f00d401b80331cd5423e803901303523db2843c35d0cc123a6ba288e92399246632a89189fdf0c9c1968fee925b41442034111822224b2828c57d25d13df67b686351ef939fe0228e7e9feb18d481b4ebb8582632a488c0451d751ade35b89111d8a06947b24f6b9fea3cb275ac3251ed5190675a8640a08f119c3ad5025a54a52dc8ff8508a0070d4c3304eb581be3ad2007c0390df61c1c04f800f272537fe6ff82131fef15fc3304ff59e4218d479a4f83a00618d48124585806e161420e95e88e9b1d3438594a6980316a46004ebb8092011c7c14e7f808e010c75d4e7b809e092403f4e739ce639fc7cf8e7a9fc312048268421082659d482f4fd9a0320bc47ef4ebf80863afa3e2c7c520913f4e1ff96ba9f7f05640a98f6e9c2f012c70b4fb7809e01fa7dad2a50dd93e7e194833e9eef3ddc8a6841722793dde210841322893dd677b94b51d2d3d4e127825506293cfe73e80dd20193cee76780d51cf93c7e79d8f1e9123224476d4f3b81ba03647324f1f9d0a035476d4f0d9f763b940cc8f7e9123224481f4f09b1ce1242320d48328fe3bca31fc24f04aa0c6a2edc6410bb618fa76bc2e305ca2df469383cc9d8f4c343329486961b0b141608b0c9d6b035c76d4e87809e3a1a749c0d701b6399209ec0f902793a1e5be803103ca471a73cc15b02a63dda449c2c50582224a189c3130295399e0b2814a9cc7070c92c4e5f8d5614a4290814a9cbb0f1c0184e5b8c1e3966339859c9caf20a4a2985c89cab05bcb4e4e5382de394607181de9c9f11840049529024537f6a59968e9bf719dc18286609ae735cc6fd8243046a426a6fdcd73211e08e48584d73846e091412090949637059402d49c7a5da3c92488c6b7033e066c75c400b854e002a473c9a9010226ba381c36f07591b5647387030da9239e7628f65034e3ee2456c27702322a12428ce7b1cd239cc73f8e7902a60ca411b82f12dd9104678f8ffd1fee10447fa40a19d9e3b2c7718ecd01423b5a3d6c97f26551b367338eb503123b1a322c41308be22b2305ce931e7606247df44118822119c3d644258dd619c4366864502da2144375867111ce1b842f785f50c5a1b3c21281df2aca01dc03a86a50c1612f458d48e783b219144738910930b3bdc23090d8922319140b681df00c61bac37080e90ce21a94a8488510bee025c9db891108624e142cb85ef0d9e59fc0f881da92373c54231845f1e19239e375921b02da2144338842f099238a4372932b0dc24edc47381bd00ea018c07485ef0bee47fc1a293b50d9e025c28482fb060e07c425146458c8a2146375950503b1191637586710c8a1b3691986cc8deb246c86246458dd619c4354938d0a8a182e8b68e288b17261474b4425884a1672279c31b06e910960b685a5060e53e2199c631314d04d61ee8e491bf65a5c09a8a0b13921fe43cc88491c9504d6b4b8dfb03e60f746b98e4f108e1bc442187cf0f0621143f2880325aa37ec30d96970cba197c17e81f307ba392417182d90cb21a24199860b317647ac10786ab00fa01e4118850b0dea21441df89c30bfe10944de9673026a271a212c551090615c209ac5c30b5660f42c4858b1bfa595c24384850c8a10942a6813509e5182e18085470c15393eb4b8dfb03e60f74c6d8d738c3626e412f8d729c971a24aeb89e09bf737ec5078e4b1c9b1baca0d4e4b9bf6282c0f983dd1c920b644dc825f30a137ee32e865f05fa0c040f983dd2d2e392c37591b51bf5392e53089cd0deb097c3fc86f5118d0f7617083dd143e197c50cc5470a5d0f7632f82e11c9227f41ee8a2114322104377920b2ade287250cc6892bae274a1eec2e10cbe285c1ee8a112416274c50e860109065e7440a86ef1036333c9e289bb1426460450c4e39890620c21eec2e1143a197c170920b0c6227f472483dd1376206c41b876b13a65d2cbb38a1a87bb18c4170885d1c7219943338a1914264f5c71d83dd04ce2df271cc65f05c2482c4fe89d30582187c3008631299e606c2e0883712ca1dac40187e5143238e4bce8a1b0902494ca1b446d843615641f6846c9c930b8472289fd0716274a723c817309939161c1838513a1390e1e680309c8341dc0c58f369c7f097c30498e1069138f61628b0e907b05b4078883c9c7715e430785fa9c73186434685c30c6e566c2d547858cee5fa2315d3f724a111b605a862b25125b743c285eb08d9005602580148f5b035445643f1878a1e9c3d694e707e10a061408e3583ce0832718c0fd083e368a717c245006a0564a5f447584f60a3423a4e2d886a1242715c421091516ce0f285b30b2e0a248f542a389d603e41514e2982de14aa454c2dd0cd222a2713c67727a538961c493d09b0f0e146c34e23a6aa09346d24d478a1a5afc2a68d469c432da4b598d309c23009c70841ed83da08aa70fcb35026e2d9270ecedb1ff20a9c8064e1b8d121a143438c749c1f0b747074e1983123c9a70bc0e500fd38562cb95809c2756bc0e981cd01c601fa708c02505d5383e16d8c4c9c17))) (q (ReplayFast.packedGroup 6 0x399a049d367012605aca62936709a2024c0b585a89cdf05547be45a9a3ea04ac2bf8355804a076a049c0970b524d9c04986eb02a225fc1aa94ed164a0b5c34e90d48b53025c9b3897f01263c449b386e90bde25fca7684530126025c2d486930d3a14b46b9897f164a53b416b90d49ae71bac8b0837a8b5317bc85b8e5508a1111e0e1965e86ab06e4bd340938d26024ca99909a812714cc04b9367215a1b7c4bf8093089646ec29b865b2cdd024e9b386a1012e1a7437590ad0dbe1eb44bf8093019e025c9b3869d0d421bac85686df0f5a14cc04986d506a910462f9845086ab25fca768b2505ae39ac7918537239e12944e3968d06f60dfcbd2835505da08b484484471ae639fc737904d0b5248046b98f2326964c547c18e7306521042049c97f29da2c9416b81cb05a6433c01380932279111ebcb8446a27b14dc1bd865f0cb6271c8f485fb041a18340b4d02f02d24512867c0cd039542b604b936712fe2c9416b86eb0d421a74a7686e9296e17dc14987ad215a586c1168d732f1e0dec8d150ada6ce25fca7686e90dd6025c3d685f72a4210bc2958165039a033c35b978f239e0dec4e3416986ee0bc431a8168a1132ac455c8aab155e12dc5564ef38cd24d12733ce67039528ae30c861d145522264448ef2a02b17c42264fff876e4012442c88523d12dde18a8fd91b0e401259bc4c929fd22165bb831482a30d5c1bd409782a24d9c0558097265622146e888f0910b05449b380ab09a22c9434986a10d3a025c442863112d614ac0b28fff166e110c80a82d52c59405630a92310b2617ec6be82630f0d2cde3188b25166d3ffe31886150152044448ed1c90bf5044632e865b022122160a8936701562c9434986a10d3a025ca76891d0dbe221459bd21509a22c9430a80a92c5a164c14a831505363ffc48882630cc22cdc018488582a24d9c5929215123a1b7c0a8961b26ce02aca76932b09a21bac349869d0152025c81788851ba2426c36a91cf21124724a8f491d82a24d9c350869d012e2c9490a80ab29da4cac867891c9feb062c7d94f6b96fa47a248ed3871fea4052442c1cb1ba2426a268c06900ca14aa0a8d36702a205ac268852b086622120a8d367164a25fc16a809726ce25fc48e8615053e098c1338b25215a436c91884330a5605940a880651c521ba434986a11ed6164cb318187032e089c7698ff11d0240647b8900501aa3df6194800a9ed7185414f826304ce076a48ed367012e25fc59290ad0dd21a4c350869d265618542289797085e426c2fd852b05aa099c13180650532076c2c99663006224741ed83c7032e089c10882ed1ae616a47c18f6b1efa03e42c8911b86523fc2856c2d52171025e9b380970cb6446c04b86a10d3a42b4148865d063645e432d865522e1446e7668536a15b025c3509367164a25fc2bd857d30fe5e5c2f8932b08a210cc29581651fc308a463ac57b1bbe37346eb8da91b922974277832918e93b360b594c49bfb1b7c31897ca81435c5c3c380a106f20c4e171831a81435c5c3c3820106f1025e9b3897f0d3a1a4c04b8593265602841488283052e17ec36f863129da2444330831306b25f2c6be49118ebe14b489e475f885e0f2426c40a1a6ce025c478897f26561a4c2c98b250d421a7413782d50c2a1d7c22b8631254a48c4a61909b2cc609fc2fd98e7001a098c02889450062592c0c38197014121462ff8d36814321440508dfd2f851d7e30a9367164a25fc16a809711e21a4c37586a10d3a53b4856909b08a225fc374966329da2c9416a932b274a5e94374826f130e0bb413f822d122235cc01b8f231cd621442d48f831fc23df43af86fb0f1a1c1c7cf97c31d9942b6a7f852d22e645c268fc2270b01025e9b386eb0d42025c68f86df11e20a4429b865f2235347e8568096920307944804097a3664d9c04b897f0c6253b4a9040978bee4d9c4bf86310dbe1bac34e8e55085e14ac0328165039a033c04b8d1ea39f268c4d289a7135212dc4d84d1f8a6e0f242538d6507ca347c1bc51b3a6ce2c944bf91b3086614ac30a806505aa09fc2fd82a12393098c0ed51b3a36622128e0d4ed08a146de14692f28627059418951b58f0a3cfa8d9d3670d261a74217827f2eea13628d1d0051fea16a28cfc5f5130e1ba28c8cee72a41460e37492a529e254828bbd1772f3a20548bd86ef06961af4660517797ce2f845d88665274145ce2f785f70bea1e1414e517186f245868b085f50a6e0d5c37451618cc20d6429b515f8afa10228abc2571c2d45164f389f3139e27a4b6389f8a27f26c44ce9881133d15ae334856aa03b404480e8f20a27b02a405587b2a113422481b511b8636446a0f6c24903d9446ea238378a1d71b7c2fd50db8be217e414f50d5a06e433e8028635205d42e62f797faa1633a04b958f24a15f0eac0e850ad852e0a0c2fd42938852102a13fc27f05253a160c48e84a1370594a9850998c2a114a84ac0f52d01422631a96faa1075a2c0e8501d831e39f2746c18f1d193e2e80983b7208938763688aa907122aea178d083215a0bc479e416982d242226c3c2c505822c1a6aecc810906318a1eacf8b21d60cb484c4295852a0f52341cb8909062e3a03ec07d00d235740df92a48c830b046c345a9808e3dac8348e1d203a416476d8eeb0c823fe401a8159082e16a434141e383c6) (q (ReplayFast.packedGroup 6 0x4e3a085d46920ed01f6085807d0dc217d4429810b02d614cc93994c48217042c0b2804d00fa1b940a5844700560d52085c10b052601f43fb80eb05aa019c59284cb0a52149c020429380fa042c37085f50dca3b8c1e687f708860a4c04b86970b2635f41ae852d2a790a4e03e921b0216586c77193b705260f34786891b15060b0480b491b923641aa78acf2d20e51fde085807d1dc614cc37283cd0a5e129c3fb90389dc7042c074816f079a075268fc91b26de3c522d4c37b06f20a4418d43cd80fa042c1e680eb05aa5294a208d1f0cea2c921e6c07d0216486c1e684332291166e148831b130d0f360858ee300fa486cb0d81cb0dc217d42f793b705263cd421b86970b3611249b398750cbe0f342688b2512fe353c2ec85a9040616922cdc07d0dc23b8c085921b2c36072c79a86a30bee17bcb87982326ce5b444bf84d10b3602848e14f3580fa4d8403e86e507561b842fa8ee30216486cb0d81cb20be4d9c592852d1e6a40e282fc07d0dc25c3c21793670a5605c493e86a69f6703643224f8381b2037c77b4f359f060de2771d4e502153a3683a8e8d1e693956a2490769b1f41e4771846720bd35367bf907b034e3b92648c0db01ba437a050c0a11a9a0dea473d71706f11c0e648837882d35c6c427410b821605c403e86e126ce486cb4e88e6821701f490d936702d21b840858677062a1a9c9db843704a617642cb88e68c1719dc3518341060e1d7c30543c98f0a0f246c74169a27a01f47d982cf24361b849b386e50bea042c33b909b11ce39544bf94ed019e1c0c0a88f0d02d144f603e8fb30dca0eac9b0837a9f6701f490d86e126ce042c473842f0bee17bc9db8fb32279420611e8237210144f633b829d060e081c10585d90d4d44de300923731b1042e03e921b02164d9c37088e7085e3ecea20852a9b1f5c342cd8d8e9e7707149bc410b80fa1b8408593672436395481c410b80fa486c370936711ce042c4bf86e524363cec37085ef019a00a4b86913705420dd279dc3ab12fe033a473c5ef1faa1142085c07d0dc217bc372810b0876608c4c38532821701f49b3810b24361b8472a88e71f663c32749ce931e7544de2cb93409fab25fca7648e780fa4d9c0858fb311cd042e0b2814b005a042c084904c9f671b941ab936106f1239e03e921b0dc24d9c72a8169839610bc9b3807d0dc217dc2f793b724360a4c59288e70a5608b404b817126d2165c0b4829d1d7539562f7897f1caa47027b0d7252e42063cb914f2da0b6119c76f4ead9faa3d840c48eac9d0b3ecc7428f2ca1ab4b8ca3850ad86ba4dea844ce350bf541366cb970c9feb2f8c2e18be08567120c24282b29fdb17dc2f7829d22e65a0a005d0171dca3df47bf800b20013eae173803088db0e8c2364fa5811a0d640c34f838cee182a7bed0271efe0ca48004f6d83163eba78bc635226d1b3631a8f1682d339ac80686cd02d211848054e419c823eea7b1c1891d493d7630a829e9d633eac7c486351f493aae30a8263053939cec20935505392cde2f780f101d22cdc9f14e67866e5a9268fc0eb242a019c02046818d024192666ce971d6218d47554c759e823d8c31a8f5c96ef19dc18486a6912f43947a084b521a51a067fa8f2c8c17198435382fb264909de16091d684db15ec2bc956b1add05a679181690c163fb49a5410f86fe0dec34089dd05c215ec08741698d9a3db48d88fac821f35bc6dd85d8812f474480b409386024ea203ec0930c62025c136807c812f531c03ec07d012618c404b8169112e10cc087827712fe38a422086930dd22ddc6a48dd12eb92dde318835d06be4e3c7f4934d08fd09de2a1810f82d201f413b810f012618c444b807d02d209dc93986e90866025c375869d1c525b44b2f817308fe00442c091e111f60e041bd90b12e5a26844d289b1199a266213bc897086601f40b4965f012618c404b92730dd625fc2958e290d42454c374838106ae0d7c9c788dd08fe004447d90b104ee44fc160971a912f01f40b480930c62225c4bf938f08f9043e0488187021e14ba44bc07d02d2024c31886750a4e1ba493984bd2a0602445bb810d112d2dde33091cd22bd05a603e80930c6245744bf816908661a743508b252f4e14ac0b2853308822ddc23897a5232608b463a4b7782d245742998441012618c4374807d09a2639c00885fb13160eb20b4c0930c6201f48ae869d12fe05a403d8b250c62540c23b80c90052009c68f496b9ef2069476f411194e24f24537407d80fa05ac9b394c5022101f69b386eb0222024c318809700fa13447da8693038a0eac23e852d02fe25ec2208e7280fb4d9c375809300fa044404b896b02a207141678e6708661a7435098e72da216049aa8b769ccf25ac0498111038a540a4b5d2a5012504460888093012e59741bb94db01da16a21bbd65d2a050446049863122ba0444136c16b02d325ac2954111a2ba1bac73380930c62025c2998b2512fe1a847da82d70d260eac0b48433088214ac0b281cb0222031c32f865b0bf609b40f3831b06ee2dda0b4d15d0dd6024c7da83ab0d26025c4bf8b2505ae1a8434e8e670c6214dc1bd84a50cbe271c23b896b23d24d342c087ff26aa05a2465c44f2a1e10bc46583c708ed04460e5804b018e0444739c66129ba17ea733c09322ba01f6714897f00f916a678891bb004a) (ReplayFast.packedGroup 6 0x294351869d038a3db20f7c0f90b21043e23788d103f903d60bf8d9b22b65a1c05286a30d3a148421b849f0302043c1bc861501670f2422840a7a2da002c05286a322b65a1c34e819709c6405c79b8e8f1efe0e9482f81c51dc9024e12982910125002e0528697086e456c053800b088203d42ec916d0186530c2d880b281eb456c052869700161104a78916d0186530c23780b3a9e64a6a005c0a50d2e149421b800b016645b2005c0a50d2e468c052869700163e948b6400b814a1a740058d4d0016029434b80f50d3a0d52005ce6b22b6029442986a31e46093434e800b014a1a5c8b680f58122030a059c0c3011a03d2053c0a50d2e02cc2eb84370a4a18348ad84490b4a0a44c7f80a7022f030c8b640b3814a1a5c8d180a50bae1a742928117002a353405281170c1a1a5c8ad843b0b4a120421b85cf0166214c34e85c103de4bc40618029080e4a6a0f7ca2b093e46a43c289b11d96267208bc0a5086e175c34b852522da03d606180912129030e2c9818706b25532059c0a50bae1a8c34e85250a4210dc0618015091e38140598d4d1e463e2a061c0a50bae45b434b8525086e356c2c9806301ea030c0c3835909c1029605294db014a539408b84fd03de456c0528e531a3e3ddc23c88bb16ee31d42928521199a0b0c874835b07e3065c0ec435b9dee13f486c8c911a3e2614b47858b0e1e06d471791c121650b0e648805306b60b0c0cb81a1256e37b2161c0352d1e52d4387870d03121c146f697c3036a0b0cc868ace822f07bc0528eb122b6394c5bb8c750a4a148c27188bb022e018c995411782a6011401a811721be43a477b84631f0610840d388290e521c4493f968f0462596c666411782a6011401a835b01ae069c08b8829199a3c5c394435b8d9a3c3a08bc1a720bd02960f785250a46456c271835b09fa2ddc04b844308760294749904b0a0a3a3c79b907d202e41ec83090571dca090c23383f322be0fc408b84aa814b025c00a823120ea115c82585051d1e3cdc83e901720c2415c8af80db07e21d243838159022e409c052825128990fce02486f900c21eac3dd83f28e93012448f43f3878a539c1f9435ba2b607bc5bb84e32012025c7bf844308760d6c28280451d1e3cdc83e901720ae054c414824301b64dc21adc1971a9a110483a8473012259643a4835b0a12195cbae4f179e2e4534224844b1cb244e40818241047643f48468307052244a278bc24324fe10742248f16a013456c0f78b7709c63dfc1aa8097088645cc73e8fad1e4220a439287290e0a1edcb4c80d31d2653b421d845708e24024091900aa2e73eec74780db1d1e45cc79b4b7796ee3c4a0f7d15b0d921a4c0f781d926561bb424f916d1ae606e40da8615204a4f8a8b9c829255a5a620f7c1ef0d26456c364849f2a9a3b5c8b68d9b1ae6503c2c9837912ca1e1417182a1030e2df419984110dd245cc224961b2596390a208c5212046070c14184a108210d46965847883df536c8ad84430d26110421d849f0b3a45b4a07859303de5d740c385f706a23b5c8c18d49236a0a8276bcdeb22b5392655585511575239616c83dd1c920d2a1a8c6c9204637aa0f7d15b093e45b449a86930b26503caa6843b0882110c0bf835111ca07f45be81ef03d20a74a864351a2b614848b6817f093e24d43498593281e110421d859d2a9a110c240850b29e241d48da83512596390c1718eab2a190d46364817f02e60b6424f8539070237ac811898704b63b5c8e88351272245da1a8c2d923a20d442b951d185b247448e9860122ed474616c91d10ae547561ee8a5b141a1fae16082ae86a31fbc3f5880322f60d4450d8ca918925af45d651d39a6e17fc8bb51d18fde1fac3f2917b0dde0d44a0e8cc9143623345dc475f81d25e9a2d0c3950b4108be9da822e897f12fc3af51cf84920b52763c6051d8d2d9e2aa8b669b03180c6c051cd8c026132480c1532a4504f60a9813c8d870704361400d8bae0032123c247120135a60258d68956f187cba446798cf22ada01fc433007d188e01a93d888d3188c23446bf8cd21afa61dc6771875100633b84008ad726cc4d189a90aa2268c4d889a90ad626728e5ca13142e14ec50f51c18d36468a7d2c49f0cc2164c7d251b387160e1455451b1a1320dea166c3910599468e2929846a2e30e1cc3d515fa0c2595c82b514b86ae0eba8a2d65d0506596225cc6bd0cce12e289fc47909fa072a250d70d128a1284284513d81e21242875c68913cd0f261e4831b0cbe52a45be4f7586ae16a24c2d0df130a3dd284dd0cd1f120c9c859507581ce53b2833c429080d3996732818f1d65417e41487250e521c1438897c305762382811d0eb0c2a05427c5d0171dca035c0054f6d874a405a79ac6a725b63cb633b83789e2f44e478b90d2899f021c2674f0d97aa15345e448cba9fe232a45dd14b1176439a3f3c7e70b1119fe33f95529dc70a448e58075041d39d67c590229cd348b491a8750923715f42bd85f5310d2216a9688848c6b41e4809863520cd22168398fb9031a3a2a3fbc2c1058a2c422dacf251eda40ca293d0731f72062c7994135862a04d48f4422fa6aa08bc1718316879b093c1e642098b6a082473a818f1e3508260c6818b1cd10036104800c8997556c31e44478bfe180c1df43cd910a08521aacfbb1efe067483d429381ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55340bf82d901862df4c0e95bd0c0a34d2052c0a5088b0d44126c49f2fde1a4c8b040a58a420d4412688f10ce255f43758523093e45b49db80a530925cdc22240a58dd61b94abe916d0ce2164c9db954d093e10940cb81c3014e14242038d6d20a20bb417d80a4849b045c290800b09c234644a68cad17a2127c1bc87850cee45b4635824d2d8e56f468844e186a2002c285849f1b360de433b916d0f0a55340b9817b02fe456c1bd8b7d0a7256f42709489105e20e48ac86f10ada02c4bad87fb174913860b9850b19a22fd452f975b0f2e1bc439c819301323fb437086e9316e1042255cc93055e3542250c53f27dd11d61ca855508e9045e24f837906f619dc3c282a1022d11d629d856d0de250b2237c66918410f266608be7105a32021e0c38530890e961a0807e86a33b5c1a843a1866e36721a8d8030a4a1484005850b05660b4c0ec8351068e02c483d435b83b20d6c526865318650d6e79b835b0a76303a1adca5f023231021a8c3790cee55341d88115308e0bec1d2909a85a7127c6cd916d02e606040bf83790cee1e14aa6915b05b22df429c95bd06a20b4c68c8cad2dae34421a8ccbf1a825b5c69a42d385a60e241a5879910765224649882d17e90b4e07a8cd085671484005850b1a86355c68d8da714c26174417883922b21bc42b680b122da05ccbab4257976e0e2c629422b804e603a0f6d39d18fd03d66568cbf291220e437880b10ad9030e29d9820808f33441d08b008017011c00580c3000a0f3cc7e987722d9030ec01800b0866011c32d8ee7018624d4952865d0a42149447c916d130e3b3431f40c38016011cb9780c322f20b3a061c125000a0f3c3769915024a15e42bd865506b613840288b8312e9029679b90271efe3df40524047a2b6011c36486cb2351011e29080470016095cac1916c808f011c16992a50dda002c12b81e301ea22ac23c842909fa13e420183fd03da09bc146828b050a3c7c46584510a7214dcb4384a122d61364aa68173281e030c00686a306f2009c1158f2305da0acc1a88adb15e62bc46b8895b15610d4683590011fd6121447742d384ae36c48b64257808e03d400595a905a60d44b7c8fb501ca0b54167825504ae09ec07283c108de1a9c0e0865906d50b4e00582d32c3e095c12a8047059e071c1e083df0dd90f06353847531350b4e00595a9008e03d489f898706ae19dc02380f508f20ff4028800b2b52093489f40478a42011a037d00306f1011e07a800b008e127c0f6828d050a0a2c03786930dda1a742cf916122da5cdcb86845080df011c8b6806f0dca0d5cbf6406f808e002c8b6928d093e07b40f193cf236e22ac03741ed86fe27741bd406fa2b614e48b6800b30ee03d4a90916d1d9a011c005928d03c603d428594411f7e0b3c3199403094225140378d1f0ad62b3c3298a9683c705bc94f40478016011c029c0e5019a02448b6404781ea002c02986ed059e0a2c02394ff05a646c2023c00b00a61bb4167828b04f61a4c34e8fbf2a2e23c4ad486d3032e03d415b850b09c614e48b6916f2a9a05cc81191b706f252dc965861703da0acc02381e307820f2466c8c9b18ba2f043008667072e4d721e0d3171b1e3fd41c583851899078e81f844b2fb5011e02380371e3e078c24184851fb60f24ab7883910761bc439c87a50ada06441e0856102b25d7a1e4cd5d178e32841e1c2af19f1078e81f8fe31db641a47fc8eeb03c64162159c8e50f3220ecab791d513c5014e8ad80f5001614e4ad4916d02fe45bcc3b8ecd06f20dec78f8677051a0a148db845107921b9496596f91a3e5534126805305c60bec1e18dc70c66169c1598cf319e2326c6df8c5c856700dc8358f3720c23fac800902702b208cc15943c99d9a59146cd860b079111ce231845f1db111be29185251e5a01021f9c601247255ba07ac00b07e603d4308944101e611bc4c188f9049e489423986c90a42128422a828b059d11ce33884e088df019c16a40f588e6002c2198ee708de4a9437683f301ea012c238989b09c103d62198ee7254a1bb4ab687c509560b0c0798481056e456c8b6853908865a1c225888b160a4ebc4c890271efe3b947478f37072603d400c44e18a4a00fa255c4030c5e11fa239c00b08663b9c23783f309c211cc25544e1a9b60742237c00b08663b9c23786ed07be0b3a255d1b7059d11be8b6800b08663b9c1ab921b075d112e30092372add0fcec0183f302ca13ec9ca43f3a9b6002c2198ee707e64a9437682cf051a09ecb2c81cf001610cc0b2804d130603cc4c881811e690fce00584331dce0b3c1ef97e507690f7e90d86df236d0b0e30d861915fd049e0d08ed48017456c00586550cba196c2fa95f505861b2437686a1024e45b43748d732d0e166cc7e4127a2b60b0c29285230d921bb400586550be217d432d85f90afe15f4221916d0dd224d46b989871a9e0a74103807f091e049c95b929a86b719546f886a68587002c1618d6f29b6378a161c00b27f65e840ef8de283df4cdc15282a91dd903d68ce88e0801745b400581d9036a5394a6d980301e9029684081ee8127162c7a0400b814a1a8c34e800b012645b40e18f6c849b0de4aa682e31a9d029e3c296828127029c8ad844b089245b405286a32d0e3c8c00581970d2e1a74126849f2a9a142404985a507be3e2a126d16d0016) (q (ReplayFast.packedGroup 6 0x14c409a98ea8b33196c6f64531a6ce13442988a51147a28d45268a4f0c361a1c30086673166285c67183812b2914c6376813526ce13446c785310a7214dc32f865b0982405c2cc8ce307021ecc6908d431a1635045f286870e751ece1608be717962fa44ad8b9e8b331bb46c790390dda25fc26883790b321a8c1d28ccd0866025a2ccc5a925e114c67208de3098214c209ad3671d9a05cc413859914a228f452686871cda186c1c48db7245a27c4420917b103e270ca0d83730d4204d22ccc82726c2259c0bf8181104e19c49b38ecd12fe363c34e85472b261844297859908663f54295816512f607148a28d71263516663d9842f0b310d36aeb917d0699209e9b3882714a228f451a8a4f149a186c34386010cce62cc73648279b1e228c6c7936712fe3b3437684d10302209c81c8e550a5e0dec1bc93530cae197c2d486a3074a10cc48848279b1e4d9c376896702fe2c94268852d104e07147b681710d461a6c295866126522df499248278a72363c9b3818102e6209c46d816512f5236e5928e3e904f1bb4592897f1b1e3f5446d88271ac655bc41791590ff63a3c58d81d1070239aa747cd1f18b939be5278a51147a1a1c0c08a172aba35da736c181142d25ee1d781d092cf0bd44b3897a9cd755bc41791651ca634946618c832eee343a729d22d28721a1c6384e3f92fe14ac02d989487930f246a24ccd9a82342c2a08ccc9c5f519478991849ac732c46b18cc29c0b420c0e742e784d20b9c0f845998a5a129425f83e526a6166422947698aee208c3b486851a4937b64bd85369187230c19b91508e9b010c3a64dbd9e0243c47cb90c1214236c606b8e6e9b3b17d4008847e9b1f4cac9b3897e9adb19dc3534d638aae326a46dcd43149a34846a08cef1a16236c91e4d5d8cae1a9a6adcfc71e8e062474e4cf9a19a3e7478390f71cde429a679ce991e8606247e24ccd9a8634846a08d0b18fe63a465f4c9d9a42350465f8c7f2eee342a648cfaf033a3dc237cc6f9208922ae4558fb103523d9263aced303423eba607d0110ac6404a5f0ce791e5d2ddeab7941d15c128ae33b96e4932346cc540838314fd261685d90ff076e43b24c1d0db1bf60a6226dc6550cba196c26d497d94d60e0c53449758482090c879496f84a208324b5c07b295d24e619b83d4923f39b44be8e9091f322ec83848ef9e0a3f440cc8f9a91a30b3470e48cba03e410245dd07b0ace41aa08dc15b023522ae0ce81a31ee52296612850d185d1cce8148fff2031052634a81630291133e26787332ccd04e6193813890ab2fbc8f447078e0e442a429cb5f1a4a2bcc2ac8cf28f8b25ac82147ab9d0206347d7478599762f844168c7c8e93350469e80a50b8634da383d109095a12bc7a443cd850e0f3237ccfb903363dea366c5c10bb51b2e1cf92868d2f184422946538d0e193e3448a028c7f14fc29e8bd28c5712649ed43a7822a0e6c1d38ac88c4331e42868c6c8c17092cc3e45d78d0e1a246384351949a27c4b648a0485a70b4c1a844f9a31613e22d2c1811271167e2868c9c8b373de482d84eb20d9164616e864e8b176294629456b85fe4c822b0c5410a0b4d9c65344f98dda40e2270c6010c3636f21adc35b20ed093612690768957199c51a44458c4210763048dbc882345ec3778e3e874b0d0c1d24351a0da41cc2b3906485a70b4c1a8425784ae40ca1efc26300610f5e121927e84af095c81a435ba0e215a4835435190aa41ba126c24d20f50b4e2b1856520c50ace100831c84f751049c142578ac640c2126c56320e1078ec2c8f110a4d030ebf08a5081673ccc74581891f7102966408d3d0c562f9a050c78f179501066a28ec71a7100e6020865b0a5e151c01c408b92f645b201cc039008215fc2be80a1049a029201cc521008215f42bf80a1000a00e429190c30bea19742f88525014a1b848b686e906f61a7435081d91d9a261c13785a9063635846f08dcd1b3211441428207083a022c0ac80151d26360c02192bf2f85029637692908143366c6b14041b006028424f80410a42002c2858d0b014a0d1c4ee80b1049a1bb4478835a814b0284020800b15de029415b8cbf17ca5ce452640a180820294290800b056e342c6a0916f197e030c1bd828d04f62f940508c7f0bf60abcbf940a184c20e146a18629240a5072029c799237d011e1ca904480830104052804706e20b3a023c041068e029400580b122de078c12688a28083011cad08047014a1484291804106f20dec33b91a305160a1424f97ed0a1246dc34e83d7128a02cc8c84041808e029415b85210a46002c167828d05160a1447880410d3a1a841bc94cb06360b6432f893501663b9c8b680a102e614e48db845100a61044316894504ae0acc1698bd118d60abc68a42d38cce4e841c1838517490ace2558bf484af02c412b9319193d02ce1ef92a48083011c29088f1014a0b3c145828d0a4a148c90d86e51dce0de433b8d9b22da5534020817f038659fc059411797a23444b638c6a81eb151c8214047b006029415b85210016045c0238d1b195a2b841ca82d2808f002c05282b7022e011c290850b0a76199c15980f5273a0452023cd5719a22c0402382d3914a49ba08bc50b0016148416982b2814b11141a895a1014a002c4b785211a1632fc6a08667093e045c1bc8be50cee45b43c2838504c2) (ReplayFast.packedGroup 6 0x4d9c33b80c3198235045f382f7058217fc4bd87ff1a6d030e2e58cbf17ca31fc1cb80c28b971d143ba85cb254a0e0442887010e9e1e6441d985d12ef1fac6844745994e2ec458d86670a82187c16098d9299e20ec2e087a50791172e2e583810eea1d14428cb9f17ae60245e547758c021ffc67786b9105e45643a78b9f17ae5ec45e5474fa5ea1c022e5d4b70e8a2e7c5eb85cb17951d1638092f50f3220ecc2e8cff19b263cc684470198ce17762a082f88957214455b43c9af1a0ee217bcc8119822f9c160838504c24bd44bd87950c5a2ada052c04126ce0292061cd0b0a823272052c0a5198230d46408d0d023219bc5f3833705ed02960528cbf181a313465386011c1e150408c83370d7d029623780a518523084bd88bfe814b02946908be518fe342c1cb9808814b11bcc6c882f22b220d41e494b70702029406143c9879259545eb43c985ba59545e5979317c50d4630a829508a10be61c28d8481872e7c1c194a280830be41a880c306de0b84020886519bd0d4602080c314a20be41e4835113850f260c0886512ed0be602082f9142e01045288a3d01861a1c5268389245a21243d296972e7e270a17cc041142e27c45288a4d0c3628f434383891b6e48b40b988410ac2457451a40c38082293c526860114a204d417c80c3147a1a1c0c0971d0dda276cbd6874f13850be617c8041142e293c5288a3d0d0e293430d919b1aed0be60208a17149a01045278a51147a1a1c30d86011cde12acc5940c38082293c4f8804101862814020866914a24eac526404185f263ac0c0804085f30f2402081350bba0be46a28b750c1206048ae8d0f17d20ae49ba825d106e1d843f2827527fe02640f98b7517d20ae46a28d430dda0b3c98786f50126170418486ac85f30f242ee8b751a4a010461b8d45030245746879375023220d43bc8d0f092a19a43578c830d1e0b6cbc982f90e8a34fc0f997051a7117761e480410bba463c61b45dd80820f246928d450cd21abc0c0915d1a1e369c641849502321a3ca25833705b61dd435f85dd0e0125de1b88d5289cb31c491543c980820f242eb84e491530364a9a94808baf0dbc33b959289cb01041e484e500820f242eb8671059e5eb445481810a8e6344945858d2df522a645180408baf0604c1944e583020dc48ca43c9879213946908d2319fe199c2a08977303513962728041231e22a409a8041079213948c786870dda5eb42eb8b7317ce180c3a7c3931c6e2db473445d78c3618042eb86671961175e5e582b516b9139627283c91a4201042eb874e89cb0f246718d411a1630ccbfe88350ef21392671c3c900821a1c3a7cce3190230d43a78d0c99c7186c237860119635654638c381114525de41791652dc631c2454cd4116e20ad45f248a3830256bc6714769a23e3e6427491248793557c020c3c91986010465f867119621a1c09a8769168a0b143018c4d2b9e1e2cbc88e688ed30104b4b83c9197e330c9b38ca7181a31343a7d6e30e9e512a1e4c3c926ce343c02081351a861da45ba82c51d6e320a40ec81d0f4a5cfa3b4c5471a4a125433888ff186e19bc5f482dd0d665ac4b2a88a3066a1e4c2ff87691a72358c69f48a3ad625e44c33456b892614d22b0c49512ed0f2645183c917ae09849098c7087931a1c6b888a326ce01042a3922b108221243d283c917962f9424a973f12ee2c4c47f8b8e87931a1c4518d710a8e48ac42487a5108245ec05288ff07911416a7591a489cb512c63f446987da11a21e4d7ad0779029697a882b17fd010609a80a50a0a34940208cc31a86320c69f82df26ce0f22020cd451a86330c17a83810dda320c16f868f294630dc33b84e50d521a9469c85c10aea19940208d910bbe0f3c68784930ad6137a282c0a50702141465f8cb11982186c343922b10821bbc2b0956e8a0b02941c085051a82348c343922d108245ec5f392f51901141605283811b72141439f924b108245ec377985d22c6554468545059b72348409a8c7f115223ac2824db9814a0e043008e5310821bbcab7853922f6186c2eb95950c8e55dc1a54749aaa24f9a282cc331a6a139633b85cf0dda1a921e4cd451a1e369cbc988350d8102961e481350dda02946928cc31a8a320c1c19107226a44bc1bd837909ce139489585df249a19946dc40a58dda573c883837b06f202942eb87490c36180472995951082191c333917b0dde14148b19187199b05cc8cd4749a6ce3332052c7492e8e02926c8c6af0cce12549f5985c88df199c23743c98dda36442bd81351ae2441c1bd8379060e19dc1a1834128061a94a9883c90ba205cc7094d918dda04d4354867706f235c48834d8fa74a396a677c6670cca341a3c2cd4f0a6d0f266b883c90f0a330c6a18d391906180433282df24e209845f447858bae228c3c2860519dd358e339956699df1994aca46e79f6a1b9a58dcc4d07162ec24bdcc811a7a0abc5f349778cde16424b3c2d90781244610486c9138d236e1b894629147186ca1f46c18c021b02413c37131dd1ece1c495df0db50f8e1f189768d9736448be86ca8e771e6441d956e826b04d403e8d210e764d9c03e8a4d1a82342c2a08be52e2e32fc1c28c9c8e772f94375957d0dca4edc67783ab1a7631fcc798cbe8a633ec470c8e8284030de41bd82e304020c6a09ac13526ce25fc59282d4826b))) (q (ReplayFast.packedGroup 6 0x19cc2cb86aa8eff0de45c085370a7e4fbcbc4883b0efe1e9448f8f39234e09c458482c116710bc60ca84770c0e4d9c25994eb0dd601040cb92a50dd252dc11688bf05e242fc47388e39b7a23cc0ef932b12d6238a479c0f112fe238e4c2856721de5bdc88042f1832a11dc9b386e9117e12cca5b822d0bee17bc95286072c1e53ac375804103a6586c071884d03be4cac066853700f625ac01480272e2e195cbc4952107ca59041bc940d05e2247c79c8939170209c45988b33165e12dc59c48bf8bea17bc0b0814b0fea077c016867300ee0f949f147f582c254c23e6cf3d1d2a06247e0406b8c2a01aa3bfd58104a618348444477832a1b9437083ab008202043bf84250c0e0de423b960f21ea3d5419b92d08eff065437283ab26c217561bc903888ef19d499d86a9166e077a1a6c1710a55065623b834d0baa304c0ca8041188a14fc62182f9172917560ca8041069a11dc2ea477d85825cca2eacc4511464d9c1c08c2718862e54a4482c124bd11de0ca8041069a11dc699853f27de20d43bc936718f6341223bc34d008211dc29f93ef106a20ec3e587a5114e17540c088a30702469c8ae8c6e8bab010423b853f27de20d43e588a7105e45641a69367195e59545ea447788ee0d340ca915d02e61264ac68cd51d06325a23bc34d032a010468e88a70f9a1df46b8434d869a065402084770a9a4d9c6178c1f0fea522441791650baa302c4518381016250e45fe45d59b7e2ff223bc34d032a010423b955f0baa30bc60f9489105e4594c528bfc8bab557c2ea853f2abe4f246bf8c228bab309429e93d1071e301223bc19506f21bb4892434d832a010423b854d069a0dfc9b387f50baa228c66f83811142257c93088c48bab065402084770a9a4d9c3fa834d06fe17549f7882f1072456439c877f194a55c45ad477f823206440b985370cae196c2c686ed1ea9175623b9367032a01042a6834d1a06046445f4477832a1bb40ca834d06fe44921a6c5d5032a0104471955f03020d1c2a8854d016214dc3fa861b094a23cc45184770702386c1a68dd917ba31e43bf8d2c91e74cd44518c5b0cd20e049e348e3aabe0e844718dc518ee4d7c5ce48e397364d7c63548df8a7e14f463647f58a7e14f468145d5832a01041bc86ed0fea44942a6903926ce583c2ea8f550a7e04646528d0105f22f223fac1950dda4d9c0ca8379008240e4b078f55023244942a8854d19ad06560ca80a487ff1a341ff47ad80c635521ffc6251aed0d3630d8c652d522f220cac195030263aa0cac195069a30c46988cb90c822f7a1a6c6110a8e3b0c1ba81950f5a238c6168c0b07121fd42a898eb182a05cc1ff8b8d18561a141a647f5a6be2e323d6c1950f5a4d9c65287f5071e312a3d6c54707121fd43d68d0122ba05cc7418c768feb151c254853d02320e7c73647ad8c821eb49b38f0c8f5b186c16e95770f6506563d68e6b032a304c4798c430a8e61a429e87f5183a14cc5ca83ff187e1fac60347f58a1a152c2b687f50f4a2e541c29770832b30240ca839307122e1a0cac5470a9a1a1c36c93d11082211c42487350de21e942b7856d077a0eec24080df0a1e090434b8099032606540b9862322ba237a604c53d1c8e45546044e478a7a153434383890db221048bd8e471846457460181730ff5391e2a6853d26be45545c545e1a43a178472347ad8a8e39bc73e9273195e0e7c3d64e7d9cde151c8aa839f1cfa1eb629e850d02323cc43d68f5e9d070e0c19b94b89cfb346c3208bd49cdf15341d08e6f22aa31246e2c53d1b8939be2a686870a8e0e2436c884122f655dc9be4e6d9e6263447ab4dc5914e14346e24e6b86ea462a72dc4831a8d0e7eb04812f094e14d2029c39f00a66112729c6891895390e15d844a9c6f187490f4e2f996618c42fd826704c6076c7e98d4e9c43388463b48bf8dda0dfcc008f5502e638bcaf593310a6d175630a8c2f17ba257c65b88bf26720ffc7f48e3723910f8633985d507c138fe27384ef1f2538de0638e0c88ef18543178fe92ee6099c1318ce287ff18540bf817b0c5e3fa413187871a9e14b41ff8e43087611da70cc3cb0819383e75391309bdb4e942264db99f5a40440c68e7c96d30ae45b44d8f8fee2f6a6c5c20906ae4c6a6c2c3932bae480c400477f866e0b041c5821b07721dfc9724d7784360e2c16d83372dbd35c6a258c969a8b0ae412e827298f7512c63d4d3f872646b266fc18117de337a69cc38f188d34de1c485e49a4b18f4658c09930a9174633b8cb08b733aa4899818f1eb50fe631783f90ba216e2677c68718f1174e2e982252ce5338e6a781da84ef09841c2827699630e943544ca98c5e2ada64ec1632a61244e1c9891286fb0a741be4c7182e660ea5f4d1df08152dce889910f09d23e3a5b6c5cf1b1e502258dc383301125ee105940290a3210437788c0902f199cc4e4745a6ce3022380c6670cca32a2020c041014a1d143809717142d1c06abe8a4d140a1c0452587eb13b51c06318870113b51d1602097170e891dd6162844a8e9f1bac3724745814a1d1450b80a5144e28f452589db31e628123a2c0a5149a285c020862d13b61c049db86eb00811c06527863b870a362a052c0412b4202922e5c8172f45137e12d8ab685ef117431d4135a49a137a052c0412e2e0292061c337282502960208135014a) (q (ReplayFast.packedGroup 6 0x15e432a86a50af61aa460f92b12709307e070847baa66196c2bd857d0886161cb0c8503014a307c206952d08f5307e0518005079e585260cc4b1023d3056c218e06982315fc2be81851329302e183829c846b08ec11a8de498131954766971f0d51301e0838d7c980b007c032812a97fb64546bd83be97c337340aa8da886274d54189822697ab3aecbb543a3a8a624021cec3a3073a3132599c245046e08f483f4211a1720a64910821096531104bda48e99cca3b7a2ead01b06523fca1cfc547073d13ae005807c854b38d4913821484fb0f5408a406b9666181c035401bb1061014389842b003501be152827c80d701ac0378039165101be0358b3300de13ac33886a504b223a4a3b44eb89d6060403785d496f731bc1c58bd496672ccc0379360966701ac599916f06f12cce5bd806b1666050c8fe8b2896672dec599806f00d656a49994b3380de01ac5998b2897bf43ec7a2818f1d352e568918ea5031e3d525c8cfcf1eaa062c8914b7b80de01ac5c88b7b00720de459986a9036a06f45ca4b7b972201bc27590f516f643125c8c06b00de2ca45c8916c972b1964a234b7b83722dea5c8c9871ed92dee1db9106965301bc81c43d596520f547c6832921392cc659890de966f062c7624b3380724cca598d0d91dee434c7278fc289bb14b428143cd89ba0f32594c3d5064e0c947c04585847e16124c2c9132759258e02a98830281137624b8140854b0a9426e42a7a13a42d41538efa8f9b40c43e690348e13159c384493980a20f1c6a7406f80d601bcc0186ec925b41142b39040923f00c42518cc4841b159c106491d8a0e01444b149138cae140a479c463290123a60a183448f571eac81948e79dbe3fec7bc90211b624042239c4731dd5238e2b3900e917f39e45f081571e31229620f8419209d1dfe30a82a11d563974228452588c6117c77842f396f60a720c4c5250a4601fa075c2f301d6159c7e58ea103123d32341cf2502b640c22e2ceb51edd023e8768f912176023c77e458d81ce38b226ec2a91dd10bce7e48f4b03123a7a175d5eb02625194aed858c83c345e4179410f8712244a047cdb1213d01be035806f0117456c952916d038a18c423e81c328ee11fc0bf817b1b36022c34984410876043caa6406f8dd6171404784eb00de01ac26e8d9b01165c5c0bd81c1038652dc1bc84e30d061a4c34e85b72a9a488c17581e11da640d481b8ff1205a411c37eced320520aac7f846838dd217bc1bc849f0a72140445f91ff0efe396434a903120321bf4341902f29563ffc81446838d06229461a82f9181922962b390348dfb2e446018c4118225b1c61c406f8dd601ba2e2d15b00d50f3602a8f130a05083620f86fc828304c40979465028101be035915b00d6023c03784eb0b8a070c37485f502860514b04971706f2083435086932a9a5a0c7ec420dae2e14b403586e90bde52dcb04808f0a0247fc10688bf1cb21dfc4528695079a3f6245fc691085624b2452c77f0d2a1cca3e6c567205d1dfe82886ab0a92101a106d1ff2a4252aca78842721720d14203802f041a3f622e2c4eb00d6456c26ec52d2e2e05eca3b850908521a4c34e905111d2101a037c08f00d6125cc4185210cea015426e80a3032a591ca5b81c300de11244e344ed9b0e5da2047c08f037213ae8b6806a811f01ac0478477836a45b2047c08f00d50656b2391ff0e25023e37485ef093e51dc81293e3265501ae04781952e2e010404093b700d630445c88c2d180630f4c79921b18310bce1328613217217ea140c49909b9023e0ca86eb011d074688e84eb1f2d023e0ca88e705020104047819526ce5c5c81a806b03a2070c7b882f3206201f46168c411806308c60884ed0b890bce2b188a509d230b460582f917190a060478041032a4d9c0dc94b70966295c0db8197254a53ac303822d11c509f6ae18eee81d73f347a881891d45023e020806b032a09f46e78dd1206a4d9cb8b85330a6e074432b84930dbe16344e380eb2a3e110c802808f205e0a042b38263206213440ed427d832a01ac3d694eb04fa0eac0df86df26ce14cc29b960f0cb60bcc074951f011e47249df42f38a6e129c24987cd1ad60a0430a829f1c124722140cd87170230b46118c0318222ca4333917484fb0654a7586e7050209f430382f284fb03a4b0d81df02c2074a075c0eb04fa547a179ccf30f9a0edc6ad428180aa059c72881d280d7065423b86eb008201ac9b381d107020eac1bc90350efe406419b88df050205ccb048f2502320bbc1798c49274231b2140c19508ee1bac035936703a20eac1bc8041070240d43bf8dd10dbe14dc32b858d050222fc0e5477f9ba20cd435086952bd632741dd90311e4a3dc43cf811909d21bbc2508d0283a306543758041254a1ba42fa877f03a2586cb8b83790e66616c67b81c1138d1dfe34a877e917f271c7ec82952cb90a0602a9531138e3f642da80790502547a0e8ce0503a20594a20896b119639d42b393868eff3274be582f180ea3752035c19508ee1bac02084b326ce583c30382f107021b7c1d581b9037e0de4035857f0af208446d0406b8dd6181cb0784b329d61eb445f932b00d61dfc30a8e0d12391dfe9df951f0a6501ae37583790f9a1dfc706806b0532080c0ed48bf86f2181cb0784b329d603a44bf87cd0efe1854035829927c6) (ReplayFast.packedGroup 6 0xc3217ec00505f9026e002809a8d8700148fa44ff800a13fa360c005107d1a9e002952e8d2f0014a9c4661800a54fa32ec0052a3d1276002849c8cb70014a3d4655800a23ea328c0052325193e00293208bf700148fc45f9800a48c22fac0050bf517c600286608b475cd4ab745998d0e4fc22c3c3b5278115fe00290868afb1b0c23c457b805200bc0ed457986f2067a27bc1a91ee1067e0cf90288147194405144f3884636b226dcdbf313d12fe9839430891b3a1cb67412f825e5824253853689133b74837419f833e40d223fc38913f911ee91686dd0c9d111eb398a40879f43fc2318efa86fb5b8c555434d91561be2187c005061d0c66a5b916d254a60aa0cfc1ab1da5049e093819f034606ac762419f824e3ee40cf8ee0824f41140938fb0861745c41c489a085eb48ac925868914110a8e002852d281d0a6e32c86a88037006c99740538c52014a11cc6291b09011e2aa8046846b0e2c9fc42298a821b0202bc15500ad00fe30f803e8023148c008420f8a9e49520b5c5470d2d049632b84be81bb636c72540bf85c22bd205dc6751cbd028e34584f6811b195c2d1407581ba122202bc2371f3d00fe1c292068023244c6f4400f83764ff2002c011001e018c99580048023003c18c8051009a015c0b5400f983e00166e89301007e15ec2be800f0caa0044353803930fe1b2402b865b000a54cc03a807d14b235cc8cf820704522972002c03f001e00e402b8005079e15e403a807d3226294a03ac655002200fc6f586a6807f02ec0074011801e015c2bd857d0caa1a840b886a3002237c401c987f00ea00fc52e886680eb110c35182f50d4217e42f8829d000a0f3c2bc8bfc802354cc00786a305ea1a8402b8005079e15e42f8801114a635bcc3b84508023001496e8df4801f003c05f953300ea0234051830b0021028e32e80791829023603a9533001e02fc00283cf0be2023426d94c5180a01e4a68830b08a102362fa800f017e0044092953300ea17e432a86a9088617c4514829d0d921bb40a886e8802301d4008953280eb54cc00780bf000a0f3c2fc865d0be2083c04691e92bf2028caf7830b024a01d48e184548147003c04680bf0cba47a4afc8da10b82015c2fc85f1046a120409284430536028c00283cf0af215ec4f989f513da27dc4db866b301a344c223861904e21f9a046c20f2a66003c05f86550d52015c11c95ef0616094c04642398d925864221837c811b197418d80a3011a578a007cc2d001d038612a96f48023015c07094d12c322192007c057000a58e411a95331bc61a7c6ed8d99011a378420d80110b0e37c46b48d611b92360cb0e823901aa003a008c0051bb6106c02b95fd1b5200441518dd685eb00141e7865b0af2195412883071e7d08d6b0c820f8146015c0468a3482d72cf4430408d800a0f3c68b405788f6015ca6d80e100ae539423d40579ba2001423d8039041e05ac04684330a56133402b83cf0be2115202bc47b041e05ac0468433007214ac254857b0afa61fc00280ed05ea53442c3967130ee4d4c027805717c208d445c8dd685eb083c23d816b011a10cc01c852b099a4a2a107cdd1011a083c484865b05ea45e4b80853485eb11ec04684330072083c48c834d0cba242426888990b51083e23d8039011a10cc2fa88af260a377c23f86c90dc2083c2f8920909a21662107c2f522f217d432e85790be215ec2bf857d16be482424684d1164a0d344ca820f09e511fe23d803908fe16642a184d088ff11ec48d869d0d4222bc6ef93050af615f401c987f0cb6197432a965f08fe0c6c3768c251ae511fe2bd857d08f600e4c3f85f5233e0bd45af847f009630441bc491b915e377c982808d0bea1b8417a847b0072246c05285990a9a15440258d9d1251246e2fa86e105ea15ec2be847b007261fc5af829308fd22be221808c84db3b34b439272811b023423d865b0a6e00141e796872029023623d8c2f000a0f3c2f88451123601ac23d865d0af215fca99808d181254cc48d857b0afa11ecc3f806b126a17d432e857f0caa1a9c37083412b962e0c39f826d0fe622bc8e34c098d4247a4771831a923711ec617893508f617d432e857b0afa61fc48d8c091ba224249828ddf2cbe2d7c17a86e10dd21a84364898702a20c6c612c2071fc1302623d891b0af615f4c3f8935000a17d42fc865d0be2302435095330b0e015c5f08c2505ea1bac03e86e91eea3f8403a8231164a373478884a920aa22e408a8e01065236d2612cb5f1bbd302623d85f50dc2309417a493588f61a8c21b869d126a05ac60494c70a55302632d932f181214da49ac47b0cba15e42bd893508f61a742fa86e105ea3094617c0391ba1309648d8b5f1cc124d60358dbb2ad511ee612847b000a0f3c2fa85f90cba17c42bd857f0afa195449a9533020230bc35480bf01c20c2c21a812500ce01e4a78825308aa0a7401891db091a0c5cafe93fd1ace3522617c47b185b54ccb388dd0926b11ec32d953329a2161c0288935180a2cf426d89550886586260ac253062e476a11ac235182911ee23d8c2583b21eb42cc4c1f8b32076223dc65b0a5e11ec6e88c250caa54cc60f86c906fa1aac00283cf0bea196c2fc85f10dda1ba46b9898706820c1c14e95b905a930ae2a6855112510df62fc865d0be2049418595dd1b76094c608837c984b)))) (q (q (ReplayFast.packedGroup 6 0x65c0dd90e708363bdc04e90df08c6159c4544b5d91623f0c07f8b5d0cee2414ae4809d032e06ec27f90e721be3bdc86c8d1f0aca104c4544b5d81fe05840944adb832e06ec77b8f83010e118c0bbc177017128d621f90d293cb041c0da8904930b110c87283f102c2044c29c8f890a16439c2b184e9014226140208ae691e73e0c479485990b23b024edc53d1c49275ebc19312938b1a342d6487580721aaa2c7c4af0a2d0cb62c78874800f069419680072cd925de21b807f04b2615a2d6c625043616b24a0cfa321f20ca485548d38d4e4ae23c0d8d910761e9446943a3874620a23b1c60927661d8c139477ba7125df2336c6a7029d0ffe2ac8bc087331bacbf6431d8c9e0d741d680410386620a135c6eb04d6285c4f093b7149a28143f58a4a856b0e1486a83c084d71bac6c989a8814325040508ca7056a343c17b82db15b628d41d5806b04d6029216dc0a1194e0bdc5e58197063a2d7415c81d908de0b6c1b78c2085b7319c18e82ed056a343c17b8bcb16ba0ae412e82db066e0ffc1cc8d091c16341a237c2cf20090e6699f877b0cd90c7615a8d0f0142329c2b082f7979602846538d0d07322d7417b93c11842342c18e8adb2e6a511218ec39916ba028465382f72782275a17bc2f7106e342c3f28803056a343c0508ca718ce0e041cc8b5d1a1a2f2cc40930f18421704170836d26ee341cb5e8d092e8a4d5418e42f787322d7468680a1194e0bdc9bb930d1a0d0e6615a8d0f04de0b3c5e582b90142329c1cc971717962b6c1d4c1d91fed0e6613782cf1a1634345e582b9056a343c0508ca707562b6c0ec85a3200a14e41ab8532856b028465382b515b60cc68b7804085ef4e4423786b8856b0bdc15a8d0c85ef151c17b855b2d4d0ad65e583a90142329c9c882b5138a2d7442086ef0d724c3423793771a0d0bde685935f1795028663382f71a1e342cb71884122f61fe45ae8c2d184219dc0508c3f1a19028663382f70142343a17bcc6705ee2b6c1cc82df1a1630b4610867712ee33fc03e868f026e276c354833506621e048bd97951469276e17b8adb317e1bac68682f715b6319c685839905be4e449d1866513b6341a4bbcc6705ee2b6c1cc82df1a165f8c1a58799107625dc37595491a1925de62182f798ce342c359939112ee17044f28b5d04be1fe416287950ed61f944f18d0d0dd6486c5e589db19b2187c13b8d0705ee17b24f2cc2d1842393468689e39a162f2c4ed976d1a0d25de6858c2d1842278c683897716ba393468689e513b125de4f18d07185a308461c82e318ce342c33b87f90f3220ec4ec8d0d0dd6371c5e5974512ed30e663382df1a1630b461086771872312c35583351aea2f2a625c5c11796319c68593912f4663c440a4c399a1630b46108677115e01f2050c8eb0142341a515c039145530b61768c2d1a1e0e2451a806b15b65ab43cc8849138930b66168c38988b0cdc97b98da985b0bb461689d715b530b69c88c2d1a1a5fdc5e54c2d8dd60e1c68789c5185a210261ccc3918870d1cbf64c2da2f630b261cc2ed13ad30b6b568a34938b492c5a48d0919b21d1c4e28cfe93cb20bc8ac804117965f8cbad40a18142278e4ed8d0a81434e440508d0e93bf47ec02049db9796319c3ff897693b31994c6c46798c060b143b087e50cf1275e0358a3493ab415461645838b06208a4e9c8490f4a469a4e8c5532545273e30d838904be5264b9f474d9bce1cd68b3973e8b430e546ca9420890b0e546f388490f4a211c3a188410e6a45ec2d08483090a15540ba97f1233230bc1dd81b103220b1c0ac874c936b45ec3778d89078115863758f0a81bb276c06e89e30ac220bca448c388ac3274c4f089e50712276c8b291592496635c4ef854d0aa227643a389d481bb27444e989e113ca0e24344867101ba21048bd87f9136a600c4ec8c3f139e15849be89d702e660ca61fc3732b2530f60ec804698630c0c02a49e1986227844ec89d313a2558c37589e30bbe125461cd36713ad27864e889d3070630e437282df2ac6278261cc9d313a20b7cab18381186227864f086eb13c61804bf193a2986355fc4ed4c2f877a1e7c3ce917b22ca5212262c2ff098a24625d4c65f098a47a245bc8b7175130b69aa8da4984b14fc40d48c7871e29a233cc8c703e619e260fd3b3058a497a5d4c10f17510f7e13383de982b3ccc75981a11e351f0606c84610f81304629c853498130e0cbbb4c0594420e0c5074bfdb1ba4f9a5f0c6670cca34425d4cba907062eea5c1c61f1c852dce2518860967b0b0471e4b298762412257ac2dd0232583252ec09129b107465b98e3f03a1296667d82c1178d11a6345846894a75cdc2bd4a41820e4adc9c492b2945719dc35482fb115d13de81484f720691016073936c803710149978259003500160028b28854b001415247f5800a1fd2514c005193927760028e2e86a300141a84149800a052249ac0051bf5246e0028a2a856700141594919800a56da489c0052ffd2426002940e814f001405348fb800a46da478c0052eb90a56002829484ff001413f45b3800a16ca144c0050511130600284c0843f001410f48b9800a23c2457c0052a990c76002831c91570014c234899800a4aea432c00519c1131e00284c690c300144ee483f800a59ba3f3c0052cb11be6002967a8b2700142c9430d800a) (q (ReplayFast.packedGroup 6 0x424218bc68d05824c442d6921d0bc6172a063d717018e287a156d6bd0f7223320e3d42900fa1aaa063d717018e27a406e80c313f9031e32680c707ba1b02063c64d0796172430086e707025c5c06e80c71426550c41b883b0fca1e941e440c7858219dc90d80390d3a1a848d59429143608bc0e380c7005a00942fd8f6a838f199c3808c4912ca086c1679090818f486c34e9429143646ac35080390582187c30083810c62606ca6788370b861dac3f2979d09020ccc23e80af038e031c156891f16fa29d410283168c9b0f2c30086e707025c5c03e85d31426550c41b883b0fca1e9406e83c98cee0b0498785c10791174e1ee864e8b935c5c29c927323950f2e90d808b008109a613481f0858701442bd840c842b186c30182c50dae36344098d248427068c0ce8f8c826329ec55382c50ce204c457c81f703b2509457f82cf200a3f7418f91291bfe084cac082150b7a0f2c2e988752d1a5e22098cb030262185c5bc82c282632c0c53d82c503b2172455389b32b1e40145729153023204c479245c9960629ec1628a91059e097400386790f425bacb9f4427884e45222cbc7e52f3a037228fc3b12051139e1c683831591133e048972c898f0b3c003426b84d64d8222cc6710dca22bc8b6835d0731103e19a96b085df600c020426ba3161bac1358a1705de05cc5288a4d05b70e246ee8a0484d70b6c0cb836f06e228144f889c304d62944b648a4c85df0b6c36489de85b71b243758a4d0d8a2944038840f08b2294451e868700e20e54207988d108245ec358861b0a6614bc8aa817309260b6c2638a1706de0dc41ab89f12c12270c7198f590cde0b1441082ef0ead131e9be881f13e20dcc4e144598c36127c45782d90a6a5bc40b987b3142d103e2ad915b14790fbe36a93fd18290f163538904860b148403e42abb18e1ae2038c3c515e22ac4038830514e60aac4d4888130ba20d43bc944b153a19dc170836d2e3a164c93480be878b0c14539807104530dc48c5407184522bbc1e28af300e22b0cc75817307dd08a69b380a115de0f14579861b00e226a45618af104523764417864d0d0e45641a597e315cd0fbe6ee8ab0878b2b0c55897ed0dd608a4417915925ea2a22114caf115de26a411482aa860b2bbc162830515863adc558430595de0c145798603058a2ac4344878b2d920e3c1e28335153a39a41b788610b8223742609788878b2bc4577861b13520e3c6ec82aa860b2bbc13782cf060a2bc416286eb000d0c164d48aef0c060b1413786af15120b3c12e861f000e4d9c050866726ea150489b974f0ec6533c41b8481013207cc2e0876b060a4a94a5b86e915a62bb42f795212eaa1164a65894508b6435a182caef0c3e0e0436f93f31002605c55842aba6ce0282119c3892e7d087615c8762841b01044d441578b2e0c1449a84c71b5d05565c08006827f0b54003409f883e057437f409b807225fa003d017000e0762049c0850e6101d6a959480800f001c80b405f860617c201ec0390a55001e00390e6802b01ac06e400791523e242738197000e438c0b7803d1f8603f402f8ef70096038c00a81bf00b601fc86f90cd21b210bc27790d30b9a1e9c3dd87e10e5a1ed409c882900ea439202fc03d1f86001c871816f11523e24273805f09c613bc86c80510852016c2ca8e2901a603c402090df0aca152c87284cf099a024a02fc0af007a001c871819700be10cc21784291661017e4548f89007a3f0c07e800721c605bc273819700be01fc2ca94db01a63a5c86f8463290254ec38790e50e4e04ec414815500eb3d04859809b2a4d017e01e88a91f123f0c07e819700a2018c86c846700be1ca451a95072165017e38887b72d1e0024091840f1d2d00f600390e302de22a47c484e7036e3bdc01e90df08c6017c7a096872d6e4394a6a84a90aca434c020841909c6147c03a96571d2e4364028965a80bf06dc77b803d21be118c7c181b9219a001c871816f11523e24273819702a603e432290d900a210a402d85951d2e5a3c387871b0e4e04ec09c84e3216625fc17884a90d3100f60dc90cd036e3bdc00390e302de22a47c484e701e210cc7db807f212e0aac10e400791523e240cb84e9027e3f0c0db81b91dee017c0b3816d1e8220a401e872521be1c140038e97130a110c21f8896800f3d048668f8909ce020c06a8007212e027c189806a80bf54043d6813f1f8622a47c484e902ae011427383c500be077cb2d96b7013a034c74b84a921be00cc106413f91523e242748197027e437c4548f8901fa01b4392871902e6142c04e83ef1e8251f42e490e5087661c209fc4e90ace38c202fc05f037222a47c484e902ae065c1e28233213604fc39687df013a53ec28d4233878a5adc45487fd210a08fc11990e9212e013c41e90df0ace620c02043c5837243340db8ef711523e24274850b09ce3d0407c803d21be03c41e2807f1f6e21c484b82ab118928d64548f8902aa065c09d84ef21cd1ed60cb810521b2117c87344e78966405a207ca3521bd0fbe7e18f410316024c22190e4878b3d042078433085a109c87190d330e243640ad83c508ce139c1f787b50e32047460c8adb85da01aa454c16103b2077c4548f41036a3f0c07d90e701d203c40498adb21bd22a64548c31218922a64588fc301fe2d7487295272a32135487193fd21a6) (ReplayFast.packedGroup 6 0x65c0fd893d0ab2258210fc21f23d11a2e028804d20ba3dec8378857258919e60b48c2b0c6d19d600f801d032e061c025804d206a0d5cad9466b809601340e54637814a01c2307c19700a2012cc73804d03ba23dcace89288997186c26545e7911614ec43e45df80a201342e5d14f1f52450a1cbc8f7117a0e5c48a45c991fa231410d895883bb32cc02881dd1106366c43f854b07da44ec24188868b5f0fb44c041dd8aa607722d6c863227516ae4ae850d12990f2e1e590d682d3216c0b4886d10d65b8c1c788490f4a0c741de416990d632cc43380dd058205a442e87eb10b505a6031806700ca077c16a804b009a16ac1d581688b57019403181df0096013484790af109d04fe0318067058204fa2d3c627083916263c780dc89731874c1f447d8d1a372a212c6eb084a100c275903888071baca0c43f98dd650ea1f5c49f1b2d0f560868fab030d0f2e77a846121b90f2616796f3000d08be11783d486930ae44e4433b96d22f6a18ec2c101b90876607900e831355f4063414380d6282a08bc117195904d62e08874818f18c42e49367001a5c5c06387ff026a2fd46688c931a5e34646a586b305be1a3c24a85750cd6208c3c992f4826b4d9c06387ff001a5c5c09a8c53196a32b465f8cc70d1e02c428698a1106a20e43e786f1241a16b48d04135a6ce031c3ff800d022e04d45ed8c772d8e34a209ad3670dce031c3ff800d17c20fe41c0930b0c6212540a18c7f174a321c286853b04c2181446482ab0972300c16c81132bf60e9409a4143892a2f842ef40c7a6ce0034b8b80c717ea33444c68989192634bc6a88d191a56125410d86250aee0b7c35992f5065e0abc3ca879306760cf415f880310464c442d7866b07d651e2063c6e726ce0034b8b80c70312050c6908bdb18ee613ca444143870218c40a1418998d634545e896c725ea0cbc1578d110f2a0cdc15c8803184660145b041438cce12542ef8c7f174a323429d948904c21a2c4649197106a20ec60182d90f961e94a2c811325fa04d68f4831b03e609fc10e8b38818f32d46568cbf01624f22006c631001a0c1406383cb018a4c2c90d808b0c9e037416c8134801b18c406383cb001a031616085ca801b003406383cb018a062441b87e5059e06244179159056e18c41a486010c72050c2e1831c8287050c5d0431d8c62050c18e43498bce186494a831d8b4e2e8a0c4c7db13b22f32062c6310dd20e041e580c7018a062492f87da8313278c1ee80dc818b18c400683cb018e0b140628bcd17362c3c986882f22b2050a062c2c50c620f2c06387db105e45640628b13173e050e33a9294818b0f2c06382c5031203142d38b08818b14ec3ed882f22b220dc3f286010c624a54604825b0bce031426f8d8e818b50a40a184030b82031497d4189879614ec06387db105e456441b87e525aa199c162930b0c621ba490d800d0c02062494a8c0904b6137c04587f683132e845848ba30c32170c31b8589090207cc112847d054207140ed400d8796031c31885ab05820b1418e92a507021ffc98586b9001a2e6c58782df0c1e57ec11285f504b6099c1a483c90f322e2c41d9444801b0b1416082b70cf22c245d1800d045a062416c82dd1b662e1410582a10d3106263ed88352f2606245ce46798fb620bc8ac88350a76199c16282c10d660b7c60493e70cf22f640c48b168d73180435989e3173e2f8c3ed866705be20d49d1867998e24fd218ec5ab058a0b0406383cb063a19e45849181002919e616086310dd20e0406e86012ac220bc8ac8748863b18c4374831d22b918866f79295067d172e300861f070a172c35c8647056a0f0405787950fca48bcbce45cb84c220dc3b587e523ae4f74bce45ab818e0f2c31886e907020ef4300879f22f61bbc8b18ccd0d790f2e06386310b9601f433c83cb0dce0e0433985ab0c3e098416086210d8a0b7c36b8a5b148a5c246b1868f042e0cd4b6f46d785820c5cbc88bf28d8b031c2e583cb0dce16ac5068621858209841c0863126ce19341de862111be1e843d1876b0de24f7c8eb45aba61619e42e580c70c62037403585ab100e00349eb822d249a5b3cc6f8699abf60f222d5cb810b5519e631886e90702031c33c8c89174e5ca43d78261077a1e843f28ab7119a323a33cc0c70c9a031c16f93670c621ba41c085cb0d662f745e98beb0d1e12542ba866b104645d43c98b19069219d612d84de8c9b4bd496c877c826b01ac33a86310dd20e04327915d24e612641718173038a14e43c2960d31ce508c08981348bc719dc5be85f0844b185413185f482875f7c924840307f208947db814326450626afd81891c75172e31885c981161b822d5cba71d6e2c620c4c00d04ce098c0c4897089bf18542fa43e1a6ca4d8c2e0982714350f261f0867327ae0e9410583db00622df42fd831a818f0f2c37383812e2e18c406383c9143616ac16083dd18aa137c3d0877c89bf0b04ba58b4d100e185466485f50bfe137a2d5d717177214fcab7883b0f4a5cfc5858a1b0b4f18544ee43c98796031c03586e707025c5c30c83c917722e5c300853f0d1a55bc41b883b10061f943d283bb066a169c2e085ab0c6e16b61f384813115169e035867724361aac045807c87930b041e483dd8a7e497cab743c98582169c62a821b055a332418b85c1066725941bd82cf045e))) (q (ReplayFast.packedGroup 6 0x71c4d1463b88b226c44ce89af133e183e06180dc8bc7178c06e45e78cee45b4457817311c9178e4d08071135e0e1422c89b10c020be4bb691e50a7626ac4ce91811349177e160800688b311644d745dda6ce269222cd88500e10f563758458825b17ec096401d803a0f522eac01d0bc5174600e897687bf00741ef45c9803a2dca2e2c01d14a515ee00e857a8b7b00742e845af803a20f22d6c01d123d16ae00e877e8b4b00746714595803a337a1f1c01d07c515de00e85a4874b00741d2455b803a3daa046c01d0119155e00e859489a3007445a40bf803a02fa251c01d1ac9126e00e8786880300746af43c3803a10021cbc01d1aa50b4600e88648577007461d41fb803a2df20f7c01d1329078600e965a83bb007486841db803a262a0ebc01d12f105a600e8970827f00742514129803a253a03fc01d129101a600e894280cf00744124065803a126a031c01d03b500c600e803080a3007403f404f809e3fbc2ea404f8b8a3dca025c677115d008e011957d1571008e35a899f157218c403886e907020f741608a7e80435c5c37580c7004232846238bab05820e2c1ee8c9a80431bac06380210096008c026c38507062e62025cbc714b20f0c63140238dd6031c010802317862e642bb868d05be2f0402587fb02e62fbc8b6864f177e36445de402385820f7467687eb18b9008637580c7296e0e041d580210c5a2c34011804d009e0f743268bc6809f33c431d8bc08047008c64d4021a96e0eac1c0862d0dd6031c035897b00421854011804d00964a5412d85f4809b2e6431d8c6280971e648ac883b0f3a0ef452c853f2add008e6508bab05820f72010ccf119362f0462e96c719d5007e80988e320190076034804d0dd60134659806900960144032847903ae05a400f801d0042008c027887b126624bc0358d93283623dc45e891511360aec157404f9b36075c0b48637009a366c027854b025201f40f7404f809a32cc0348d9b00ca075c0b48063009e019c43f895d00d6120ca0d82d1118a172445082bb212501360eb8d9b009a012c028806508f2258433c8d9b00960144032847912521eb442b404d809601440328479009a24f40eb804b00a2019423c813f1b3619e40ee8d9b03f50776025805100ca11e4027869d0b7a1eb4498892e827f01a4025805100ca11e46cd81d70cf2177c33d84d0809b0194028804b1a3e04fc4c981691b36075c31b81e1009904fe0348d9b00ca075c0b480510096155c09f863703ba1ef48aa84d083bb366c9b385aa827f155c026cd9b00ca075c0b48051009e013431b848303de44ec350869d07da25042de890280d3366c0eb81690c6e01a409f81dd0096014403284791b360e5c49484830f5a3baa1cbc04b00a2019423c81691b3632cc035867700fa156c2a588f7125e5c5c48a83970dae22f22adcd9b00fa07ee025805100ca11e43d6868a83df0194028804b009a120c2d6885883bb04fc025805100ca11e40eb81dd10f50786025805100ca11e46cd81d70cf225842a5893c827f01a4025805100ca11e46cd8169027e24a449e85af127504fe032805100961bb468f40698096014403284791b36257449b8d1f00d2152c37681298096014403284791b36013c65981fb1302242c854821b119d01a60eb88871b360102032c06500c6077c09f80690252075cb7c8871110e002c8c5406983ae07bc031806910e621fc443806500ce078444681690c6e15349af41ef8252019403181ee83c3018c028804b00d23c2209fc06300d2124409f930b03c2264c490898f02d24d9c2ee88ce83c3018c0f0812900ca07be0ef96f883c3018c0348491027e4c2c0eb806500ce222c44688790c021e3c439413f80c601a424880510096639c0318129009e012c03386ed027e4f0416b81e0827f1bb40b481d700d604fc44341e1800e07bc44988ce825312040318069025212440f0930b02d201ac33b8173070206049b38d9b0ab6452cac9455b82d2156c4c98921119e263c2eecccb1299156e0b481d70c6e156c4cb892711aa254c6d386010cce4d722adc1690ab624fc4a885af8a7e35fa2adc1690a7a351c48b88c51996257a0f0c06300d21244094848103ae0194028801f003a012c0268067110e061c038835731ce22349b386992316179c43e85071a8e21fa094c7ad02d204a40f081d722ba19ac4438879111621f42ee887283c3012c026855b0396019400f85af2c4207822d7c1d7110e05a4031801d00ce23fc8dd82d710de0b146dc455b825205a403583ac83c307840b484430d924bc2094c381025107860b489c7088616d2094c04b009a072c24081d702d20194031801f00ce156c09488770c1e078416b946728c2110c48841e18b5e0dc4a30844303c1183e0eb88871116511430088370fca5e7443945af83ae221c0b48063003a46ec43782c525f1156e025804d0396075c443816900c6014400f801d00ce5c748dd886f05ae0b1480292f91b720dbca50888b0a0e0f7431b413f827e21ca0fdc95d0b5e24da0ebc1fb032e0194031804b009a075c33a86d483f707ec028804d2356141c985860f0ab6153c4b9460f92aa15544b041fb80a201348d58507032e0194031806903ae124435981fb0d72183c4aa46b98ab2153c49546b380c601a42488065032e075c028804d2356141c345469980ca01a46cd852a83f7) (q (ReplayFast.packedGroup 6 0x85c2234275846a107410696bf108a1dac3b08603058a1a1c2a684cb01ba08d420e820d0906180c162861b0726097437994b504e9107611a861b072a10743ce916508f510761ca973e87530ed41d44235846a014c1ca841d0e6a492a20ec23500a60e5420e82b10b820b1431d855d077a186c3cf879d0dde4594c7293b28cc70e543a6463b846a014c1ca874d04d508d620e82b10b82198c42487a5046a50a41198a1113fe5b2431d89ea846b08d433188490f4a08cc50d8a092d9218ec4fa42358cc6211430d876b0da208d406e46d18cc621243d282330da1198e06e861b0562170420e83932dc60bd4a1489fe8abb28bca148a5a883b107402981ad108a1f9416286030972157415885c10c36281434496c904d61ec4369976f0cc619dcaa589f8883b186c8b786e713fa1074c018a0c8dcf180c162861b2b16211442087e522f612e43fc8a168da345bc4fe46bd914627f2324c26b149d0ac630182c50ea21b44409916501ba0e4cbee9169042e1d9430d825d0562628c358864910161194b7186bd05e91b46409916501ba5f7434381688d7b49244ff46b98df218aa201ca4304e7100c35e8a15148a09cc35c8a0288071af452386eb148603741608403098d1b1625380308d7b290c30d8a150d7a13844e0981114051af650a89ef07123114501456183b22d522afc0b50582187424184b90aa6204c3b287bf24224fb2207c6310bf1100e72689ef00fa1584201840f142909ce41794450fb64c344f78a33147e09cc8c089c084e720bc9868a3f0fb628cc300875d058a097c13981f30abd1ae652391590c334bd44f043a98752014a05fd269017d1386270971d27821b4caac44e1947a285430c8a4509c2270430d8a030ca623ac6288a3f230228ca30cca1502d22104501917b0ff25a5c4e044f193de280c06e861b2d510f264228169adc6280a087c6ed079103360e981cd01c60332045c61b136e594c4dc400d976e022c5d6800d177613c45d7810f172e03744ad98031771022e04584f1175e456c5d8800d17761514290864f01ba2ee403588c1172e45b4171882f02fe45940b486b924ad043e006810f177513c65d880dd09e214e429e9273175913c60068bbb17622edcb5f88470de213c45dc854d0ada14348aa8bac89e303740068bbb17622edc1fcc8512d7d065616284c6811700341d98bbb150230f45d8400d832a2edc0459885001a2eac1fc93671759022e045804103290fe65db808b07f22eba0caca8101162ebc0ca8bb7075a4a945d58bb10ab2120c89692a120890fe6c4284b71771022e1fc8bab254a486c04583ac87f32ec41fc9367175a2edc24180dd0a7a62145dc8ccf10721bc44e88a8131f25f9a1fcd367175a2edc30e86e9296e1d3c5d885ef14362ee424186010cce333c9a28837106a2c2c3f28779239a5e7c2e08bb307d6532c4b282d903e62e1cc6a89e0832b0e045db92a517562ec424194b70e9e2ee41fc8601175a457493980dd02e614e4ab788311072152c39c8baf0322044c0ca43f9976e5d8c50d8bb111ae2eac24183810c320fe42788bb90c02199c66788370fca6134bcf85c117660fac374916d021a17bca6593452d06082c58544f187021d3a1fcc619175e01f424a850d07da12dc2a58bb909e217041fc46b98aa22eaa359c18503dd08a603581d904520ec435986b90d7a315c641838701ea14f49b38c6e8d7b01ac11486d10d660ec40ec8671205203d436486bd1826330c19b853d203632bc350915d23b20a0235ec06b04520ec40ec86b30da203d435c81751d0630dc29e98688d7301ac55d8aa7159a63b474146b38c3608a435986b90d7a455462480a117f60b740ba85550f651af611486b30d720e54b718841109245ec3d282292f2a0eec19b87448d7308a4359806b1c3a1ae435e9367157d1af670e88c326ce2ab235cca9515322a4caa88ddc8d6701ac1d881d90d6601c470e853d01e91ace254806b03b20e5407a853d0d6604641cf8f268d6730345ff81751bb91956141950e8a4f0a0c32a41d78152075a1f7c8850a4e044c1f742cd87660b3482446518ca227b234cc5931af91a2e13385f48cf3101c215877a8ca320ac509463b85c2012a31ac385058226d43cf83bc8c531e0c3a045f38ace18d22eec5f70be6039c3284053838e26cc06e805313621164417916524a2267a029c1c7136617744ce807101ba18a44d1855100a518a606e85dd133a071c4d9863b00a718a44d082dd00a519d61da88da8c5319c431489990cd70dc4ac94629838e26cc06e86290bba267415c9653133d18ee03881c7136615344d38747038e26cc4d680dd0bba2674c54924b10861e0c191899e8bc7110c81745dd8bba5a5c4cc45dd8c22151c4d781c71366389c10a89a088b301c422c881b278a26644d585dd230252244d245dda7de267222cc53b0bb90f668ae818507b200720e3c9af0cd6178c1c08071038e266422c89b1058a0764167863b00724012335c5e3070201c40e3899908b226c44d781d900fa18ee16280dd059e087429c92608bc74a942f189a5134601c422c89b1038e26644d780dd090655745c145e3934601c422c89b1038e26643049489106e1f944d78e3701b9071e03884591362178c31d937713564c3441d87a5106e1f9430280dd27820e044cf8677135e0ab4160930f135a0ee425c85c1066a) (ReplayFast.packedGroup 6 0x2e403a870f00261bec0ac90f504b20954125912700de1d6c851400993ca3f3c04284fd222a138c89291190826117c03081970376051478180d900121f0438687e30e0a0414891952729ca3d54b4c8ea480c3449404284fd222a446422f841313ca012427d84e32572234c9fe802d02123d5407b8789000e037c0bb910d02461eec01a86610d3625d487a815900c105de24e904c81ef449488a911908be3f3c88386e506ca068c2f480f72d2611e207bce4915b20e6c55e408582c2052c9f28a571f9e0914752808501fe3d547b180f7224a065c0dd81bd02f23c0c06a81768493449422b84670b6e44520bbc0c50806152c0bb424581d205840ef423d93ca3f3a0cac26f032908de87a823d211643d411b8241048a428c86285b3224d016e2148e2909fa3e64271816f224a078402d8ea501e2038c88c8f032f6e118cb47870f0e4e20a445c8f5480d3093c03441f58fbe146a0f5c3c7293a10f4b5a81eb0be9079e1248068834310bc26896411c2a094c0f385571eb901d62338074824f01c413081a103b2049a0d0c07103420314a96853124c6499c0b081f5120909860ec834c83434ff41a691ed01c623bc13081a1033a3af2130cec9034e3da2106c38d19050256aa28261093e08340a88071018a0254952916d03b20b6c1a3959710c20d5c327814105ee028216dc15104c2626404a426182a20f5204ac151041a4d9c8b680a1093e01c406281d9012a0d1c430814104c20b6c1ab82f7a06a5c1c05885a318690b6e24f9367014201c416d803922c253dc8b5839120763c9c258904085b74adc9c582ada8821cca130c15122da07649bc849f00e2140c01c972c812b054424f80950a06142429183ad063102560a8916d045617140ec937900e2041c6038187012a0ab433b82610af10ab645783ad296e067c01c867929ed098633b8673130e523cbd6846e841b2f940a8820d02a201c4130849f001a21845c798d3173d098613086b502a207641a38071070e0ab415ac3ad20510ab61bc84eb0cee09ae8b6947729ee0eb42c9814700f60c62130c151041b0f545f3415182a22f94106971700190836062806b173e0e0c1068be70c0245b48ad81730a722ff2106c6770dd61d3c37085ef0d9e13acbf3415182a25c5c65f80c500d631fc97a87951006083413582bd057e25a44b68c7f1c9a35041308d3b065e1a34b6393111b960cf458a42619c9a350463f897b04c109ae63f82af1a764edc375897b1a820986b638d34841b31fc97a91590f3a0e148d68b7082a30544106971718990836062806b02a208341c5971704c218b41358b451c9a0b0433b8cc10c0225ec65d930d25d620dc19a87e5156e1854987825b0b8216ec43a89d484d718b41c582c1018a5d2c3d0883707720cd42128cc130ba4c3417b83e1197509861c582c114360c5c156821b0b8232ec3758332841b0b049db8d930dca001c50d8c4d07020b3c18b82ad0b82259465d4151818a054410691590f3a0e1416083b9066a1092106c06b0cee09820a8c0c500d619dc0a8820d04c3259c457420d85820e1413087950ed600fc10b8c810fd634f431697090955054613080c500d619dc8b688af02e60b648ad834f0a721cea062c0c5149a19243008151105e551a0a8c0c5055645642f340c581ba0b6c3248151142e28141068387018a09ac1bd8a4d00fa0aac33b86d72d8e292c4bd8a48818b0ad44e1820d147a293416280c5144e156416790c0818b054450b8a4d05b6192431880c501b90ad6155867705b60ad40a880410b8a18c430a84df044a1a2c1ef82f58b26018a15ac20d144e293430e8151142e192406e8781016a0b0432382b485b7054450b8a4d14a20b6c5028a4d14a2186c13582ab02a2285c32498db302221044e186ef05ea29243ed918105ed0bd65268a5102a2285cc6d88410dde210c34482df02e6192435785750cca4f1441185390ad50aae0a88a1701ba27c416e86490cd229343008385055505463248a0505ea270c0a8841d147a083419889f1097e501a198ca05083a08340a882f51386192452686010cee0cc4528807d10360b141c6883710761f943d283b9066a1aac2e097a301b910763248a05149a127c430860f13e10546aa285390082054492c890d0a6905465268151144e1874324826b088e0bdc333833114a2293403e8a05041a28f409b82f5138609ac32482c5071a568c20e95790b820dfc19a978910c1111e02083d987b2193a20ec2cf1f09054629c82f504d6456c020833114a24a9429981d9059e5eb40a8900486630bd44e1816914990bd65268649083a294419893c105e90cc620e8331076910765028a4d0c9210741c080dd310227c49bb8a49055a292c31685f8883b19249e089f1140a183c52643c98b825d821e2c38928d50c2e313855108d50bd60d689f0856317ec9bf40a388da04dc2ac83ed014509d60b489be846b19dc8b681b5078906b6a22882f22ca0176b7181ad0c3608d402e83890db65b8c4ff8551140908d613a96e3046909d6b71861b0da6100c343922b07020e2435e830a846b11fc3a3861b05e906b630d823500a60e540d686dd140627fc30d8053072a1d1c17a42358c360604272916d0ca505a611a82750562204c8b28168856308d420e8053008208d413a82b10b82180c16283c9097203743298a030ed628941c982392ece))))) (q (q (q (ReplayFast.packedGroup 6 0x16ea08dc3b326350426c578b7a820b5fb41d84103859e001c07fc0dd063a0d22008c011074903f60b9881e81f729c45378a7914d2602453540d38fee0cea05ecd8b216100d632b80348047062401140b7870e4e7a049c4310659021e0a88040810b07049b5408384c60bca036d01922363dc2034c54d0805019eb15932f2b9101864f2836505d2241202dc6770d2e215202cc0591f2e3f340cd910280b3084c7e381a91ecd015e0fd85d50d820acc09f40498bba1f9a01ac4970619004e17881d4801340e400980351e06035475280d92232016400c911f00123e640438f5501f2054c89287692f6e01b439687df0092110c89140498ac6163a01ac01300b2006488f80091f32021c7aa80f9006a0864a968fcf032e44943b4806d0e4a1c64a3e91230886112488c97c70ace02f201ac01900123e640438f5502a63a943b481d9032e06dc7e78f630125004e00c911f00ae004c04291188027004c02b8019223e00247cc80871eaa03e40a991250ed25edc2b1806d22461c9439680610e321f7c02d85188027015c00c911f224a159c88c80350026105402493588027006488f8057224a159c88c85632246021c0308019223e015c8928567223200d42b19123207200243b4806708ae11c488a80690246004a034c01900121da488f8f99010e3d540a983fa80cf021c7aa80091f3242fca4d8fcf1ec6067472b40358032447c02b91250ace4464073903900121da47cc80871eaa03e40a98035008a065c03687250e521c6402d927f00ce4434be3952515b60472033c42d00cd016e00c911f00123e640438f5501f2054c289805b0239019e118823702da014202bc01900121da4033805700b6006488f80091f32021c7aa80f91b4640e40048f99224a5edc0ce81a901c63f3c6e0910680cf015c02d8019223e00247cc80871eaa054c01a8045065643d400c911f00123e640438f5502a608dc88697c70a2e1f543eb87230e3204f419c952480b7006488f8087083e106c88c910d087e10ec5ca40578032447c0438f5500123e6407c805702360bb415540578032447c043805700b65f1c7aa84af224610ec88c841f00123e640a981f50e41016e00c911f00123e640438f5501f2054c961811d083e106c21184150e2e44648869127222a1c8c09e81eb21460ca487a85af2071015e00c80090ed100660048f99010e3d5407c815300ae00647e780832072016c08e875f1ec5016e05b9119224a00247cc80191f9e067404180712072016c0438f550e2e1c74391882909de152c2a691150852019c0348a9724362a9a041c0091f32449400c8fcf033a015c05b9119010e3d5407c81532072016c035811d1cae1ea438b871d09de1c2c39191150852019c87a81390652441c85181bf03ce23cc781405b80123e6489280191f9e067402b80b72232021c7aa82ed12020e8c38b871d09c613bc39191152c6e10a403390f51ada0ca407f4019a24a015c05b9119010e3d540048f9900b6065c81c81b703723c0c88380d90c8a445421480d300d60bb448087170e3a1c8c00c808281a7021c7aa80091f3202dc88c805b00ae449481c81b71e0603643229115085206e4883819701f2054c08e87a90e3a0c9c041c06721e9016e81c9693224a015c05b911900123e640438f5501f2054c78197b701b219142318071222a159481c912302de46f4bd38ea524c603bc041968f00b61c3c38684c90e361c14886811f2cc2106417694ef0de9015e81c83f1016e00247cc80871eaa015c2178429222a034c41484ef2249034e886911900123e6439487b70b9a449202bc4a9016e44640048f99010e3d5407c8153006a011481c8e2909c604ec39587290f1a019c87a806900ae428c0f3800701be090493f8413222a12cc02d406780123e640438f5502a600d402280670d46001c89380df08420f5a034c2ed00123e640438f5502a600d402290f5261201a400380df048249fc0818421221a068489340b7a9b640e2043d039010e027488c4087a07202dc0438fcf01a6038c78180fb01f903fe8f790a281fb447c0048f99033203f4892876908c6223c03640fba07202dc0748ea501c63c0c0438fcf00123e6489284632a76448c07bc4cd117102deb149038810f40e49b396b6810b159c8924075a74a49348b594bb2b8e59ca009c43b2219003e54b8119159d002681c912500ea4464042800908c6003c7814009810a4ff404288b11f9e03fc004911f00ea446420f91250ace004c271819703763c0c06c94810e1e1c543d387d90f360414891951909ae56fc26a84a9221a145c1e8815d222a43d417f84fe810b004c23b80851eaa05840ea80e91ec608f2042c009223e01d488c91250ace031203ac01307ea45b2024c4712229004ea2b8a571f9e002488f9125032e06ec78180872b923d5400980492232018403a84431ec501d67aa80fb223e056c04381970e5e0472030c43b2f8d01262b3804080273f3c7aa80fb22462e44397947c801305840428009002605149a84013801210cc5da89e51f9e021427e84e302c244940a381bb037a3c0c883824900263d54a9391fa80273c0c043819701e210cc88a81130092001c15480d7016e004c38784170e36449c2d785d104a643d4035964f2115012688a825509a23d4c73d80692b8243d489390a326120c946004013806a3c0c04382310092) (q (ReplayFast.packedGroup 6 0x287416e94950bca1a147018a428443062453041af94c2287469b8a36821355f4176810900d603741608139035e28847338a0e835f187c160805d108245ecb2a965313f904e62ca818106e214cc3648102821355f417681d90ce204e40d7810907662344814949f04521c0a0d7c1af021304e4abe915503b20bb41da810902320e7c1da82cf1e423c9c16283492de504261678b3d0212401a0d7c1390ce20764abe82ed104e19d41b885452c125c1c1da81091ba504e6abe8053035e04e41b880dd07220ed46e941afaafa03140ec805301ba0ecc3208047144104e606e80ff059e0ea2026c04d001a0e2c62341358a9e462206cc797026e153c0ba81ae8173150c09c4089846602e433183b913360e4c301861b0796562c3bb973f090e1e843f280890b8e1d2a05cc0b9032a036436486c7026a1e8469f41358c361d843f29893196248a206cc0b904660ee44cd8393058a180c30d8135191e5b8c34488451cd21f9491493f101b104d61dc83930c3604d4110862f2e962114ac58cef245908861dc83930aea0b14301861b0d62318cb6496e30d1260443c58c1b108a210c734823919420c8443087610926160c1e9413587260b14301822118c65b24344878b183639a419a86770269088692483c9285102e68c583c68113097430d86b10ed617b44089889011202e4387870d0eaa088421c43cb87261cd21e3d88f0329036612e861b0d621dac2f6988901b2022405c87150f925e021dcc25d072615d4301861b0d620ee4bce8815102620348b28765311a1194c4443b984ba0e4c2ba86030c361ac41dc8845311a116c231880d0ece1bca1dcc25d0ed649ec22e988884670b141dc861b077a1e748b2958b04650ee61c78232876f01ac0ec83ef22aa58242c98d7d30b10e8e7b78ed1034a406a1b2d431141505a60b489c082db05b4354435b859e177a1a7c36f00d605a21a4c395118d0cb6196851d209e12bc794433b86760f2a17ac02b004a0bd219dc52511110ce6b988f3b2e350cce9bc8ed506ae3b4a143c28730d504760a6814f00f200b4015822702390cc6a088016865b147425684b51e5d0cae83d81a91efd0a4eb92952d05264c6c0d48f78865322dc824432780e214f429f8ae2862f10d40788050861b05fc2ea42f7a20606e481a402380462aaa153c61d245101be03782a6853b17dc123964305390bce0108bc483e30c1c9da81f08287050c08a42b997a20ae45b042dba00e404c0d58ece855703fc84742a9a162014c16780ff2e350a4e03598592c122212130c4350fce124212cc5f70bde302c14f405f8cee017a12ac67705f617c2129c52d10c1087e350821e8487178c4e34033848600cc06d84f311c1092e0ba8af48467321c63e82331916020412586eb1911092e1258c5f0466322c952838117420b041ee8a06849718041258ab30abe2e82125c23319165c5c5d08635189d08ce5038c7d04664594b5f824f18e62acc125838922de313a125d6bf18e662349258551190a1d1c62f42338da61e74119853f0a7a092c6448c69156619ecac783952e7e0efc1b98228846720bc3ce86d32ade32241198ab3072a1214b9f8c4f077e3c2c2c38228849701ac29c853f191223fc12583be846720bc3ce806b0cee55bc64485d7189e08cc61f83be849f0e546f3424b80d65ee412586eb1915092ec018c730d0e22545d04249ae5a01c204ec0f1013a541c8f4424591f2010211ec37b001108de602838f08fd08c62a080a0843314fc029401382da004a109c06b024506362b484af0141062e0c6818b1ce107d603581d883d7001c5ef83b70b71079e8908f51031e3a8a0eec1d101a5004e035801283ab160423c81d101a6248c67241bd83a201642838a86837705b46bc41a18dbe17e20cec25303b901de9c79379052601dc204419b84ca3d720ccc35d072d05e6820990b208905de5318a1f105a28320adcd9f2da200c20aac0451d7d054ec088a0a828b0f9c23e413b8c260dc47614123827627ec0a2812302a627e2091c1450d6a27dc062812324e627b20a2c54713ee03140a2812393f204ec4fd876d024627ba0a8c15113f2151c09d89fb02a719c44fb805d02d221044db917b104e27a44f392f501b905464fb89eb027627ec062855102a205544f9866502b2054c4f64159aabe0f620aac15513da12642a1915d26e656ec33f4155827627ec2a8866702a714ec875895682a327dc4f4813b13f618042c4413f8d6a1bb409ec379001104ee09e813f018a04ec4f786eb13ee27e425b853b199e27ac41c80c70de246bc029413f93ee486c0a88afb13f227ac09f813b00fa27bc06281d906b612dc4b586b913d905464fb813b13de04fc03e80c503b241c428681458a8627b209fc13f243627aa09fc0c513ce037409d89ef0a961a3c09f89f507da2dfc40287d30f2204f209fc0dd13ee1b8c1d589e9058218d400389f904f6109209ed36713d904ee062980313f204ec4f5813d00a6154c0ec89f70906258c9b3959922b63ccc4f6843b0a72199c4599052827b5c5c4f4813d300627e209ec0dd0c6a27da09dd2a5070245b48ad81730a72600c9b389f913da199c09d840f136e307c4fb413ba6ce27b406e813b0f3220eca0e413b93d220244f3413987c614a49b9412393ce27e4091866722b614e49e389f682470e3c4f3411f859e055208ec5bf2d86) (ReplayFast.packedGroup 6 0x5ac5a58b6122ba05cc3fd8b3882d7046c07e81430262022c9b3854d247a211c378817502d632b20bac50d307105ae31389db302231aa0a8c0f502a205a6b4b806a82a3022c0a8969713ed054607e8143011604c450e86270d0e1b4c6db9551035d04c6338866b01fa050c313808b008e04c450585d702a203fcb294143811603d40238a2d00d6050c2eb8c9e8287046c07e8047011603d4516806b0d0e15341c485470db223fc4208b5722f65acc630408b81fa1a1c08d854d01ea011c40788490f4a050c2a3808b02d2284403588ff167e34e4b9f4169811619c4ac9854701fa03d4023836f104e0d3c03589bc811719c4ac9854701fa046c2a68687101e21143f280f509060a9c0b4836f104e01ac07f808a82d3046c24180fd0a9a1a1c40788450fca0a9c0a1936702d626ec0b48b4082d7151c0a180fd0c3603d402388ff00d605444fe9653058200320a1c0fd01ea011c0b5814300d605440ba838902e617948ae8a228287050c0b58547023603f402388ff137a276c5a7915d02e637cc597416ba6ce05aa0bac0fd0c361a1c07a804700d636dc0a8416b868e03f408d854d0d0e203c420917b01ea0e240b5817500d6194406e417582d603f42a381430712046c241854d0d0e203c42487a5108e1bc4420917b108a1f0c07a819705da23fc44f889d185e0eec2b8935f05920b1c288850f0dfe1bdc3c6870b067e18849f385eb2c7e0c2a0b5c0fd0236120c2a68687101e211c378850d0ae105a629e8e5a8287151c308821501f904c607a85d700d503f607e811b85de03d207ed367023656840238a310c22151c5308ec3090603f41b78371141e05444e680dd066e0a9c48793b881fb046cad08a21026218442a38ec314c228ecc018a47092a011c5188237141e03f434789cd06e605443378591066e5cea098c11b2b420c74530412582ce58acb5b8e128237568407a806b0cee564c8aa80f500d6011c1b986110a8e600c08d95010a5e38a489e84a502d611341f296a32fae358c319883e8237151cc01861122aa011c08d845502d621349d2842d12d614ac0a185331e2a531429e98590a96341208dc54701ea01ac1b9836f22aa011c08d896b229210fc076843303f20cb46378d1b195e5d045b1411b81ea01ac1b9965d0a8e5ee4c01861122aa065c023844d1bda0b4c35088b90d3a026c592842f1e220b5c29585350d025bec0b2812502364d540988f2b166e239a0a1ccdd0b3e33a2098c4610906416c29e8d1a82372d641628cfc821b0bec14d40f582d207640a180f50236011c0988671115e258c8aa810d0aa615541ea8a31183a337429e97070232092c79383531945043609881430ce222bc24f81d90236411429b810d215904c68c598eb03b2011c07a811b026256849e741318e9e04c482241698a8e456c02385472b4214cc3389593018a07640a180f5023604c48228357076d050e0a185d70731050e2eb80f50762076408d8047208a600c098413b83b22ca2098cb6710a503d6ad0918b03b2046c02380f50262151c299835722b62d7c822413181ea0dc41b78131160503d6038811b008e04ec1b980f5157a2b2407e8a6a81eb04ec1b980710236011c07a8b0315b229ec07ec61d0906207491440f58276014c0ec811b01ea0dcc07e80710a7a273c8aa8a6e81fb01c408d804715aa29dc31385510db621042a3917b01fa14ca09dc11b008e0dd409d814315462c0c46181148287014c0ec811b076208a4824413b80e22a545668abd0aa20e84554411b8236462a09cc4e70229046e1c0874f11a219c41c084a306b222bc1b7874f008e4554b048a190a5a0764486811b00e2014cb758b5f071e41cc29e8aac823707641c08395071a320c5078c6f0a7a0a4a084ca4302d2291a023c547008e55f4084811b22aa14cc29784a71afa07641d988d1208a04e447f82cf200e2f54bd685552de504e609196092635046e29784a7008e084c47f915b008214cc8aa81092afa04e452b87532a0212cca8c90b71c525a5445b813b1c1e046c8648563218d04ee20180ff218e3e1c27490ca827355f402382130cfa14bc32f88ff2da2456c020849b0a66455427c86c702720b3c07f821d0d42130404d831b1e220814b8684548273456c0208047042623fc299852f22aa55f476182cf0272087416996f301a65c042a68e8b20e6616429e8311167a3f9c1388b608273130404d8f1103c6407408dd6f30a9a034a084d575027645540ec957d008e046c084812282370dbc27c4109808e456cabe81d9021201c46198c37164616646144109859e13b4808853d184e2c7c54c85a11715011eabe81090ce204e40ec82ed008e046c5818175068e02c41108d31046660cc0b98143286218a438f42339a86346c45387cb0fda63120bac1390212046c581804719a605d41c385390a8a092c68d41758272011c084811b1606334c0ba838726fa1e5c3a18d4322b634c42a7871f0229046e0238109027207641768233074e4554c759609047214bc2538d7d023508e609c81d90a7203d61d880f4846704e4084834701620e8408a4221893e45b44849034808f0424338813903b2014c0628a61044208cc521916d115e0d740234233818a298402983950aaa1a1c36c88430f060d92110c13900a60e540848a1d1186282a09cc10905da455403580dd146e088409c81890726))) (q (ReplayFast.packedGroup 6 0x1a7c07796d10936009c015951d0baa193c4578a290a661d4c0c081b72d6e054485b835f1d0e0274a2e806f0066037445b804103ce0e4c0c494b71c3205a20a8c0ef00260d0c3a997d702b647f412c86e881df640c34f8013068605442ca834101de065c35081d512320bf429b82e32a0e54040bf81b7036a06e448e80e9044e0a6403780dd006622dc0c494b705e6102c0ee892280673e3477d8e9d2202441401990b481df03bc16a41d58d3e1a54009834302a2197c17a84992a32471c24f8a290a5a12942ca86a102b606249aa9745120e54041a08343074a078407180411eba07540e880eb04e5054618391fd2fae134c193835e802705440098327ae2e056a023c047064d05de0238176873f011cbb740fb808e03ea087c047021d0e6602388de8403011c1004393808e18fa1bfc0470b510dee023944686f3011c4c34375808e369a1b9c0472e4d0dc6023972886df011cb744365808e59f21b0c04717010d7e023837a869f011c62a4349808e2fc219fc04717250cb60238aea8643011c5ee431f808e3282188c04719cd0c2e0238ad685df011c54742dd808e2ae216bc0471a810b1e0238cb68587011c4e542b3808e2832158c047143d0aae0238a388553011c52d42a7808e28ba152c04714bd0a7e0238c408537011c5714295808e3202149c0471a790a260238b04850f011c5314269808e2e9a12ec047192d09460238d228497011c5654247808e2bf2121c04719e108f60238be68473011c5804237808e2f1a119c04717f108ae0238cd48453011c6974221808e324a10ac04719f508460238bf4840f011c6ab4203808e33420f2c0471aa1076e0238aa48333011c58c418f808e29e20c6c04715ed054e0238bea8293011c52a412d808e3462009c151003a004c023837f0bf21b7c1da401382a2128c178938f003a054417891b909461a542a48909093e052415196710d420a04009818f09125c8c096815a82a3011c1bc801c825b4a94248818d1121032e02383788027011c00e83790d2a054400e86950d42032cb3882a306ae242402982810026056c023849f00a64a94a5b832726f2241c2cd8f1515a1032e35080cb0946011c37686df05e2152413d91b9092217e40a940cb8d42011c376863103b614cc178827b0bea46e4220840f02a501660e8972d00de2a1a00ec607003a5b4434a8199025a0164350869f04ae0284383854909b1031e2da869921610076303815b01961a840de801d008e1f344b580c731310076065815b0d2a066409681bd0d421a7c00e849f094a14b43e684810212100c2a49691145216040e8401d808e032c0ad8695037a1a8448c90511c220d1400e80c729e21f3200ec01d0a6d066634a86a10332150c14041bd8d2a02540628087029218dc0c381bb992240d20c3c593099e061a0ccc6950561056e02386ec80b3011c376869500b2164c065815b0a5a5a0c48c415b808e016412880cb0d2a1a8434f815b275225bc9ab8919115e06620adc0cb00b21a542c986a10d3e011c8ad852f02b60c7caea8199ae8a08ac03580c7010e100c4838257036a07420add6d107be080c71d849b1afa09ec85c4059808e094406586950d421a7c19a86ed02b64ea49ab8919115e5d140dd814900b21b7c1524059a54a016448381d1033106ee023896f004e031c128881905e206ec867415b8d2a056c02386ed0dbe0a542bd82f505120f7c7ae4199950e2ba456096b11535056e02386ed04a21a848b692a5296e1ba416185ef0bee091c0ad961b050e01bc00a81490379056e13d829e81970e5c34a815b0196094434f852d123207a49d4827b10961124108415b8d2a14cc2c9926b02b615dc299938b019606ec2a482f10d2a1a842c9926b0d3e066448c88af094a00c40f285810aee14cc9c783b531ce1244169824881971a5417880cb0a66164c10a82210332473c1038918844349ac0ad4215819614cc8ec82f10aee46e4299938b271e08541af91c303360aa210ac5770a6646e49c586950b2649ac6cf8031094a24641b091c3053242c4155805281970e5c02382f10dda5c5c8dc854924d61a54350852d0afe4a943748491019617bc13d96cb033e054e0a98070840f197c25384a524d209a4018420591a2147a0d1d0352052068c7d741f9a9364a1485c41e391f60b5a0d7c04706fd063e4eb87c48317062c78e818f1ced05f659c8047161205f40f18b2d166a1bb40238b3b05825c5c5348391035d078e0238635167506be1ee89b882fb2ce41ad8b0882d7246c36a4169a22e3bfc7a78f951f6644420b1c047047904f6023813c823f011c376811e82a72f5400f415182c622aa0a1ca6107122872024c04926b104c6a528e16823718c426f4109848616d207ed71d02fa172202bc02f004e015a07ad2d30bb2081ca71408b85c60aca023d80301ea042403585d702860424098808b023603f402386110a8e054464c8b430aa2120c30182c51ca6132a0a8c61b042a2d442a88483078a14f49398b5a828703d40b481098262022c07e86d3300613c427081088263600c07e8143071204c407a806b0236022c369804719ca1544932884122f6151c47f8e20828703d4098806b0116600c2eb8cb48263022cc018a42811703f404581430c4e04c40a8816b1392054c50e416b82a204c40a1808b01fa046c2a6923d1082211c8bd86f102ea) (q (ReplayFast.packedGroup 6 0x34e0ec892c816b02d49f7406d90c206ba00ec06900e205f40368a67066e07640d79019003a0022036ca7b02fa19dc029853f1b7e29ac17088af00da29c42a6811080db12642f8406980d2004e0368013015a14fc06980eb2ade29da075c01301a625f4535817d015a20bc8ac87fb02e645b45f7864f01f5034e0be801306be07641c682b481a3128405ad25d2d5d004e0ec80b505da06bc004817d066e004c80c40b580da02d40e38a670cee218417088af093229c4537985d279220ec2a587a514da4a941c08bd5077902d603681d901a202d40d7813b163902d60368861093202d42a793c9137e2c3c29f85a316c102d6430849905c219dc45781d916a22c4405a839106660742068c06d03b218c495280eb03060d5c094835d206a17f42a780d104a60aec41989c081a305f40918b071642558424f85f10e8e20dc3e88b2710060512036c06d06be0eb4068406d812a01c40ec8e1f01a64a94075835700d903ae8ae839703a206ba069c07116260e4404a8b651c3e07640be8b53238a028c05a874116de0ccc3c1862d023a049ca188f7106a62c8c32781d081a32c4c068807080db398c7b84069810e5c5c07e80692e2e058cb8b835f02fa062400b82cf00da016c81a900501a6152c075405b8372457402d406d8cee52dc39987f5045d01a60be971700d219dc8b688af05ea05fc0b1835f05c6005c167806d296e1ccc11a822e80db1b7c0dc81c31ab2488c0364069ae2e01ac03440fd80d602b202bc05701f9075e30282c12d8232a450d41d1832e07648b681d70a665c7433b81970cda07420ebc1d722da065c0ec971d0cee065c167866d2e6203e4bfa80d283af19dc8b6819703b25c740cb8361059e19b4b9841a78a9a2aba0bbc6010bfe05220a1c615277a075c018413b8aa640d2056c13b02b602b47228069054a02b40a194b7055203743f582b2828704ec36f81770806127c03482a5015a45b40b982b3034e0eb47418615044a070c0bd817f024617d406e85091a4e096c16082a9028627120bbc069054a0314271807d02ee014c0ec854f20de1434155864f303e5674159417783120a9406282a70906152c271807d26ce037415582c10a1a4384a55914682770314034813b01020a920a1c5c10b8625940a4413b80d20a1c056838902760a9402e88450ed603741d782c102ee09dc00381730a0901a60628069015a18d406e406980d24d9c51b4069815a5224417915900d218645054069a2b24594056815b14c2050c004813d290a28ac03440ff82b60b3204ec0c5013a0d7c07f80ac83bb120c22540ff81ba03fc167974c837b056c0b1409d82c60e041af80ad01ba03fc16790c11b8620ac1e0812305b2087c80290bd013a159c85d41a7854a0accba082c2831707648194169a6ce0dd2056c0c5143a05a4510818b0312069c05682b1254a0bd42e28381183e26ec1ef811a834f0ac433486670246174c509418b94220ac450e860109064d9c5098ccf0b2e20da0b4d36703fe284c15880dd312252220aac11504722b8457481392eed04c619890b881f32cf415c40f387564f0403540efa7864de41b5405786da015a070c36d0245028e10d86250145036e35580170d4903560c58eac817f0d842634091834e3b5203bc6a90b5e1a9202cc20305be0882019c7cd0491005e019869500261a7c350805902b601dc17a83430682024406a8537017e005c2218d7d0f9a021a00bc69f02b60164009834306821a8434a803300ee0bd404880d50c2a14dc17e80bf002e0a6447882d5010e03cc3e640d589321294296808b07be054470680a902623d72048c69500261a7c350803300b2056c03b82f501b6095417d836d093e12942968a2907be18542fa86df0c5a0d340e681f1038e26440a880a90a6101de1a180ef0d8601dc12a830706da127c5148533094e127c04896cf276a18b41124091ada2126c0a88d7d012203540628f610c6d035601b88bf01c2071c0238e8d20da3de4c2c88e902aa3a2421184e91e623f9406a80f9047e5eaa070d7251ec21224b918403095e567450040778d865b44045849b02a249ac03b40bf85c202fa06dc01306861314095405980261a5435080590a8603ba02cc01300b200cc1a186a10d3e1b0c0ad81bd036e038422184410876036c0b4840103ab1b7c2fa40db86be401407f8683138e40dc818902b1d0214b406d82fd1e4a3f7c2588271113e16120dec01302b600cc34a8095018a28a431b81d106be06f20e8c8610a5a0b3cbd69730836f056c05e886102d2100429682cf0dbe007c32e80ff01673a1438480b282d3218429684a2817b0d7c3e640598066004c1a083430d2a1a840ad816911561b0c0db834302d222ac02c838103a202f416780c501fe08720e8c35f00ef095c06380c480b35b44a3b83410dd214cc95294b70bee01dc206822d0a5e0b3c32f81d106be01620e8c6b303e247da0dbc15b30d65974299970105a60ddc03897ad06720b6a0b4c34106865c5c24d951d115e01041af8256822f045c09641518d8a1752013c02700561232077c64f05fe0a02019c03303b103ae5868b56806700cc07585f704ce098c0ad86e90372018a075c0330bee1a54350869f2a0e03c4074815b2e2e0624374808706be0bd430597e70372601c2dd915d0a6e241ca8c81d101d6100a019c19700260d041a186950d42) (ReplayFast.packedGroup 6 0x4dd441780af00e2021c8b284f51a8502be02c8b710c12031447680b1032e076416797ad2025016605780b1068e016411c8107040e0b5c2a998990429041e05780590472155416b40af80b202bc0ec82a522b6150c096916d047204541c69045020e0a7c0a083792e0d041e02c80af093e076411c8115071a411443083ac80b30a9408380af00d60884098820702521a24101805922da05cc3658210826302bc24f8677020e5c5c8b685f1040601642c9821106ca05cc0bf82e3250e1e5440181310c5a3562098c211044202bc0f29223043611f485283e73059041e16b82a501620d1c035836500b2041c057849f044219dc108850301b60f0c09985c1292e0792083c0b1068e02bc083836522b614e48b681730422088440487970de2062410a850b007204c4c5b83cf03723b4c231902e826307146fc9028820f02bc24f820705ae154410a916d22b605fc0bd82a500d619dc45785d505c607f41fe85ad087615f2057c221020e02bc11c81312e2e081a098c107015e08e4094806b054904a6369918f023d041e05782390082041c103822904061a3c2a6839b0db221048bd92f50421041e057823903120854101822905ae152c056821125ea1e5c378817526ce04b2057c229026e065c16b854f0252569a026c6e90bee17bc95294b701ca067c057800f318640a402680f30dfa0372057d2a50dd203942fb86e5015e148c08386a1296e025481785f70bde120c09884fd2596630c13e413188e640d2083d4ab22923d7207ac1ab20f23ff4111905c81cb586c07240af8dd217dc9528095015e0b4ca558f5d093e109c28040af812a52dc95294f7015e491c3e640afa96e1ba437280af29ee03d400b84dd020e02542fb802f026219cca0683eb2d060ab47de4131a9ee1ba42fb92a5291e109c3e640f58bee19dcb3480db085603d2057d16d015d039609880e5217102be0578189039e0734b8c961b2b9204ea057c6e9015e068c2fb8367151a2b241c29028815f068c03886d301f61ba431881b7015e1b94350955704ad02be0d1800f0da603ec3008071106e1f9425c82b7015d06de0d180710e6618c40078483295640ba0d9d25929e61ab452085b1258106c64a28d6323fd063624184690bc20fda051c2510486028c1494183a96e4a94996415d8a6e065c253916d02ba053c1a6415d832e0eb2024c441009104ee4e380ac819300940644129a4b2243429b41278dde558422c411185ce126a082c041020903e607c800680331a8400c80392a0e59fc327897e815f02bc39940fb807e0a22057c017001100fe01f867306e603ec3f2823900e2183408880af001e120c2ed85c1299625949b281db0536014c0ec82eb02325c1c1428f20815f04441b980fb0fca08e4177803f0ed618c4207811b049609dc05780010b8248bc2ed40018c1a19cca65859d04f209fc1ed800107bd044601f80fb0fca08e4177860d0ec2063c6c085c1299607cc1e9403f86e603ec3f2876b04720bbc30f818d0bfe233431c863d048e1704ba28217007e092c0388483001e103c0c7836f102103ee03880fb0f2a0bbc12592f505b903ee11c80fb0906003c3d0840f031e0dbcb9f40fb82221e5407d824b024e0cb42a59899001d049e17782dd2fc6202207dd36701f60a6c02987ef0e6e15cc286832d093e45b44308173274e076a088c111049605643f780fb0add04463f7856f0f2a0bbc07d89670c9d003e00781110932218454b8ad502520c2a007c127001e2b62093c30b00e22b545678ccf105e45941be400f95aa04ec03e830b00e22b545678ccf106a1f2c29d812715a25164089850d10721bc4088805303b2003c83890310ae641b41b68145890206da09dc11106162b5424f8861152e04a654180c31555049e088830b0cce2b3c3348a9705c2193a090c53f1b7d044655e830b150618d456a40eba2da01c4075849f01f62ddc41d87a510721ce4417916502e6014c0c8886102220e3c81e91a7306e2a843a38a9682232ab408c8a9281f7011c02940eb80e203ac420917b0dde522455f838922c605cc24f8c111b7e2ab2075c0710da63874925983701d6199c29d80fb157a4e7455540fb8e8e136c55a40eb95be1d1c56740df8656412206bd4f1248e592426940438cee195c1bc85368027007407583950086004c1dd4043803a03ac1ca879f0f3a1bbc8b2917f1692492c93c855501f5004e00e80eb072a010c19a8013077e4c3497f8837105e20ec96a91650e7a1e940908b4924f20ef407d8555311a5ae4a1080df02ba044428c87dd0faa1dc439182cb01ae06c4b3581b28223108c20d8ec681bf4c3441c86f10ae2037c16587730f92122c71584191d8d004e00981270a160442093c673023b056c3544111a6ce03ac021801d0142155408880392319044602180a101d600745ad8687195614fc4df40eb8086004c9b38b628087010ca44985d0189010e00e801310721bc402181110a7646bc5b5849f002627340ec806d106603ac59583cd2e0d03ae0ec80ea8223010c0098b74808720bc8b2801d072a2d249259279008603ee0888b6480870e5441d87a510721bc4417873d22ca20d43e586670a7611d412794210aaa03ec1dd83bd0a2a144c36c80df0482192c16584bb0ede010c757411196a61d1c5b740fb8a7615542b74043acca010c0d940eb90c20812036c06d06bd)))) (q (q (ReplayFast.packedGroup 6 0x3ec0078a7d14ca120c77940498da60374079807101f6010e29f818a806f1ba42fb836305b218c430b801f00061b4c01c8539006e037407980fb14fe29f430083370d7e4d9c45640378a721b4cb8b8ebb0099007eb8a91f68007007ca529441059e024401c94eb00065c74b8b827b006e01c404a8043029a1b7c36a81bb051a196a01bc01f059e000cb8e827b2e2e53aca529441056e00e430f86d3009200dca31837b008613ac32c80fb0a7e029a01bc01f01221b7c01b4049803e0b3c001971d04f65c5c04894eb04ca5294a20803900a6010c36f8bef06d20a3432d804880875c74a31837b008613ac8ab977c8093014cb8e81a100870dec35b82e9028d000eb8b801f01220b3c0d08002806f17e41674003803e0244a759583059e010c145826528824f0437c828d254a52ac78f94b71f7e00dc1ac803909d6529415b861f0da64adc13d80030106060c205818503de0b44b6886910a720124026c07101f6077400740499cfe0e8c44884892e862cccb1a809f0f8e1d6402481790ace013c07a8ee080932fdcbc04043803e5104ac192b7006753ac1678039254a0134a55807d0065007e01c82c1003d00b60d1804d24b1007e051819703b2007c05181972e625c6c9bc92a506ae401200fc0a3032e02440ec80b10dbe02d4024802d012a007c021821c805b065c05a925902d600b2021c441008501260578095003e012410e40b58d26234a058c19701620b6a016c0390cda05340a7869100f601e4039802d0056089c2c08f0908f2007c19d8c170486030c62e40b1a54a03bc067865900e622aa057c14d029e01cc06440a38122028cb8b80710072187c029853f03b202bc22586930902007a057c07100a614fc01c81d9014e13ac80240a7aade0fcc41d85c10f4a49b435540a38da65c5c07d4091a76e486c37283ab007202040488071052a0254051409990c212640e8409180e200e41ad80c500720b042d18007001214e4b88828b06ae042a034c16f02d901660d48090803b00740c74043880217d201dc05f130500e6021806900764d9c01c8a37032e0d1c058805901420764068853f184641cc430852d03a100ee02c8069068e02c4021803901325c5c0c080a71a36629442086ef0b2a14cc6f5853900764fbc8c78212814f557c034409980724d9c5704069807263dc04c8043027201a401c93671a022b8405080ad01b25e5204cd36700d202b402080590a7e010c01c8d01195a36fc68d818919b62f4408b98f30ffe3452034c04326ce01a200dc49f0a422b1c43082f1003501a604c80a702b600248b780391a3601646568df700d1029e04c80590072251c4a581892e2e336c5e88117195a5b1c97a879510061ffc68a82af08fa4c4419782bd057e0fa419e94788133016401c8ae10132308caa280b4813300e4570838d00b2127c33b916d10c222642f8859302e6456c65682d90ff614e43cc9159274220ec3ce8be110360ef45b082b727ae082c224843b0b5501a65158c2280af28ac0354043a6ce00e4635403b859e03e201cc043007601a402c84a900ae14ec5bb882f22b2045401c83470272217a034c0590952010c01d80570a7602bc01c403b80720d1c02c80570a76199c35d882f22b201a40c480ad01325d6cbd9817318c245b401d8c768133016402b853b0cce1aec4179159174a1fec58d81730fd101a601c806900b2015c29d80991a62302464a409980b2056c0048039068e28ac09f406980b2015c29d86670d7620bc8ac91650da60e246df98d7306e492c2a6873f18ee1d1c6304039807205cc05880690086015c02c916d01fd01a60588099007205cc02c80572e2e45b4034409980b2015c29d86670d7620bc8b2803902e602c4069805900ae14ec33386bb105e459441a87cb0086026454698a3160502668b6809911460e04a0f87f1174900e602c80570a76199c05881070072056c35d882f22ca034c0c08fd68133016402b853b0cce12a4698810f28b2463ca134039820e02c402c80572e2e003401c8069a79232d201cc05900ae14ec33386bb10761e9441c87390de25c5c0588c530716127cb8b80ad22da01ac0c998b902f619dc17b83bd0ade026403488af014e00e415b84810b5647ca083c0b10086016402b853b09522b245bb88390e72041c24f886115464e9c02941078086016402b80ffa7922ba2069c58b19a5010e07f80d30086016402b853b0cce1aec41d87a510721ce4417915901620d1c1c380ad077a041c8cc88f5056e01a404c825b1eb903fe021805900ae14ec33386bb105e456409480b1068e02b406580b72fe219dc16c88af17b5034e021819701620d1c0ec80fe8087016402b853b0cce1aec41c86f1032e15b42b7848103b2010c0ad88ba8087065c0ec90350952015c06980590a76065c33386bb10721bc42b6883b0f4a0e041de82b70ade120409686df00860bd4018835703a217e40d7403186be1714112827f054200c2096c19703b222ea069c05900ae14ec33386bb10721bc42b6850b032e15bc0698197288504a602c80570a1a153c0cb853b0ada1fb43e7820f022902be1a3815480af016433380c5015e04a40388637010e01ac6a1805703da32fa094c0c500b204a463f92972f2904a60cb80af018a12a465f80b103b240d41b68c33023204bc79940af815e2f92083c25f2f5d02be02c80c516e2) (q (ReplayFast.packedGroup 6 0x13401c800300a2000433b805500fa456c8b688af00b214e40b982d92ade014c4178c4722b20e1c1a54059809a00e402a807d0a4202843338677000600048ad916d115e313429c817305b20e1c9d040558cee036c2e08051007201340018001015a018402c839900aa014c16c8c59115e5fd462d405980060162030c0030c9e0b6402a8059989a32f45cf40558c0214fcab08053105e311c8ac80b680a718042418553106101460019898809b000c000834f04d20dc4b9c82b2806f00dcad940438a6e127c48681d900020d54028839703b20004021804d076901460ec815d000100de01b80591ee50126100849a8027000c0564011802653c44b58345002200540cb92a11a9a10141aa4011802625aca78834500221b8414794ab22920962008c01312d653c41a28011295600f2008c049002625aca78834501da53b4008950709f209341b681048093004c4b594f1068a110cc81828f1dce01440738d4d002a0964370803d807a0db41d7403d83360eba009c03d002e486c01c848f076a0ebc009950b0bbd00f600b921b075e005c90d8433091e0e9401e83b502e235e44928110807b10cc00b81710a8600f40044043869a0734000402381fa076402180cb01fa008c023c001033e021427b404381fa0eb201bc05903563ae2011c0cb006e008c81a803783ea02b2016c305158d008e05680fd0002324463a80552a5a271a00ac001004600b40ad803706b6005201bc35b001900b601183470379008e0008023017e0d8400b82cf00060d7c02d9004804700049b38601059e000c0c4835f02c6005c043805b200a2c3459e831d090612dc2a088170fee20e4bf386f131f100762da85270411003e1f38fa91f4e172a000c039001e00040018037154e00b455d80c31521003e038802d0c0200dc007866915265b8c0938840801f00b4000800302b601c430d860131b221a441791652dc62abc00d80ea800300dc000815b02790006011800d005a00dc0118a95288a20dc3b0860111b21704000801d1a8a07dc0f994cd15890006011802d006e2a54a2288370fca01c416086010972003c31888d90b82046c12d8001158a235c0eb403f8efa003201bc023006e014c006803900e200b4160899107b900de1708003006e0db41da93cc806f007401c815b0329008e0168037004600fc1c180432f6661843cf91a714f9010e016821900e100fe01b8a93005a00e4a22882f22b2595453f4037805a00fc01b8a7e807f014c0168023273a4d9c01f8ae50a825ecc548403f80464d9c0169861102a0b7c1c1834700e2011c9d08173007e626401c85c1239a003a01fc67722da036c03e8038804700b433386690cca008c00e803f155a2b7454c803912f62b7c3f58a84807f00b43348665007e02e454f403f805a1994011801d230200b401b8a8a804700b412f8023007e2aec94a8799107605a440d403f805a01c41c4803f0c86191cac3882f184a014a01fc02d0712104442085a7001e11149d9977b105e2ad48ac8747034e635a01bc6350071008e01c802d00e200dc29c881b105e45643fc8609058a20dc3f284b9004500de038826f068e00b404e835f008500b601c82dd005a03ec0ed8689071e274c916402d806e00b401f80fb076a0bbc9e08089031d00de16e8039006e063c07d8689071e1cd49164037807203ec16e8689071e48b442487a5005a4ddc8d381da8067056c9d7402d81f60b74344824b05be52541774015a2de004c00a8003006600b408740338026005400182330066066200ad3c1002900ce016800304de047a016c0150006004c01c93c101ba01041fc815b032a2c42009c003002a004c00fc15b0011004e001836d021e0db4001811f00720e0406e836d118220bc41d91650f4a50e4b9f817c80075c5c01680390102000c8b6801f06ae1b7c2fc8012800700dc016800326ce00e43009717006601f40488049150a153c030883109062ef2048c037005a000c01c86012e2e00cc5438061298238e45df4061805a5c5c01c80610101012601b8667006600e4ab788390de220d43e5802d00065c5c06e808103b2631425b850d114e5164007906d0ae629f408986310bf20512016c0032e2e01c404a8bd703b2012401685591782018631892a50bf20134009402d80065c5c0ec8071012a2f5c0248017206a013401682cf1ce9013636f83570bf202640d74049a4360ffc83d4037800608f40198039006e17e401686df010100deb8b81d90da603ec16783612022401403681af0a5a0262019c00302b203741c982310479007e00f802d093e01b2016c039003e13ac00182652782103cb8b85f903b218b49b386e5002e128c1ac802d29ee456c45783eb012a06c4348803330ee110c46585f3270d00ce31695212956035a016d3c101ba4d9c251960926f217e430b8615006e00b45f4852f2f1217040198ecb090242641698291168e01c2019c23d046e0e4c78a402d82e614e41518673005a4fbc11e823706920c840a994c10b860632016c8371072200c39c819102322f245e68bcf30962ef200fc01f032e4a9402486e903f2076437280170e6600b4019401383b20b3c009900480930b3cb8c801f032e004c85a900500c237e47c281a51ddd004e01c8361058a004a01bcb8f067e2e345c484b71715007e00f80030da600e437486170c6200dc024801500e2) (ReplayFast.packedGroup 6 0x6e0028003004619dc008800d001609aa002c011001a002c0ad801b003e009c00081d911a2083429f907120ee137445d938b03660012013c011001a056c02b401f802200340ad801e8037006c00fc057279e4eba00dc25d00a20e0c000818104550036008801b001a056c00f822b004e01440c08000804f0d5c0c093ae803f006c006825d0c9a08ca006c01b0006003400081d924b2009c1288295003e04dc1d68f72804f00340ec800100060134013959f058d009e006800102e601341c687fb0c9a1e5c3a1813506410036001801109d6004c0b98189010e008c33b802700520c7c00684830efa0b043d080db0fca1b32014c7fb0c9a1e5c11b83210de2120c2a5856f0a7218ac1c9402784d20d3c1c2975b25b25dc200dc1730c02006cab0853f106e20bc41c883b0fca456437887a5004e000c0148189005a00bc17c8b9d1732152cbe4402f988e51d4006402d8ff600fa014c00302e6000402685a30ff60032013c0112296004400d815b004e0604014806b032e004c0da8df90966056c300956110761e9445b94eb07ba0eec1648335062633e2014c1810651009e00081d924b2018200dc011014a18dc00f801b279e00ca00dc0a50c02004c0b98011000613ac0118677003601343bb800d05be4f9c9d187990cce20ec050956f0a720a0200fc20d00060e741c3800c8027004400f8357000659c40ad8067004e4f04035986d0025009e008967104da007c001815b266201b200fc26d002259c40118677023a004401183030cee09b42f88027010e062429684992d6e007a013c10100024ff40ec96cd006d007e169896b2989005e833840708561aaa008c0110006007a008c011004e008c17f8016804f007c01380110006008c33b802f0d5600a49fe8003004601341d68e23009d00a600180230cee004401786ab004e062404380291df21f32014c0870312000c0118677002200b401786ab004e00a401a803b0b1a02f201dc1892c36000c01180e500761ba45d481c50f5500d60c48003004619dc2fd812b2c5601cc4b58dfd010e008cb0d80bd0532055c1a8402f860a22e2016c003004619dc354802d117100a601480870312004400180230cee17ec0138021090600bc0e5803500fa1aac3e684352292050c252803a806b620c76694c509ba25ac169402f8022009c01481890006008c33b85fb2b9258ac0af80bb006a1c4c01d842b229240ba014c0030046065c00a8733004f00440b393670d85005e327830e8023014c008801f0006008c00d80170052009c0848059075a011a013c003004619dc17a94eb0285005e00f801b0006008c008802702a2018cb9b81970312005c18a9355005e5404a758df9036a44f4047402f803e006c817801f0006008c008802700a6018c0a89737002e0c549aa8189032e110ca558a5d21723fc480c90050dd2070c7b88db11da5005e00f80170dca06e481c4027805e009a029c011003e000c011805309364d9c0454053804619dc0ec80c68023004400f80030046016c00b805323d1004600f801b0006008c008805b002e0c548f4805d03d240bc00f801b03b212cc6fc969513ca065c113808e802314e400f80030046110421d80110cbe0b94171801f0036000c011853700b6005c18a80790dd24a9430b935512d652aca788a5d00de502c18b807b203240a41928ff080f705f43ba826880f3000c01180150dbe065c489405b80065fb402d86e48023000c011867723d2012c00b8a2900221b92038d7d706fd01869e780de80bb0024021885500d5016e0cb801480b314b4186403d801258ac0e080b28063006c0ad80310a865404714800903b201ac259801b007a228c02d852d0cee16f4354805900fe03a417e829902c5016e714800900d619dc29b808d0fea038c0e9403d801207640358677032e540425981b90a6e023403f80e9007a005401c405599320c4462d812119d100c600d84810062127c0ec916d036a140a018c5430062026c99540318032127c00481d922da05fc0bd806b036a03dc2ad932b29ca19dc01785091272349cbc59565073d006e24080390006006c01180950096120c018823528e613ac00c81d90072000c01180090042016c37240318072000c04a800922da00c42758055004619dc00094f3030d00c601c8003004619dc17a800928ee53dc47c8021115601ec03c807306321f3436f81e30061016633b810d0be1006e00d8039001214dc03e848100b2021c24180210dca06e412240598006008c33b82f50a6e0004b6681d9123600de1d68036803700e403e80030902195c25284a701b601640218d7d0a5a006a02cc0390012021c24180558042020200dc4530126113a009c0df0001002601c8055015a000c06e81030026006c50780090186038200dc013015a015402c81028027004c056800300aa040c13280dd050e017416088450fca185400d82a91fd22db415381770972031200dc0ad00060a1c02e88430f060acc02a810301ba266c191814926ee048a009c01b00260a1c0628055015a127cac685610001006e0308055003602b2030c601018a015400980ad00c228ecaa1800910761e945158123141e5abc8b7800080c302b430080c500aa017442086ef2a8609d402cc1ad01c2002202ac01302b5003e00785cb1f4213a48a040538cbe14ba028c395071a0972026c0030046))) (q (ReplayFast.packedGroup 4 0x1b7c066400b801a000c008800506be021c2758001039e003c0058283052e110c0ea88f8801700140358677000200340e586a7039e021c0c4801109d65f9c005814a801f0004002800d039e072c001801106be021c0c484eb00d6093416986df29e252ac00e86151c1a149c739962b00be5b3c032400d800a0624b0d800300220d7c04384eb00d619dc000916d0af62fbc32780db05ea18541ef85f50c5a0a74b6785a501820984122803d1bf9002eae4896b01650016021800180220014369815b001600040ec93cf072a4122005c0050da6056c009801100d6002c020800d001e005c72a94f508665c04076836d074a012200bc1b92b520064a7281ea801f003c00286d302b60034005824d0081003e00286d302b601ac008810d001a19dc009807703020d7c0389098801b002c020806b000a1b4c0ad80130022150c0c0835f0c2a003c086801700e2006c006807508a1006e33b80f100d2077a00bc17311f210ec83d986f0a9a32946f98c64801f150c0c080110136004499580050da6056c8a58328801b01040c08245036a37e40078d1f08f20152005c06b000a1b4c0ad8a2b00210016006915b001a001400d81890022000c0118677012a002c02584dd05f60c04086977d23e627940e18021085652dc24180172b7a4b4c2ec94f1270d) (q (ReplayFast.packedGroup 3 0x38a400692f08027197c0098d5d2662130472080d5033a0c6a009c3091c825f5c06a400f893e002a006c00500d6065c000801105222fb400a81c902ca052c01580251dc646ec05c809a8017000429b400380020044001800b001a2fbc007400d801a00140059501031244f4259800300220d7c275806b0002004c00b865f0c2a383422881bf01c6130c6d581252a0e50ba00bc67717de17c2009c57b2a020d7c035867703f6175430a8451098636ac06d85a50b9e082c041400d800a002ca808189227a12cc001801106be13ac03580010c2a195400685f4801f12cca8081e102ce01c2006d4ff0156078405485bd02c2) (ReplayFast.packedGroup 2 0x1200e4002800f0082002c001806b0cee0bb4000801102b6004c0068309060e28a400397d72a0e03c40188cf4800f4bc422484430fe6025c83580070d46121c4528fbb1efe3fac8388f3730de011411d8622801b0044000800500d6002c001815b0026003c32f8d5d266210dc26084bd0636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41226 : (runProg 6 (evenMask 217) (s41226,get4 s41226 0) p41226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h87 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s41226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R (R Z7422 u16 16) u64 64),(R u1 Z4 1)⟩,⟨Z895,(R (R Z4803 u78 78) u91 91),Z895,Z895⟩,⟨Z1805,(R Z5322 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4096 u112 112),(R Z7500 u64 64),Z175⟩,⟨Z1108,(R Z4923 u87 87),Z1108,Z1108⟩,⟨Z2030,(R (R Z5492 u91 91) u112 112),Z2030,Z2030⟩,⟨(R u121 Z2981 121),(R (R Z6783 u16 16) u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4350 u91 91),(R Z7736 u30 30),(R u65 Z418 65)⟩,⟨Z1319,(R Z5052 u120 120),Z1319,Z1319⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5757 u120 120),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3359,(R (R Z6998 u30 30) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z641 109),(R Z4696 u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1553,(R Z5188 u120 120),Z1553,Z1553⟩,⟨Z2560,Z6038,Z2560,Z2560⟩,⟨Z3574,(R Z7217 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R Z7440 u16 16),(R u65 Z26 65)⟩,⟨Z941,(R Z4825 u78 78),Z941,Z941⟩,⟨(R u4 Z1837 4),(R Z5375 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),Z6502,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z251 u38 38),Z4156,(R (R Z7594 u30 30) u111 111),(R Z251 u38 38)⟩,⟨Z1127,Z4947,Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z5540,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3097 124),(R Z6843 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z466,(R Z4408 u120 120),(R (R Z7763 u30 30) u111 111),Z466⟩,⟨Z1343,Z5079,Z1343,Z1343⟩,⟨(R u124 Z2271 124),(R (R Z5798 u112 112) u120 120),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3420,(R Z7070 u16 16),Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z4737 u78 78),Z720,Z720⟩,⟨Z1569,(R (R Z5216 u87 87) u91 91),Z1569,Z1569⟩,⟨Z2609,(R Z6130 u30 30),Z2609,Z2609⟩,⟨Z3617,(R Z7277 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R Z7456 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4871 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1964 102),(R Z5413 u120 120),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2885 u64 64),(R Z6618 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z309,(R Z4216 u87 87),(R (R Z7649 u30 30) u111 111),Z309⟩,⟨(R u32 Z1191 32),Z4970,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2166,(R Z5570 u112 112),Z2166,Z2166⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6914 u111 111),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z523,(R Z4564 u112 112),(R Z7826 u64 64),Z523⟩,⟨(R u124 Z1435 124),Z5105,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2367,(R (R Z5848 u112 112) u120 120),Z2367,Z2367⟩,⟨Z3463,(R Z7117 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z742,(R Z4759 u78 78),Z742,Z742⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5261 u87 87) u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2666,Z6250,Z2666,Z2666⟩,⟨Z3683,(R Z7333 u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4016 u78 78),(R (R Z7473 u16 16) u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z4900 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R Z5460 u91 91) u120 120),Z1984,Z1984⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z6706 u64 64) u111 111),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),Z4278,(R Z7679 u111 111),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5017 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z5719,Z2187,Z2187⟩,⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z6943 u16 16) u111 111),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z577 68),Z4620,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1490,(R Z5153 u120 120),Z1490,Z1490⟩,⟨(R Z2427 u45 45),(R Z5970 u16 16),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3531,(R Z7169 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R (R Z4780 u78 78) u87 87) u120 120),Z811,Z811⟩,⟨(R u102 Z1750 102),(R (R Z5292 u87 87) u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2724 53),(R Z6342 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3753,(R Z7402 u16 16),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R Z7426 u16 16),(R u1 Z11 1)⟩,⟨Z903,(R (R Z4808 u78 78) u91 91),Z903,Z903⟩,⟨Z1815,Z5330,Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R Z6453 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4114,(R Z7529 u30 30),(R u1 Z188 1)⟩,⟨Z1115,(R (R Z4930 u87 87) u112 112),Z1115,Z1115⟩,⟨(R Z2052 u38 38),(R Z5497 u91 91),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3012 57),(R Z6789 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4355 u91 91) u120 120),(R Z7743 u30 30),(R u65 Z427 65)⟩,⟨Z1326,(R (R Z5058 u87 87) u91 91),Z1326,Z1326⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5769 u112 112),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3376,(R Z7015 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4713 u120 120),Z657,Z657⟩,⟨(R u32 Z1557 32),(R Z5197 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,Z6058,Z2582,Z2582⟩,⟨Z3581,(R Z7237 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7444 u16 16) u30 30),(R u65 Z30 65)⟩,⟨(R Z966 u87 87),(R Z4853 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1853 68),(R Z5383 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R Z6538 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4175 u120 120),(R Z7615 u111 111),(R u102 Z264 102)⟩,⟨Z1137,(R Z4952 u91 91),Z1137,Z1137⟩,⟨Z2136,Z5545,Z2136,Z2136⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z6855 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4520,(R Z7779 u111 111),(R Z487 u78 78)⟩,⟨Z1349,(R Z5084 u120 120),Z1349,Z1349⟩,⟨(R u124 Z2284 124),(R Z5803 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3427,(R Z7074 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z724,(R (R Z4744 u78 78) u112 112),Z724,Z724⟩,⟨Z1573,(R (R Z5221 u87 87) u91 91),Z1573,Z1573⟩,⟨Z2623,(R Z6174 u16 16),Z2623,Z2623⟩,⟨Z3632,(R (R Z7291 u64 64) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1968 102),(R Z5421 u91 91),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2920 57),Z6634,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4230 u87 87),Z7656,(R Z328 u87 87)⟩,⟨(R u32 Z1202 32),(R Z4975 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2173,Z5575,Z2173,Z2173⟩,⟨Z3200,Z6923,Z3200,Z3200⟩⟩,⟨⟨Z541,(R Z4574 u120 120),(R Z7836 u64 64),Z541⟩,⟨(R Z1469 u30 30),Z5110,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u102 Z2391 102),Z5856,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3491,(R Z7129 u30 30),Z3491,Z3491⟩⟩,⟨⟨Z752,(R (R Z4764 u78 78) u120 120),Z752,Z752⟩,⟨(R u65 Z1694 65),(R Z5268 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u60 60),(R Z6298 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3696,(R Z7356 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4034 u78 78) u120 120),(R Z7477 u16 16),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4906 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,(R Z5467 u91 91),Z1998,Z1998⟩,⟨(R u57 Z2953 57),(R Z6733 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4291,(R Z7687 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5025 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5724,Z2196,Z2196⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z6961 u30 30),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4657 u112 112) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u125 125),(R Z5161 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2465,Z5986,Z2465,Z2465⟩,⟨Z3539,Z7179,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z845 65),(R Z4785 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R (R Z5297 u87 87) u112 112),Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R Z7409 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7430 u16 16),(R u1 Z15 1)⟩,⟨Z914,(R Z4815 u78 78),Z914,Z914⟩,⟨(R u4 Z1822 4),(R Z5336 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6462,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u87 87),(R Z7568 u30 30),(R u65 Z212 65)⟩,⟨Z1119,(R Z4936 u87 87),Z1119,Z1119⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5502 u91 91),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 Z3089 124),(R Z6796 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z436,(R Z4366 u91 91),(R Z7750 u30 30),Z436⟩,⟨Z1331,(R Z5064 u87 87),Z1331,Z1331⟩,⟨Z2249,(R Z5775 u120 120),Z2249,Z2249⟩,⟨Z3386,(R Z7028 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4718 u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u32 Z1561 32),(R (R Z5204 u87 87) u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2599,Z6078,Z2599,Z2599⟩,⟨Z3591,(R Z7251 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R (R Z7448 u16 16) u30 30),(R u65 Z34 65)⟩,⟨Z970,(R Z4858 u78 78),Z970,Z970⟩,⟨(R u68 Z1860 68),Z5389,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),Z6578,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z289,(R (R Z4194 u87 87) u91 91),Z7641,Z289⟩,⟨Z1153,(R (R Z4959 u91 91) u112 112),Z1153,Z1153⟩,⟨Z2151,(R Z5552 u112 112),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4537 u120 120),(R Z7791 u111 111),(R Z492 u78 78)⟩,⟨Z1364,(R Z5092 u91 91),Z1364,Z1364⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z5813 u120 120),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3445,(R Z7078 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R Z729 u16 16),(R Z4749 u78 78),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5228 u87 87) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,Z6198,Z2645,Z2645⟩,⟨Z3641,(R Z7298 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3977 u78 78),(R Z7464 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5426 u91 91),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u57 Z2928 57),Z6654,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4246 u87 87),Z7662,(R Z333 u87 87)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5003,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2177,(R Z5582 u120 120),Z2177,Z2177⟩,⟨(R Z3209 u125 125),(R Z6935 u16 16),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z546,Z4584,(R (R Z7852 u64 64) u111 111),Z546⟩,⟨Z1473,Z5139,Z1473,Z1473⟩,⟨Z2409,(R Z5864 u120 120),Z2409,Z2409⟩,⟨Z3498,(R (R Z7134 u30 30) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4769 u78 78) u87 87) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1734 u38 38),(R (R Z5273 u87 87) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2700 124),(R (R Z6310 u16 16) u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3721,(R Z7367 u111 111),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4054 u87 87),(R (R Z7482 u16 16) u64 64),(R u68 Z167 68)⟩,⟨Z1088,Z4912,Z1088,Z1088⟩,⟨Z2010,(R (R Z5474 u91 91) u112 112),Z2010,Z2010⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6747 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R (R Z7694 u30 30) u111 111),(R u68 Z378 68)⟩,⟨Z1302,(R Z5040 u112 112),Z1302,Z1302⟩,⟨Z2210,(R Z5736 u112 112),Z2210,Z2210⟩,⟨Z3337,Z6975,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R Z4666 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,(R (R Z5174 u112 112) u120 120),Z1535,Z1535⟩,⟨(R (R Z2479 u16 16) u64 64),Z6002,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7192 u16 16) u30 30),Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R Z4792 u78 78) u112 112),Z859,Z859⟩,⟨Z1788,(R Z5305 u87 87),Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z6386,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R (R Z7413 u16 16) u30 30),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7434 u16 16) u30 30),(R u65 Z22 65)⟩,⟨Z926,(R Z4820 u78 78),Z926,Z926⟩,⟨(R u4 Z1831 4),(R Z5369 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),Z6486,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,Z4146,(R Z7578 u30 30),Z228⟩,⟨Z1123,Z4942,Z1123,Z1123⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5533,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u124 Z3093 124),(R Z6829 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z459,Z4398,(R (R Z7758 u30 30) u64 64),Z459⟩,⟨Z1337,(R Z5071 u87 87),Z1337,Z1337⟩,⟨(R Z2266 u60 60),(R Z5784 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3413,(R Z7038 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z716,(R Z4733 u78 78),Z716,Z716⟩,⟨Z1565,(R (R Z5211 u87 87) u91 91),Z1565,Z1565⟩,⟨Z2605,(R Z6110 u16 16),Z2605,Z2605⟩,⟨Z3596,(R (R Z7256 u30 30) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4866 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5404 u120 120),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2881 u64 64),Z6602,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z303,(R Z4210 u87 87),(R Z7645 u30 30),Z303⟩,⟨(R u32 Z1184 32),(R Z4964 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2159,Z5558,Z2159,Z2159⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6902 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z514,Z4546,(R Z7817 u64 64),Z514⟩,⟨Z1396,(R (R Z5098 u91 91) u120 120),Z1396,Z1396⟩,⟨Z2348,(R Z5842 u112 112),Z2348,Z2348⟩,⟨Z3456,(R Z7085 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z734,(R (R Z4753 u78 78) u91 91),Z734,Z734⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5233 u87 87),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2660 u123 123),Z6214,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3647,(R (R Z7304 u16 16) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3987 u78 78),(R Z7468 u16 16),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1978,(R Z5454 u91 91),Z1978,Z1978⟩,⟨(R u121 Z2934 121),(R Z6678 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R Z7672 u64 64),(R u4 Z341 4)⟩,⟨Z1235,Z5011,Z1235,Z1235⟩,⟨Z2182,(R Z5710 u112 112),Z2182,Z2182⟩,⟨(R Z3234 u64 64),(R Z6939 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z5147,Z1479,Z1479⟩,⟨Z2419,Z5954,Z2419,Z2419⟩,⟨Z3505,(R Z7142 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4775 u78 78) u87 87),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1743 102),(R Z5280 u87 87),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2715 u120 120),(R Z6326 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3727,(R Z7397 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4068,(R (R Z7486 u16 16) u111 111),(R u68 Z171 68)⟩,⟨Z1103,Z4919,Z1103,Z1103⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z5479 u91 91),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u121 Z2977 121),(R Z6779 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R Z7720 u111 111),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),Z5046,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨Z3352,(R Z6991 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z637,Z4686,Z637,Z637⟩,⟨(R (R Z1549 u78 78) u96 96),Z5181,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6022,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,(R Z7198 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z885,(R Z4797 u78 78),Z885,Z885⟩,⟨Z1797,(R Z5312 u87 87),Z1797,Z1797⟩,⟨(R u117 Z2748 117),Z6406,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,(R Z7417 u16 16),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R Z7423 u16 16),(R u1 Z8 1)⟩,⟨Z897,(R (R Z4804 u78 78) u91 91),Z897,Z897⟩,⟨Z1808,(R (R Z5323 u91 91) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2757 53),Z6426,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4104,(R Z7502 u30 30),(R u1 Z176 1)⟩,⟨Z1110,(R Z4926 u87 87),Z1110,Z1110⟩,⟨Z2038,(R (R Z5493 u91 91) u112 112),Z2038,Z2038⟩,⟨(R u121 Z2982 121),(R Z6784 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4352 u91 91),(R (R Z7738 u30 30) u111 111),(R u65 Z421 65)⟩,⟨Z1320,(R Z5053 u120 120),Z1320,Z1320⟩,⟨(R (R Z2238 u111 111) u123 123),Z5759,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3372,(R (R Z7000 u30 30) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u109 Z644 109),Z4702,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1554 32),(R Z5189 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2575,(R Z6042 u16 16),Z2575,Z2575⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R (R Z7441 u16 16) u111 111),(R u65 Z27 65)⟩,⟨Z942,(R Z4849 u78 78),Z942,Z942⟩,⟨(R u4 Z1838 4),(R Z5378 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),Z6510,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z253 u38 38),(R Z4162 u112 112),(R (R Z7596 u30 30) u64 64),(R Z253 u38 38)⟩,⟨Z1128,(R Z4948 u120 120),Z1128,Z1128⟩,⟨(R u121 Z2125 121),Z5541,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3098 124),(R (R Z6845 u30 30) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z470,Z4414,(R (R Z7765 u30 30) u64 64),Z470⟩,⟨Z1344,(R Z5081 u112 112),Z1344,Z1344⟩,⟨(R u124 Z2276 124),(R Z5800 u112 112),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3422,(R Z7071 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z721,(R Z4740 u78 78),Z721,Z721⟩,⟨Z1570,(R (R Z5217 u87 87) u91 91),Z1570,Z1570⟩,⟨Z2610,Z6138,Z2610,Z2610⟩,⟨Z3618,(R Z7280 u111 111),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R Z7457 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4872 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1965 102),(R Z5414 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2914 57),Z6622,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z311,(R Z4218 u87 87),(R Z7650 u30 30),Z311⟩,⟨Z1195,(R Z4972 u112 112),Z1195,Z1195⟩,⟨Z2167,(R Z5571 u112 112),Z2167,Z2167⟩,⟨Z3196,(R Z6916 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z526,Z4566,(R (R Z7831 u64 64) u111 111),Z526⟩,⟨(R u124 Z1436 124),Z5106,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u109 (R u102 Z2379 102) 109),(R (R Z5849 u112 112) u120 120),(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,⟨Z3465,(R Z7118 u30 30),Z3465,Z3465⟩⟩,⟨⟨Z743,(R (R Z4761 u78 78) u112 112),Z743,Z743⟩,⟨Z1659,(R Z5263 u87 87),Z1659,Z1659⟩,⟨Z2667,(R Z6253 u30 30),Z2667,Z2667⟩,⟨Z3684,(R Z7342 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4022 u78 78) u112 112),(R Z7474 u16 16),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4903 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,(R Z5462 u91 91),Z1986,Z1986⟩,⟨Z2946,(R Z6710 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),Z4280,(R Z7681 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z6944 u16 16),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4650 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u125 125),Z5156,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2455,Z5974,Z2455,Z2455⟩,⟨Z3534,(R Z7172 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4782 u78 78) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),(R (R Z5293 u87 87) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u53 Z2725 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3754,(R Z7405 u16 16),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7427 u16 16),(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4809 u78 78) u91 91) u120 120),Z908,Z908⟩,⟨Z1816,Z5331,Z1816,Z1816⟩,⟨(R u117 Z2784 117),(R Z6454 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4116,(R (R Z7530 u30 30) u64 64),(R u65 Z202 65)⟩,⟨Z1116,(R Z4931 u87 87),Z1116,Z1116⟩,⟨(R Z2053 u38 38),(R Z5498 u91 91),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3013 57),(R (R Z6790 u16 16) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4356 u91 91) u120 120),(R Z7744 u30 30),(R u65 Z428 65)⟩,⟨Z1328,(R Z5059 u87 87),Z1328,Z1328⟩,⟨Z2242,(R (R Z5770 u112 112) u120 120),Z2242,Z2242⟩,⟨Z3382,(R Z7019 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z659,(R Z4714 u120 120),Z659,Z659⟩,⟨(R u32 Z1558 32),(R Z5198 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2583,Z6066,Z2583,Z2583⟩,⟨Z3585,(R Z7238 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7445 u16 16) u30 30),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4854 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),Z5385,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R Z6562 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u102 Z270 102),Z4182,(R Z7620 u111 111),(R u102 Z270 102)⟩,⟨Z1146,(R Z4955 u91 91),Z1146,Z1146⟩,⟨Z2140,Z5546,Z2140,Z2140⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z6873 u64 64),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4528 u112 112),(R Z7781 u64 64),(R Z488 u78 78)⟩,⟨Z1351,Z5087,Z1351,Z1351⟩,⟨(R Z2290 u112 112),(R Z5807 u120 120),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3428,(R Z7075 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z725,(R Z4745 u78 78),Z725,Z725⟩,⟨Z1595,(R Z5224 u87 87),Z1595,Z1595⟩,⟨Z2634,Z6186,Z2634,Z2634⟩,⟨Z3633,(R Z7292 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3935,(R Z7461 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1970 102),(R Z5422 u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2921 57),(R Z6642 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z329,(R Z4234 u87 87),(R Z7657 u111 111),Z329⟩,⟨Z1205,Z4977,Z1205,Z1205⟩,⟨Z2174,(R Z5577 u120 120),Z2174,Z2174⟩,⟨Z3203,(R Z6932 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R Z543 u91 91),(R Z4575 u120 120),(R (R Z7841 u64 64) u111 111),(R Z543 u91 91)⟩,⟨(R Z1470 u30 30),(R Z5111 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,(R Z5858 u120 120),Z2406,Z2406⟩,⟨Z3493,(R Z7131 u30 30),Z3493,Z3493⟩⟩,⟨⟨(R Z753 u111 111),(R Z4766 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5270 u87 87) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),(R Z6302 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3710,(R Z7357 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4036 u78 78) u120 120),(R (R Z7478 u16 16) u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4907,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,(R (R Z5469 u91 91) u120 120),Z2001,Z2001⟩,⟨(R u57 Z2954 57),Z6734,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4294,(R Z7688 u30 30),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5027,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5732 u112 112),Z2198,Z2198⟩,⟨(R u124 Z3291 124),Z6964,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4658 u112 112) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u125 125),Z5164,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2475 u64 64),(R Z5989 u30 30),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3540,(R Z7189 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z849 65),(R Z4788 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z5301 u87 87),Z1773,Z1773⟩,⟨(R u53 Z2735 53),(R Z6362 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R (R Z7410 u16 16) u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R (R Z7431 u16 16) u111 111),(R u1 Z17 1)⟩,⟨Z915,(R Z4816 u78 78),Z915,Z915⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),Z6466,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4124 u87 87),Z7572,(R u65 Z213 65)⟩,⟨Z1120,(R Z4937 u91 91),Z1120,Z1120⟩,⟨Z2083,(R (R Z5504 u91 91) u120 120),Z2083,Z2083⟩,⟨(R u124 Z3090 124),Z6818,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z440,(R Z4368 u91 91),(R (R Z7751 u30 30) u111 111),Z440⟩,⟨Z1334,(R (R Z5066 u87 87) u112 112),Z1334,Z1334⟩,⟨Z2253,Z5778,Z2253,Z2253⟩,⟨Z3388,(R Z7030 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4720 u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u32 Z1562 32),(R Z5206 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2600,(R Z6090 u111 111),Z2600,Z2600⟩,⟨Z3593,(R Z7252 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R (R Z7449 u16 16) u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4859 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R (R Z5399 u112 112) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z6589 u111 111),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4196 u87 87) u91 91),(R Z7642 u64 64),Z290⟩,⟨Z1154,(R Z4960 u91 91),Z1154,Z1154⟩,⟨Z2152,Z5554,Z2152,Z2152⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6886 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,(R Z4538 u120 120),(R Z7793 u64 64),Z493⟩,⟨Z1367,(R Z5093 u91 91),Z1367,Z1367⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),Z5816,(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨Z3446,(R (R Z7079 u16 16) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R Z730 u16 16),(R Z4750 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5229 u87 87),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2646,Z6202,Z2646,Z2646⟩,⟨Z3642,(R Z7301 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3978 u78 78),(R (R Z7465 u16 16) u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R (R Z4890 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z5427 u91 91) u120 120),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u57 Z2929 57),(R Z6662 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4250 u87 87),(R Z7666 u64 64),Z334⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5005 u112 112),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2178,(R Z5583 u120 120),Z2178,Z2178⟩,⟨Z3211,(R (R Z6936 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),Z4588,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,(R Z5141 u112 112),Z1474,Z1474⟩,⟨Z2410,(R Z5865 u120 120),Z2410,Z2410⟩,⟨Z3500,(R Z7135 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4770 u78 78) u87 87),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1735 u38 38),(R Z5275 u87 87),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2701 124),(R Z6314 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3722,(R Z7387 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4056 u87 87),(R (R Z7483 u16 16) u111 111),(R u68 Z168 68)⟩,⟨(R Z1098 u30 30),(R Z4914 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2013,(R Z5475 u91 91),Z2013,Z2013⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6749 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4312,(R Z7695 u30 30),(R u68 Z379 68)⟩,⟨Z1304,(R Z5041 u112 112),Z1304,Z1304⟩,⟨Z2212,(R Z5737 u112 112),Z2212,Z2212⟩,⟨Z3339,Z6976,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4672 u112 112),Z599,Z599⟩,⟨Z1544,(R Z5176 u112 112),Z1544,Z1544⟩,⟨(R (R Z2480 u16 16) u64 64),Z6006,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3551,(R Z7193 u16 16),Z3551,Z3551⟩⟩,⟨⟨Z864,(R Z4793 u78 78),Z864,Z864⟩,⟨Z1789,(R Z5306 u87 87),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R Z7414 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7435 u16 16),(R u65 Z23 65)⟩,⟨Z935,(R Z4821 u78 78),Z935,Z935⟩,⟨(R u4 Z1833 4),Z5371,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R Z6490 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z242,Z4148,Z7586,Z242⟩,⟨Z1124,Z4943,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z5535 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3094 124),(R Z6838 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z461,Z4402,(R Z7759 u30 30),Z461⟩,⟨Z1338,(R Z5072 u87 87),Z1338,Z1338⟩,⟨(R Z2267 u60 60),(R Z5785 u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3415,(R Z7053 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z717,(R (R Z4734 u78 78) u87 87),Z717,Z717⟩,⟨Z1566,(R (R Z5212 u87 87) u91 91),Z1566,Z1566⟩,⟨Z2606,Z6121,Z2606,Z2606⟩,⟨Z3613,(R Z7262 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R Z7453 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4867 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1961 102),Z5407,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2882,Z6606,Z2882,Z2882⟩⟩,⟨⟨Z304,(R Z4211 u87 87),(R Z7646 u30 30),Z304⟩,⟨Z1186,(R Z4965 u91 91),Z1186,Z1186⟩,⟨Z2161,(R Z5566 u112 112),Z2161,Z2161⟩,⟨(R (R Z3181 u30 30) u64 64),Z6904,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z515,Z4548,(R Z7820 u111 111),Z515⟩,⟨(R u32 Z1399 32),(R Z5100 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2360,(R (R Z5843 u112 112) u120 120),Z2360,Z2360⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨Z736,(R Z4754 u78 78),Z736,Z736⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5234 u87 87),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2661 u123 123),(R Z6222 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3651,(R (R Z7306 u16 16) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3992 u78 78) u91 91),(R Z7470 u16 16),(R u4 Z155 4)⟩,⟨Z1023,(R Z4896 u78 78),Z1023,Z1023⟩,⟨Z1979,(R Z5455 u91 91),Z1979,Z1979⟩,⟨(R u121 Z2942 121),Z6682,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4270,Z7673,(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z5014 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5713 u120 120),Z2183,Z2183⟩,⟨(R Z3235 u64 64),(R Z6940 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4606 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,Z5148,Z1481,Z1481⟩,⟨Z2420,Z5958,Z2420,Z2420⟩,⟨Z3506,(R Z7144 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4777 u78 78) u87 87) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1744 102),(R (R Z5281 u87 87) u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2721 53),(R Z6330 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,(R Z7398 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4080,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u68 Z172 68)⟩,⟨Z1104,Z4920,Z1104,Z1104⟩,⟨(R Z2026 u101 101),(R Z5480 u91 91),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u121 Z2978 121),(R Z6780 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4332 u91 91),(R Z7729 u64 64),(R u1 Z392 1)⟩,⟨Z1315,(R Z5047 u120 120),Z1315,Z1315⟩,⟨Z2219,(R Z5748 u120 120),Z2219,Z2219⟩,⟨Z3353,(R Z6992 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z638 109),Z4690,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5182,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6026 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R (R Z7199 u16 16) u111 111),Z3568,Z3568⟩⟩,⟨⟨Z887,(R Z4798 u78 78),Z887,Z887⟩,⟨Z1799,(R Z5317 u91 91),Z1799,Z1799⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z6410 u30 30),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,⟨Z3780,(R Z7419 u16 16),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R (R Z7424 u16 16) u30 30),(R u1 Z9 1)⟩,⟨Z899,(R (R (R Z4806 u78 78) u91 91) u112 112),Z899,Z899⟩,⟨Z1813,(R Z5325 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z6446 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4106 u120 120),(R Z7511 u64 64),(R u1 Z180 1)⟩,⟨Z1113,(R Z4927 u87 87),Z1113,Z1113⟩,⟨Z2047,(R Z5494 u91 91),Z2047,Z2047⟩,⟨(R u57 Z3010 57),(R Z6787 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4353 u91 91) u120 120),(R Z7739 u30 30),(R u65 Z422 65)⟩,⟨Z1322,Z5056,Z1322,Z1322⟩,⟨(R Z2239 u123 123),Z5760,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3373,(R Z7006 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u109 Z645 109),Z4706,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1555 32),(R (R Z5193 u87 87) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z6050,Z2576,Z2576⟩,⟨Z3577,(R Z7228 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R Z7442 u16 16),(R u65 Z28 65)⟩,⟨Z947,(R Z4850 u78 78),Z947,Z947⟩,⟨(R u68 Z1848 68),Z5380,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z6526,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u38 38),Z4166,(R Z7602 u111 111),(R Z254 u38 38)⟩,⟨Z1134,Z4950,Z1134,Z1134⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5542,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z6847 u30 30) u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z476,Z4418,(R (R (R Z7767 u30 30) u64 64) u111 111),Z476⟩,⟨Z1346,Z5082,Z1346,Z1346⟩,⟨(R u124 Z2278 124),(R Z5801 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3424,(R (R Z7072 u16 16) u30 30),Z3424,Z3424⟩⟩,⟨⟨Z722,(R Z4741 u78 78),Z722,Z722⟩,⟨Z1571,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1571,Z1571⟩,⟨Z2611,Z6146,Z2611,Z2611⟩,⟨Z3619,(R Z7282 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R (R Z7458 u16 16) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4874 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1966 102),Z5417,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2917 57),(R Z6626 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z316,(R Z4220 u87 87),(R (R Z7651 u30 30) u64 64),Z316⟩,⟨(R u32 Z1197 32),Z4973,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2169,Z5572,Z2169,Z2169⟩,⟨Z3197,(R Z6917 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z532,Z4567,(R Z7832 u64 64),Z532⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5108 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 Z2380 109),(R Z5852 u112 112),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3488,(R Z7127 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z745,(R Z4762 u78 78),Z745,Z745⟩,⟨(R u1 Z1663 1),(R (R Z5264 u87 87) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6262,Z2669,Z2669⟩,⟨Z3689,(R Z7343 u30 30),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4024 u78 78) u112 112),(R Z7475 u16 16),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4904 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1992,(R Z5464 u91 91),Z1992,Z1992⟩,⟨(R u57 Z2951 57),(R Z6716 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4286 u112 112),(R Z7684 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5020,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2190,(R Z5721 u120 120),Z2190,Z2190⟩,⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R Z6945 u16 16) u64 64),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4651 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u125 125),(R Z5158 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2456,Z5978,Z2456,Z2456⟩,⟨Z3536,(R Z7173 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4783 u78 78) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1762,Z1762⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3756,(R Z7407 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z7428 u16 16),(R u1 Z13 1)⟩,⟨Z911,(R (R Z4811 u78 78) u91 91),Z911,Z911⟩,⟨Z1817,(R Z5333 u112 112),Z1817,Z1817⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6455 u30 30),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4118,(R Z7566 u64 64),(R u65 Z206 65)⟩,⟨Z1117,(R (R Z4933 u87 87) u120 120),Z1117,Z1117⟩,⟨(R Z2056 u38 38),(R (R Z5499 u91 91) u120 120),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3014 57),(R Z6791 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4362 u91 91),(R (R Z7747 u30 30) u64 64),(R u65 Z430 65)⟩,⟨Z1329,(R Z5062 u87 87),Z1329,Z1329⟩,⟨Z2243,(R Z5772 u112 112),Z2243,Z2243⟩,⟨Z3384,(R Z7021 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z661,(R Z4715 u120 120),Z661,Z661⟩,⟨(R u32 Z1559 32),(R Z5199 u87 87),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2585,Z6070,Z2585,Z2585⟩,⟨Z3586,(R Z7248 u30 30),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7446 u16 16) u30 30),(R u65 Z32 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4855 u78 78) u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1857 68),(R Z5386 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4186,(R Z7633 u30 30),(R Z275 u78 78)⟩,⟨Z1150,(R Z4956 u91 91),Z1150,Z1150⟩,⟨Z2147,(R Z5547 u120 120),Z2147,Z2147⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z6880 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z490,Z4530,(R Z7784 u111 111),Z490⟩,⟨Z1358,(R Z5088 u91 91),Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z5809,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3430,(R Z7076 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R Z726 u16 16),(R Z4746 u78 78),(R Z726 u16 16),(R Z726 u16 16)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5225 u87 87),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2635,Z6190,Z2635,Z2635⟩,⟨Z3635,(R Z7295 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3974 u78 78),(R Z7462 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5424 u91 91) u112 112),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u57 Z2922 57),Z6646,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4238 u87 87) u120 120),(R Z7659 u64 64),(R Z330 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),Z4978,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2175,Z5579,Z2175,Z2175⟩,⟨(R Z3205 u125 125),(R Z6933 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4576 u120 120),(R Z7842 u64 64),(R Z544 u91 91)⟩,⟨(R Z1471 u30 30),Z5113,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,(R Z5859 u120 120),Z2407,Z2407⟩,⟨Z3495,(R Z7132 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R Z754 u111 111),(R Z4767 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1706 u101 101),(R Z5271 u87 87),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R Z2692 u60 60),(R Z6306 u16 16),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3715,(R (R Z7359 u30 30) u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4048 u78 78),(R Z7479 u16 16),(R u68 Z165 68)⟩,⟨(R Z1070 u87 87),Z4910,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2003,(R Z5471 u91 91),Z2003,Z2003⟩,⟨(R u57 Z2955 57),(R Z6738 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4298 u120 120),(R Z7691 u30 30),(R u68 Z373 68)⟩,⟨Z1288,(R Z5037 u112 112),Z1288,Z1288⟩,⟨Z2202,(R Z5733 u112 112),Z2202,Z2202⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6970 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4659 u112 112) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,(R Z5172 u112 112),Z1531,Z1531⟩,⟨(R (R Z2477 u16 16) u64 64),Z5994,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3543,(R Z7190 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z851 65),(R Z4789 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5302 u87 87),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6370,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,(R Z7411 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7432 u16 16),(R u65 Z20 65)⟩,⟨Z916,(R Z4817 u78 78),Z916,Z916⟩,⟨(R u4 Z1827 4),Z5364,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6470,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4130 u91 91),Z7576,(R u65 Z218 65)⟩,⟨Z1121,Z4938,Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R (R Z5505 u91 91) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3091 124),(R Z6819 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z447,Z4380,(R (R Z7753 u30 30) u64 64),Z447⟩,⟨Z1335,(R Z5067 u87 87),Z1335,Z1335⟩,⟨Z2255,(R Z5779 u120 120),Z2255,Z2255⟩,⟨Z3390,(R (R Z7035 u64 64) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4730,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u32 Z1563 32),(R Z5207 u87 87),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2601,Z6094,Z2601,Z2601⟩,⟨Z3594,(R Z7253 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R (R (R Z7450 u16 16) u30 30) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4861 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5401 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2878,Z6594,Z2878,Z2878⟩⟩,⟨⟨Z301,(R Z4198 u87 87),(R Z7643 u30 30),Z301⟩,⟨Z1155,(R Z4961 u91 91),Z1155,Z1155⟩,⟨Z2154,(R Z5555 u120 120),Z2154,Z2154⟩,⟨Z3158,Z6889,Z3158,Z3158⟩⟩,⟨⟨Z503,(R Z4539 u120 120),(R (R Z7795 u64 64) u111 111),Z503⟩,⟨Z1394,(R (R Z5095 u91 91) u112 112),Z1394,Z1394⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R Z5839 u112 112) u120 120),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨Z3452,(R Z7080 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z732,(R (R Z4751 u78 78) u87 87),Z732,Z732⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5230 u87 87),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2649,Z6206,Z2649,Z2649⟩,⟨Z3644,(R Z7302 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3982 u78 78) u87 87),(R Z7466 u16 16),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z4892 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5429 u91 91),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u121 Z2932 121),Z6666,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4252 u87 87),Z7667,(R u4 Z335 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5008 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2180,Z5586,Z2180,Z2180⟩,⟨(R Z3232 u64 64),(R Z6937 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4596 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1475,Z5142,Z1475,Z1475⟩,⟨Z2411,Z5868,Z2411,Z2411⟩,⟨Z3501,(R (R Z7136 u30 30) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4773 u78 78) u87 87),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1736,(R Z5276 u87 87),Z1736,Z1736⟩,⟨(R u124 Z2706 124),(R Z6318 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3725,(R Z7394 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4058,(R Z7484 u16 16),(R u68 Z169 68)⟩,⟨(R Z1100 u30 30),Z4915,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2022,(R Z5476 u91 91),Z2022,Z2022⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6764 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z384,(R Z4314 u91 91),(R (R Z7696 u30 30) u64 64),Z384⟩,⟨(R Z1310 u30 30),(R Z5043 u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2213,(R Z5739 u120 120),Z2213,Z2213⟩,⟨Z3341,(R Z6979 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5177 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6010,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R Z7196 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z879,(R Z4794 u78 78),Z879,Z879⟩,⟨Z1790,(R (R Z5308 u87 87) u120 120),Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R Z6398 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3764,(R Z7415 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7438 u16 16),(R u65 Z24 65)⟩,⟨Z938,(R (R Z4822 u78 78) u120 120),Z938,Z938⟩,⟨(R u4 Z1834 4),Z5372,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),(R Z6494 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z249,Z4149,(R Z7588 u30 30),Z249⟩,⟨Z1125,(R Z4945 u112 112),Z1125,Z1125⟩,⟨(R u121 Z2119 121),Z5537,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3095 124),(R Z6839 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z462,Z4404,(R (R Z7760 u30 30) u111 111),Z462⟩,⟨Z1339,Z5077,Z1339,Z1339⟩,⟨(R Z2268 u60 60),Z5788,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3417,(R Z7067 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z718,(R Z4735 u78 78),Z718,Z718⟩,⟨Z1567,(R (R Z5213 u87 87) u91 91),Z1567,Z1567⟩,⟨Z2607,Z6122,Z2607,Z2607⟩,⟨Z3614,(R Z7264 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R Z7454 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4869 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1962 102),(R Z5408 u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2883 u64 64),Z6610,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z306,(R Z4212 u87 87),(R Z7647 u30 30),Z306⟩,⟨(R u32 Z1187 32),Z4968,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2163,(R Z5567 u112 112),Z2163,Z2163⟩,⟨(R (R Z3182 u30 30) u64 64),Z6908,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z517,Z4552,(R Z7822 u64 64),Z517⟩,⟨(R u32 Z1400 32),(R Z5101 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2361,(R Z5845 u112 112),Z2361,Z2361⟩,⟨Z3460,(R Z7108 u30 30),Z3460,Z3460⟩⟩,⟨⟨Z737,(R Z4757 u78 78),Z737,Z737⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5258 u87 87),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),(R Z6234 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3663,(R Z7310 u30 30),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3996 u78 78),(R (R Z7471 u16 16) u111 111),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z4897 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1981,(R (R Z5457 u91 91) u112 112),Z1981,Z1981⟩,⟨(R u121 Z2943 121),(R Z6698 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4274,(R Z7675 u111 111),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5015,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,Z5716,Z2185,Z2185⟩,⟨Z3237,(R Z6941 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z566 4),(R Z4608 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,(R Z5150 u112 112),Z1485,Z1485⟩,⟨Z2421,Z5962,Z2421,Z2421⟩,⟨Z3527,(R Z7162 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4778 u78 78) u87 87),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1746,(R Z5283 u87 87),Z1746,Z1746⟩,⟨(R u53 Z2722 53),(R Z6334 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3730,(R Z7399 u16 16),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4084,(R (R Z7488 u16 16) u64 64),(R u68 Z173 68)⟩,⟨Z1105,(R Z4921 u87 87),Z1105,Z1105⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z5488 u91 91) u112 112),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u121 Z2979 121),(R Z6781 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u91 91),(R Z7732 u64 64),(R u1 Z398 1)⟩,⟨Z1316,Z5049,Z1316,Z1316⟩,⟨Z2224,(R Z5749 u120 120),Z2224,Z2224⟩,⟨Z3355,(R Z6995 u30 30),Z3355,Z3355⟩⟩,⟨⟨Z639,Z4692,Z639,Z639⟩,⟨(R Z1551 u78 78),(R Z5183 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6030,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R Z7200 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z888,(R (R Z4799 u78 78) u91 91),Z888,Z888⟩,⟨Z1802,(R Z5318 u91 91),Z1802,Z1802⟩,⟨Z2753,Z6414,Z2753,Z2753⟩,⟨Z3784,(R (R Z7420 u16 16) u111 111),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R Z7425 u16 16),(R u1 Z10 1)⟩,⟨Z901,(R (R Z4807 u78 78) u91 91),Z901,Z901⟩,⟨Z1814,(R Z5326 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z6450,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4108 u120 120),(R Z7526 u30 30),(R u1 Z186 1)⟩,⟨Z1114,(R Z4928 u87 87),Z1114,Z1114⟩,⟨Z2050,(R (R Z5495 u91 91) u120 120),Z2050,Z2050⟩,⟨(R u57 Z3011 57),(R Z6788 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4354 u91 91) u120 120),(R (R Z7740 u30 30) u64 64),(R u65 Z424 65)⟩,⟨Z1325,(R Z5057 u87 87),Z1325,Z1325⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5768 u112 112),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3375,(R Z7008 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u78 78),Z4708,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1556 32),(R Z5194 u87 87),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2581,Z6054,Z2581,Z2581⟩,⟨Z3579,Z7229,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z7443 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4852 u78 78) u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u68 Z1851 68),Z5381,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),(R Z6534 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4174 u120 120),(R Z7604 u64 64),(R u102 Z258 102)⟩,⟨Z1135,Z4951,Z1135,Z1135⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5544 u112 112),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z6853 u111 111),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z482,Z4420,(R (R Z7768 u30 30) u64 64),Z482⟩,⟨Z1347,Z5083,Z1347,Z1347⟩,⟨(R u124 Z2282 124),Z5802,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3425,(R Z7073 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z723,(R Z4742 u78 78),Z723,Z723⟩,⟨Z1572,(R (R Z5220 u87 87) u91 91),Z1572,Z1572⟩,⟨Z2613,Z6162,Z2613,Z2613⟩,⟨Z3620,(R Z7286 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R Z7459 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4875 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1967 102),(R Z5420 u91 91),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u57 Z2918 57),Z6630,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z322,(R (R Z4226 u87 87) u112 112),Z7655,Z322⟩,⟨(R u32 Z1200 32),Z4974,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2171,(R Z5573 u120 120),Z2171,Z2171⟩,⟨Z3199,Z6920,Z3199,Z3199⟩⟩,⟨⟨(R Z540 u91 91),(R Z4573 u120 120),(R Z7834 u111 111),(R Z540 u91 91)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z5853 u120 120),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,⟨Z3489,(R Z7128 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z748,(R Z4763 u78 78),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5266 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z6294 u16 16),Z2679,Z2679⟩,⟨Z3691,(R Z7353 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4032 u78 78),(R (R Z7476 u16 16) u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z4905,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R (R Z5466 u91 91) u112 112),Z1995,Z1995⟩,⟨(R u57 Z2952 57),Z6719,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R (R Z7686 u64 64) u111 111),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5022 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z5723,Z2194,Z2194⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z6958 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4656 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u125 125),Z5159,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2459,Z5982,Z2459,Z2459⟩,⟨Z3538,(R Z7178 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4784 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5296 u87 87) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6354,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3757,(R (R Z7408 u16 16) u111 111),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R Z7429 u16 16),(R u1 Z14 1)⟩,⟨Z913,(R (R Z4812 u78 78) u91 91),Z913,Z913⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨(R u117 Z2786 117),Z6458,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4120,Z7567,(R u65 Z207 65)⟩,⟨Z1118,(R Z4935 u87 87),Z1118,Z1118⟩,⟨(R u102 Z2060 102),(R Z5501 u91 91),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z3015 57),(R (R Z6792 u16 16) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u91 91),(R Z7749 u30 30),(R u65 Z431 65)⟩,⟨Z1330,(R Z5063 u87 87),Z1330,Z1330⟩,⟨Z2247,(R Z5773 u112 112),Z2247,Z2247⟩,⟨Z3385,(R Z7026 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z670,(R Z4716 u120 120),Z670,Z670⟩,⟨(R u32 Z1560 32),(R (R Z5201 u87 87) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2598,Z6074,Z2598,Z2598⟩,⟨Z3589,(R Z7250 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R (R Z7447 u16 16) u30 30),(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4857 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1859 68),Z5388,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),Z6570,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4190 u87 87),Z7634,Z281⟩,⟨Z1151,(R Z4957 u91 91),Z1151,Z1151⟩,⟨Z2149,Z5550,Z2149,Z2149⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4536,(R Z7790 u64 64),(R Z491 u78 78)⟩,⟨Z1363,(R Z5091 u91 91),Z1363,Z1363⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z5812 u120 120),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨Z3441,(R Z7077 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4747 u78 78) u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5226 u87 87),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2639,(R Z6194 u30 30),Z2639,Z2639⟩,⟨Z3637,(R (R Z7297 u16 16) u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3976 u78 78),(R Z7463 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5425 u91 91),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u57 Z2927 57),(R Z6650 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z4240 u87 87) u120 120),Z7661,(R Z332 u87 87)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5002,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2176,Z5580,Z2176,Z2176⟩,⟨(R Z3206 u125 125),(R Z6934 u16 16),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z545 u91 91),Z4582,(R (R Z7847 u64 64) u111 111),(R Z545 u91 91)⟩,⟨(R Z1472 u30 30),Z5138,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z5862,Z2408,Z2408⟩,⟨Z3496,(R Z7133 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4768 u78 78) u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1712,(R Z5272 u87 87),Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R (R Z6309 u16 16) u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3719,(R (R Z7361 u30 30) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4052,(R (R Z7480 u16 16) u111 111),(R u68 Z166 68)⟩,⟨Z1076,Z4911,Z1076,Z1076⟩,⟨Z2009,(R Z5472 u91 91),Z2009,Z2009⟩,⟨(R u57 Z2956 57),Z6740,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4306,(R Z7692 u30 30),(R u68 Z377 68)⟩,⟨Z1291,(R (R Z5038 u112 112) u120 120),Z1291,Z1291⟩,⟨Z2207,(R (R Z5734 u112 112) u120 120),Z2207,Z2207⟩,⟨Z3331,(R Z6972 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4660 u112 112) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R Z5173 u112 112),Z1533,Z1533⟩,⟨(R (R Z2478 u16 16) u64 64),Z5998,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3547,(R Z7191 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R Z4790 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5303 u87 87) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,(R Z7412 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R (R Z7433 u16 16) u64 64),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4819 u78 78) u112 112),Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z5366 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z6474,Z2806,Z2806⟩⟩,⟨⟨(R Z225 u101 101),Z4134,(R Z7577 u64 64),(R Z225 u101 101)⟩,⟨Z1122,Z4941,Z1122,Z1122⟩,⟨(R u121 Z2112 121),(R Z5508 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3092 124),(R Z6828 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z453,Z4388,(R Z7755 u30 30),Z453⟩,⟨Z1336,(R Z5068 u87 87),Z1336,Z1336⟩,⟨Z2264,Z5782,Z2264,Z2264⟩,⟨Z3412,(R Z7036 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨Z1564,(R (R Z5208 u87 87) u91 91),Z1564,Z1564⟩,⟨Z2602,(R Z6098 u64 64),Z2602,Z2602⟩,⟨Z3595,(R (R Z7254 u30 30) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R (R Z7451 u16 16) u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4864 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5402 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2880 u64 64),(R Z6598 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z302,(R Z4209 u87 87),(R Z7644 u30 30),Z302⟩,⟨Z1182,(R (R Z4962 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2157,Z5557,Z2157,Z2157⟩,⟨(R Z3179 u64 64),(R Z6900 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,(R Z4540 u120 120),(R Z7807 u64 64),Z512⟩,⟨(R u32 Z1395 32),(R Z5096 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R Z5841 u112 112),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨Z3455,(R (R Z7081 u16 16) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z733,(R Z4752 u78 78),Z733,Z733⟩,⟨(R u32 Z1611 32),(R (R Z5231 u87 87) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2658,Z6210,Z2658,Z2658⟩,⟨Z3645,(R Z7303 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3984 u78 78) u87 87),(R (R Z7467 u16 16) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z4893 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R Z5430 u91 91),Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z6670 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4254 u91 91),(R Z7670 u111 111),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5010,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2181,Z5708,Z2181,Z2181⟩,⟨(R Z3233 u64 64),(R Z6938 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4602,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,(R Z5144 u120 120),Z1476,Z1476⟩,⟨Z2418,(R Z5871 u120 120),Z2418,Z2418⟩,⟨Z3503,Z7141,Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4774 u78 78) u87 87),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1738 u38 38),(R (R Z5278 u87 87) u112 112),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u124 Z2707 124),(R Z6322 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3726,(R (R Z7396 u64 64) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4060,(R (R Z7485 u16 16) u64 64),(R u68 Z170 68)⟩,⟨(R Z1102 u30 30),(R Z4917 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z5477 u91 91) u120 120),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6778 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),(R Z7704 u64 64),Z387⟩,⟨(R Z1311 u30 30),Z5045,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2215,(R Z5743 u120 120),Z2215,Z2215⟩,⟨Z3351,(R Z6981 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z621 u45 45),(R Z4678 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1548 u96 96),(R Z5179 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6018 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3564,(R Z7197 u16 16),Z3564,Z3564⟩⟩,⟨⟨Z882,(R (R Z4795 u78 78) u120 120),Z882,Z882⟩,⟨Z1793,(R (R Z5309 u87 87) u120 120),Z1793,Z1793⟩,⟨(R u117 Z2745 117),Z6402,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R Z7416 u16 16),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R Z7439 u16 16),(R u65 Z25 65)⟩,⟨Z940,(R Z4824 u78 78),Z940,Z940⟩,⟨(R u4 Z1836 4),Z5373,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z6498,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z250 u38 38),Z4151,(R Z7591 u30 30),(R Z250 u38 38)⟩,⟨Z1126,Z4946,Z1126,Z1126⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5538 u120 120),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u124 Z3096 124),(R Z6842 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z464,(R Z4406 u120 120),(R (R Z7762 u30 30) u64 64),Z464⟩,⟨Z1340,Z5078,Z1340,Z1340⟩,⟨Z2270,(R Z5797 u112 112),Z2270,Z2270⟩,⟨Z3418,(R Z7069 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z719,(R (R Z4736 u78 78) u91 91),Z719,Z719⟩,⟨Z1568,(R (R (R Z5215 u87 87) u91 91) u112 112),Z1568,Z1568⟩,⟨Z2608,(R Z6129 u30 30),Z2608,Z2608⟩,⟨Z3615,(R Z7275 u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R Z7455 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4870 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1963 102),Z5411,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2884 u64 64),Z6614,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z307,(R Z4214 u87 87),(R Z7648 u30 30),Z307⟩,⟨(R u32 Z1190 32),Z4969,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2164,(R (R Z5568 u112 112) u120 120),Z2164,Z2164⟩,⟨(R Z3183 u30 30),Z6913,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z518,Z4556,(R Z7824 u111 111),Z518⟩,⟨(R Z1418 u60 60),Z5104,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2364,(R Z5846 u112 112),Z2364,Z2364⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩,⟨⟨Z739,(R Z4758 u78 78),Z739,Z739⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5259 u87 87),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2665 u123 123),Z6246,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3680,Z7332,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4008 u78 78),(R Z7472 u16 16),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R Z4899 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R Z5458 u91 91),Z1982,Z1982⟩,⟨(R u121 Z2944 121),(R Z6702 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4275,(R Z7677 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),Z5016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R Z5718 u112 112),Z2186,Z2186⟩,⟨Z3246,(R Z6942 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z574 68),Z4616,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5151,Z1487,Z1487⟩,⟨(R Z2423 u45 45),Z5966,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3530,Z7163,Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4779 u78 78) u87 87),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1749 102),(R Z5284 u87 87),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u53 Z2723 53),(R (R Z6338 u16 16) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3732,(R (R Z7401 u16 16) u30 30),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4088,Z7499,(R u68 Z174 68)⟩,⟨Z1107,(R (R Z4922 u87 87) u91 91),Z1107,Z1107⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u121 Z2980 121),(R Z6782 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4344 u91 91) u112 112),(R Z7735 u30 30),(R u65 Z415 65)⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨Z2230,(R Z5754 u112 112),Z2230,Z2230⟩,⟨Z3357,(R Z6997 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z640 109),(R Z4694 u120 120),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5186,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6034,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,(R (R Z7201 u16 16) u64 64),Z3572,Z3572⟩⟩,⟨⟨Z890,(R (R Z4802 u78 78) u91 91),Z890,Z890⟩,⟨Z1803,(R (R Z5320 u91 91) u112 112),Z1803,Z1803⟩,⟨(R u53 Z2754 53),Z6418,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3786,(R Z7421 u16 16),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41226 ok41226)
