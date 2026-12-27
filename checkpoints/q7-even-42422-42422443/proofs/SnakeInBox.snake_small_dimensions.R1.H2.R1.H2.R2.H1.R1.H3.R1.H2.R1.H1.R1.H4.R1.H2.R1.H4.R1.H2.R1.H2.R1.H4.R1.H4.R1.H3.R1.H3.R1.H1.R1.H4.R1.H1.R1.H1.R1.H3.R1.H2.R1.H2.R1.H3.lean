import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8925904940) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 1135030259721961524) (lf 12550758539) (lf 12550758539)) (node (lf 122609439695047) (lf 999913476552523798) (lf 122609439695047) (lf 122609439695047)) (lf 132506789224625)) (node (node (lf 11476787339) (lf 1035940071326973957) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 9150666047623862812768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 127554087092256) (lf 122610110881991) (lf 122610110881991)) (lf 208915598835820)) (node (node (lf 83572884127876) (lf 126450682724380) (lf 83572884127876) (lf 83572884127876)) (node (lf 16912982202) (lf 990906276626694156) (lf 16912982202) (lf 16912982202)) (node (lf 193520556769360) (lf 14899789894) (lf 193520556769360) (lf 193520556769360)) (lf 3244337)) (node (node (lf 1288063580033433614) (lf 1135020364117164076) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 7047094345) (lf 7010456383720266088468) (lf 7047094345) (lf 7047094345)) (lf 16175145129) (lf 3359091))) (node (node (node (lf 1335443) (lf 918829990421299246) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 9150512904345811009594) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 96767358402586) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 43433863553039) (lf 1080981567373705302) (lf 43433863553039) (lf 43433863553039)) (node (lf 855785096216887446) (lf 6124958620587021942796) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798001593970114710) (lf 107763951239216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636487230)) (node (node (lf 2214797333) (lf 1080976068271767580) (lf 2214797333) (lf 2214797333)) (node (lf 12685090993) (lf 7305586271203111387150) (lf 12685090993) (lf 12685090993)) (lf 1013431976714764448) (lf 3195205)) (node (node (lf 29140078370853) (lf 1135002771930906670) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 7010555462912068419604) (lf 13758980235) (lf 13758980235)) (lf 1958125) (lf 3391869))) (node (node (node (lf 581639) (lf 102263507337268) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 8855365009061525962828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 114359544709146) (lf 132506252353681) (lf 132506252353681)) (lf 2072821)) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 990874390789013516) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 107764756545596) (lf 136904298930377) (lf 136904298930377)) (lf 3162383)) (node (node (lf 1269787) (lf 1117015860944044060) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 87970459942926) (lf 14161584323) (lf 14161584323)) (lf 134156257886372) (lf 3375445)) (node (node (lf 8486285992611741450374) (lf 9150512897748741242926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849541) (lf 990900779605344276) (lf 121509793849541) (lf 121509793849541)) (lf 16175177933) (lf 9060057116))) (node (node (node (lf 1384593) (lf 963872583764852794) (lf 1384593) (lf 1384593)) (node (lf 132503030849681) (lf 8855473096552094679118) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287650886631492) (lf 103364830920736) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 13872496543863466164312)) (node (node (lf 7674638256168252850316) (lf 138546786959388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855787295844155546) (lf 90169349013516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060556353690) (lf 122060556189758) (lf 122060556353690) (lf 122060556353690)) (lf 3490079)) (node (node (lf 10478020867438799962132) (lf 123151745187884) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393151171) (lf 108861181181966) (lf 118211393151171) (lf 118211393151171)) (lf 66528037642343) (lf 3490145)) (node (node (lf 12416524453) (lf 1008908577555300404) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 990879889018322966) (lf 44535523139655) (lf 44535523139655)) (lf 16175194287) (lf 123154362794012)))) (node (node (node (node (lf 548883) (lf 112159112134700) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 1117024657037197364) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 14899396630) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1085498367919390896)) (node (node (lf 1155085) (lf 1135019265209892940) (lf 1155085) (lf 1155085)) (node (lf 12416606359) (lf 9298240003512342544486) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 104464611000356) (lf 119311441649815) (lf 119311441649815)) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 918836583665713180) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 122060555780108) (lf 516155) (lf 516155)) (node (lf 123710025212121) (lf 118761215164496) (lf 123710025212121) (lf 123710025212121)) (lf 3227961)) (node (node (lf 10625756950164750401552) (lf 1117010363385823276) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 84672327663636) (lf 14564270279) (lf 14564270279)) (lf 136905372803241) (lf 3506547))) (node (node (node (lf 1089541) (lf 963865986829303854) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 9150548933142830039098) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298454544) (lf 7305757414586021543962) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023603)) (node (node (lf 113809185431691) (lf 1035951066443415557) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974287171734) (lf 999877191997177868) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769431) (lf 118759067680816) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 5973155865) (lf 1008919572671741980) (lf 5973155865) (lf 5973155865)) (node (lf 855787295642878112) (lf 5903651735997144842254) (lf 855787295642878112) (lf 855787295642878112)) (lf 843875) (lf 3260743)) (node (node (lf 1368103) (lf 8264979110216524578862) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 101165002326036) (lf 1663171) (lf 1663171)) (lf 1958059) (lf 3506557))) (node (node (node (lf 1630343) (lf 123154228576308) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 9150548943038434689100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906966672) (lf 14899429402) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121147479)) (node (node (lf 5436088337) (lf 1135043453861691399) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455804051498) (lf 6936669403027247153164) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454570648) (lf 990910677894496316) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277077)) (node (node (lf 102264984453258) (lf 1135033558256893980) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 96766553096206) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798886) (lf 3490133)) (node (node (lf 3825541159) (lf 9298122879135705120814) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 14765162516) (lf 121510062301325) (lf 121510062301325)) (lf 1957999) (lf 8925904924))) (node (node (node (lf 1646761) (lf 1035930177802911802) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 8486511197877514797142) (lf 1466419) (lf 1466419)) (node (lf 1531287650886516756) (lf 104464342564896) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 136905775456473)) (node (node (lf 10403094675) (lf 927837185984806940) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504365) (lf 96766418878476) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 7969930296323065118788) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 2214813719) (lf 138546787024940) (lf 2214813719) (lf 2214813719)) (node (lf 8486430125394151096454) (lf 118756785979406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642281) (lf 3457383)) (node (node (lf 15637881001) (lf 963882476215304244) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758551622) (lf 101165136543766) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1080995317645164718) (lf 126452897726492)))) (node (node (node (node (lf 1335429) (lf 131950321729580) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 7896125300132025040954) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 7969714100451206758426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 958547)) (node (node (lf 81000833945388945089052676) (lf 1035941172919189582) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508055) (lf 9932922900) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 96768163708966) (lf 122609976533143) (lf 122609976533143)) (lf 139104597410012)) (node (node (lf 118207768879251) (lf 1035930175722176540) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564847) (lf 6124985643284297842702) (lf 1564847) (lf 1564847)) (node (lf 123710025179297) (lf 122060556402776) (lf 123710025179297) (lf 123710025179297)) (lf 3391803)) (node (node (lf 2617548835) (lf 1080990361923141676) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 990879888884105236) (lf 15638012101) (lf 15638012101)) (lf 893003) (lf 3408249))) (node (node (node (lf 565253) (lf 1080959575597105157) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 103364428267546) (lf 123709085573321) (lf 123709085573321)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 1080990361923141637) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 6051198665889813790732) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901705) (lf 103366441533496) (lf 8120901705) (lf 8120901705)) (lf 3227913)) (node (node (lf 14563877015) (lf 1135020364117164060) (lf 14563877015) (lf 14563877015)) (node (lf 104465954111648) (lf 7969687072256372719630) (lf 104465954111648) (lf 104465954111648)) (lf 16443580581) (lf 3457357)) (node (node (lf 10847144907794660253702) (lf 9297996778346138517550) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388872717) (lf 103364025614356) (lf 44535388872717) (lf 44535388872717)) (lf 8389533805) (lf 3408255))) (node (node (node (lf 1253511) (lf 136348368306228) (lf 1253511) (lf 1253511)) (node (lf 62125695672361) (lf 8855473095452583051340) (lf 62125695672361) (lf 62125695672361)) (node (lf 712787) (lf 7305658338692754096160) (lf 712787) (lf 712787)) (lf 16712130791)) (node (node (lf 11879456911) (lf 102258474057756) (lf 11879456911) (lf 11879456911)) (node (lf 11584834533905444192282) (lf 990876589812301836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967087315) (lf 127555966140476) (lf 14967087315) (lf 14967087315)) (lf 3293463)) (node (node (lf 15944730714125) (lf 95661001654316) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 103363622961166) (lf 918844288368394372) (lf 918844288368394372)) (lf 135805324288199) (lf 3424599)) (node (node (lf 7046766629) (lf 9298167915131978907694) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 7010456384819777716246) (lf 130306960629901) (lf 130306960629901)) (lf 7584210991) (lf 102263507337244))) (node (node (node (lf 1812045835) (lf 1080966172666970119) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 8855473100950141190230) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788998) (lf 990906277968871456) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136904835801273)) (node (node (lf 12013723795) (lf 1080959575597105180) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 999902480764993548) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 122060556238916) (lf 138553499295948) (lf 138553499295948)) (lf 3375405)) (node (node (lf 4228128791) (lf 1035930175722176556) (lf 4228128791) (lf 4228128791)) (node (lf 4899528773) (lf 127552879132686) (lf 4899528773) (lf 4899528773)) (lf 16712016103) (lf 3359083)) (node (node (lf 3154468899) (lf 1117005965339246644) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945547) (lf 7969849206241004863510) (lf 122609573945547) (lf 122609573945547)) (lf 13577312605488510992432) (lf 131950455947292)))) (node (node (node (node (lf 1597575) (lf 138547525812268) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9150503897146556252218) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 6936714446720102334490) (lf 62127843434573) (lf 62127843434573)) (lf 974899)) (node (node (lf 112159649513604) (lf 1135020364721520718) (lf 112159649513604) (lf 112159649513604)) (node (lf 12013854871) (lf 972881979761164350) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 104464745218086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139544861982818492)) (node (node (lf 1677910037) (lf 927853678659469340) (lf 1677910037) (lf 1677910037)) (node (lf 12819341473) (lf 81373390077966) (lf 12819341473) (lf 12819341473)) (node (lf 123709890896033) (lf 15571058792) (lf 123709890896033) (lf 123709890896033)) (lf 3522875)) (node (node (lf 12013838499) (lf 837765192095268910) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 999889287162134548) (lf 5302231115) (lf 5302231115)) (lf 909355) (lf 3506553))) (node (node (node (lf 1613957) (lf 1116988373152940039) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 9150666026733141884986) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 7969885237237047148570) (lf 132505178595473) (lf 132505178595473)) (lf 8389566517)) (node (node (lf 1140973581) (lf 1117019160485757030) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 7674512144379207122956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 990896384243122236) (lf 136904298930391) (lf 136904298930391)) (lf 3178765)) (node (node (lf 12416458905) (lf 1117010363385823260) (lf 12416458905) (lf 12416458905)) (node (lf 5033730115) (lf 7010483402019495477262) (lf 5033730115) (lf 5033730115)) (lf 134156258181316) (lf 3457359)) (node (node (lf 11745419427) (lf 8855355985369596788782) (lf 11745419427) (lf 11745419427)) (node (lf 12249124496039062568972) (lf 990896381558767636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389500973) (lf 3539327))) (node (node (node (lf 1253509) (lf 138547525812276) (lf 1253509) (lf 1253509)) (node (lf 11879702697) (lf 8855401038958056620110) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 101165807632416) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 14026940557) (lf 123151745122332) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 990879888347234316) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832722075) (lf 114361960628286) (lf 14832722075) (lf 14832722075)) (lf 3473693)) (node (node (lf 33537319477269) (lf 1080959575597105196) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 104463134605326) (lf 56630687948871) (lf 56630687948871)) (lf 1108016365787996326) (lf 3375457)) (node (node (lf 11342766245) (lf 9150666020136072118318) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 84672461881366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909359) (lf 113258623778844))) (node (node (node (lf 10403029131) (lf 1135009369605242938) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 9298276023513268551766) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419007622332438) (lf 118757993938976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 112155286732828) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 999903580276637708) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967038159) (lf 114362497499206) (lf 14967038159) (lf 14967038159)) (lf 3522861)) (node (node (lf 4228079631) (lf 963882476215304236) (lf 4228079631) (lf 4228079631)) (node (lf 5436416069) (lf 999881590580625428) (lf 5436416069) (lf 5436416069)) (lf 136904835915977) (lf 3375473)) (node (node (lf 11745452195) (lf 1117010363385823284) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 990900779739562006) (lf 114912858267791) (lf 114912858267791)) (lf 132507192074449) (lf 138546786828295))))) (node (node (node (node (node (lf 548869) (lf 9060122668) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 1080990361923141684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609439694991) (lf 114359276273686) (lf 122609439694991) (lf 122609439694991)) (lf 1085498367919587536)) (node (node (lf 13624270987) (lf 1080976069681348684) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 9298240000213807661152) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 96768029491236) (lf 135804653084887) (lf 135804653084887)) (lf 1711436585663037500)) (node (node (lf 83572884127876) (lf 131948911951900) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 114358605185036) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 127556637229126) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309873)) (node (node (lf 1318945) (lf 1008923970718318636) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 7674539170375017906196) (lf 7047159881) (lf 7047159881)) (lf 16712016073) (lf 3391859))) (node (node (node (lf 1597587) (lf 927837189676056622) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 8265105217603160948794) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 7969822186842263846938) (lf 62127843418129) (lf 62127843418129)) (lf 2007251)) (node (node (lf 5301985295) (lf 1117010364258517078) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974287270054) (lf 7010402336126691033100) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 108863462883376) (lf 1777753) (lf 1777753)) (lf 210014640652350)) (node (node (lf 3825410069) (lf 1117004865827602460) (lf 3825410069) (lf 3825410069)) (node (lf 12685090977) (lf 990874390923231246) (lf 12685090977) (lf 12685090977)) (lf 1013431976714698912) (lf 3293509)) (node (node (lf 10773096719422698307588) (lf 7527109347266800336942) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893198019) (lf 7969786154746709934100) (lf 13893198019) (lf 13893198019)) (lf 1941707) (lf 3416479))) (node (node (node (lf 1171591) (lf 112159112134708) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 8265105227498765598796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966728) (lf 118757591285786) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023543)) (node (node (lf 3288473613) (lf 1135039056419192944) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 999881590043754508) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 990900782289698876) (lf 136904298930329) (lf 136904298930329)) (lf 3244303)) (node (node (lf 3959660571) (lf 1135030259721961500) (lf 3959660571) (lf 3959660571)) (node (lf 13624729795) (lf 90169483231246) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3391829)) (node (node (lf 1384489) (lf 8265105211006091182126) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 114359142055956) (lf 121509793849485) (lf 121509793849485)) (lf 2072813) (lf 95666437472284))) (node (node (node (lf 1646737) (lf 963872583899070522) (lf 1646737) (lf 1646737)) (node (lf 16174686377) (lf 9150666037728258162766) (lf 16174686377) (lf 16174686377)) (node (lf 1531272257321074708) (lf 7969849211738563002400) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 13872496543863466164280)) (node (node (lf 1543675923) (lf 95661001654300) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 7010510422517748121612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060556288154) (lf 14765506622) (lf 122060556288154) (lf 122060556288154)) (lf 3244321)) (node (node (lf 10478020867438799962124) (lf 126450682724396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023044291) (lf 999913476015652878) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755017) (lf 3514795)) (node (node (lf 15637749925) (lf 1080966172666970164) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 999887088273063958) (lf 44535523106831) (lf 44535523106831)) (lf 16040911055) (lf 126450682527749)))) (node (node (node (node (lf 548899) (lf 117656804573228) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1135039055815114804) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 127553416003606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1085498367650955440)) (node (node (lf 24740957921293) (lf 963883579015348302) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819308711) (lf 9298276032309361573990) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415255) (lf 114360215797796) (lf 135804250415255) (lf 135804250415255)) (lf 1711436585663037500)) (node (node (lf 5838675991) (lf 927843783054671900) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 14765096972) (lf 516143) (lf 516143)) (node (lf 123710025212113) (lf 14765654096) (lf 123710025212113) (lf 123710025212113)) (lf 3277113)) (node (node (lf 15100813465) (lf 1080987063388209196) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 6789122476433113088020) (lf 15638012103) (lf 15638012103)) (lf 9150666052579047833768) (lf 3539315))) (node (node (node (lf 106501) (lf 1035923578652311557) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 8486511182484352008250) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 7969840201240773361690) (lf 123709085573325) (lf 123709085573325)) (lf 1728691)) (node (node (lf 113811198713999) (lf 1080987064931844192) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989973884518550) (lf 78074720927756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510288969) (lf 14765391920) (lf 6510288969) (lf 6510288969)) (lf 3383707)) (node (node (lf 10268893333) (lf 1035941170838618140) (lf 10268893333) (lf 10268893333)) (node (lf 104466222612656) (lf 6125012664882062114830) (lf 104466222612656) (lf 104466222612656)) (lf 16443613417) (lf 3342663)) (node (node (lf 10846892702916925472774) (lf 8486340039101441851438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663115) (lf 7969840197942238478356) (lf 1663115) (lf 1663115)) (lf 1663147) (lf 3539325))) (node (node (node (lf 598057) (lf 126452763508788) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 9298122895628379537484) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 127553684439066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974951)) (node (node (lf 5436219409) (lf 1135043454599921784) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455804051482) (lf 7010456379322219577356) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117012018962432152) (lf 118759872987196) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293461)) (node (node (lf 18143888236565) (lf 1117024657037197340) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953832472922519257092) (lf 101164599672846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 108203214782563297027211302) (lf 3539285)) (node (node (lf 7046766631) (lf 8486511175887282241582) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 14899380244) (lf 130306155323533) (lf 130306155323533)) (lf 7584211047) (lf 3489890311))) (node (node (node (lf 7379454317793767374980) (lf 1035930177937129530) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 8855446079352376918102) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 107762877497376) (lf 1761367) (lf 1761367)) (lf 136905641238745)) (node (node (lf 12013707411) (lf 963865983540641820) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 101164465455116) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 8560226106682844512324) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 2214813711) (lf 918836583665713196) (lf 2214813711) (lf 2214813711)) (node (lf 8486466154191170060422) (lf 122060555796494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282196222757367775272) (lf 3228009)) (node (node (lf 1400875) (lf 1008918473160097844) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 990895282181341206) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1974385) (lf 131948911755269)))) (node (node (node (node (lf 1138823) (lf 136348368306220) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 8265060181606887161914) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 990879889286758426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 958515)) (node (node (lf 81000834017446539126980612) (lf 1080977169192976462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577405079) (lf 972865487086747680) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068439) (lf 7969822193439333613606) (lf 135804653068439) (lf 135804653068439)) (lf 139104597409980)) (node (node (lf 14429659287) (lf 1080966172666970140) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 7010429358823966933006) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 14765719640) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 2885984291) (lf 1135033558256893996) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 999887088138846228) (lf 14564335817) (lf 14564335817)) (lf 892971) (lf 3424633))) (node (node (node (lf 1155205) (lf 1080959577006932014) (lf 1155205) (lf 1155205)) (node (lf 131403519221927) (lf 8855473085556978401338) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 7969849208440028119066) (lf 132505178595529) (lf 132505178595529)) (lf 991349)) (node (node (lf 927837190414786694) (lf 1080990363332509798) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1405154423310975000) (lf 6936642381429482881036) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8120901657) (lf 104465953177656) (lf 8120901657) (lf 8120901657)) (lf 3260681)) (node (node (lf 10805780629) (lf 1008923970718318620) (lf 10805780629) (lf 10805780629)) (node (lf 103366442483872) (lf 990876589946519566) (lf 103366442483872) (lf 103366442483872)) (lf 15637979301) (lf 3490125)) (node (node (lf 11342766243) (lf 7600977388355065577518) (lf 11342766243) (lf 11342766243)) (node (lf 12249124497688531386436) (lf 7305766418486741418004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194637) (lf 3441023))) (node (node (node (lf 1384583) (lf 136347495333895) (lf 1384583) (lf 1384583)) (node (lf 11215841098488869093392) (lf 9150666036628746534988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 680003) (lf 8560036935707285307424) (lf 680003) (lf 680003)) (lf 16712130775)) (node (node (lf 14026940559) (lf 112155286667292) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 84671790792716) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087307) (lf 999907981678657598) (lf 14967087307) (lf 14967087307)) (lf 3375389)) (node (node (lf 33537051025429) (lf 837765192095219756) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 7969849201842958352398) (lf 1630279) (lf 1630279)) (lf 128108608413863) (lf 3473751)) (node (node (lf 3825606697) (lf 8855473078959908634670) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 7969687076654419230742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 909415) (lf 102258473926663))) (node (node (node (lf 2885787659) (lf 1080966174210916410) (lf 2885787659) (lf 2885787659)) (node (lf 12550824099) (lf 9150621006130030886998) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 999913477223612448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1121531563521933528)) (node (node (lf 14161207443) (lf 1116988373152940060) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 103363488743436) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321431) (lf 14765555780) (lf 15101321431) (lf 15101321431)) (lf 3440941)) (node (node (lf 4228128783) (lf 1080966172666970156) (lf 4228128783) (lf 4228128783)) (node (lf 5436416071) (lf 5903633724897170210836) (lf 5436416071) (lf 5436416071)) (lf 136905372803303) (lf 3457387)) (node (node (lf 3959808043) (lf 1135020364117164084) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300559) (lf 990896381692985366) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510795824) (lf 136348502523932)))) (node (node (node (node (lf 1204363) (lf 95666437521454) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 8265069188806141919290) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523155985) (lf 7010510430214329516058) (lf 44535523155985) (lf 44535523155985)) (lf 811059)) (node (node (lf 112159850864772) (lf 1008923973335646294) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819161239) (lf 972891875365814352) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 101166881374256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 25636552814)) (node (node (lf 2214797335) (lf 963882476215304220) (lf 2214797335) (lf 2214797335)) (node (lf 12819308721) (lf 5682272792713718054926) (lf 12819308721) (lf 12819308721)) (node (lf 123709622460577) (lf 15571075176) (lf 123709622460577) (lf 123709622460577)) (lf 3309885)) (node (node (lf 801734203301724323) (lf 1008901980485484590) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13893214411) (lf 90169885884436) (lf 13893214411) (lf 13893214411)) (lf 811051) (lf 3187075))) (node (node (node (lf 122887) (lf 1116988374160179246) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 9298239979323086733370) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353741) (lf 999907979262738458) (lf 132506252353741) (lf 132506252353741)) (lf 958517)) (node (node (lf 2214731791) (lf 1135033558256893957) (lf 2214731791) (lf 2214731791)) (node (lf 1515689) (lf 990873291277369356) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 999903583497863228) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 14563942553) (lf 1135024762163740700) (lf 14563942553) (lf 14563942553)) (node (lf 5570617411) (lf 7969714093854136991758) (lf 5570617411) (lf 5570617411)) (lf 134156258181284) (lf 3490127)) (node (node (lf 127005338427555) (lf 9150503890549486485550) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531337228) (lf 999903580813508628) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7315497005) (lf 9060122629))) (node (node (node (lf 1384581) (lf 918836587491065914) (lf 1384581) (lf 1384581)) (node (lf 132503030849705) (lf 8486511193479468286030) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728707) (lf 7969840204539308245024) (lf 1728707) (lf 1728707)) (lf 2023639)) (node (node (lf 11879587985) (lf 126450682658844) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 999887087601975308) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005339) (lf 990910678028714046) (lf 14967005339) (lf 14967005339)) (lf 3490077)) (node (node (lf 33537319477261) (lf 102258474123308) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 107761669537806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071984270166769830) (lf 3408225)) (node (node (lf 11879653543) (lf 9298239972726016966702) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 6789122477532624715798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449731119) (lf 113258757996572))) (node (node (node (lf 11476770955) (lf 1135009369739460666) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 8855473106447699329120) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 122060555943968) (lf 122610110882003) (lf 122610110882003)) (lf 1121531562716496056)) (node (node (lf 29139004497941) (lf 113254932578332) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570745373) (lf 104463000387596) (lf 68723570745373) (lf 68723570745373)) (node (lf 123160269340878) (lf 999917877820325958) (lf 123160269340878) (lf 123160269340878)) (lf 3457327)) (node (node (lf 4228046863) (lf 1080976068271767596) (lf 4228046863) (lf 4228046863)) (node (lf 5973286981) (lf 82473304375316) (lf 5973286981) (lf 5973286981)) (lf 136904835915945) (lf 3457393)) (node (node (lf 12550791339) (lf 1035951066443415604) (lf 12550791339) (lf 12550791339)) (node (lf 131406606508239) (lf 999907978994302998) (lf 131406606508239) (lf 131406606508239)) (lf 132507191877809) (lf 138547525812252))))) (node (node (node (node (node (lf 286731) (lf 102263507337260) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1117019159478976564) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439662223) (lf 122060555862038) (lf 122609439662223) (lf 122609439662223)) (lf 1085498367919587504)) (node (node (lf 11476885643) (lf 1080976069815566412) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593222676) (lf 9298276029010826690656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 103365099356196) (lf 122610110881943) (lf 122610110881943)) (lf 208915598835772)) (node (node (lf 10000416900) (lf 136347495333916) (lf 10000416900) (lf 10000416900)) (node (lf 4228341807) (lf 990910674673270796) (lf 4228341807) (lf 4228341807)) (node (lf 193520556769312) (lf 999917878491414608) (lf 193520556769312) (lf 193520556769312)) (lf 3375413)) (node (node (lf 6509830173) (lf 1035945568885194796) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 7969687075554907602964) (lf 13490512069) (lf 13490512069)) (lf 16712016041) (lf 3424627))) (node (node (node (lf 1597603) (lf 927837189810274350) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 8486466146488078221370) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 101165404979226) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007219)) (node (node (lf 81605370723237347941498886) (lf 1117010364392734806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107989974287270038) (lf 7969633027961332547596) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288983) (lf 999913478297354288) (lf 6510288983) (lf 6510288983)) (lf 3162371)) (node (node (lf 3825475609) (lf 1135019264605519900) (lf 3825475609) (lf 3825475609)) (node (lf 12685025441) (lf 999881590177972238) (lf 12685025441) (lf 12685025441)) (lf 1013431976446263456) (lf 3162439)) (node (node (lf 11342749859) (lf 7600896323561772761134) (lf 11342749859) (lf 11342749859)) (node (lf 1695947) (lf 999895884231999508) (lf 1695947) (lf 1695947)) (lf 1941675) (lf 3441021))) (node (node (node (lf 1237127) (lf 117656670355508) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 8486466156383682871372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8265082710607389065360) (lf 122060555894810) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 991351)) (node (node (lf 5435957261) (lf 1135043453861691397) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 82472767504396) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 108864268189756) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195157)) (node (node (lf 12550627475) (lf 1080990361923141660) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 7305658328797149446158) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 3424597)) (node (node (lf 2751782949) (lf 8855401021365870575662) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 118757188632596) (lf 121510062301381) (lf 121510062301381)) (lf 1941709) (lf 95666571690012))) (node (node (node (lf 1384601) (lf 1008908580038639674) (lf 1384601) (lf 1384601)) (node (lf 16174686353) (lf 9298239990318203011150) (lf 16174686353) (lf 16174686353)) (node (lf 1531287650886631444) (lf 990896382364074016) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 13872496543863466033208)) (node (node (lf 1812111379) (lf 837765192095219740) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 7010555458514021908492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120960373571738) (lf 14899724350) (lf 120960373571738) (lf 120960373571738)) (lf 3227941)) (node (node (lf 10478020865789331144716) (lf 131948911951916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023109831) (lf 114358739402766) (lf 127008023109831) (lf 127008023109831)) (lf 66527500754985) (lf 3359079)) (node (node (lf 12416589993) (lf 1116994970222805044) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 87970996813846) (lf 43435743043599) (lf 43435743043599)) (lf 16040911023) (lf 126452763508764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682658821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 1135043453861691444) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 6936696432321592819738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1085497268139327664)) (node (node (lf 42334217805837) (lf 1008919575289135182) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819308695) (lf 9298276037806919712880) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631447) (lf 14765293604) (lf 122609976631447) (lf 122609976631447)) (lf 139104664395965)) (node (node (lf 5838659603) (lf 963872580610506780) (lf 5838659603) (lf 5838659603)) (node (lf 1564859) (lf 14899314700) (lf 1564859) (lf 1564859)) (node (lf 123710025212065) (lf 14899871824) (lf 123710025212065) (lf 123710025212065)) (lf 3309881)) (node (node (lf 15100813457) (lf 1117015860944044076) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 6936696429023057936404) (lf 14027399365) (lf 14027399365)) (lf 909421) (lf 3252619))) (node (node (node (lf 172037) (lf 1035923580733145134) (lf 172037) (lf 172037)) (node (lf 97318524510375) (lf 8855446063959214129210) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595533) (lf 990895282449776666) (lf 132505178595533) (lf 132505178595533)) (lf 135256306499762)) (node (node (lf 783705509597364358) (lf 1135030260326170720) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 5682263784414951669772) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 14899609648) (lf 8120967257) (lf 8120967257)) (lf 3178761)) (node (node (lf 10805780631) (lf 1080977167783411740) (lf 10805780631) (lf 10805780631)) (node (lf 104466222612640) (lf 6936669404126758780942) (lf 104466222612640) (lf 104466222612640)) (lf 15906709669) (lf 3375437)) (node (node (lf 88859811084653856798556166) (lf 8855274920576303972398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 990895282047123476) (lf 1679437) (lf 1679437)) (lf 130857723052202) (lf 3359103))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729588) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 8486511192379956658252) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 90170691190816) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974935)) (node (node (lf 9731956877) (lf 95660598984732) (lf 9731956877) (lf 9731956877)) (node (lf 11584834534455803985946) (lf 7674539165976971395084) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9150593986187843141784) (lf 14765490236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162391)) (node (node (lf 18143888236557) (lf 1135039055815114780) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 990895281644470286) (lf 13758931139) (lf 13758931139)) (lf 131407277777095) (lf 3359063)) (node (node (lf 3288670245) (lf 8855446057362144362542) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629957) (lf 127553281785876) (lf 130306960629957) (lf 130306960629957)) (lf 925807) (lf 9060122652))) (node (node (node (lf 1138699) (lf 1080966172666970117) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 9150593984532266614870) (lf 1532083) (lf 1532083)) (node (lf 48934106587207) (lf 990900780410650656) (lf 48934106587207) (lf 48934106587207)) (lf 136905641238713)) (node (node (lf 14161191059) (lf 1008901980485435420) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 7969840193544191967244) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 8560262135479863541828) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 4228128795) (lf 963872580610506796) (lf 4228128795) (lf 4228128795)) (node (lf 8486466157489772093574) (lf 14765113358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13282196226605859799080) (lf 3309929)) (node (node (lf 3154485291) (lf 1117004865827602484) (lf 3154485291) (lf 3154485291)) (node (lf 12322920480632667160590) (lf 999902481436082198) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 62129454063665) (lf 131950321729564)))) (node (node (node (node (lf 1204359) (lf 136348502523948) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 8486421110491804434490) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 999887088541499418) (lf 1712209) (lf 1712209)) (lf 974947)) (node (node (lf 79174300680324) (lf 1117005966212005966) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819259559) (lf 972880880249536572) (lf 12819259559) (lf 12819259559)) (node (lf 135804116066455) (lf 101166210285606) (lf 135804116066455) (lf 135804116066455)) (lf 139104597278908)) (node (node (lf 14429642899) (lf 1116994970222805020) (lf 14429642899) (lf 14429642899)) (node (lf 12819341497) (lf 7969660050658608447502) (lf 12819341497) (lf 12819341497)) (node (lf 123709890961617) (lf 14899937368) (lf 123709890961617) (lf 123709890961617)) (lf 3473723)) (node (node (lf 11208532131) (lf 1117024657037197356) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 87970862596116) (lf 15638077641) (lf 15638077641)) (lf 909411) (lf 3449251))) (node (node (node (lf 1220741) (lf 1080959575597105159) (lf 1220741) (lf 1220741)) (node (lf 105015240155279) (lf 9150620990736868098106) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353743) (lf 999903581216161818) (lf 132506252353743) (lf 132506252353743)) (lf 8121131061)) (node (node (lf 927837190347636870) (lf 1117019159478976517) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11511308765289616048152) (lf 7010429357724455305228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 14765457464) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293449)) (node (node (lf 12416393365) (lf 1035945568885194780) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 999883789201260558) (lf 1597507) (lf 1597507)) (lf 16443613349) (lf 3359055)) (node (node (lf 11745435815) (lf 7896125293534955274286) (lf 11745435815) (lf 11745435815)) (node (lf 12248998395249496195084) (lf 7674701299961603538964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7584194605) (lf 3473791))) (node (node (node (lf 1646727) (lf 136348502523956) (lf 1646727) (lf 1646727)) (node (lf 11216124826914795094032) (lf 9298239989218691383372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761491) (lf 96767761055776) (lf 1761491) (lf 1761491)) (lf 2040055)) (node (node (lf 10805715085) (lf 113254932512796) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 6936696424625011425292) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967087259) (lf 108864402407486) (lf 14967087259) (lf 14967087259)) (lf 3391773)) (node (node (lf 33537051025421) (lf 963865983540641836) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 990896381156114446) (lf 47834058006599) (lf 47834058006599)) (lf 135805189808295) (lf 3277145)) (node (node (lf 7046832169) (lf 9150620984139798331438) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 990876590483390486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927759) (lf 102263641554972))) (node (node (node (lf 5033271307) (lf 1116994971095728186) (lf 5033271307) (lf 5033271307)) (node (lf 12550824083) (lf 9150666042126304673878) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 114359947362336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1121531563521933496)) (node (node (lf 12013756563) (lf 1135002771930857500) (lf 12013756563) (lf 12013756563)) (node (lf 33538661785629) (lf 7969849200743446724620) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321423) (lf 14899773508) (lf 15101321423) (lf 15101321423)) (lf 3457325)) (node (node (lf 1812127759) (lf 1116994970222805036) (lf 1812127759) (lf 1812127759)) (node (lf 5973286983) (lf 6789077440436839301140) (lf 5973286983) (lf 5973286983)) (lf 132506789404873) (lf 3506539)) (node (node (lf 3154468875) (lf 1008923970718318644) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945543) (lf 999903580947726358) (lf 122609573945543) (lf 122609573945543)) (lf 13577312605488242360368) (lf 138546786828293)))) (node (node (node (node (lf 1335435) (lf 837765197128482862) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 8486430117691059191866) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412361) (lf 7010555466210603302938) (lf 53331750412361) (lf 53331750412361)) (lf 679987)) (node (node (lf 1171471) (lf 1035945568885194757) (lf 1171471) (lf 1171471)) (node (lf 16577454231) (lf 120960238510160) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 103365904662576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014640652350)) (node (node (lf 3825410071) (lf 1008918473160097820) (lf 3825410071) (lf 3825410071)) (node (lf 12819308705) (lf 5903633721598635327502) (lf 12819308705) (lf 12819308705)) (lf 1013431976714764496) (lf 3350935)) (node (node (lf 1351717) (lf 1080959575597154350) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 7010510426915794632724) (lf 13758980291) (lf 13758980291)) (lf 614443) (lf 3219847))) (node (node (node (lf 188423) (lf 1135002772535476270) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 9298276008120105762874) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579089) (lf 7969930273233320935450) (lf 132505178579089) (lf 132505178579089)) (lf 16980582645)) (node (node (lf 3288473615) (lf 1135033558995271782) (lf 3288473615) (lf 3288473615)) (node (lf 1515673) (lf 999880490532110348) (lf 1515673) (lf 1515673)) (node (lf 136903762043081) (lf 104466221613116) (lf 136903762043081) (lf 136903762043081)) (lf 3244301)) (node (node (lf 14564139161) (lf 1035951066443415580) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 990879888481452046) (lf 13356277955) (lf 13356277955)) (lf 129757942939812) (lf 3244369)) (node (node (lf 15503515811) (lf 8265069182209072152622) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301387) (lf 104463537258516) (lf 121510062301387) (lf 121510062301387)) (lf 1974509) (lf 138547525812229))) (node (node (node (lf 1646725) (lf 918836587625283642) (lf 1646725) (lf 1646725)) (node (lf 11879702673) (lf 9150593980134220103758) (lf 11879702673) (lf 11879702673)) (node (lf 1728659) (lf 990895282852429856) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 14027071633) (lf 131948911886364) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844221098) (lf 87970325725196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14966939803) (lf 999917877283455038) (lf 14966939803) (lf 14966939803)) (lf 3522845)) (node (node (lf 33537050976269) (lf 112155286732844) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 990900779202691086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108016365720617126) (lf 3440993)) (node (node (lf 15637749927) (lf 9298276001523035996206) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 7010483406417541988374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194343) (lf 117656804573212))) (node (node (node (lf 13624254603) (lf 927853682484691020) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9150621011627589025888) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 14765260832) (lf 119311441748167) (lf 119311441748167)) (lf 1121530463204868280)) (node (node (lf 3557007381) (lf 117653515960348) (lf 3557007381) (lf 3557007381)) (node (lf 11658617006051033448476) (lf 999906878811570188) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843297) (lf 118760544075846) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 1288063580436119574) (lf 1008919572671741996) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7047028805) (lf 5903651739295679725588) (lf 7047028805) (lf 7047028805)) (lf 16712081641) (lf 3482023)) (node (node (lf 11745452171) (lf 1080987063388209204) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945487) (lf 108861718052886) (lf 122609573945487) (lf 122609573945487)) (lf 132507057856721) (lf 95666437472300))))) (node (node (node (node (node (lf 548875) (lf 102263641554988) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1135033558256894004) (lf 24741897609229) (lf 24741897609229)) (node (lf 131406606491791) (lf 14765178902) (lf 131406606491791) (lf 131406606491791)) (lf 8892402629997261095088)) (node (node (lf 13624369291) (lf 1117004866700378188) (lf 13624369291) (lf 13624369291)) (node (lf 12819308723) (lf 9150666050922397696102) (lf 12819308723) (lf 12819308723)) (node (lf 135804250415303) (lf 999903581887250468) (lf 135804250415303) (lf 135804250415303)) (lf 208915598770236)) (node (node (lf 10201768068) (lf 138546787024924) (lf 10201768068) (lf 10201768068)) (node (lf 4228341807) (lf 118756651761676) (lf 4228341807) (lf 4228341807)) (node (lf 193520556703776) (lf 8560262142076933308496) (lf 193520556703776) (lf 193520556703776)) (lf 3424565)) (node (node (lf 6509830169) (lf 1080981565829988396) (lf 6509830169) (lf 6509830169)) (node (lf 14027399367) (lf 990876590349172756) (lf 14027399367) (lf 14027399367)) (lf 136905372803273) (lf 3473779))) (node (node (node (lf 7158066364012550996100) (lf 963865986695086126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 8855401027962940342330) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 7010609509406131847194) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023635)) (node (node (lf 96216999387275) (lf 1135024762768031830) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107986675349635222) (lf 990869992742436876) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120901719) (lf 114361021104176) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 5972959257) (lf 963883575726948380) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 82472901722126) (lf 12416589985) (lf 12416589985)) (lf 1013430876934635680) (lf 3227975)) (node (node (lf 92370051022980) (lf 7896044228741662457902) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893197963) (lf 96766955749396) (lf 13893197963) (lf 13893197963)) (lf 1958091) (lf 3473789))) (node (node (node (lf 1368199) (lf 123151745187845) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 8855401037858544992332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 14765211674) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8121147495)) (node (node (lf 3288604689) (lf 1135043454465704056) (lf 3288604689) (lf 3288604689)) (node (lf 34638710399003) (lf 5903651734897633214476) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 114361826410556) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227925)) (node (node (lf 12550627467) (lf 1117019159478976540) (lf 12550627467) (lf 12550627467)) (node (lf 945866985711370435) (lf 91268994875406) (lf 945866985711370435) (lf 945866985711370435)) (lf 108203214782563847118798918) (lf 3473749)) (node (node (lf 3288670247) (lf 9150548926545760272430) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 122060555845652) (lf 130306960662733) (lf 130306960662733)) (lf 16980484301) (lf 3489890309))) (node (node (node (lf 1646745) (lf 1008908580172857402) (lf 1646745) (lf 1646745)) (node (lf 1080961229026295952) (lf 9298276019115222040654) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063285182484) (lf 999903581618815008) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 113643491687329514818043960)) (node (node (lf 10134659219) (lf 918829986595848220) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 7969786150348663422988) (lf 1548349) (lf 1548349)) (node (lf 122059885199514) (lf 108864805060676) (lf 122059885199514) (lf 122059885199514)) (lf 3326245)) (node (node (lf 10478020867438799912972) (lf 136347495333932) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7896134315035445444742) (lf 999917874062229518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66528037642313) (lf 3424615)) (node (node (lf 15637815465) (lf 1135009369000722484) (lf 15637815465) (lf 15637815465)) (node (lf 61028197523471) (lf 96767089967126) (lf 61028197523471) (lf 61028197523471)) (lf 16040714415) (lf 126450682527751)))) (node (node (node (node (lf 1138821) (lf 126452763508780) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 7600977394952135344186) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 7010483408616565243930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974965)) (node (node (lf 80999653353768227677749252) (lf 1035941170838618117) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577454265) (lf 972858890016981012) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 14899511332) (lf 118211661586583) (lf 118211661586583)) (lf 139104127525053)) (node (node (lf 10256777027746147745798) (lf 1008908577555300380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 127552744914956) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 127557308317776) (lf 123710025179345) (lf 123710025179345)) (lf 3359035)) (node (node (lf 123156108083344) (lf 1135030259721961516) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 7010483405318030360596) (lf 14564270277) (lf 14564270277)) (lf 893027) (lf 3375481))) (node (node (node (lf 303109) (lf 1035923580867362862) (lf 303109) (lf 303109)) (node (lf 97318524510351) (lf 9150593969139103825978) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 999902481704517658) (lf 114912858316945) (lf 114912858316945)) (lf 2007157)) (node (node (lf 927820697673220230) (lf 1135030260460388448) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279119913) (lf 5903624713299868942348) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288921) (lf 127555160834096) (lf 6510288921) (lf 6510288921)) (lf 3211529)) (node (node (lf 12416393367) (lf 1117005965339246620) (lf 12416393367) (lf 12416393367)) (node (lf 104466222547104) (lf 7010456380421731205134) (lf 104466222547104) (lf 104466222547104)) (lf 16443580613) (lf 3440973)) (node (node (lf 10847144904496058220550) (lf 9150422825756193669166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 999902481301864468) (lf 42336231399437) (lf 42336231399437)) (lf 1941613) (lf 3383707))) (node (node (node (lf 1187975) (lf 136347495333893) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 8855446073854818779212) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 6789149504627947126816) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 10805715087) (lf 3490021404) (lf 10805715087) (lf 10805715087)) (node (lf 11584825526706189451290) (lf 7969687071156861091852) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454455960) (lf 14899707964) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3277079)) (node (node (lf 33537319477275) (lf 1135043453861691420) (lf 33537319477275) (lf 33537319477275)) (node (lf 13758963909) (lf 999902480899211278) (lf 13758963909) (lf 13758963909)) (lf 131407277777063) (lf 3408215)) (node (node (lf 3825541157) (lf 9150593962542034059310) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 5903651740395191353366) (lf 121509793800333) (lf 121509793800333)) (lf 7584211023) (lf 102258473926661))) (node (node (node (lf 1006739467) (lf 1080966174076698682) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 9298167937122211463254) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 999907979665391648) (lf 48934106488855) (lf 48934106488855)) (lf 136905641107641)) (node (node (lf 10403111059) (lf 1035923578652311580) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 990895281510252556) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 118760409858116) (lf 139103322218701) (lf 139103322218701)) (lf 3162411)) (node (node (lf 2214780943) (lf 1008908577555300396) (lf 2214780943) (lf 2214780943)) (node (lf 1646665) (lf 14899331086) (lf 1646665) (lf 1646665)) (lf 16175145191) (lf 3342697)) (node (node (lf 3959791659) (lf 1080977167783411764) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300615) (lf 103364159832086) (lf 114912858300615) (lf 114912858300615)) (lf 13577312605488510992464) (lf 131948911755271)))) (node (node (node (node (lf 1335431) (lf 138547391594540) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 8855355991966666555450) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 87971265249306) (lf 53331750412365) (lf 53331750412365)) (lf 974931)) (node (node (lf 918813498284261508) (lf 1117005966346223694) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819259543) (lf 12617277500) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061571270) (lf 103365233573926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104060407996)) (node (node (lf 963853893275631750) (lf 1135009369000722460) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819341489) (lf 999880490666328078) (lf 12819341489) (lf 12819341489)) (node (lf 123709890961569) (lf 1818844) (lf 123709890961569) (lf 123709890961569)) (lf 3506491)) (node (node (lf 11476967587) (lf 1135039055815114796) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 6936714443421567451156) (lf 15638143177) (lf 15638143177)) (lf 909387) (lf 3473785))) (node (node (node (lf 1351813) (lf 1116988374025961518) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 9298194943326812946490) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573265) (lf 104463939911706) (lf 123709085573265) (lf 123709085573265)) (lf 1024117)) (node (node (lf 1187857) (lf 1117019160351539302) (lf 1187857) (lf 1187857)) (node (lf 1405189058262794264) (lf 7231790286609372577804) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 14899675192) (lf 123709622509769) (lf 123709622509769)) (lf 3326217)) (node (node (lf 14563877013) (lf 1080981565829988380) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 84671925010446) (lf 4765294659) (lf 4765294659)) (lf 16443285669) (lf 3440975)) (node (node (lf 15503532199) (lf 8265060175009817395246) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531386380) (lf 7969849205141493235732) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389501005) (lf 3506559))) (node (node (node (lf 1187973) (lf 138547391594548) (lf 1187973) (lf 1187973)) (node (lf 11216124826914660876304) (lf 9298276018015710412876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 8560118000500578123808) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 11879456909) (lf 117653515894812) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 7010483400919983849484) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832787611) (lf 999913479236878398) (lf 14832787611) (lf 14832787611)) (lf 3440925)) (node (node (lf 18143888187405) (lf 1008901980485435436) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834057990211) (lf 999903580410855438) (lf 47834057990211) (lf 47834057990211)) (lf 1108016365787996358) (lf 3318163)) (node (node (lf 7046897705) (lf 9298194936729743179822) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 999883789738131478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909391) (lf 112159112134684))) (node (node (node (lf 9597722763) (lf 1116994971229945914) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 9298239994716249522262) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 999917875270189088) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1121531563521802424)) (node (node (lf 14161240211) (lf 102258474123292) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810925) (lf 990896381021896716) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162959) (lf 127556503011396) (lf 123710025162959) (lf 123710025162959)) (lf 3506477)) (node (node (lf 4228079639) (lf 1135009369000722476) (lf 4228079639) (lf 4228079639)) (node (lf 7047028807) (lf 7674521155976508391444) (lf 7047028807) (lf 7047028807)) (lf 132506789404841) (lf 3285391)) (node (node (lf 90067113590792198824411146) (lf 1080981565829988404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967751) (lf 104463671476246) (lf 131405666967751) (lf 131405666967751)) (lf 13577312604388730732592) (lf 138547391594524)))) (node (node (node (node (lf 1597579) (lf 837765197262700590) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 8855364999165921312826) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 7969786158045244817434) (lf 62128917192783) (lf 62128917192783)) (lf 13651122103079349665842)) (node (node (lf 5301739535) (lf 1080981567239487574) (lf 5301739535) (lf 5301739535)) (node (lf 16577257623) (lf 14496325720) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 104465416306736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552766)) (node (node (lf 5972893719) (lf 1035940071326973980) (lf 5972893719) (lf 5972893719)) (node (lf 12819243169) (lf 7010438366023221690382) (lf 12819243169) (lf 12819243169)) (lf 8302034753247350751392) (lf 3547567)) (node (node (lf 29140078338083) (lf 1116988373152989230) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679563) (lf 6936768486617095995412) (lf 1679563) (lf 1679563)) (lf 13355938164704931299370) (lf 3375485))) (node (node (node (lf 319495) (lf 1135002772669693998) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 8265069198701746569292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 999913476820959258) (lf 132506252353737) (lf 132506252353737)) (lf 2040053)) (node (node (lf 5435957263) (lf 1117024657909678192) (lf 5435957263) (lf 5435957263)) (node (lf 2039993) (lf 81373255860236) (lf 2039993) (lf 2039993)) (node (lf 136903762043033) (lf 990899682778054716) (lf 136903762043033) (lf 136903762043033)) (lf 3260685)) (node (node (lf 7969822190145161576596) (lf 1080987063388209180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 999887087736193038) (lf 13624713411) (lf 13624713411)) (lf 134155989450916) (lf 3342673)) (node (node (lf 15503581351) (lf 8855364992568851546158) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 107762072190996) (lf 114912724082829) (lf 114912724082829)) (lf 16980517101) (lf 8925839388))) (node (node (node (lf 1253521) (lf 927843786880041018) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 9298167932724164952142) (lf 16174686383) (lf 16174686383)) (node (lf 5973254165) (lf 999902482107170848) (lf 5973254165) (lf 5973254165)) (lf 66527500640313)) (node (node (lf 14027202705) (lf 136347495268380) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 6936714439023520940044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060556353738) (lf 118760007204926) (lf 122060556353738) (lf 122060556353738)) (lf 3408159)) (node (node (lf 10477894764999764770828) (lf 113254932578348) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118211393167559) (lf 999907978457432078) (lf 118211393167559) (lf 118211393167559)) (lf 1908841) (lf 3473761)) (node (node (lf 11879653541) (lf 918836583665713204) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 7969714098252183502870) (lf 1695823) (lf 1695823)) (lf 16175194319) (lf 123154228576284))) (node (node (node (lf 10403045515) (lf 963882479503720524) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 9298194964217533874272) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 14899478560) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 83417800140907063963435012) (lf 123151745187868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16980091067) (lf 990900779068473356) (lf 16980091067) (lf 16980091067)) (node (lf 53332287299617) (lf 14765572166) (lf 53332287299617) (lf 53332287299617)) (lf 3211569)) (node (node (lf 1288063580436119566) (lf 1080977167783411756) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5973352521) (lf 6936669407425293664276) (lf 5973352521) (lf 5973352521)) (lf 16175145161) (lf 3506545)) (node (node (lf 12550758563) (lf 1117015860944044084) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 990906277297782806) (lf 131405666967695) (lf 131405666967695)) (lf 132507057660081) (lf 95666571690028))))))
set_option maxRecDepth 524288 in
private def p25882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215642888551a4613ac27689ff120a27b40c289f093f310542af860293e30c2c2ec82b90d421eb435587590a0e141420b84a513e213e44fc4d239a420b8c691827304ea37aa6b4c6950d2e18946b446b38d660132690c5ab03fe080469047098dc61e34384470d8eae1c32709c321054537f62e6869a8ee71784304459f8ee6167a344c3a51bf90ae668b885105721a244b38147120a13a44f68099011a2c32708c4eb0d2a382631184de8d130ae47048a0d1c2208041d58d7109c6139c17384e90c5611544f682e513f218dc2db83030d1138467048a0d1c260e7c4f685b710a221546f38e1105c60b9c70a86ab0f3e1a1a70ace13074a27c442888551bce384417283030f5a213a709c85110aa379c70882e305ce0b941818e09141a0ae427184e709d211544f689f90c6e16dc344c6890f3e1aac3d6864d0d3d38462d581ff1a3d379e315827304ea379c2734e0f88b6009a706c4e10c560b92705c6a70f41382615c885109d6138c1d5839f13da24144b38099011a2c22703c4190be538160fd830f05c137960fd85ac9b5337942d642b9857236a46e342b985fe0ae26b8c147075635c4100814705c5380e0318067031d36ce1b28d1c909f175c35042b99b6628344ff8853109e371c6d48c7f1bfe0c9419187a1195a32dc353875b0571371e1868ce49b6736cc4ff4da9860636a23b0c0a316ad1aa635487609b5335246e342b983a6141c28280cb06fe04a40268da90571380631b86809bff0b9c6f84dd3894a11ca264c5b91ba5131626280670991127e32d84a08933127c31384989bfb177c2d64dfb874e0e8c0134df98d02370c6fbc64b0ba61a722a5c5290a9537d62f183651be7195c2ae4df18c6e1a12345c6370d1537be0c582bd06591dc635587710b3d37b60468af89bd70eac6f34de9810e05146f3c3a9004d349e1368d269bcb0e841ce80269bc737043d94de1861a377e13682e49bbb193434d47318efa1cc26edc4ef0b8e1a5a6eccd290ef1375e2e6869c9bab0c3c4cf4dd38d0e37463cf8dcf8d561eb434d4dcd8c82170c29d4dcb98d22ef40ab8afa9b9307ec1224dc78616267a6e2c5b912cd370e6d787ac9b831e543b34dbf86b2152a3a9c7690efa1d4a6d5c6a31b5608926dec5a91a4d086e2c9859d0be6086c1f54dbb88a211c26dcc5b10d0136de18586a29b6b1eb4355879f0d0136ce0c289048e5b1eb43d7872c9b631ecc34d4daf8f5e1e7a37dc77d0df536b60f9830704561a8c6d5c6fb0efa1ed215bc2b7009a36a638586b38eee1aca6d3c2710c5a03cc1524da5867a0da26d1c45509c1368607680eb0c59367e32d8116820f00d40834d1d8cb234726cec47b090618b20cac195034d0d0e024834307360d9a200c40106860d9a080c0e90201366e0a482db1b3313742d64d9781d204d40804d95873e16b26c9c38707ea112a6c8c049071601aa6c7cc810bda31d26c6c31b18a91c961698148812b00cc04a47118f361c920c0c2d103021b7e38887a30dbd362e355879f0d11362618280a302fd361e2e186410d25361616082c300d5360e1ca806a9b031e143ca87129aff039c0824d5789ea355a397c3091aba354435143b98de61cbc69f859d077135f602f84c68eeb1ccc2cf86a90ee935ee22884a508e135e622a8d2b09ce35de1d483689aeb1ebc38744499a6e1402221c44300c611226b9c41707320eda6b8c62b09cd347e68f84e69adf105c2834d3f8b7634fa6b6c3070bb207cc3508d51059935ae07e84649ad3169416e4d67894a14026b2c65b0c59358e0ce824b042535861cf84e49abf188c2724d5d8612050c6adc2ef03de0b326aac38f0ce534be136862c82fb2514697817c9a6f34a43ac4d2f93220bd45014d27861a0b720bec945030a34bc543817d1a4e2a2431e8693128a22cc2e38a51132231840468af301aa026a693cd2714660c2469b8d549ab3115427c8d57874a137a6a5c45509f235161d284e69a4f352c6ab8d270f3e1aac3d686a10bb23512693cd27132134e631c85b91a71355e53081fb13a626442ec86a10f5a1aac3cf8d269a730bdc3414a6184da0b720bec2e702fa0c0c185830913a628cc13681fb05fe0b945448945140605040c28d390f521aa436d8d3c82fb05f45198a610d561e7c17f8a891a730b9c69c868694c31eb40be8a330d3e1a8432685d70bb229c453089d3062613e46724d55928a35360a18d4d0d561e7c342860f0c261a7c6a9c2cb1aa31ec46a7c7a30e21353638787ad1a870b2c30c869e82fb350c38787110d561a9c3ac86df0f6205f269fc08d042d05f634f86a10c8619342eb8a7114c225140a1818502fa042422a84f90936128c2824d3b84d60b22697cd3f146634ec6978d4b86060c2c4e98d4984da351e0fd82dc9a5f19146974d3b9a760bfc5444d458626274a6a1cd4305ce0b340f789909a87050c4a24d41882e140269fc645061234be34f87ad0d561d646974d3b8c8a34ec3cf87a90d561aa43d686db0d361a7c2ec83030612274c51981fb04da0b7417282e70282280c4a281851a7b03f40b04d3b8c621a0469cc5b9132134de17989449a6b0e442c54d338d0234c62c6869a9a5f251425681850a0934b613682de9a570e9422a84e69a531ebc3d64d278b721a1c17d89449a4b1aa43db4d2389ca18ac1714d2189ca347e22d845d004d34762f281bf0ab9) (q (ReplayFast.packedGroup 6 0x11c42af84a30cf50b4613582d09d5716dc3404ea98b8e13b43484e6f83e639ba753c2ff1b0d3a962538d149d470e9427584de9cdf0bcc7374ea181a602ca74fc5c70d253a762548d149d3712b42804e6d81ba063a729c6a90a01391e27484de9c732d040b88b269c3718f433a4dc58c6612b433042578d6a1c0c12b4dad89e6115426f4d8d83e60b426c5c16f18fd35e606880b29a9b07b42cf440b8b4e102a3d7ccb70cbe34523d1c33d06d5003600686ac8f3b129c3304429808210a210dc5db04351e6e0218e9a8f2b10fc71c47939c6a386a0cac03703291e363278dc48f1717646d64789809235e23c3c2f31a991cee294873a8efb189c736477b82b2362a3bbc5291c8d1dae1368e528ecb0c746c6472580f21c9207fc02d01fd151e2948546834700bc0d1434b80620d2a049c02b0125023e015808e812300ac048410f807a043a052c03b014906b601f81ac835f00fc0d741ab807e06aa0d8c03f03610d76020835c86b701041ad45498a52152236ac7a30da91d0e3d187428d6f1ebc35b47638f5e1d923a6c7af0e991afe3bb86be8e531ddc39447278f1a1daa363c78d0d8d1c7e3c687268df31c7c37c46dd8e3e1b723a4c7630e911cce3b187328dc31d8c37046db8ec61b6a2cfc77d0b3d1dbe3be877a8edb1e543c947078f2a1c1a3a2c7950e891c7638e876e8e7f1c7439f472b8e3a1caa3abc7570ed91c6e3ab871a8e071d5c38146eb8eae1baa390c79d0e4107de3cd81f6801b1e6c00646e98f361ba230fc78b0c3d1e063c4861e8ddf1e1c30f46b78f02187a0fbc6ef03ed013635b804c8d6b1ad402646af8d5e0132356c6ad00993a463dc869c87df01241f74e7d80863a426f5c0431bd539d62168e7c9c93170473a4d9f808a367a6eec0d7012936960248da49b2f175c6ee4401809210026bfc0351b2d040601a81009aef01e404a41c1808e07021b5c04906d50da6024836886cf01241b3436d80920db204cc0330131041601a81048163010c05840b5808602d2570c0351afd045e02281168167010c05940ad808602b2057c043015d025e0198096813700cc04d4103806a040a0d3c037034d0d4601c83508d4b010c6bb420d8b7a3922104c20d04122b82006c6a5001910a61b984289d3702b40408083810616b274ccb7102d6312a74bc36b068a18b274ac20103fe18b4749c45708b2009a692cc61198e13fc665473b8ba61522351c5d707d61a8c692873a9aef034c1f98e9087df0fbc6bb4e91810602ba747c1fb06260912121c043008e090a746c63f0afa19ca745c6530bbe15cc70a4e8980921262743c399082e0faa64ccb59043e32626aac63f1aaa14e233ec5d90ba6275a33dc67b0c4219f2742caf71772055c6324e8387120e3c1a34e4189823902740c14b02ae2b4273fc131025e19da73ec5df0736103a5dacbc702ae2c225d9cb13176a0f8c5d94e7b96ae335c1f18cd29cf32cd458b8151155139de6098be102ea2cf273ac5df085a18223d0c31106020caa355c6ab0f4139ce717884105ee2012738c123056d39be38782cc9cdb188c23f86768deb1df437a4e6b990a2ec413e8cb09cd3177c21a84109a7707cc69d4e678ae619447284e659cbe06a412582249cc72e5456e8151182d39862ef84350c11397e2b98daf8bba1812606c6830f5b36bc3d647398efa1ce256acd8b15aa05446064d8b8296055c564470f9b161c3a72ec2bf0661396e2d486089b03360430f4e5989ee149271dce3b0099395e2ef84350c0539562f081fb06260922729c2bf061a0a8a728c5dd0ab1393e32984b90ce539362f0825f0c091d9e15f86550ce91cde3b387950e6d392e13682a29c9318fc2be85389c8f174c2a346b18f1a1ac40264429885238a6714804c9c8b073c15b4e43825e01aa366c79b0d993906261806a8f071e8c3c1861e9c7f11bc44546c58f3a1b1271ec2ed12dd38ee35d86ae8dc71b8c0c44e39898638de220806a9c6b011402382aa8f0b1e543c2861e8d831e6c3604e33857e19da35dc79d0d7538c609d80db00d538be17882ed100138b606e806a9c571d042324e298d621e3439e46e58f1a1b92713c0d300d5389609e806a9c470b342cc86a29c430994131806a9c3f07bc17882cc9c3b047409484729c370aac15180ef025e045a70cc1850a0d1d463ca87509c2f037c03547198e3e1c623b4c77d0ed138561b285568f5b1eb43878e138d3a36fe30c82c89b7b35d43cf4a058be2092c120499f8c4a0b7239ac2ff1ad11aae3d1875a8b5f1ebc39a42d98a5236fa15ccdbd141a241415c82fb12cd0ae616c899f061e36f450682b90b5e16840fd86870f3e1aac3d6826d05ba37fc50281bf0cb2384c1204dff8c96174c34d4deb81a202ba15cc2b905b2267c6eac1fb1bc137161ac8546857337141738dbd141a0b644cf81fb057213742d685c90bca281432584c912cd371616c899f03f6298416c8dd49b7b0b644cf8d7383f60c3c17f8a6090ab16fc34946a78b7602346b942d98bb20c2c3538855141a1e846ff82d890ab0bfc16cc855120a051c15c84d510a20b642e18a0d0b8a27b404c8967011a0bec57742d990aa05140a382b909aa0c2c16c8dc50d2e283216cc8550b52298416c8dbc9b8b241415c8d9b12ce0bec65c49f184da36f2353c6a70f621a8242ac30b0bb2215450686a10f5a1aac3cf8dc51c01) (ReplayFast.packedGroup 6 0x19a27e6c443089a034c2094f7781e203cc334c66b0cd218b2088c021003604447bb4fcb81e603c43164fc980ee033404a4fc783f206ec1eec5e504810f561ee85a307a90f0e1e883c30b593f1607f82b30e1a1b2a7e1c133020506b62a281ac9be7131426780651be6162a7e0c021003a05222fec395089a17f42fc85ac882316f40fa440b881610427dfc4ff1a293ef606f844c9f77017c2664fb9879211327dbc38b06d93ed62d085a707b13ece09d84cc845317b468d41f58ce2162a0f8c3770d6100361c085ed044a08a40f881f5017e0032154c6590bca06fc2ac42a1855218a415040f581ea18b27d8c5e30cb215627d7c293051218b27d6c2990c593eae32d849a9f530fd424883669f4f01e404b4fa584e2009a7d1c06f01493e8603b80cd015d384e6948d751c253e7e7cd8f9d8b3e1c543da8e129f37185430d8f998d3a3e5e6a882c89f2b195415140098d660134367872b021e00241ad4f9388aa126a7c8c76d0cc53e3e2c6869c9f1b1adc3c74f8b8cb215727bbce9309353dd63258df71bc61dda3d1c3850f453cbe3b687b294b334dc28344ab89aa3dbc25549b984da35923a7c137020d132609d84c700c6063a255c4d50956142428684e909ea13cc264894d14aa299453b84510bae19347b582e71416265c07e863b011a26e40b3816502da1a743a787b2937318ec22886d70e9f1d1423284a71e8e2a32264cf6b05ce18dc78f86830f3e1ea469486db09921d3c6ea8d291bc207ac52c89c5137226fc4ce89590c9a175c07e808d0d3a3bbe0b6816494b334a42ec8f4d0c2a19343b88a590732291a3a7cdd5061a378410080b50e9e26e44ce895901fa2ce604681668e9f0c2c7a68b390c9a3cba264c9370c9a3d346ea88f08957135425584c9129a2a0c53b8a0b0c9a0614136830d1bc207ec4ed8f4d0f6e1aa477782bf0caa0a94084874e9ddf3bbc54644c9895613542648a6b0c9a27f44c58d390f3e34a47a68dd5139913267b582e71be21e7c6948f491bc213240fd818511e113266f081fb099218dc7a48dc30d09132677a89c48957135427c8f8905ce3dd42558185129a24b448188dd0bae34e4264879f0c86192c3228d2902fa252c7bb8f8a9eeb2a0c4fe898b1a721e7c6948de103f63d244e644ab85ce12ac6ea8a6513b60c2c051830d1bc2080405a8b58895718dc342879f0f5234a435485051bc207ec7c58f751e9220d441889bf095a175c2554f7593de3dd44ce4f8b925a3dd44784f8989aa3daa7c3c4a501fa3e1622884649f07035404d4f81819e02ca7bfc5e3037a15727bec0cd01353dee32c81bf0f253de62ec869c9eef06fc3b54f758bae0c2c3504f7382ea2ce27b8ce0b1a711d3e25284511ba618ec07e874e9edf0bfc7b54f6d8c621a127b5c26d061a0b7a7b4c2fb1ecf18dc75f4f658c8a1a7a7b1c1bf05553d8607781169ebf07b478b4f5d943e105c50b4f5b833a0d242a04f598c8a3ca27abc0fd02c93d5602f81029b5717646d54f5385fe3d462d28d269c2b178c32b8e149e9f19147a6c30b0d3d3d261858f489e970bb469d4f498bb21a827a3c6551e8b0afc7a1c63f0ced3d0615f832c9e7f18fc2a04f3d857e18f433b4f3b8c8e1e1279cc0db031d3cde13781c09e6b0bcc17689029e67164c3414f31882a0f5a78fc5b71e3d3cbe0518a589e5b0b543164f2b9bf616b2794c6811e4f370c34f47438e861ec2792c6570c593bde2f18ef68e9f11943a1874e9e4716e434049d38bb2274a76ac6391da911ce25384729e43129c2304f1f8b7225ea6a6c5db1a993c762af85589e370f342d64f1985f218e43424f178146176c1134bf182d205b45f8447786a611da6e9c4511ba53c563188eaa9e273c4c50582eb14753c4e17c82f313c53c460308065031d3c3e78782f905ea265a787ca0b05f6259216dc2db0b593c3602f844c9e17050c1654ed188a23b42722c5d7109e105c7228e868d8b1b143574f098bce16b2783c64d094a1a7c69b85049e0b0c243c34e4582e6141a255c1850c6e0be407e86850f4a1e7c3d487071a521b6c354869b02ce141470c8619018a12ac25782811c8a0a0a781c6ab0a0909de3a2876d0f0a119413b86649e030e040eb8e299c52109a77fc08101693bf603d80949c8f0e7c7234efb8f523be636d81629def0d942044ef58c6e19342528ef38eb614121a0c34106a1351e1878d469de3354434f4eef895214123adc75b0eb2382c6948d329ddb157c1a985569dd7028c5ac4ee98cca0ab41964ee79b861a0a772c5e50aad0b0631e86510ae2170c70d853b058206660cc81a69dc70cf41b34e539d56105c72987a89dc305a42394eb98d0636f41654e6f828639ba277c4ef1d713b7e1cb85569dbb05a45fb435f80ce1154695835f096e125c24c8edb81de367a76cc45f17953b5e1a984089dab0be43414ed38c6e3aaa768c4a708e13b3e2e186410d213556252863708a211c43408e0b0e9d160e2c18d54869f17141a785389d77170c75d4ecd80fe02b2765c63d1c360e5c33b4ec99c161e42763c7030d693b1609a81029d8701fc05a4ec18d6a1c0c12a47af8f5e346a75fc5b90d053af60eb81c90e751b3608786cd0d593aee32085389d73171c3484eb780fe37aa75ac07f015d3ace2d186909d6310ac1cd84089d5b193c3da8ead0f653abe12e825900d53ab63b487510eee))) (q (q (ReplayFast.packedGroup 6 0x45a143c28f050e18b2831c3930a3613320f8c04103e14186007801300d5417e6d081029c1f017c03184ce87e3144c1f88e0ea0bb178c2ac505b80f601f42d65059890a415a0ecc39302621214263419583b2065282bc1311ec141561f983ff0b59414e2de8e56845f08bc11b85aca0a301f404b40ff81ca09f407f504f80ca019c2a9858aa09b14340c7504b8262121408b50498d6a411e38682b2891b12340798116a08b100c73e5043826e040a820c40506cd35f60318d7ca07f070400e80ac8e53101475a40038e521acc001835a8163020411780b09b070e142028ee2955b037c6c1477b8ef62ab40a78ab2a07b09ec09180fea077033403b80aca073006c08150378d66197c38582b4a06b01dc05850338a321a42818c133020d40ae165900782c23f5636d87169f7303a40824257818e095a7d6c3fd1f413ba63e487cd00d504d609a81069d8f03647dc4e979d8e094a707c0d9088935c61ca860110a7037c22548398c821a622aac5cd0c8a1a7214fc03d053e2c9a29bc27d02062c6224ac13109120d161c484ca853f0a7c0208b61068a2da40988489071218fc265434595c22c6422f8b5b15c22c6414f863f0a5e2dc414f803f168e0a445a5865f10a6117c13e8b5b0a6e2d0a14fc03f168e01045b08345026212241c484cb008a0a7c14c82910cea154c74b448f874a103a1a2c03f168e01045b08345091e12547d6434596d200fc5a3804116c20d142a9855516e20a6c14881bf16b22d2c32f830b10710d1601f8b4700822d841a2829b053e0a446d38116868b019c1b58345053e3eb22aac5530aaa19ca6aacd9f1f593066136865905490b7613981ff05b92e5e2a081e30a7126ce210841f13652b7e60c8adf02a22e5a695c13702011d8e06e80df065d1c6e25686451faa14122c7cb3f17c605ec6334477819e3b3213ccd2b11d6193475388f508ee3f9c3e187c508a209e417388cd0b723d9c80d87a50f3e16542e485d70f0a34a447482690d3e0e94181902b200e23c416b85bd0b5909e623b87c30f8a35c413c8d23028a349c17ec5ab03fe383c26f42799a5623ac3268ea711ea11dc7f3827909d2239c3b185b711e63ca434084a706061e9468a876d0a2e3ba213ccd2b11d6193475388f51fce1d6c23b82c511da13c477a8d67094a0eb41cf841504f20bf46cb869b11d216342e48d5508110bf669588eb0c9a1ecc3a881711ba509e6228864d0d3e3ca43d987b10b1e16e43a287511c161e0c230846508e21a141bc8337069609e417e871b0e4540b61cf84e909c540ae80082e49bcf18ac6f350018b5607fc1008d1e8ec734ac4758477200e23c43e187c50ec613042618e212002182c2c4867100d606344775001a00e23c423b8d2b11d61d8c26087c50f86130c71084410a363614477c30d06611d8e8008fed11ea3f9c3e187c5202a110421f84351b0a3744474867b0316157c2b98601066623bc17385d50f1a1d8c34150158a4a062c0c68dd10b0e3a2e30583270cf537466c2806b0b1219ea1f7c4b90ca63744220843f1b0a19dc33d86230ae60fbc24b4dd18b4e168c29286090c06062c8154d2b9d1623b480388f11ba223a421a85df08ee34ac1d28147081e02b406885bd1cc1403680c86809ba311546e888f5201a238c816879f1a524052806c5d71ba223d4471902d0f3e34a4806869aa05f0e6c2168ef69b9f373c3c74e8d873e137a745c8e31ba223d48168fe70f4a1e7c3b68d291bfe23bc74588f30c8a12b434d86610bae157c70a88e89d171e7c6948dff11de401c4788e8b11d2115431f90149ba30bfc320900710aa23c223dc5d71ba111de471847711d6401c478902f11e6194c31f8e8d08f626e2817cea711ea40bc322847711d6401c4788dff0d3623bc2eb88e90ade3852817c7b11c1640b669c88cca057161c7105029a05219ec26084c30c1b3884305c60d0b42182a814c4410a1e10fc6c2867aa0033fb480088f488ef11dc27a88e91ff3365c3d88e0b1fda3fe447a478d8a521e3223bd00711e211ac27d85df0c9a23b475388f51ff21e7c694869b0d3e37fc2c6830311de196423b88f30ae6155c6aac3531aa93fe67f38f23119911de254864d1fce1a6c6ff858d11de09b432c8e010f4a1d443b68ff90cc20ab42af82a50aae042423b5027825a045a812c62b09a2136c69082e4a0471a047648660a0430d4c20a84088ec71d8c3cf501f8f4e1dbc2f74de789ce0eac6f3501d88aa125a80dcdd10d0540667fe879ea02f0d9432b8496a02b365c4dc88ea8dc71ac437150138caa34ba808c55f0bdd403e2d88db4a01b191431f88f2a00f401c322864d11e623ac805c63f201311544dc50078b9a1a6c3d88e0b1fb23a9c47a42e180f20b82802c2ff1a4d400e0de80269db333d476c8d14a00316e44664fff8f661db43304ffd9a5237fa7fdc4f31c8d3fe67f386649fef3fb447a408f8186094c04786bb0dfd3d467a886969feb0ba44664fed8c823fb27f9c69d0b320b227f8c56f0bba180a7f7c4bb0a493fb627585c30d213fae1ac8d970f6a1ce41f44fe9855a128c33b4fe78c76238a7f2c5cd0b663f8e21085ee9fc307bc1644fdf83de23327eec55f049617c27edc4f3092d3e467c887b29fb316c47004fd78c720bb43414fd59a6e1a6a7e9cdd90d353f466ec85ee9f9f05f453d46699eee04c408b847f052e) (ReplayFast.packedGroup 6 0x1dd63ba90b8a3171dbc3af51898b8615028c3c039006e15028c2c0cf0f3544f6228913ca3070d64238447388a211ca8c0d10f037237a28bfc1b904810f661cf83d8a2fb1d14230517b8ade0aa279dc5291e75358e2de86070a77358c29d51798f3a45a42305177a0b602628bac5e30aad186e2cd861b059145ce1d284e29fbb12e43298f92837706ec7ee5171822e0a928b7c63f220145b626d8d2ea2d7179c20751698abe0d2429c51678ca2155a8b2c6250c5219e28b1c3990b3d458602380490ab944b62e5912ca2bf24843d58936a2bb05046ea515b8b9615843238548a2b315843238662a28314a48a04da19b42041287ac26f21e9455e1d284f509c545560fe81f9004d454e20c90b8a2a303d40a4514f88aa18b28a6c4f320391e76319879ca23718cc88d4f2188a23c828a1c5cf2285452e2f383a50b5945260df82a2a28f19640df82a6a28b179c204479d8c921e728a1c4190bdd450632787849e3b1bec3b782250be206a478e513f83520ab4151513d894e11926f3c39b1bcd44ee00f8023029111ce3248472a2730e6c1ec4d958b82365289bc2e71a9144d632b8e50983b1b6c0b24ba1811a16ec10a4ae5974230740a88ae4a2672eb4577815718b944c62dd859ea25f057462e4b4f97da05bc5a74e078b9e381a896c5610be1379e215840e85c740046f382e2a25714a435b51298ede17ca893d05b012d449606b809aa24716842d383d2a24317442f8511f969a31740b78bea9a930c4c6a4473fa20244141a84425809a1cfc212511d8a7614fc1c2833d0b8a0d4288dc649094e199288cc71d0ad53b7e0248363004d0d1626583451dbd445e06c8d76a22b090411f85e71d69444e098811687bb06fc1ee4f638cb23d8a5cbd0710a720e2c5cb4e0d9c1a16ac27151118c560b54272510f848237ac124510d8b1614ea885c351172f2e5c2c58538a213132c098813d05414416880806907224412883c1c1054144160d3853a9a6b14ec69a8540a20740046f382e4a20315045cb81a6a1ff09b46ea8455028e116c3c981b9004d43f603c8098a1f71dc43bc50f99912084457d50f7837e196415482a30abe0ab43314fdd8bca09047ee8558a1eb07e40dc819a85b70e9416d50f38756009a878c1bd033543be22d83a909bd43b62ef84f5081d43967c88554940b179415481bf0abe28127fdcee71ccf1e7c2cc90e49ccb399473343679a3a0aa41c583669c2334e46e18f4882ff1764051817f0d391eae22a8ffa85c31a5c2d18e1080f7026403d82e08df31be43d54ee79dce1a7271bc43f1c6d43ae7eb8dbd1e953c2e13582eb1e153f8613582e91fc11c7e0f3871e9be70e5c6f9400186ea000217ec20105f93f160918fc499f7191467d411180b204427f5c5d71fd53e6e2ca8f9a9c5b011471640ff824603fa83ec1dd20f942861d490a087e30efc1f841ad839606b2208c397082107d60f481f486bf13d41af50dd87fa3a82831c38b21b93fc609d9062851f04ac14741d98a1e07623c6c5d50f193ea62de8ff09f470e1c7d44f7f8cb23dfa78fc0b91f453af63258ebc9d4716c478f48e589ea3a8a39dc64b0e751dde32587768ed719543b540cd84f2239203bc0cd00ed43a6099810081630344058429f80760a7a81ac0cd20693b8e1c28ee29b4b0e146d250e78e321eac34250e59aea0b22871d0710aad164e2c685931f31176e2be859d8c7e1d9a1f6c0a30bb60c2c34e87b50df61ce4115859d07d943861cb84ce9c4b079471241df83be069a86fc0d901351c7e710858a80ef01dc7d081ab8bce02b2004ceb50007179c7664001808211bc0048003000206aa35cc03d023e1ac21adc63f0a75001e1f180bf0d7a1ae438f86c106b6001c0525003808e400a86ec55306d1436e06983fd1d6943662d1840ea1af179c20650d5a0f6040a869c0d71aed43460688ecca19f16a42d5841281231aec04850cd81b20f247d3433f867e0d42865c65309412ab60f38aac810f021c04285aca193037c0f3860104cd431e06e844ca18b0ff40698444a187177c1cd90c18b8216b285fc145004d38b60968e2c9ceb17041cd8e75217b08bc85dc0d10f3542e61cc83b2a16f18f427750b58c46189c33b4fbb870e0da2123c0631f7508fe12385a9047d42ce2e88226a16314a42e58770a15f15c415448398b8620e2856c7b90d4142ae31c901aa153138c272845509f5429e1e5905aa14b196c24e50998b8a0f62370c26d061a42620bfc6e102fd428e0678eb48dc31b843db50a1803e008c22d814909c9427e31282a4a13b028c1858b52a13703546bb4e338c4e188c7195099857e0a92682c5b11fad33ee318901a96cf2d9c68283e319f5425e6948d96a12b367c246862ca127124408b434388161e8c83883430bc6103a848c35120e20cfc204505d8b7a14ea367c36720ba0daa07ac0f701e9024603780b9012106ae367810e832306440d5508f80620de4359508d871201aa845c0410dc542262028fa0a10f1cac0265085871204ec2408511098d420e35e8091075a0d4271dc15100e2031471d906ca103145c83fc13b099d41f62a781c10bc2162a83dc01b012941e60a8906aa0ef04f43388397099541d606a8096a0e7035404a5071867a0e141a8506f871e131a836c0c507620242835c071012141a61b9835aa0cf07a40355065852e0a74316428f81ce)) (q (ReplayFast.packedGroup 6 0x170c320890f200a09b417f8d4703fe44041a4917c84e322b432085c3201209c23b9c1610c8a1e1432288ad0b861904319865d11fe09ac4238773098a24cc22884a7153e1adc3a0878f22f1211e75488ac8f0b173434d87b11a9e0c246ae8f0b12c11dce46c88ff05d20b1432d84550c5a09bc184873f1f3e44ec6a5474d8bae354a3a5c3091fc11b762ee8659221905864568a6b05fe0584516893f1316191454a41618c8a22b417f82e70c6616fc0b0890f12de278432080fd1d52284c04682711446114425384650e821d2c3a686dd02ca3b840b3461b84be1dca138c96f121e22b43208ea9142602344f080fd0cb61154316827104de041439f801f01322afa0b0c8ad05fe0b9c57684ed0d1a05820b1c1431aba3f540b24161915a16fc32286330cba186c3c284c502c2129c0b180fd04d63c9c54781050046008439f4163908e25840b189ea82c318cc4fa898301fa165c4e1825f062209ac0a181611ab91e1630d88ad0b7e191432d845521c618b4138826f020a1cfc00f81491a9643cc07e859702860c248b18b8106221e128b1c14306121cbc5c0831112ad43ce4b089fb1b03174c397461b915a16fc322863311b223fc13590f312661144184861b1fc216546c0461b8612186c8cd50f391b207bc48e85bb11fe196c22a90e30c5a24f413785290ba61cfc89d83091a963f8449491630e292bb676788ac88cf129c22886330e8a1db457684668b2f09ac3228f9882c716ec04681ef08a2050c6ae87150e261c5c39787310dea1d143a886db0b2e175c1db8d3f1742119423881630196073409084289f330c1c2ec81f31f312bb68b4879c952b0c247788d5c94d722b454a883909da22b432e864110aa28b449f8a4f061a402403d898b13fa29ac262808d05ea2bb254ac2c50c8a22b432085c310aa24fc4fe80fd05d609ac54a865b08aa18b413881050286354c5bf85c9205f021c0a44d5382860c246a9869c952b197453584c5094e2a54793c63308a2129c715c6b71c552a662df869694ff1ec46a78fe094df42ec2064a5f8ade18120b0c7130e2e1c1c36d828102c20ab40c1833093970bc46de8f66915b272c3228a01115a0c0c1868f27146122be12f823e915b2a644e58a010c661974184830b146227446ea8fb9128603f445684c514de129c5e248ad9baa051c0fd826d0c8a196c8178a5f23721ed43d987690eda43dc53f88ad221e0a8c2f082ad22b22a0a456c8af1baa22b40d481b922b637a454185bd1bc940be7c78c5a9533272c8178a3114021914319865d0d3e1ecc4a180fd21e613145378451094e2a6413b50f3a33a43cc4e88de11a96297c77f8eeaa33b3754879cfb9177940be4e58a010c8a3c9e4a1869f1aa23c2a4e5c9cb061a272c3228303062243cc3cf902f1e4e243a817c633205d43ce6948d750d3a16642ec88ed237626a27ebc5d919f529a607e8a689e4f3da44b74e238c563e941d484e694d31e943a284649397272c3198e231e4e0c2c7eb87a50f3e1d143b68d2914d209e44e191b5133529a613686450c6643dc6ff8a689e4f19143198f271fad388e4e586450c664674184830b144626a422884a71c4643ca8cec6450c663c9c879c6810b7225bc817c6810b721a1417988d89c471e943cf87511a5246721a6c34d068d12ce31984b30562199252dd0ef21e6137a4e5ce2313960c2c52d84f91ab2352c2788fb91f1e09e44cd8ffb81fa2f2a7c7c1fb0b8a452a52dc30b04da19143198fd70f4a1e7c3b68d29237226f487b8dff14b5272e3228e2304da18cc7eb879f1f1e34a41d284f91ab21a742aa8df709e217647fd89cd205e272a7fdcdb323423f3a7ebc6810d0a16e44b082f911b13e3e32287a50f3e1db469491b90d3a37dc7fd4f719ee21ec2711c6450c66388c48789e11e321e7c69491b914363e3c18589a91bfe36cc5154f8f9f1e3ca2711c6450c660c247eb88ff05e6050c342879f1a5235d471151bb85e6050c16651b98bae1a6a7fdc6450f0a43dc52d454b8ba6152a7ebc30905da09ac2c98ffb1fad29a6534893ca36f352416e81c0a2e3019415d917094d318cc4fd8a69236b03f489e51b385e61a12886c649094e11443a8876d08e23bb43ce50e785da439a882c1a7220a44328d8c30521d546be06780aea35b036c8d5c1db04cd3e961378fa4a2fb18cc47689331e921144253917d0f6546a66658cd10cbe32c28d3c09921fa01f42724f9f921e236448e8f9f1251387e2df86909b7b36f470f4f9f83de16ec7cf51a580c60d42576c4a715d9316e2788d58985725bc509890f011a2bb404d809921fa3e0c02f801b1856316c081814b17553e7e2eb83991f3d438e2ee856f21c614e28d1cbc91a26117c67951a18b8237928cfcc4702962f228cecdff08e228ac1a98d1c8c37353c30d519b8f621a7222dc45b09c9466669485549f37196472847858bb2466234cc5cd0b623b9a30fc62504d21a6417382c88b37166c30f87850e321ecc7f9459b8b363e6a8ccc5d71379439e8738d3a9bcb17846f251979996330422f8bb0a32b01bc05c80929ceb39d47245193810e45428c8c6410a81463e63e8bc902ae2c2a3c1c2d70b59186e30d8782a30715bc303515588a2129c324918288b7116c22e91550b5944e62e0842d227131965aa8bf302de31928c6c42d07360f5a563c15d158d3e363248f8d0f39) (ReplayFast.packedGroup 6 0x42423a51fb8bbe10228fac2170186084a10ac0cb018a0852823d0470da147ae686851b18fd479e2568160a3cb0d8420451358bba44d41f6c55703520fb28e2ca170f56289a7edc6230c423f6a384c0e90291062609281890e120aca8d9c3a521d90fb61a983eca2931e7c2cccd751a520c242cc513f8c9a24e2859cdc30d413e162528f849f3b37fc53e4ee7860e1a826dfc365227a3bdc7bf81151bf51666350869f0b3236fa75cc7b51e9118662eb83991f39086e17981431dce186475c400d8146003410d822aa02b17343504fe3849a42ca7c8c41f1c021aac6b34dbd9ed2050c6de45498f4a1db43d387690c8e18bc31286210a9244fc3314ef38bc2365276bc39f09cd3b261eb84f09adf18943109148946f3d8c24a8d1c8f5b17640f9830705e61eb48d9454b808200fc2a54a359d863baa519cec91da528ae2d886810f3e34a46fe4a25890a131250ec6470b6215848114a158c8a3e444cd49ab9a523d32435c471146e21ac7f68a2a922312e479e486b88e228dc488863d1d5221aa488ca35122228cc2e68d6f0e3524464358911030a1c6c20885d9143a255c4d5486b9ade21aa4b8c99b08421122435ca1508e228dc4358471146e14143af875d0eb21dbc3b68d291e9226ac4b88a350c6619144cd8661238a28ca4b8c471146e18f43b3855f12e216ec2ed8fe3146521ae25184ad1e7a28d2238c86b08e228ac77a89f9144a28d415f91eb0ca61ea4354850509463d0a4fcc637095a1914779486b88e235bc515447192221724512847109ea28746cb87b11c163da44b8447188e22854434c4e91a2d17268f3847193f211c4769879f1a52172450e835f075a35646a5913b06a2479427984551db22b847d545c989e611541d691b90c86191451a84b91fba125c57090711db111c6769879f1a5228942388d97143911c651289f91da61e7c69484f508e219346fe8a33086a3432238c9f909ea2894769879f1a5221a4435841508e2128c2538a35202a47cc5194471882a27e427a83a5144a1144769879f1a521e943a8864d0d3611c42e48ed698b70e241b549f99da61ea435487a50e8a18dc5158c5b144a11448fa8d67094a118450e84211466177c8fb85bd146a19244fc4c5b94563b4c3d486a90cfe316c6b7c185122107e60dc81f90481316e5158c5b1ade287262dc3ad18b547e603f81489fa317347e88dfca0cf0e5483351f7869208328fac4171acd47ce3268dfca3e3107c2d885010d561a028f7c2bf0caa19da8f6c6450d3547ae31b8f2312e10d1e1a3838d1f9947a66e18ed2a3cf1eac50a51e5897228d428a8517096e12ec25187ab142a13ac322863310d221ac51b8ed30f4a1e7c3b68d290cca1984156855f0c1a28cc2aa830306160cc475789aaa3c718f434851e18cde11fc31651df99522e9c22f8ca0a3bb31ac63c845f17290ee604685bb077138a60648e289eab006c7aa4f0983f63c2229dc5bd14be15bc29d51db9b9a06542ac51b38c6e46ca8ecc37d069544be0ab912ea1db10d4876400786e6001a088c0510221460e2de9182a2031934880454b8c96152a7eec4f31fb946362e0918ca1e309bc87841f5872e07d279ec6551e79475e6c8806b0086102a006c5d1001909de31a8276976b2ed463d51d58042080a7efc1f31fbd38261cf85c709da38228e3c067238d474e0518b6ca3a3170c8c351cf8ade14f28e4c7a70e6247228e6c4f308aa472e1d28d59202e145477b477587321dd28e4c4172171471e02f8446a38b157c72651c38b9e107c2f751c18b9617ba4fcc4ad0f4a1ea43b686a91b8a27e428051bf8692157c75d4e078b66381a89ec657227946f62e685ee93d7175c4f54fe38b9a3f8a8ddc41f14a9460e2ee9182a36b1d6c2804f2b8bbe3caa8d0c3a509ea139a8cec5d903e6167a8cdcf5b1a7d45f62e98fce8823175c38d41e983d210428bcd17912ca0bac46e517985d20bbc4815175886a186a170c4eb05c145a61a98776a10f10ec84351638ac21e3289ec365094144c620f85009c9b16fc7264eb389c2138c3118eb2a203175c34e50f397622e540a7815b17123e9c55f50e38b46169c3024ef99df21c5a843c5c10c3541d60aa8adc8ab717742ad4f5f849a3d7a23ac35308e93f5617a8ba183da09345d046978b8e13b434b4f8d8b263b9a704ce090d210a0607e82eb050139d62ef8e748e1f00547c642c98e1e0b2252fc5dd14bd3b7e2ee910c8abb3b7c2ae4f9f8c6644f27c6c05102053cce02f82669e4f0d841a34f2584162c2a776c139031d29fe53f85549b6311547924d47873e13b47048e9e9857421c8344bab873217bc77683e895db023407e8ab4951f11542738a8f1b4506ee0fc81ba953f353c7058f3305912a3e1cf84f094bf16f452f4a6b9f72041413a82de93d70e6489849c38ac2151a4cdc6451bf9255e12f8e48915b04cc0c7484784d618cc2288f8c8f0b0c2c066477386121552233c65922e909c603c907482c31dcc0b088ad0c82170c32285cd04e21e1442382ff1446278407e84671b61211e32e8271098a22b441c84ed108e03f44cd896f13060c347b7826d1a8e129c7dc895706162eda4cdc0fd0cba131445682f51336129c6158bab1f723dba4cdca2314860c347b7808d00f63ee455948478cba13144f0896113ea27ac186826d1a8e129c046807b13360c2c57a4785915a)))) (q (q (ReplayFast.packedGroup 6 0x244a914cd291335489e5708ed89daf3b5c278522582664132911c235015948861b986b2835b03440d6521f825a3d8290ec50f01ba486e09d818ea43303540c75217808a012424e521583920ad2909c0e72095482e1e490de9307260c0468a42896b033c0c7435da3ce12d20d6c2351d99002e0d6854500160d728f8c5cd0ba62642164c1ef059147b609386e2a3a7418404a4ffb84be3fea7e2c31104be0cc230bc27d1f890626063818888a71db43a2846508d2185c229834b0cca1c8415786aea1b30c44198508d9c1e407e1c9844a9ffb16942d486049ff717847474e278726389a7f5c1610ba93c9607e89a09df331f468984ff1a15322e6538c8b04162c0a74fc66f1b393a662d090d89acb0bdc17d8ee899b700cc01b8c8d1e4a32aa638d1e70cc921ce7d28d6490cf16dc3188561203e3aaa2c4c5870b1201aa24fcc7d02ae05345e48101188d077e63880430092077c24f886710e6336c746c42b081521ce439849f10ce010c0ef804910be102c28d85151bdb01146efcb6d180e05bc63e48739bbe21cc42e81df009e01541ef8419088e343250ec6311439377e63881df093e219c02180491cd2336e42f8c819a1a34041f18b6e98e3077c24f88670a2a345a5ffc41f1a19156e22a8e8c893f077c02480450ab6115424f455b89fa156a431cdff10d5156e02a8051098d077e0ef885f10c6014402a84f9098d077e0ef887b0c6e156a57bc3991fd5077e57b863f10c6219c02880550946131c6ce81df0a021d646948dff058221aa0efc017082a107c439857d1b9a077c305455b95ee218c4338049008e128c3ea91f110e615f4106855b069221ac7fe87410eb21e7c234850502b21a1257bc86315ed2fe65818c4102a22f0a5aec63d1d512c062eb91ec95ef014402a84ce8ebf1d7c2814a8780a201542654a759d323202431c86309ea217a431c50f0a122a1c2888049008e010c5468b5d09e6218c1ac886b14ea3e2a546c16f18da0f8c6384a878092010c0228bf917fe0f8c5914a75808617948e9881e94df0e241c9840894c7177c1d28a6f0c0d29762b9916694a70bfc1704a3982123f7445f4a2f811a03f455f4a098cb609bc31649d9845e1e6a4cac3091e9a35446c6417f861605fa4c6c46f1811252e024908c917f252c5178185132a2c0445f48c18616339245fc98d147222fc4609103129628247dc8ffa932b263451c84ab1602294c18589d91a9207ec4ca82ff14122a3469c8c7d0f3e0c9469483dd1bfe2a1a529cb01131a28e44a58a5d14a6298c4ec81fb1412267c54682f92415267e17f899f1d3d298e580898d147212ac57b821914ea298c76180a316a929d6580898d147212ac27c8a75145e13f426284a519b52c064c6830d14712bde45f88c1131a28e452e8a531ac2348c81282e705fe0c0c9058a8c94bb263451c830d132a0eb44c68a39145e230445f8af72206050487e894b011a06145808a8d05f629745044b01931a28e44a582ff15e20bd45044af795ee263451c88c1117e40944ca894b011a28bc4c68a390956061458083a509ca0c2c0a089d903f63524504900505ce29745464b01932a252c0468a2f075a13f45318443082e2c047c18c7095ef252c4c68a39075a2bdc87e80990402377a57bc995011a263451c8ded09562bda6f6c995075a263451c88c1117e440c87e8ded1295356e177808d1df2356a908c0fd15792636184898d0f62353c4a58d5d1329483e2628d12a41b04bc7b04cbf997e2eb422f8cc8a41726346e18df0945f28bc2ea4d4385e207bc1838c1d8bb23032576c5b905f61a0a517ca2f09d62a342748a530b6e18dc4a58aed14720bcc341879f1a5235d417981430612350a576ca2f09d212ac60e8a531296230445f830d220628247dc899521fa2bb260eca2f095613a452984eb151a252c46088bf0606440c0a0830b13b2352450482e7132a3b5407e808d183a1ea2517cd17145e2a342798a750c9a13d453185d71296482c51c8f5185fe3d42905c72f132928be68b84f514c6175c2798a750c9a252c4ca86370b720bec80d49ff82d62d5a4c6c6a10d3e37dc42785d90c9a2a1c53189d91b6629d24a0c39b22d517564c68a2f061227fc4a0898d145e3c2c6a885d4a41309ac31c82c885b3193c16c459b88a219342cd4f97837a3e2a703cfe11aa244021ddc24d1c0d0ed61dd8591076917564c68a2f06121752606cc0d2412184c7cb52098d3a183c6065207861237da7f9cea9073e13b46af4f9d88862ae277dc5b10d052a161358ff2950316e4178868294db193434e498d94da26347b54a7d84e607fc172498d93fe0bfc542898d1a721e7c6948a810ba929b6186894113fe2a047dc80fd177213545dd4a5d9df634e24e7cbef02de2d422eac84f0d421a7c6ff8a5d0bb2193453e89cf1b6629b216cc5d505b12a064ff898d240e2a142dc830305ee18e418589cf03f63e7452e85d71502097c1ee8a7d0c96406a540c63905ee16e45408d3920361e9c325876f140a29f27cec30b139e07ec9038a85131a16e418185e7074a16b42de8a810b9a34e43d3879f0ede34a45028f9ca40f35cc18589ce850718ec07e82829dab16dc76a5205862209047578113057a0a82733c3090d39164e2c98f8d1cce1a0a166c1410599480e0a182ce9cdf0c1473752018b560f4a8ffd05b012947f6154886a88eb) (q (ReplayFast.packedGroup 6 0x18dc0148db9073e1e7c69487a70ede222401485b10b9a00140198039062237fc03a82a9140a157c2d28f310bdd01d63f280fd109501ce4448637005236e43d3876f0b6217340028161006e00e4039863f0a7e157c2f78421109203f43ef40738fae03f44214029800a058401c820d10a100164448afd000a0b1403982f100ea00a40394075911219fc1808723067101ce00288890c6e1efc1798565229236e2002c2070aca081c57e8193111215942d88afd0c6e058432e8219006a00cc6dc87a70f3e1dbc55f8d290b9a07dc2f885f307020744062800501261af43938dff0ad500160e8800500e601d40d190b122321b9a0fbc1cd0186094c38086ff0dca1aec0d180050125064e44485cd0c6e086401a8033007216dc6dc87a70ede2afc5df8a91075e0ec42cf85f300e6064c0fb81cd01861bf4129420795fa22240b0805900ae00e402d805d00520ce46b28f670f521b6c391820703062ce410687ec8e4700d40198ab3041602345cf825f0fd90ce60b08339110618fc443433982c200e41064207911219fc180830f040e22241738f670f521b6c33f802906020c3c01a80330fda023455a8eef155d081e0b0825f1cb900a657e88890b9a16e431b81610cba00d4019802900722afc5df8a910422082c1038bb11df62e9c3d38321064a1da43b7859f17522e544238339075e073c09280c106fa476439187210eae1abc2a5856a9113119c0b0863f110e222440b8857006a00cc51787f6910f00dc01c85c50a81214642680fd0fd9211e2e685f0908b0bfc7024771909a47cc422459580720834461456582c200e4106881082c305843cf8d291bfe1dc42b281610f3e34a4580899b0f4a1db431886450b2a21442af86610b7a45ec448917523cd05862b281610b721dc4318868305ce352471445958ee219144cd869b0d3e2c0442888b30b2a0c0c449855f1ace36cc437889f108e2132428c03700720aa445985bd0a7905862b287710c6219140b0830f10021efc78c87a50f3e1db4694826d1bfe43dc40741618aca0584717880482c320142b287710c62191442881610b9a16c480d41618aca1dc43228631006600e44048811073e170484383d702c2479c20a91b490a315943b886310c8a16dc1848f288ee3204c2b285b90c6e00cc01c831110a21a0c3d3879f0ede34a46ff88b70552157c8bd88bf0b9a47cc6fe8a050bde228c30a81eb0b4a16ac20a8db30ee20f5c44a8399110d214617b88508acb22642b288a71582202244cc8170acb119c46388a7111215943d988988acb119c46388a711122c1443c876d061e07ec322863300b6017413690f71de61592582c85711321ec46a7874a913300cc01c899b1602230c8c688989583171c2768ac095fb00d401b8b9a958300cc01c839f07b5229e23388a6954f082c3df4a8d811a03f455d445f88be33c2453c8a71c8e205a453c05900ba231c1d68033114e133c8f384f11609229e4638035006600e454684a7114e13cc55e845f15f92a36728805900ae00cc007805d16122c1426585110a1e13dc2408485113202bc5608a8d154d39460198b07006614245864e47811a1fda714cd390d060bc44204dbb807a1b3267bc03300722c3c67b83b11a1d35066a08d379a6e2c026b3cdd504da36cc7bd4d3185ee33ea5eec4a90c9219925c6c17517c52dfe6078f7317b928ce2d88f908fa72acc5c6814d16fd1f3e1ac8dba8b93191c2b08dc4859316e41644565806e00e42e291870a7a18fc2c5456394661e722a4c313029111d62d88df888cf19048e84453861209ac1768f8c87db011c02185ab0b4e09221abc0d123550ac62f683811d8106260ed831f054104360e98188801b00343208916801b23dc00687b11c160d5a006c63f122a1914006890d07da242c34d8dff0bb221ac6d980cc801b003448784a50c9a0fb4485862f021a244c8f987b30eda18fc48a86610ac221ac2f18452821b04342f5864d001a243c1f688f70f9e1f4c317846710d637fc3d987b10f6e1db470586a90cc219942b285630562190448b8eab1ace38a44fc446787da242c2ef84538c9a18843208917221a1e943d98d311c010fb6006890f08ce243431f8915095211d4229891307da21aa23ac00d121e18fc48a8b010f6e1aa4233890d083e359a1f6c62f0c7e2454233890d0c9a003448784a916021ecc3b686610abe0aa406686210bba0fb47284467821a119c229886b001a243c31786210c8a2c043d987b70eda1aa4330855f0552033489a91311225114e006890f11ee1f3c3e9862f0c9618fc48a8b010f661ec43db876d1c161aa433286610562158c320891713f2394c6f88501019209ec2294467821a00348f343579a722342006c00d021b18fc48a400d86ae242c3208917021a2434006862f0f5647341d289090b9216dc75585d31bf21e9c181876908ce244c2b0854888cf414c2ef84350abe45a420443578c82245c086890d0c8a18bc3d5890908f63aaa086c4a708a2003432288f70c5e189431186210c82245c72389091d561e943cf87510eda09dc694911b0f3a14a42ca8d970d3a0ab42af886b12160c0c23384750549003632288f70f9e1f4c312862109e6243427a890b2372175c3da87b30df61ce43b787510eda3b44239911b09661e741ac83570212043415682af10d60a9415391471dbe0c0c0d480cd001a) (ReplayFast.packedGroup 6 0x147d248c3800a296a45bc0051c45116e002845a9167001487f48a7800a38da451c0051c59227e002900291330014712471f800a1c7a17ec00505f922560029000912700145564891800a37421f7c00507dd22260029024910f00148144883800a3a4a43cc0051d5d21d60028e9490df00147204795800a1e52432c0051a4121860028e2090b700146914857800a37ea428c0051bd121360028d1e909700146c84027800a009a035c00500d521260028d8490870c340a4473d95e6082c64246c3a1663bea213c0050726385a052ce3902f605cc5f2409380de02e435e86c30e7a024c052824d084d210632991e0900b010440244cd8276133241ec2ed241120de31b8e6e8e0302143804833825a063a416c12d2099209e2eb8e66904718cc79042818c760a0237ec0e50df91656069859490430344911435784620d5a0e2c3131acd06460e2819088af115c793481d862209640da823e9037021c6cd416385de058a40bc64d1dc11d861858760850309ac14048138c72439a408c64d1529047e32290e48003047c000480f8b66454a0f3c005072e079c7184809891a3552402c0c92441200663f8ce502e62dba3fecd2f22a11e8e2ef842d0b820e7c2768d5922720f4c7e4905b081a1e8c6ee91828fef18ec7c347ed800a051c2d383a523011f960b58b228fbf05a460342438bc2186c12f85a504851f660218b6d0092342c1f18cfe8faf012402284550ca6127220dc127024a199204fc3990836027c1f547d18c8a3ffc8dc47c98612272a3e1c049008a115486547bf97f60f8c6004777808601140b9817116491dc6024804318e62cfc1f18c6e8e6f010c022872796de362c604472588563ac420580771f691c8e6e191f28e0300140ff90be852f0a5c31646ff880e100c2d646fd82a640f2373c12f091a3eba372c0051b4e36a235dc5771b5d111635280b3015e112c22280810bc24302356c00520cd133670184cc8c2300ac06286b48be300ac05c86ac8b2b0fe405744af808212bc2528c2a8aeb03bc392456580c601842c543e98c92173c1ac85610a8e1cdc1f4449f800a062c710447185423cdc152446994b24052233c02d00562aba231c5cf0ede1ce420c8baa86732ec40ab8af283271eac7d341618842106450d405d88d21844231405b83f6090202cc00500d638940f3867480af00140228e428073054407f40378aea180a01ac5b1236100a664e8ae90422320a008c5bf0c11003e1738252800b119c00780290022001402b803700b6099c641400f801e0044461803502c100a60078011118605840148035849a205a019c151184100a60078035006600a45d38ae9102e084464e885704fa0ce464d40298022001402b805b04cd00460c9801100520ba417a87d1032600e400840298022064c0148841007305840198037061a0c2c87c40298022064c02c805700b601741778ee8802305842f5800f000a004401b803900b6119c42b8595118e16f4014853d0c8a18d42a081c10abe1884312825310f20c3415182ad0cc626ac3c74339806a1fdc07e8321174d094e1358f988327003c0c9881710022a6402c8057006a2b0427587bf031e03f48794193801e205c2df82e702c2176440082ff100a0c1c0f9826b1a763e6438a86450c961bec4098e65101d0586002800f08ce20f2007c005002200e400785cd0b6205840c987fd10360bdc2e2916f19f620da0c9c00f0c6e403c7a4416182c20c2c0c941f79a5240520c9c00f03ee064c3d890148327382c0c941f7a3d24054007416183ee0584007800510423b4c3cf8d29133620da0fbc00503ee208440e881b06120014769879f1aea3f843fe41f7801e16c40fb830700ea43ac17987c883ef094c0fb886506160ce21d7c0fd1f3d0ce60078ed30f3e34a431b85b11bf215546eb847110ea193443084b9057e15c433d4075860e01d2129c00f0b62216c18390eb108507de00781f7040f1ec47058fd883ef003c2d885cd000a47cc7a48821104e108476987a70f521ce43b786a90bde157c0028e451bfe208c70a882c83a3177452e407583e63072039c2f11819003e01c8073041a01d400786450c9622dc014c5bd005101d63d88e0b1da601d40c9c8431a72202203ac7b70d521ec47058637006600e42e08df105ce39cc69385ab07ae105421d8f231fd63a6c409400f801e3d340028033007220dc410918d1602208a007cf4d1da61e943a283ad000a20dc40d87c301fa3e7c41380050cfe015c00791b9015a208c6ac83a521da13c2039c84d00e61e7c6ba8d29000a20cc03a886f02c23d3c45f4161800a004401b803900b61dac0e0863f0ae214fa03ac3071e9501ce4088d39109900a601b8039239d00160b08005074a00a42e688890b6218dc6dc87a70ede01cc0c987bf0fae1f6420c81d0800b001403a81f682c3001403ac0fd02c201cc4448637005236e43cf8d290bd6001432a8311057e37fc3b88075097235bc33b41f78052173444485b10c6e36e43d3876f00e6064c3cf8d290ed200143df87d703a2105420c87d90bce13d4204835303ee157c1548dff00e907de0b08cf70eee15c43f241d182c201cc4448637005236e43d3876f0b62173401980370be646f4125855f19b6322c28a81a3857e19ea0c9c059006a00cc01b803909d20f5464691a31616105428d849f154e17ca039c0731112))) (q (q (ReplayFast.packedGroup 6 0x12fc2af85850e7e45bc00c801f06921ff445b8d4b090a140c7e785290e2e248449685bb1582175c3ba471784d607bc07e88b48a0716d416080fd00ba1d043a28d750eba3f84181847110f2221419842c18b9a1fb43c684211231077e0b28b5d0c86361c17f85db0c7a077c48489130b761084422886b0b963cf43b384a30abe1e320efc0fd02ca13f45ae86531b0e0bfc2ed863d0b86368422a914f1e7a282425181df0e7e45bc00f913b069222dc6a5805d090a283c221874516ee2e0c3ae81690a0505965ae86430ca6361c17f85db0c7a05944888a13121e2784516808d01fa170c6d0845514121cfc00f913b0132352c4b58f9c82cb24440b288ff12fa190c42289fb0b96192c39741658c8625f42da81ef16ba361c17f82e70c7a059448e84550b86211449e852914121cfc89d8d4b06121864494416581fa09ac32181ef16ba361c173814324061c5c36d8165011a0c24160497d96ba190c2ed89fd127e2e6c5274963808e077403549519796052c63f48b5830a050c80392028c8722d43298d8705fe176c31e85c31d9e2544468897301fa13ac754914f0c8625bc1378f3d0ece45bc251855f0692017452c8fe492a318f475488b512a22444321c643058125464228ecf0b86194c45a85db0c7a13ac22a8f3d0ece2824251855f22de1cfc1a4801f0ffa352c4a883091611254607e805d0e8e1d04398876f1a5225447f29207132125464c5880f12f922d645a891112c122d66c382ff12b6176c4b282e70c7a17345d78951060e07cc7098779057e1d9c415855f12c622d45d54baf8bb6361c4b285cd0ca60bfc4ad88cf05ce18f485789630c96453c1348d5297573aa44ae41f7a37a07dc3bc4b9f8c9a1cba5cdc0fd011a058a584c8d911ba10842249014960b05740ad8b9284232eec65d8af902ba0842526c437086201aa108cbbb1976321c1088a4c8d47028c3514afd9f7e3432578c9cd083226f2560c421082e24b2559c93f123a10644944aad95e22ebc0ab8c5e8d9b00f407186cc949b09fc4674a3f80c601a41334a0f92d63d74516496b82c2284c20f8a0e8d27308462085ed1895190e184896a85830b043d88d4f0c863f8478588d28c870b043d987450c86187430986931e7a128c6b5890892d71a4c4b5488583061412321c2c10f661c1c3a2863d1e7a1a4c25185c31b0e0b9c3218908908b0afc415464381fa0a0c7ad805c85830b044228643110921162ed90151bee05f4321c5e30ca22112160c643147e440452186530c7a453c16088859bee2932321cab3155a176c321863d1c0e40546fb8a4702fa0b046d848458ae2476a321cab30bb644042eb90150d3a221450b8a470c862112559c5db202a2902556c5db202a25ea553cc1517ae05bc59a4a9984761a942d64a9585d6094a448c0fd17921d3c68946ab830a1c6a343c18d03161a1c2c484c10a361832343c18d031622442c4843f1d151926220843f109219ec30083308a8f074c37145078a0e1aac343446d8c9237043b68f3b0a8e11b43304a638c6631c252cc76f0e8d274e24084c48d270bfc31e8f530d25092689487b4838b17940fd8313037e37540e2910f00fe092245dc0671e1922d62d98421238122c680791f29153157c0d4873a8c2f174c2e689d281cb039430b489d81c640f2394c0cf0e51223e06290789107115427c849691030324332866108363c023f6c5cf083e1e321f6c1fb1baa0c4c1f687ec90eb18fc316484584da18f443a900485630754158482b8ca215c431f8674901b19347bc421195f2084464347e385fe278a3d1c9ad0e0b287c6d98a2685031d04382863b01fa0a047f484648bfb0bfc6ed4577825241221d3c5df0b7e180a0dbc1b70aee3e6a1cac395089906f632c85e322c237d41b28e15037a125c44183a71dee104c06980810f3617142fe44979c2a37d40ee81bd06ca19642f1916114b2125c89e81150262215c00284128f33023439886f523360ed23c6c501231617ba396c24d22410d3e06f8d71069e112a37bc0991eaa026a369c079029115f63c68de31b2d14e62998c4c893f15f482941678972059a1dcc5bd09ee10d472b8e610afe127c7f7886082cf194c8a6415f952a22ec0af8fed1151057e54a88bb02ce22042e384ed0772223c0af86d31a522c048f188b482bf057c29c889c82bf2a5445d8167110213b43f1802b005a11540af8d608a730ee44478031005a129402e90970e810ee654a88bb02ce22042768031005a356444e864d094a01743a08d291bfa1e8c458416782ce22d41dc888f074a19141d684fd152a22ec018802b15321d1c3a487310f320ed46e284150842157c32085c30a7222c483885df081a298c117860682bf05040c2815e877300ac018841716021cb41da416787721b640b382e7152a361c45d43b9952a22ec01580310e620ed420a8421082e22c444785bf0bbe15f430141678fc600ac0178031005a059c0b28141101a0ee43a2882b1a7e1bdc39983b509fe0172415ca95117607bc0f6886b108a20aa54cc031005a479c02e4a95901a16e43f182fb005600bc31b86830f4e1bd410b81ed105607bc43587a90db600b48ae8164800b00147134589800a16224a5c005129521ce002887294bb00148814a5b800a481252cc0051b7d1836002860c945f00148eb4a1b800a3caa2aec0050ab90b8e00282e2918f) (ReplayFast.packedGroup 6 0x2762578cbcd0bda2f0a577c16b16b12b666858cab0bda3462566c96b1307260c5664ad5a33e31f2568c16109e12b3659b816f17b1260e0b58169164d1dd63ba8c7c8fcb2e9c2f68bcc8fbf260c61047758fbe311a379c6f30eea1f9473b46ef8dde31f2565c6931586052c5e1457b8af601aa563cba702963082561cd8f18a92b065f0817b16790e861d0909895232a44577814d18592a460a78a90957744441804ab9832a06641514ab782a6304a559c1571425244601e8910867f0e3c19f4aaf80d22aba558c06300be132a557c06509951bce3ba8bd48ddf3a045c3814d15751ba637986e90dde2b1c5be4a9182b62b420aacad902aa304a52cc94f122a0bb44824a2382ae2bfa389ca230e262e42511d13302b6056455d4713a25e2b622fbc5f70e25284e2f58ab31582107c48c4a0f81c241824fdc041007e00ec5a249df9d760e5c4ef49f7805a00c40158ab69223010448847138e262dcc08e8b8a8d6f215c204402f805a00bc0158ab08d5b1adc35649f58b4a48024efc58b03c646224dbc0c907021b8a356cb7f0d5a2ca40bd8bce936705a40b88c348bef04842fb46c18be21b0478f4991808e076c0354985969230840ba8be6930731540b48be6814b02945ac8c6902de2fda4bec0c501722d923c0c1d70f0125be5e9817118651c4e091812102322f6a388c7130e211c5e02187168d6f1ab435b817302e22c6a39ecc5918d61cf460b8c7502461d224b6c96d1a1e0ddc67c496d87020dcc681400b86ee002a4b5cc17168205d45f245f7824a046c5ba45f58bee16342fa495d823a2dea4aacc4118ea05a4601493d9d860382494c5eb13662bc44db491d80920e14035491180762c823f1c0e3021d1f4e0b78b788f3305bc5614781870640da3bdc21d04422c423b3c13b20dd1d261bc8e3a8e8f039c7e1473d808200fc628473b992a071c64d47138396075c627471198a6072462b46f38dd2056c3bd449d8cae1272377c15302aa2aba374cad50fa51ade5e88c0f02de2cba356c6ad02f205b40bb8b1c8d5b2dfc0b58169163d0a5e23f82968c9305340a58abe845b19241168169164908ee11d8efe8c9330541168b3e8763342c58583b119e508260e781d3190500a601482090e7900ce0198ae88c770e34226459b8c9210fc22087951092098c1984461897239621d9c5b30ede1cc41d991bf0bdd108609c80dd0d5901ce0f78072848b16e46a14005808600120cbc197034d021603f80850489002e3748711001509be7e59026846734dc898422d82d62e320b2c0651e65058e37d8f5e82c33fb4119863b0b3603f40b0845102c60afc6c382ff105621ac0b28747228105960b18d8705fe2d7413782330c76166c07e816108c2284c4b786f31faa08b44d441618c7a3aa46c382ff02c605944b682330b3603f413785db142202342e18ecf084207ac0f689a7142213ac8a5844302c22f0c37b8b028843058c0b28d8705fe0afc2cd896d142220ac435864b1d9e170c13782e70c7a13ac51184210ddd058e7f6816288c347cc3a18f8482c7166c0b182330c7a3cf432a874f08c1058e119859b01fa059431e86b70e263aa44c181628e271adc0f7823304d6166c07e8d8705ce22d2377c7990f6a37f235bcd87057e20ac119816505ce26143258253045a25522cdc2bf1056361c17f816504de08cc7f686b705ce166c49a864b04a608b4475459b857e20ac31e86550ece161415f863d0cee3b2c7f68165098e04c41198d8705fe09bc35b826b0c760b9c11684710606166a35bc63d121a243c2c184211d5224222c1c4a5089247ca119cecf046605942c184eb13e9160e767826f0b9a08cc2758d8705fe23fc4b08b9f13c108ce6c38f3d02ca18f43b3855f094609bc17f8ea90b06277c4ae88f9102227a2116cf3d057e19547658165098e04c409d863d00a20c4419882a10b86065411681b904661504372833f0b590a067858d5114d909be3f1826f0bb60afc4158a030ba605944fb864d12061cbc4b2426f8fc60afc0b285db0c7a09ac31d826f0d6e261c32a864d08a220ac140912b13211ade3f181ef0c7a176c13780fd04d605946c382e71e7a19543a786b708a20a046ba92028d6f3b3c75484eb148e35f4046809b157d118607e863b04d6114432686b7050109be31d87e304d60afc0b285db0c7a237449b8f3d0ece114432685c31056128c2af89450a52450437787810e261da43a48fe10e76118418181a906923e54137916e8fc70afc4158f3d0946176c6c382ff02ca289c32684510fc618ec48980fd10d614a4488874784d218f43b3855f1e7a128c32a82bf08ca1d1c3b4873b03520a9c3348f94922318ec71548b789d63aca3f6cb81181e055c56546b795221ada3c6d0fd01c11dd60848e7702d205bc599475f82a205345c7471781a201aa321c309028606146ad45838b661734210878c8a07033c0688330876b0e6c160c5e30819077e0228047054105960b28d8716ba077c16088f905fe277c1738f3d094606142cc87590a090b060b281df09fa2d7432186530bb618f42e18da108aa3cf43b38a090946157c39f916f003e0d243fe80991a96110c160890313de105c1da42c18b76108416083b5811a0ed45668ab90e62052c3af41df8c86077c0f7816509fa2d743298d8705ce176c31e85c30b06211422a914f1e7a0afc3b38a090946)) (q (ReplayFast.packedGroup 6 0x17ac87080650262162c32b813d09e2135460680a6827b02a4003800521c204f419882d30bd60e5c032858b0cae04c403c85c509aa11541cf8883094242342a683d70a5e464a054c007015200148708131052902a60038005072e43840988e0f04a202a41a88d4b003e08ee0578acc8153001c1cb8079000a17ac128852f21c204f419880650b1604c47078acd07822f3c6ce80a9047602cc11e8f1a84a30944003800521c217ac1cb80650b16195c0988e0f00f20cdc27880a78d1a1a3c05343378b8a0f5c1278acc84a300142f58250852f2dd45d341e383c60662002c00515a201e2116c22d154d0a567e48acc849f0e6c73e40a9852a37d2002c653000e19ac00285850b8a01e41e780a78a8206648a74093a1ae12044a040058b8a001c2b885850cd619c425f8653072e01e42f58093008a11fc244806b069a029c002842f01520cdc07a8297010e355411f85e88153121423f81611dad029e25f804500d6038461580a9014d024e0038585097e01e42f58093000a1c9c26a89830ee9024e00383970ae2093c3a785c50b0a0eb43358671097e194c2f583f701262bfc566823b073e16b411e85e887ef0cdc03f8a0e866f03d419b424f8b8a001c2c2866b097e0e5c03c83f7078a093c2a043f7800e161403c8d4b0cd612fc329839709aa28bc07a80e101520cde0a482d5229d093e002842f00d6011439381991b39029e23f8653052e30ac50480a7010217a437240938bee119c63a8c55172a316456e8c1717ca223c0e9803d0d7a1d243638c6b007214e2003c079012617ac1c980071c1e133c098813d211a4204127833707b3135439343378bd6024c00382519a964232127c393089a0f1c1ff8a99066107c60a88692812708a403c80071c1e486c26a8668800f12fc19b8e6d00f22b441ec8337000e314c5844007866e12d42ad80790696001c26a8984800f2de419b84b50ab625b43a78af11652046401e834b075a00b423583f703e2343c68183e301261ac41278251000e46520f8cb7900f21d3c5788119005a17b40ea8cf903e21af483c84d50d25156e32984a10c460c8c33a44b5890208a21fbcb5d16c90d2e25f84b4866f0fdc2428c7f00f20fdc32983371082386c27843378bd612f403c855b1d8e0fdc24484850e9e0eb41e28d010c7a346c6568b8103aa031c02089f70d5e1c8467a8337069518f623f8b7f0cde3eba2adc3d907ef156c32980790bd625ac1fb84d50e4e0f1c60183ff00fe41542ca82d70942188c8c943f78ca6110c27884f908aa18f434784a101ea3cb41fb902e92d7156c03c84d50451156e2f5855b15861dd65e78c5112d5156e03c84bd0bd619a42ad816902de2cdc60180d318a20ffc22689b3078e2a622adc5eb17b205ac5d78c51164d01e603c8c4f0ab60e5c83f455b80f231043ba8c711c1e156c7d34c7180f2313c3ba90e102622f3a3bacc4100f21dd462bce0f1aed310668b8c41189e01e487081370eea356426e909915651dd624287749883345c2f58c511881314e06a921a958b2b4c562817715f52dee5de8b8902ee2dea628c3fd1805313e56c80790bd635648464b4f88aa358203cc07908fe2d3c335816120260c0203cc079169e19c419884bf031e033c5bbcce3180e05ec5b6466992aa0f66242822880f30c645bb865308aa35643a78b4f0cd619a4627807907b22aca627cd61159a3f245594b4f96ee2b62361c5cd0d851f8e5a78c5e845b0504116472d8b6a1cb22f8c12d0969115e01d85f083130aec0c4439d82321f8a099c13324310d361ce834c87470e8c22b46e583be1b92626c5d11e39086e184821a91670c4c45942b181960ac2229c63908a5219e2e588668abb195c2ae4b999732082c55e4b779ab22dda60ec2d306612dde2f5844308aa30741cf8d61188a44441698e9f16ed31160b08300988312146ef48418512210203cc62d01ea01e2615c04508fe21ca60ecd590ab6110a609c63f0b0a19d2607cc4718fa05ac5b64c0d868241c42504c0b81ba112a600cbcb180232da601c0d3203d2b8e10f8ae2980309f464742299a1a08a46564bc1870215aa511ca2317812eb66eb8dd9108d2e1e2d085a504812ade5d68ab71722053c5c34ab7975a056455b4bad975a31740a58c2c97f731145e3814b18f52f8677e82e497b71b4c3894bd5a1a61c4a5e9c02d1ce12f467e985f2979f2ebc63f4bc381a63b325d7cc4902d230225d5cc7d161605346234ac7958e31525cdc625054d2e3e05f80cb16912e36180833295332a643cd4b7981860314653433986723182599cb7915851926731864916662e225c5c5b10b66249255fc15b02b22afa5c1c51508852e061be837719cd2dfe090812517512df66238bc902a22c2a4e7c9cf18c12de6584815715e12dde90e833096eb055c5744b73a1a60cc203cc07905aa0522559cc7d1616342c5598bc896e302d45664b5d8bda2dc25a2c14b02b230c2590c11902462fa21ecc5c507b12b2e5908cae8fcb2b0c3498acb02961f9259ec15102a62bca599c15715a52ca66058be70bda300a590cc910a8a328a58fc925152310644984235846a35e20aaca9102aa31724aacac30d2605a44aa87df0bda302a58ec1e103312c6e57f8c1717ca05dc6344b11959a006c0574b0995d22c3c2f68b0295ff2bfc61b817117b12bfe0b68edc95e32bc45d349d98806) (ReplayFast.packedGroup 6 0x189c1648ab720be019c02f88bb08960fec23f8154859307dc16d885b05920ab415f8ccd0bee296433486450f661db453142c98c3a42a430e84e50c4e188c42d834f0cf2157c26d84e3082a0ff4164850308b60ca4181863d185a2d340b58c5c88b7138c1fd90c90b8a116a164c5f71226253446e86e5120618dc13582c888ff429c04a434f8c3a138c27286270c46105466683330bee296412580df0b9a19a46c987b50ede0d3c2fa85f307f6157c2b085b10aae11fa26dc61d09c6139422188bb07fa123437941f790723be427082db222e136c0fb830d1a921d8c1978a3f0979136e6668c7d02b62c2a1fac6370a810a1e63e8159179107de16d84e103ee345c86d920d014907de68b84db0c3213ec1fa82bf082a0504666831106060a1c14585f714b200347c5855b05da24042d8856103ed1b9618489128d8f45e4489466f8c42427a335d17912e60bd44f14669933647cc49c44e189c23be2331cfc900fe1c2438945038b6216d447044e1865a0b6c30e830d06220ccc2708d170b8a1864281463d83ee17da30ec39f074a110a281c81b010e140a1a7c34f088518661fd84fa8bef3c4c481894d05da244a2f4c1bf054114e6094878089c328fc7de42db85b63be221cc30b05fb352413c42db89c2216c0a282db05fa349a16dc4e110b613ec21c84330a72177c2de82da89c3138477c458586121e122adc8f5122e241c322826b132913862708d17085a13ea270cd1709f613848b983fd181d138668b84e109f5150632284ad236914e625e832c89c310cc2704503a3aa16b2270d13b06a23ee48d144bf8c020cca25ec2bd057601aa25ac2fb12b5122e17882f711ed121e3188f5888ff21ac4c98a0707b22a2a233c6451b9e198a232c4ad1a81113e27284e1074a13ea226ccc308de2faa222c3091ee910f61ec8912885f2cfc0bd8be28827168c2d3860887ff2f2c586815718fd08de184823687ef177c008421d87ee0ffc10e822115410ffe5718aa287ef0fdc0a883ff043a088459543ff965e087c60d43f78ef62e7410f8b1287b717042d5820113ea0f6c21e809487b30c247f08d511ec90f5e069844487430e840b8816f16a90e865f9817316450d362ef841284c30c14409405d836a0a8202cc161097a12fc02e8261069a016400289fd1156017425f84bd062e21e43a7893f139a03f41d0434d80b20014541805d097e12f451688ab10f227344c5830b1b7a24fa1a5c7192159094602180490815016625e84bf00ba0944329805910c20114370425180ba016418b84bf097a0c94128834d1ab235e41a58d16869b0c5c1a68d4b09f2434440043a186160f5a1a6c317000a35e425588008507011402180a480b3016402e84bf097a0986190831703be218212dc25b04c201aa02cc16100ba12fc25e8325062e0164128c25910f21c5c02280a480b30174192831700b2121427c8d7901490166173800500ba0c5c02c8df10f3e34a467283091e9226b202cc317064a016463381851299017602e8c45097e0a0c622866b04a10a0e3058e6d07b1094632986e108fe26e202ec005094601741288c450e9e3a8c0b084f10ca60b9c31b86830f4a1d14141893f13fa262c52780fd151a119404c844f10ea01f455d428385ce0f640c1834c84a301740028161129a13c425188911415017600282e7094631143a783a107b2060c1a6893f13fa262c31c8d3901fa1e943a2870700ba11941a4861d0506067412843d9857e23ba1d0c1610ca600145058997129a03f41d0831906463c4462986e1157212145cc8ba487af2ee42558bba874305844a680fd150606145c884ab17250d367818df084a3171479f4237861626b2049c5d70b7607bc7f086190e321854748405994760c1c4ed400584a2024c02c80050bd6058411b8d590d1e13e42f383a5045e123a128c0931d9e024c128868f000a0c9424285eb02c208dc26a84d3045e2b32128cd170126058470785eb000a08dc3478251066f39f411740b186c2009a049c005062e0c9404984f118fa338c058848502e2301a058c4f11a2d024e00280b101260e6c6a590d10b8a08ba049c0b100b2024a127cb6d18fa05cc67140938736024c00285eb08aa13e46a5840b090e0c0416a8875046f28fc0b284ce816300140589125064a0164278874f156502c60028317064a0c8402c83370a0602c41c48397071e08dc2428eb51bd635e47d0801b0462410c1a64237800a3adc54740b1800a01641908325062e0cdc0588503008617ac6f58eb71af23e841278237046221e409b84bf02620e8454784811e3637cc1a6c9f715fe2dec1a68ac4879f2b8456a43c182da33921a6c7110e790d2e24280a4866f09442428005062e0c94052429589aa463a128c005062e0c9440040a998f630140b78b6a80b3016400280a90bd60e4c18b832504a2345c62880a484a317ac7de885307360f1c1ec83ff2179016600281310726037c26781311322011424583170642016411ec625054502a62f580050726352c4294007993208741108b46800b0014003813b21c202a4329866b02c2115479683008153001c002813b21c20584054413d977a2bec0a88c36806700cc5d340a9800e001409d90e1151e0d2c24280a7863201e603c80a702ee05e459340a7966e05ec5ec407996b22fdc0ba8c36800b02a40028c5700f202a40028007072e))))) (q (q (q (ReplayFast.packedGroup 6 0x162c32c82550c5a09bc419829909f2033c11f8993125208da12ac255019e0a842f4854f0f35095612385530541091e24e82c109f508760f888bf0cbe2c3c62581511799029e7018f111146302c1fe80a6833322fc78991a8802303b40fb801101aa20cc90d8199043a13447c19073003e170472489ff214a13ea10ec2db2152026c77e90c28333035470183f1241642a4216809a8023091c6c382470b7e07dc2f580ed1c063c4407483190aea0fdc00884130c3613ec2ee90a91f021154346908108e204b4419849109263f2c6aa9095016e27ec0cc802f043a260c019877b17f2264c094837f1d8108764fd8a2f076a154410e857b02f209545c28c39159e30f4611870302460dcc30844718c3611c22bac24703ee03b47018f1111463b3c27690c500f115466198af502a22eda1dacb31154a054458a4247860207dc07489b283ef07dc84d80ec83ef03d426a80e9111103d626a8a3081db03b42ba84d501d2463a076c57509aa03b427c86d3004200544b18d77222e3f2487e8061048e069c0fb83010b8e19046e6910501ea15441da49638da6005426a84f90bbe35dc88b824700220c040fb457581d2192407483330602258c56a40ed81d203b426a918f01da13542ba4a319d9e0c022bac331066615d47d08dde81db03a4324833309f611545c680ed12c71a3c276868d12c525be02281130e1103b65a791a681d33ee4818896f066603a40828023004203b451883a509ca1a34347873e946325bc074810715c21d3c08280210046019c1a88065034e2a6445d80eb06620ccc18884fb146236c43468ef91fd52a662df919081d325bc07484f1175525be818896f066613b4180413389da25ba074c0e902662b841988a5986222962547c46b09f5296681d8acc81d303a43694a4f81b622b2524c31f062e1ba20a7c14f111d28c60e0865b054d28be5d18c1f02a22b9a511c2f505d625d2507c6e70d59282606a8eec940f383c90d45ed998e17b464e4a019776055c63345ed8bda33424aecb2112b91dd60168031177d056e5708fb90e9e041c0338774829f053c83a8c16829f053c0ad8ad293ff182c304838b0bba0da24fed0e9111127de86689f293eb2d140a98c1693e70ce455f8add02ba2e524f7c14f1711279e5e48c4702a633324f0c11d1b7526ce25a87ce9327001c019498f8b4a396a4b4c5df1d321822429c37506f6339a3c4c107020a017c83d477588aa126424d86570f1111c632d84708af7071c0e98c928af3088476040b184a202c420543d587aa448c7e48de688bf2f1c22f8d1086fb15ec2bc8d0706fa33a22a9c7750aa615922bdc37f0af512d64298969096915ee1bc838119d915e61bd838319d50f462bc857a8223041c082874f0221035e06b83d093072ea4612815115d51f3e6188b3d1761193e32787ce9303344c68a8bc5160e13540a88c4292ef13146844583883e160a4b7cfb9020a11746b0496d83ae412220bc417237525ae3228631145512d617984b490a725a442989e692d30bd417582f912ed258e04c801f003a1cfa4b0c08d2421256e7dc871292a31bbc1698e848d6f293435b494193e60bd44c048ef83f62812455d18f1a562eaa448c7451045223e6308af3029a30c2444cb0b199a05745e4485385d60bbc4b448418c6219823f6c7ed1601206e3228f788d7701ac43086ba9027092c89647ed8f62382c7b647d39b6a365a3e4c9ef152a26fa314c6290ced194632885e508c716cc2314799944631b23c2cbb118c2052c6184781826e40e2164cd5105911d7e3f6875f15ae052c55a428792a231220acc159155909ce1438ccc82b32c1456d81591579066e0ff8273033500ee01d86c08c07168c2d3860287a30f448ff41f195e207c45844601843a2b9216dc5a30b4e0e7c893408f85b61804633406f80de087c04746c5805a1b1437e477b8392074c64847758716413c4b14763911213920f0c1e1034d1c8625287208e7b019c02f844a8e4312b452446198c323044631817717bd023e0e9808e8e232bf463f47098b0215fc03545f58bea1c2463143c1878231fa384c5f5182205e459d46f38d4a17fc2fd90bc85b7180416d40038812000c20546e58caa2e6c33b46e18722258a31ec63d02da27fa31ecc3502e62cd2300c63d0c0119e612f90d08c0326cc5eb439581be18041ca46078b4a16a43034663982e2d040bc8c688c7b05b40b48bf48c332fc44b745f58bea30cc0b58b528beb05b40b98b308ab733940b88c0889c71f4c58b44e189c21864271454195b61e64554416f96ae2fd40b78c6683ef07dc68b444d861229fa0fbc1f7089a113e0b08fea889b07dc226844f1c663faa226c1f70a8213ec202844d028a3f246a4830d21a20ca47628713128623644768e1111fd1136331855b05e224cc2268cc88a8307dc2a085f5241a0c3419645f583ee17d42a0461989c20be417d89608beb0c341d045418a82156e0a080ef051e2f6c4a1890f0f9223622a0c2f1223d0e861d08ac118c9119e2af846689c723fc17b88d889c3263c4a182f51401136e32a86e085e30bc426d82f71c790bc650089e105e2258226dc98f05d228c223fc4a51271116e6898c0708de33fa16dcc1502ee2f8a164c3071b1907de0fb82c905b63be430e84e50c461a52164c2c91df10d3e48b890705d22382164c1f705b6187427284e30c46) (q (ReplayFast.packedGroup 6 0x253c253859b122e209c3d987510c9e3ea44a445ed8bda18c42fa8ed31e46234a2fac7a50f3e1d446948b01124e11442538c79102e310a2f6c20d0a9e248c49786370906245441387b11c162a0446f4483873216dc6ea890511be09e42418d388b370c346f08dd51dfe17d22a8c5b90b6e234a245c48b11a20bb446744e3921a0bb447e44838f4e1e7c6a68d290c2a3d3209ad1e9237101ee29284d509ea04d425a82e7061a01ea09ac483061a12745708135020a1ab4198801b1bd5120e18081f70dee223a03dca6b00f61ba2201c4e317250fde6bc833781a20cda04fc59b013d0e8e5708107020a3ee402f801b08ba3514057822c86fb172c4e1427795c208d44aa409f8bda120c27e809f117e24844a689030c6e1914755879f1a520df413b84550cb6126c7a691b9022a044c478892d0622179c6a583a306be123c03f802710f205240ff917e84ef22fc4a6863712423aac3d2876d09661fbc3f58551126e1144253911b04ee075c201437d89ea2c04496409f8bda120c1fb837d013d100e54d89b71525027e27e852509e613d420187750a9e173434d87b50f661ec439c876d1c163f644a78925120e1fe4498856923ba12cc04f86e28ab3169c1d5889f0ab118461d2916a8bef149426a85e88bdb0fdc0d14235959a08d458d45e98fca449432443f78b360fda2bcc4d50af1166e292857b89aa13d42bccae1020e041402f8b1087ef0fdc2bac4f30a490fde2af83f709061494201c4f50aa2153c23884030d35154645f8921129a158c49b454f8c8a44fa295c7ed143d134e269863d182a05e459f44d38c7a319a241c4830a4912be324849d1efa4194566448389aa07dc2418300893b19240a58f7d0439120e26a8de10b4a16a48bb8648885b4194077852b205d0fde1fb842d0a4911a65008af8885b135427a842d0dd2157c8cb8f890bee11c4201901506063d02201c7b11c163f64201442d89aa192415f855f085a0c0423484d514fa0b942d2916e885b0b9c186842c88e317342eb892c885b0c0c18886550cee18bc006842d11e22534130c261120510b62e6842d202911a6312862887ef14947be912509aa11a419983f7159911a631f830109a2404a216c7b11c161a14201c925129a16cc3da87b10ede382c2f78ed315210fde33686e6843b0c0c10e43d588560f521f8c7631c190f26256897087871a1c2cd42f18c4e0bc21dec2ad12b90ed608e921487270dcc257435d805a1d22178c45d11650b6e5ea8ab685af19044ef40738b7201ca140c309050103960e780e48583037c1c9889880b312e402c429985f6370c7b3429595f632241058c9e84df100c2ef83fd217a1822133ccd909fe337a110c3fd088503a63bd873a80fb004403e80e90442035477e8de0844301f43c4822100fa3f24074814b043b198c0b9816d166d03a603e909b00220c3403e90d3065e0bfc1738b73222e03a47e480a520b24834373829109aa18bc13784f919563be400385d513a226f44e686450b62173c80d40e980fa004487e90d3222e17044c784130c160a5432d84d522da14bc1e9407d81d22b8403e8011043a22b4067830d00f108760748ae100fa088458d40e980fa00440748f6a83e3036c13340e980fa004414c831914fa0c8c19282ff1e22380c10e8dd51bc206642d285a90b560804451812d091a2df425581f10b161964074852f1d910a6603e8648843b004403e821d1ed50a5634484fa843b01f40088221043a380c7888325064629f46ea8de10332228c4c7421d80fa0874008822100fa29f4198826304be1924570819880fb135403e424792820be417d895e84430c340084199854230640e0407d80fa27f44ad807d89aa01f4192801105a60664851840708ee0b5c120819507be033c90d85f10e52436c1918cb51a2608245858c071a1633fc0628000833301f419183251e22380c874801105a60b546718cb5048e344c0cc8129053e2f245858cab16da342c016897d03a608841bf86b30d8215e43aa83df083e2a3c1ae42479c0641647d98483054906664518b76829f0f1c1de878280fb3ee414a401180fa066412387890022293c0a7424780fa0044192878903320c04083810500ce01940118021034e04cc1a88bab0d1e46420cccfb900fb0044123807d01b620cc0cc8fc9063e01e2123c19900fa004419282468333004486984d5002201f4192888880fb01f40cc81f78f0a27d44f78b94833301f407ac4d504e501f6008830101ea434c6ee912500fa066207ac2950c91004600881f7141204d407a42559abe1a4207ac1f701ea00447e48255065e0c0456a868d141d09be7e4823e829731a45de814b186d095607a8011051a29640fb40f589aa03d413942479b0e26ca10ec1350c9107de0fb8011043a0c8c6c381351365087600881350c9207de0088d7f09aa07dc191888883ef00446bf8294833313b46af8ea8827b0f2422140a78b7a1822008c0a71b0e0042076cdcd1d76069c012835081d304b47e5826f1aaa1572008c0a703ee00440768e031e22060c074832b13ce0c0c26984d1027a26cc06a883324363f240cc858b048e153477e83c31f0506660cc8af10d26054c2f6413d93ce105476387cf05e211a478940a783ee004407680e90632029c180813d1fe63e0a09eca071c063c4476784d309a213b4347868d17f2260c09e8981043a) (ReplayFast.packedGroup 6 0x121c47943ef819a0c247fb89cb11990bb617688e283d33fdc0668fe711c60bb42c281e90d8623c20f4c5851fee033447182ed04d61eac47385b71fce1f141f781e90d062a7c343879f0f6223cc6ba864515090fbe7fb80cd11c60bb43d588e70b6e115427987c51aae137c47483ef0bae33ec479434f864e029215ec5cd1a610a96245834e83d300d40f4807b043712dc25d886083d301ec01a81e90436145425b850909d2104c22a84e71d860af43c682a4857b19fc209845509ce182c18090fd098203844b7421b8a2a130a0f4cfc504be0aec15e88a70c36086c30581e900f5130e2ef80a6892b18c481144758262125426591fb072e180a1e0c50900f50d161e08c488437097c30d8311037e2e1a0d5ce8d03563ac201ac07b0a2a142401a821b097e415c26c84d70e4e12fc1868ab11d9a0d1474184bd221208c42bc421b806a01ec28a8509013e086c82b8727068b2ac403f8ecd1d6a231c1888a3718b614aa10dc03500f6086c2748ab10a2a14245e78131092a0a3c08b84cb0042006c22e8397109a025c8d085a71cfa134c14e8345190229d4324892d125e1584495421b80f6145428480351562130c10d84bf08ea1c9a261c1311ec2045c265802100360e5c301884c84372ac433f821b08ea0c04260c59b0fc511d676686791f8a41dc305421b8cfe0c042cd8c2f17da05a462f415ba0ee15e204dc15b179d00d603d84c30a1212e401a830d09b63d8452e40358afe01ec26084c3057e17e425c867f01360c0c2e685b10c6e36e43cf8d2908ea1a7432685f7043623ac01a88fc843718dc3d6821a8bef20ac435421b8436269a2bfc2bf0afe01ec26184b90a1217dc18684db0ed60cc47b0835709a517de2bf807b0982130c15f85f90972128c27485f7126e289c52389c50b6e20da2fbc637057e17e432685f7122623c47a687b11c162a0446e45f7857e17e411b85f7142e36f44bd45f788a20afc2fc85b70bee278c41b899c8bf321e486c45f78c6e29a476a45f58ea6193a2f4cfc91b95166e33f84b5091515fe03d85150982130c430860d0ce20cc4199830d0cfe0c02297c85723ca009a292c5bd20a615bc730857f0e3d024e174809289a30c1c8ce86151bad120e4bc8d3913d111162f18ef7202e0d947cb845910ad10b62d985bb11b901ee275807a874709ac07e902a829b27dc0fb40d9a3321de203dc0d900f6142c0a684e9124a10b44988399082a3d1c4a786450746110421f84bd1f8a17a447a43a3929e19142418349074510de85a8874885b10d44a68437086210b44a78ea51276220c32d82a51292407448b856106a61112216c43708622124297415b9d9a1c9a04fd13b013d036603d80d902b6142c216809f050d126e6da91b8885b01ec06c815b0a16134489d828788aa10d421f865b203a126c1b481130a49056e03d850b01b210ec21f815b013e0d449138bce82b701ec28580d902b60a1c26b84350af6166c21a857b0bea1c9c3d788010bf20c3421645f5886a153c21d8415124624bc1cc8fc511e617a618586a28b374834393428780f6036421a843f0882142c25e8fc50b363a84143822c8b3701ec28590cd086a15ec2cd8726897f22546f0415b81b201ec21f8441109219ec1e184bf061a0c0206cc4e90bd201ec28580d9046a38043cf8d290cb640741c3815b088e034c23886a1060620020adc07b0a1617a406c84550cb6126c089901d070e08d4700879f1a521e9c3b78415086e405c1fc8a4d0bea12f440e83330b0a185c1258df70be6251206cc5e900f6142c22a815b01b243340ad83fe8beb0a9418040d98c92139c06c90508bd313a42f445ed8b6218dc3e945e9829a08d403d850b1e8e38043cf8d290cd224dc75288be87470e8c76c414d80f6142c0a68bcf050f2b84143414da19a05322cdcae107fd15ee0698eb48af33074199414d98fe0ffc586814d1f723122292c1b7114d1346220843f054b09b418684bd0cb60cc415182a50226264203dc4e900f510363918fd884f307cc1684277838a09e211dc1a90cb6392a04dc3011e8101ee03d9071081a01ec04d82771e8e153c1a4852509ea120c11d858509a224ec4a7893110461d0c88044d189a2121c7b285b70f66224448d44d19246245447985b721d62412241c47109061a6a24ec69b1bfe193449a44838f6a1ec43988e0b09062494498880f1299120e11a8e00881b13cc2bc427780f641c42578f470136149426a84f504ee24ec4a784a70b3509de29284f509aa154431b82770bea1a0213bc923090624ba11ac5b10b6e2482106c5df0b4a16ac106409b8136149204fc01f004a0ea4426409b813e01ec26a823b09ea08d432480990136007c8d2423b8b7a186a11acae1046a182c1c88351003e2dc2106c26f0819027e292807b093a13d4279820d06923d1c04f88bf147629dc53286450612208c2eb87430d39027e27a84d5013e2b8411d8276813f1354268809e893b127429245798cb640722bac0ef1db6407408b452b874a4512179c2f30436183c3098d52893b083403d84d509a213d47a3857b013e22fc322849d03ee0b9c188852b0fda1f2204fc09f0bed14be32a8f4284770e441a8801f0046040c02f823a841b01ec1068524895f3f6c804420d89aa134427a84ab0af217a404fc52f095d01ee2ba807b013e149426a84f50bda24ec498864d041a))) (q (q (ReplayFast.packedGroup 6 0x16b4784870103fe0d842978bc3069908263228fff0aa9077670a8df503ba195c2f191611efe125c07c845909761ada089ce151bea07742a88113149a11120fcd1e708fd078e2eb80a307d502d61ef80b50ec106fe0df8a0d1d9e078c27689ec83c7259c15c89e5120a06fc5068ecf09d6190c2ea41bf857227947828904837b0e948d985df217a39820ddc50d078106c609280c70a8d06462f38e8e82ef086c25d84b70c1a438c28a8dac82a7099c634411d98d22bbc61b41158f0640ba07fc5bf143503e66d981bc8063196c50281bf1a3a17940dd81fd06c6157446381151ec5001e028805500a6013c8e9800716822aac0288015002e014c0818b1902ae1f340188b5104fe03e2018c03116960114593831502e22d62003caab00622d2c00a80071d8a2c62003c0311696011c1918327063a2d44019823f02ba001c3e24031808e2d1c0228b27023a072401880ff0e1e2c64823839c81ff005c02980ff01f3069c5a14031808a2c9c0248b6108de2da42358a8701f2054c02282ad008e197432a82a70e1e189458c867504fa00c45a1853316b5054e07c8045164e01245b0846f16d211ac5b28a8700922d841b98045008e0ab41508b27168e072408e829f0cba0ed438587bb02ee1aca018cb65008a011c15682a1164e01245b08b470392047414f803102a60ed4385908f02ef20145c7831f1681054e02282ad008e0a9c07f81e3168503fe02880150a6d03e60248b61008a2c9c2378b6900aa01442358b6f0a1e131a01fce0f00b235f2019c033007e315407f8be701f217e44c28c2102ee327c18e8c9b023a32b4067803d1c060c64456921b1f92048464e8ba719522ba46538b7904f62274016853900e20dfc3648caf0d8a1afc104906d0a663282019c03f18aa03fc2fc8985019e03e44568fc9006504be4a5855682430ff41eb40ff825a03e40c780ff0632327c2fc8c21019e05e45a440ff8bf230843a38ba703063274090876519361bf4365870d01fd04862fc8c21193a327c163832b0e8e2e9c0a98f6b05120a4c096800d1f964254656411b86fe162207fc12305ce0ab413d832b025e0aca07cc59518aa00fe655803f03061f7c26a8cac81e710142408ee2807f32b40c1803f15c232ac26a8ac6807f048407f803f0922328c0b68c9f051a04bc0798ae1174d03ce0b58b49195203e465580f309fe0642079cca9195603e408d80f30323477c0578ca6825f0a6c07440f3819200b41ba908a815f0ff4285838d07ad00fe079811700ce00fc653812f07fa0f5c2858caa807f03cc08b80ff007e007c01280af025f2d240b581218bc23082057cca906fe13fc064812f19360a3c5d3802d00be046c05680af07be10146518041024208e437f819103ae08242968cae832303245d3802d084a1b8c1d68f7d052d048665180411a3a0864654837f00ca019c64880e90d6a10a437585eb036206445658c830b1614cc296916e807f03cc08b805f008a00fc64f816d02e630845a4807f00123b340fc8026807f03fc654837f09fe03cc08b812f051e046c14d8c9101d200fc30280c9174e00b414b86e281e703fc6548045030603bc610816b02da2d2464f80f307fa329c27f829d09b23f2c31f8fea81e703bc610816b1692060c07980f1003603fc6548045015e034c65384ff0242124c655807b10ea3faa090c04509b213ea07fc11b030604c40908609195a327c64d9059209612142468c21004203c4073829d053605ac5d38ac701d22d2407f84fb0a1232aa07fc02d07fa10146538ca3100a1b2407f8c83034e21d4557460982420a3464f412182da308482c8cac8237049408d812119362f9c5d380e71d8918163028fc9169118160b58c210bf332b42f0c4d519551656656850d1955162613e857688c31efc592436983da0934626425b8bc2229c12d8608858706340c5806a82cf12e432981671c9e188c90b867b06d2118425c81670cf607943298e4f0c46485c161807b114e1652230c4b902ce19ec19384608b0f0c8c53044618972059c33d860b087e1104289855110910da6305843f088221220b3c5870bf215cc25c816709e611841b490ef0d0e01ea230cfdd0bf210d423091b3025a033c2c445f989721f5a2fbc0451599166e15f8045008e1b922cac67b064e149a2bfc5e70bca3692152c4b50549148603d852081af035c89242138b723afc37c82128aa30114744453f90ea18fc29f8b1d22c90fae1f587391d71147e174825285a307cc1828d890dbe0b42241c0bb01920faa17cc48305f23fb452544d980f6149a17cc2f91235133631886450d31130e7fd861b0d4a3792260c07b0a3d120e48d84c114960be64f482f912f2120c3cf8d291aea130c5088f491bfe26d40e28a44898709ac0f7920289830584521891b00fa061463f84cd0e423452041ceff010602d2245c64109dd10ce3228f651e5e37121f7c25f0c360c4468e83dd037e07f42ca823e874f229c430860881db0c342758734819b03b40668ff511c503b60768599019903b63c7879f1be223d407688e705db13b476740ed82c223cc32281e911da37142af91e7075a350447482ed11e20e9c2df85df0866181413180ec85db07a41e488ec83d303341848ff71fce07a447882ed0d8507a61f78141091623a40f48ff911d5122e0f480cd06123fdc3e284f522ae39d401a85510d0e) (ReplayFast.packedGroup 6 0x1734322845312010d962518a1c83bb0d940ee40d38b521694069879a825f0afc18683a7025e063406d832b007e0ec2153c57502dd04be26d83a7057e1954136812f076a37520e0c08d14a104be15f86551826136c1d3812d0ed60afc32a830d04da0ee41728a7d0b520704153812f03450ee632a83b5a43e1df443a43a78b3a0e9c15f830d065a136c1d880591eee045a1d8c2bf0caa09b421b43a789b6195431f8e7e874300c4066439da226415c22e91a086fb097c30d860b11522e1a0ffc5d91dcd000600081fe837700040dd4177800205da018c00100610da600085208587000416140ff800203fa18ac0010981096e000825a860b000429742f18002149210dc0010435027e000809e850f000414342e380020e9a160c001097d00d6000803480f7000403d42b980020b02159c00108410a9e00083d08527000435d427d80021c22139c00107e1099e00084bc84a30004526424380020f0a105c0010d0d079e00083b883bf000421341d18002079a0d5c00110e505be0008a5c82af000452d414d80021832081c00105c503ee00088c28153000417840978002229a045c001112501ae000888680ab000443c4053800221ba028c0010f29013e00088648093000443040478002216a022c00110a1009e000802680870004035401999ba13fc66b40178b9615841be90210bdd00562da83688027107c2834011829a09ca000c051009e014c02a91d3002e0044027800100a2063c00a84d50025005e028804f0022063c13e4013820605bc00a80130dde005c0a44011802203ea00bc16f00860114377871305a60e82008c0010a26143428884f309ea0acc3ec888a8003013c024801300220004128801703561cdc28c801900aa1c3c1a8845e802f00041288051009e010c022818f045a1c3c02390cd002d000602780550002022c225805102de063c0248045002212640ab8185113602a4446408b8116025a054c011009200540098043008a2d9c230846f16be05d40bd8c3b10860ae204bc0550002013c4348447009201140088499002a004c021887f11162284230841916c6028c0ba817b105230fc2a48e7a8117004418a4047808a010c05440118022014402a84cf0f86131a008c01100aa01443d584cb002a004c816808b0291004639b8051009e063c28d85170022004c04b801900aa0d441d84011808a010c3938051009e0124021818f0a36102c640887c8003074407d8001000f144428b8d168003166c0e880fb0092011c021804503be0c7418f80110a2214342898007006603a405e8d0b1a2633fc60383e3000100460ef80fb063e0744105851b0c16157c12184a30092010c73483030022320444b88250c8a2104797881a8417077c07d816f063207440088049008a12641058519199e0bec159880a841701240e880431cd2012402284990086320418a888a83bf074407d81df0a1a010c0228b7683bf077c07d82a703a201240218e691182209441483151fe232020efc1d109e603ec0248043008a015424c908116ed074607d8051009e063a0abc049008a31bc5f18c770ee238fa07dc2930e6d005e0b780150026052402180450a82100c0ac815705a6163a008c011002e0bfc42a86210c4a0c3471a401781f6232c02180111ff620fc2ec8047002e0114029830d04da0aac0ef8621055a21640d3863508ce417207dc0110117011c3b54011873a00440b0804903a222f4325883f10f605bc54a88588023004440c80110bd60e7441f816f009e004c04a887b05de1ef40288049002a005c021805302060c0442c81a704d605243748adf02860c140c1818f185a40ac0d08ac9165a30a461384fd0a32143407d808b0416028c2148a49194900461ce816f00a2013c00a8013002e010c2df8103029202541018267076a0f0440f887710d607b432285290d12217c0518f4d1cf21ed400889eb091621721e0c16f078220ec41786451b010f060b783c1037e1764322872e878305bc177826b078222e42ec864b173e1d344528d4b112d0f060b782ef0b2d0ed60b787ff100e205440182eb0b2d0e7618882a6869b17345e843158092011468a898d1a0109261248554858f112434d42b9809201146698bf508de3372159c049008a116a0b1c1630f690a9e0238043115d0a5e1f290fa85070c24427416f85060c0c0b787fb00a2013c029805502c21fcc322829705fe3ba43e087d51fc20c4438c80cd0f723d3214bc16f1b0e1fea141c28302de1fec0ef82898646361a0b7c2890fe217340b78303040e1a820b7c0150026010c022816f029201e20b7c043008a0a5c153816f0eee10ba153c29700a2013c029805503be0c8c3e08d65199d0a5e028804f00860a0c0c7800709ea1f6c05187c503f6161c0ef4289852e0a24028804f002a004c0218045031e08b40a48ffb019a0c2c186816e852f012402182891cd21f6c0228297045a005400981490512011c0218e55019a02d618680b4852f012402182891cd21f6c02282670fd23204680851b06b212643ee428985120a4c028804f052e1f74279818e852f0a4c0c182971dea1f8214bc2930092010c022851323661f6c1ac857d000e2ff42af817b0c160c7c66a42938086011456684d5008637b2144c2670fd109f602185f684cf012402385dd1f1508e62db91c91c0107fe6a58147028a0e9427c85df0b7a)) (q (ReplayFast.packedGroup 6 0xe642e7864107661ed4804828312290b5e27588388593098412c83ad0bd60b2441c8249849206ec68642c98cfe068c232823284c3190413081610466173c17f891511be03e40df426182c209641d685eb0592110c130800523ce3422164cecf0d1e0eb42f581bb0592096468642c9970640cc03d42618cfe068c256897684b70aa4480424988862e0c1034233846624c413088d50592242c2e682590b66092412d80cc84930c1c126824884b70b2448582590b66096c8de87791a521dca164c6450b9a08cc49882590b66235417f82fd057b09342f989ab0ef1096e2af8561055224aa119c2331a5240546ff8f49061224ac06681c51215096620c8259125e096c914879e84b73b4c12d42598832096c12c8927075a284c329829389723d12130c161125d096e20c8931075a3fb450942598e463b4a122c455092d090e2a582a90fcd068e2278942827b035c1fd813c80a723f44868053019a068c49d824305ce361a121c25302c2153a0d1c053019a24342d884e300e9014e00a893311fa090c49c890d02c224ec2d88d050f4e1dbc15f87a10496097412c884700a6157c0d142438486243447e830914fe235a121c8d711fa090c49d85b10579090e00a80ed1265005613082430f6a096c12280cd06161bec32c88d7002a3d7c2f1892684c324ec2d885cd0c6e3f6451587a70f3e192c3b78d29126a40547a483030612033450281fb1219096e2e6849d0f661db449a81610b9224e2122c5cd038a243446b80f911f9090e4cd8161127108ce3cf8ed284171de43bf8d290b5e1aa472242078a3201ea0ffc161037d07f627b91ca83f30a840b7cedb054503e63a58309069501ae20f864b1fa1014607c89a900d6269c028865d02de03320bbc65d098a3a7207cc99901f213d44d280511fda26c458087b11c163c6406640f981f226c403589a700a2345c01a85171d4903e64cc80cd09d63acc7048fb921fa268c546895280d701ac4d880f902ee26a207cc1fd0ba621ac06681f9134a014427e865d00fa03e20fec0cd030a1c6c02841f983fa26a40fc841100a107f603589b102ef13ac0358ecf136101ae03587b11c1601443188f2312a501ae0288b01134a220c4314051935e07f40ff89ad093e07fc4d68167134e11440b089b1041600d44d282bf00a221ac1ac8ead22020c0c0bb806b066107fe0b089b1040e37fc422886a82ef059c105824302ed07f64d78161136207f44d685b1135238043d486a903fe269420f8e19019907fe4d78161136218dc0fe89ad1456192c43588b11106269a0fec5db135d07e60c280cc83d30b240ff41dda3ce08ca0dbc1f91fd506ae184901482ef00d42934037806e1774149806105c500de2ee843f006d05be262807d1d3901ae132826300a501461058573036e0afc0d1806b00a2148a042c98f05663ff200bc245010a005c32286330356128c0bb84f30f56157c33087d10f2e1e443c787691c1634a47698f4d123203340ee8435061e0df448f4085802e12ec25b8049048a191431981ab0972128c042817709e611542af8667055a05bc2bc90810a36104c26f416f88aa13cc6d184e70a2a104a042c78f1a52005c25d84b70092091432281fd035616f452f84c30cfa36dc0f44017848a19140fe84f30f5602144a68b8b02de1e5c3c787690ede34a48dc8f4d126203340ee83a50bce005c4a4416f97161fd43fc86450c66128c27e86650cc215842b3894906822c7c1a681b123d502160d587ab09e609143228633097612dc2518235010a35646a585170d021e943cf876d1a5219947a682ad019a01542bc4085846a1914319816f010a126c496416f8f221e3c7058d291da646e448c40858c8a18cc3308561010a24ac09a891e810b18cc32286610abe195c12d80cd00aa0c3c77285e51f8e05bc1b18085028a009a12dc645040e3d32122c7ab097207f44a7892303563b4c3cf8d2904da0c347a48dff019a28dc4a341fd89d63d440d5c4b7097607f425c825b035607a412284f308aa22dc26f82e10282168c17386911ada0032122c4eb03fb096c1a082d7097612dc25c81ab03d207f44a6894f122e2384498830702c615520fec4b9096e12ec12d81ab03d20b5c0fe8261122507f625c825b048a12dc25d81ab03d2140c15280750f5624220d5c0551a3a0c4451b83dd08fa0d8c31281fd0355091616b84b904b60d04216833f1da61e9c3cf876f1a520d94496892f11aa242c2e68555048a0c0c1d0436587323b4c3cf8d290f4e1dbc16b842d04b612e458088bf122a450c268855f0552033219fc2d70972096c1a084a3129a253c48b88e1126218cc19f434189ee077219fc33f03d20eec18380d8867f0aa42af87d080e70c2403942d7897612dc0248a5f04b70b5c25d84b7009205dc27987ab08aa16f40f3858104fa0b0c12d80970826139c87e893c85af12e416b89471fda12e4482864b129e22fc2e5845312290b5e31982d7128a244c7f6894d0f5608d41848df885af12dc25c8365067e0e9c4a4865b0c8a1eac2e1864105ae361c767910b12022e5c1a082e70a2e142401284a104a644148328faf019a096419843a789720d9419f85610c66128c1848208867f18cc251800d122e21ac323856109de234448486610b6a1e5c3b4876f05ae3b3c8a1872d067e142448580cd0bce005a1b2c4a306ca2874435436586ca) (ReplayFast.packedGroup 6 0x332c032800b17de01bc0088ccf08de331402580bb00ca2ec484487290051012e037800b199e012c5a88bef00ca05d461884d521362222025c00b139d00e60058bef02f60242008c01100de002c01c80c1139d00e60328bb1199a333c2868a0909aa00a2008c06f0022002c5f780651762038c0168cb100722782008c0231996002c5f780651762038c08c804b06fe0dec1c18cc71982334400882b31962043c368870d0a6639ac25882b481230c7465e406f999a01bc029850d199d01be01180e6805707541938c9c804702440118c61005613f40058bef00ca2ec408c802d007a273c0b48171018230c465e81ad0066031c371802318c2002c5f78169186201bc6638ccf139e0dcc1bc8cc501e63302011c0230121031e0e381d3192e0a2c65840c180ca02ee7e483388123002c5f780bb18c2333c0b480908177002c5f7921b019e2d4466781750123333426a8c3080df002c4e790db199d0196032800b17de01bc6188091019e05d45a84091999a01949128cce81131464736406fa1d201967dc8c3118c2002c0b48bee808305a4618402b819200ac663403b81820924579402b818202ec0158af316a210ac7be402b818e030405d8c9d15e62d447be9035077e0f2c117400b8016333a014cb3d1861008e28b8ccc8017002c0118cb1011230c40148511090a484c5d88123210a331402081d9198e00e40158af301aa20ca01cccb10392073c64b8195190900ae1ae8767198100a6044800b025a1234014802b15e602e406280c316a2331c64e86a50a2604d4272402980522bcc015c00b00763332014c023199602240378039198a1244014828f005632c46658129232e08846c180af20e22d4435783ad012100e60448c310056008c6588ccb0252002c020837500ca1acc35a86c90eae2b845d8919700723334642850d0a6606548f38cd1192e15142b54065804632c403280af232d022626a8ccc8047002c0118ae100de487c04484d51111022606a8193141101be0058ae1176230c44f38b3d00770354416402380462d44005828d197a0a4464b8223019a0c9c11f40238016033c4168ccc8017318400580f5199a135463080df09fa008c6928ccd186205ac5a881350665008e06f84fd00163184037803b0262416461880f12426008c5d8904b091a331400d8041011232c40b680e5197a321414d9065104214c40748cd106ee2f4c32e8a2481e3318482c8c3102d62d4206fcc61001603d40788cc50016041c06f8d83051e465a06fc0f1198a041c665802918c2002c037803b053e0a3c06f410781e2041c662402387124104011904a820f41646188389001631840b5904b020e2d42078c03b18c20104092813120b230c40938bb1005a04ac658816b02da412c2468b51197a006c078829d0c5a208401981b1021a0ddc735853119a104ae0928089a0b20222093c00b051d0496005828f19960dd46308041001601bc01d80df01eb4834618816d0255037e8cb80df015f32c40e780ae81bf332c5d8802d23da3182005cc6100de00ec24284910926331457080f502e62bcc0058124815f08cc642400b99960dd40208c61024e13f46928ccd0016037c1e2919680173334692800b015e465a06fccb1176200b41ca80df19a246a40eb86b50eae465c31d85eb0ad905ce07a848518c2124c0928d251f5a33345a890cd02d630c2092cccd1e8601ec7f540f5890a03d4692812501130224095c28d19790496630828d21b632f40b98b5081eb00ec24280e7999a01ec029408998c205b4618406f8192030405d8cc715e63eb45a840658256039c0e481d7039e325c6688c850a62202201dcae101ea07da014c37f04163e8c663400b96a20a7c6308cb100662a5c0448173197a05ac4e78ccf186203bc8258ccb04c2325c0378029053a002c66290930922019401d806708020dac36781970a9a14b42d6403b804a069a005c06f041e081410f802b03a60494063837503c6115c760803b056e12a400591c307ce0a5a130cc6102e60a6c65e42599b0e13c2124c0bb1f922d42119ccb103ae14cc668422180820a7c6c18cc484170dd41bd8cc5067a33020f1c04106ea06c20d1c71d0dd9015e0f2838d01be015a09ac6f3044243741fe83c7066d041e011904080a72364035890f03de23fc0d18053127e16c4184883c80d704bc7f540538bb63faa018c26100a600c44a783ad0b660964119839908ca17ac47081a30c8a173c03582bd019a0fb40e28283049236b2035c26100a600c44a788e1122e113448340538466014c322813480a700c411983990b9e09642d98ed30f4e1e7c398876f1a520edc2f988df040a27ac30a91b88063041c1d6826109e217ac22182330732173c12c85b300623b4c54e87a70f3e1ea439887390ede167c69486a9076e17cc1028e4511b100c613080310466014c32985cf04b216cc0d1894900d6192c6ff855f058e1ed4251873108aa42e41a4853e8063014c329823304b2041c1cc85cf0b66078c06685e508c61e9c3da8ed30d42068c181820b0061041e11980530ca6096425c83ad0bd6092408340538466098412c82c923d247cc0978052859324ec1cc8d9715ee078c3da89490ca20332141c94907d224ea083c5cf0b660eb42f58d0b238e041c8d18349217218fc39986730efe4042130c26102c208cc12c82c905ae19fc0d185831272)))) (q (q (q (ReplayFast.packedGroup 6 0x7400d80810bbe03fc6ca84f0811f004402e80e504be099403d821b011e0c5c07480ed045a40ec05687810dd103b61328ae1222641ec52440e9811e0c5c008807b00ba03948698d2b02b1023e008807b043600d428a805d01ca097c04790d320ae434469584eb08d2100c1858f24811f134c04784751af103960dd807c8033006463340d581aa2b52071c07b0a4d030e04584de8143032c0618b0280db03a40728053014203b4318864500da0f7c3e387cb01e223f4254875b0a0214140798dff0d36163424a85d90abe038a079c6310f6603cc3d840f181d2039402980a101da18c4322806d07be1f1c3e588831202174c0788dff058e1d6c3d987b10a0a03ce3b68e0b1e2a2202078c0e500a612b405040e9814225ac07640e581d201b405080ed0c621f1c3e584e911f23b4c3d387a50f3e1da43b68d2901e2240c2aa80e511fa11540fe8901143a45644338ebd0962108c2bb40f180da03c40f388fc81e313a447c806d014203b42b1855f20a503a603684f5014219741d28d5901d2240c2ef84350a3a148c537813b099503a607480ed920e3fb405080ed09da23e4029806d01e2220c48086410b86174c6a581411d4e23dc32d914f04d212b432283c9058e07a448184150c360332078c053014203b425684ed11f2197403688fd098a0f2448185bf02ee13541378c4316d205e40b58f0681db01b405080531ab223f4254865d241d03a60368d5911fa47cc3d88e0b074a13d476988f901cf10ac1ea8725070a0d0c7e49098814303040df406d81ce241c0ff806d11f223ec050846500a50286073890700da23e4018890309d6190470f406d81ce241c050805300da240c07480ed11ed01b607389070142014c85b81bf09da23ec70f806d1c1103a607389070142014c85b81bf09da0b1485088fb0f5623f41cf85c713361ed43d888cf0ed2353c0f791631202376c1b3825505ce161416640a181ce241c0ff88fb01d223f407888f709522c043d9876d0ea21ed437d864509fa1f1c3e58a6308a235ec3ce864f01e6075c70e835306aa240448190491a3a03347ef88cf060e02847f140f181ce3a9c48340e981ce241c75380e7120e23ec58087b11a9e13b42e388f70612196c467864103de187c8a740e791f603c407a88fd020e1eac02980e7037e03a458040e78f56039a083c0f511fa03c40868107037d043647d864508f63b4c47c410782ce039a07ac8fb01e2176c0df8b01094e1ecc079c7510c9e1b7448040f1920623ec01888f901e21eac2f688fc81e3240c47d805301e2107c1fa8a33037e402c47e40f191f623dc2eb8073119d039e0b080e711f6356427c8e7509e1039e029890701ce23e48fb823881cf241c31b85c100ba397c48080e71bfd01b632089070c422c043d9806d12023b7c47e87ab01d2014a036cb010f661d44036805309e6455447e406d8f62382c6f882e701d201b40df40e98f62382c70085910c6e1ecc3b687b50e7213f42eb87c70f9619144fc83f51b8a298c20d8483083a25b2073c7b11c163c8c46740e58c6e17342d8864d06160c2480d80cd226e23da071c25b0199037e49280311299035e0c5818d002209f430540d58f122eaa064cfb91755031e4298cef06e233f2062c18507450306097816100770c0401d40bd89ba1e0a05dc4f7022502e618d834e815f2544389406f880e01ba048c49f05e1022e28a820680e30cac008832c80df03444ec405d80ba0c5c036c12f02c200ea02ec2bf00220106196812f188900a62e083d280230c940088327063e01b40c4866f054201bc0148079046201041524029864e0c9406d802900da0c7c337921b23de01740c4806f002201c434a82a480e3135c26a8fab036e345202ec05d00520c9c036831f064a3c4403784b5002101be16e8d49033101b609680291e710196184830b00a101761928d8680970744045851c80830c9442a81f080530c946c38029064a00ee152800a806f188411e40298052062c1928327063e09b416f803703e246b40b78188806f0c9469385a5063e09b416f82dd0052062c1938263006e00ec8db82a280773b6c32c910680530c946c38028807319ac363402b944606fa014c325005235241524029864a002a011c2311af1007e02e82c28017002c008803b18c10046005801116a202fc05c80bd198e2bcc64e8ccf0a26333406b85fb027900467e4800b15e603146638ccf07fa144c70183d68017004401180291a4a002c658801f00722d42005c0650046465c0088ccb094a00a4663837f00162fbc5d880e3005a0ab405789e08053004427e802300ca465c66683c504b1007e667801109fa008c665801f06de0dfc0908cc6803f00440118041198a012c6638d25199a135406780231996002c5f7846f00ca2ec408c802d1862007c1ef8fc915e600a4036839119a21b3401580ae80db00a40088023199601945d8800b17de02ec016815100e2024419a8392803f033c0118ccb00162fbc2378065176246bc7c08fa1003e01b45798b3d232e01bc04880bb838602bc09c8042812300b435c908280df08640058bef00ca2ec40718119005a00f41c88cd10562327419380af1b75012e01184fd00ca04841c6919680830044011800b17de012c6308d2521b60102025c405019e46bc8228f8101023334014857f0b5a0f348384029804601948cb40118046) (ReplayFast.packedGroup 6 0xa644c4419394523c140af41899bfe3d2453981c5138d015602a833082f332cc5a5817b17d100ee01d8ec305c905de5708b7c82eb010c064403b83f63bfa006c00d007505ce006841682e30034281416f801a3c3a0b6c00d118905ae00688c882d300343fa4167801a253a0b1c00d14ad05860068a6682bf003453c415d801a28f20acc00d1505055600688e082a3003449d4149801a245a09fc00d129104f60068930827700344924139801a253209bc00d0ff104d60068a0a82670034545412b801a2772093c00d14ed04960068a64824700344ed4121801a28ea08ec00d151104660068300822b00342784113801a2952087c00d132d013e0278a7d04e60b941d483ab04ea009a06fc00d08e2037c11a90aa821b003415240bf96b202fc66c41078b9a041c2d88fd90f3e34a4086812f23e6266c4e3410d85e60142083c00d0b9a27244d0864d05020144097810713ba1a6c3d9876d2235041e0068107025e2772083c30d055a266c3d987510eda00343ce84730ac2042460c89d681ff1a0c3cf8d2923e61e9c3b786c31e9237fc18189c711de29ca025cdad21de012c8718287088212ec13e40f7862a43bc143400d9fda003207ac5f505b103ce0528ec3163503c603e8ce481db09ac18482ca81b3173406c85ee8097148c28e84130c0604ec02540a981520fb426f40a78c160e2c83180a7004a41f2062c30b02c6203204fc04f1bc100b62ad8c7e801f00b408c8e96801b003c17f830d001a027c0218070813f003c7b782ff02c2003403e8d47061a43f453589f280cb0144382886a801f027c227800d23ce19140c286ab0a0a174c3ae87590eda34a46e28f650abe0c248fe8064801b01b406280ed019a176404f8645001a17f427681330d361ecc185876d001e03c413d830d177103c63228a62801f03b406680c5001a0bfc276830b061a32e2002c0050989003606280ed019a027c32286971d52003c00640c581da0334062809f0c8a01b44698ea70a3e2422076c0c501da234c06280ed1ae6242404f83d900d903b607681fb061e267a076c0ed013e01b407880f31c9a10f2079c0f101da027c0368fed00a619142af8dc50f1e34a421e809f1602171c4ab83ef1bfe24aa078c0ed013e3fb4029864501e237143c78d29160223744ab88d481e303b42af8e4d11b903b604f8fed00a6191407887b301da1db46e285c90abe0aa446d40f19336027a076c5b5013e01b47f68053018a19143da87b30f621bd43b4876d1a9e371425985c90abe15a42b382a90486057c4358dcd04d607bc174819d059e47d410b86b10d7a41aa062c6411d4e3fb402980c501da23741e4809e81db01b4029809f07b20f2448940c580a6027c322806d10aa119417380c5019a16147a682530f6a1edc468890b0dea1aa48f384330b7607b42ef85010abe10546b140c580a6170c04f8e4d0c36157c2b78415018a0c2421940c580a6191443591e70ba60b1a04fc2ed1fda03140b080f101da05840df82f500fa175406280f31432027c07e818516721b6436b85c30c821cfc39887451f821a9c3fb8a211a9628a2079c2ff001503c60b080c51d4e25d2062c1611d9e13ac2ea80f102c206fc175814306120312078c0f102c206fc17480f301ea16ec0f7864106121d2c38a87190dea1ee40d58df7117e14ec4a340f39d9e0bbc0f7816101e503d60f7816112460bbc0b089231d9e03ce0df84eb04d603f445a85d481e3058446f40ed9d4e2452075c011006503a625c836881cb0bd47ab40c981ca01b418e83230192002c15d8d270052065c073cbbd04fe3222072c32308720322056c21d0239010e09c804281131eac27a8088811f1e943d98d3281130e9427480e680931d043a28d290f4a34ca021c0e52136010c0088085063a0c8c53082890075010e15f80e521d20c8c021807d03762222021c0490646010c170803a808701240c68043011e03948748323063a03a469390cf0016091c444808919010126021808f064639b4205800b015a0122021c32300860326064800a80870c8c021800b0093361c78740438646012402180dd031a023c4f88d270b56103c00580ad9b0e13845ff82468093010c0c682bf00f9010e15d80e521d20c8c18e8011031e010c4a5891d10960e1c024904d15b203ac0748039197d01268748323015a01241708f0e81d70c8c56c8f0f197d023e072832308ee033c851818f1a92023c26b88e5007501de11f8077048103a6529904d1ad103961918f6b015a03266c382a4815b0c8c005408fa14601fc6ab80f7029102063d78229117d0126584815d15e100a66bf8ec501d60b7a00ec2dd1f81006e056874f00360204008918e8037099404080ad0092434c0088bfb04ca0254014831704c602b400d801d0642097c02e807d0a1e412c7d49106809304dc86a4029815a0204131801105b604dc02481df071e0e5c301808f00524492047c0ad0022020404782da815b0204131805d002202b403e85270bfe10ec86f85fb012e032400882db0dde0c8409f80ef09ba0452064c01100ba02b403e80810a4e10ec86f80c8815b020468b408f9a560552040c01100ba039412f826501022b8404d40818102004412f805d01ca434c868808f062e27ca047c01110010206008805d01ca02041168ae100220174072808109a60c5c0fb4081811e097c13280ad1af2)) (q (ReplayFast.packedGroup 6 0x169c1cf861d010605cc5b1402780ae04d4011812508aa009c2738dd5073e048408983090126043a013c135004604942eb810f004e016e07c8120804f043c0a08057026a196c01181251a92071409c811105ce047432580270f56044c87e8960804f04d40ac818523721ec436a8d3c8047015c22a8d4b092e050408e802302420c246fb87b11a9e04d401c80ec8047016c09181fb00ae352c0a281470bce3564011835f0116055c0dc8304804735241898d4b028a051c1d28f090bce356422a8023170e06e4013830506c20f1c1a3405b80ae352c0a08455092e04743258f4d0f62353c02d812102720c2c32d830d026a044407e8bba80b70c2c13c813480af049c02d812300ae06a432685d906161a743da86fb00c2017409280a30f1608ac09081eb1bc1017609a80610272016c09181270c9a01740ac8a95024213d4160406180b6048c2ec81270c9a0c2c34e87b50df601740ac805703520184090830d021e07b411580a3024a04d409c8fb901fa13d45dd40618272016c09181270c9a2a5409a405d8272049c326805b024604d47a687b30e8a1fda02bc1270c9a016c09180570a8604e409a8a951e9a0c2c09087b300ba1c1c3a8862100b6048c09c80610ed622fc186806f05420ab415d8d7f008601d42e290fd08d212ac0574075826a22fc31a813902de34d40ce80fd050901be093810908e501863b5826d061a29f46f085a50b52441403082bb17c21e6c150828f0ebe00443004057823a1964093864d00b6048c7a687b11a9e017402b812080bb016c091830b061a09b43c982a3055634b4191828f029604e202dc127026a193402d81210612043c778874a80b7049c09a81c51baa07ec08e810f028a051c09c812f117e016c0d48105094e03f407a8125004a452c04a85c50226023454684ab1579016e09c8dd5028e3524188805b000a00441908ddd05420a3c82b807b231d016e1888dd5024e07140fd8139028e051408e805b047e445403b85e7235e018c02f812506da045c08083590f3212ac0164057827235740874041828604e200ec1850271006e08680708033006412f8265021a0044020800d0036038c03f80b321a210141068de080370044086825f003201040068263049617fc2fd809701b202f46f7401980321bcc0958005020617ec2ff810d00220cb412f80ad0172135400e80871afe366402b820307b601d200cc05d1fd6006c12f80cd021a0044079806f06160062037c133021a004408a84d50b8201ba099c0f300ba3fac0088ef881e70174262812b090a043412f801109f203ca095c10d0081040e086801105720cb2023c0470376040a094c7111fd5047e186800c821b0c5c005830d021904667b080ac820f01c40028330809b182c33d80808013029475b8b1a800b046400483170022092c17380050036097c06685d906163d243da87b10df6382c6f8815503da089c78b809d027a16f405685df0179001600483170022092c173812f00fa01ac03680050616033408385cd02e2047c0e2804c823f18e467d901b0c96042e0e28946820f22fc09c88dd0c8a18d40e285b922fa406a002c005117e04e446e8f711ec9001680a85cd02e21ed43b785f3082a00140a9406f815a01bc1fb407f814a41640564009862e0024020c011068a19e44004009804601fc02083170022041c82b8f611a2e1c4402f88bb0e7a20041cd83c7001242f2083c31700220d12020cfeb0642004418b804080ff0c5c008802c80470c8418b81070cb61154008880100fe008c01b87fc820f115418b801109ce352c1d58deb09a503fe07b800700b2281a07bc007099103766728b6f02f6302206dc0dd01b500a6014810c81b7036c067896881cf0d1458d81bb079d036601990bb015900d60c1803481a316f40de40c981ce002a012c25d01560642010c5ab0042009487885310ab1031603d80f680eb04548d14073883626da011c02301a208c40ed8245207d014603880c9065d013609c802b82ce04fc2b086450c6600ac0a48051019a0c3c026813d237215f43da8151142a1da4156823b22b501467a687b50ede0142026c02b0292158432285cd0d361ed43b4876f22b606a402680cd00a31cb40aa404d861e179c02d8171102500ae2b08529026e05a432285cd02e20c245d68dd71eea047c06c820903a61ed43d987b106ea032c0948d4f0aee01343a5826b0e563a5c79d846d233a0cec1f0906880270144009824d0b6a01cc01580c500ea0c1c0c486f11742058c07f800b006601f418b8ce481ff20443d5815e818b0144039802b0026057418580c5037d01ce0288013061a0c2c078801300a20c2c186807302be13cc67240c583da174412685b51a7218e43d382130d321bec3b7819f0342192c112872d0be62f040d181ae80e70c2c0df82f503da174412685b5018a19345368e11069a03c45d68dab0f6a1ecc0b6816b02c20e0427e855f0352072c37a87511f623f5410a8133084a1514085845108f1014600981671c2206fa009c0cd00e601440c987a90db61e7c694812b05f6041c0df80ff0582050400985d50f5626ec04680e4802704ac2f581851bfe004c4ea88831381064e7ec812a81ff173409585b500e601440df82f70c7203fc06684f300f901ce2e680730255057e0af8938831307cc18385d91c25004e45f85b10025057e0af81930312) (ReplayFast.packedGroup 6 0x1fa00bc1bb0036092c0188527001a092c00b815a80632b6401c401ba1b6144c0dd824f1bbe00c4146801a80630b4c006402180320cc200fc00709e6000c288850d003e008485190e9243e09c401b91a31dc6116c5bb82f905a622240184037804243a400f80070a1a144428991a3002244ec1a8839115b100d604f800c8043001c286800d009e0c64023401f800e144c05a4007800e006400f80210096022c05a4021803e01d490f800d0006428c18680dc800f00340038075003e487c00190a3061a008428c80d68043007c0038075243e000c8518011061a03dc0ba8c190042244484d90e905420654017818d031600cc0bc80a103a60ef402686e1018e30048244021800e000c7db804c800f007c22a865b0f56003413680c100220c340038175095e0a8c8388195014614f42d184df0116013200fc01f01d2007c0068075028a402432d8455000600d418a84af00f643bc6d680fb00423eea01ac01f001a00d403a81470f56026432d8111000600dc5da8016806f12dc25d800d00ea09b432d811101160c3400b88010076015475b8a3700ba2cca01ac01f001a01d40a387ab0132115400180b9008212ec25b80b31d8600d426f808b00d6025c00c80e0806b007c0068041017212dc25d80750b4e011401a819b034a02ba01ac1b3015d007e00f800300ea3ad42bd831501822ac200fc72700ea415c1b44003823e000c04580350c4e355a001c01d006e007c060809b031a037c90f847709ea02241d2848f1d32000c2f1806502ea19ba01ac037003e030404d818b09ea0e94045803504a2355c3159170803f179c01b801d01be0e9427a801f00c6019c034843114de000c4258315002208a200fc4f5003e02a4006401f81be13d4045861101560c4413380b1243e007a058c07b20ae00b201bc0df074a13d46ac835f001a022c0a38145201200dc2f38f09060a14d487a4037801a0c3404580e508ee05d416180b1036600da072c07b005a00fc40040df89ea01d2069c3f9070e0f5a048c2e50b4a16a40fd918480eb0b040064061820e04342bc4059829e018201fd03b02623b347b08ec301de2f0c23b90d10912034c8fc81311ec22984570803f14c201641228091002e01d459940d38b5216ac77f80d30811036e6bf90e90af1036600c8050813713d41b4839d1562026a06bcce116d605ec60240d1819a09340aa40c5825e01f2061c115015102f63b68751223611cc156810918310076068801c8177036c00e40b9818a0072025c04b0039029e053801c810b021400e40818bd6020205ac0d700390006000801c8167130c00e40918122007200cc019003902be171801c815b17ac60540a38bd6154a04bc27d00390256303801c81273fec00e408d9de60072043c5eb218d020e2f5816480ef17ac51f40758bd61592037c5eb06ad01ae0a6801c80cb17ac5cb40618bd63f3202ec5eb03e9016e2f5858a80af177c00e40498b820072020c5bd003900e6305801c806b117406140278616203200ec027058a00743cf80390b31007600e8f351be1009e024801d006a18dc02b830b004e05f46ff87b11c1637c479182e71a922562013c05706160714418883500821dac0ca802680af00d427e80570f3e34a47a4869f1bfe213c3268fcf038a01844e24057803a18dc6f88f2302de2372024c87110da0104024823712e600d427e801d0c6e3c8c3cf8d291bfe42bc7e74049806a13f400e863712e616e47918f291bf21e7c3268fcf1a523d2442787a28083007401a84fd0c6e22fc8f3864507ea27e40478183030e1db44208a6307020ab40eb81070606043424380330b72095a01ac00d006a007431b80410c9a015c0668049025e22fc1d7899c80af0034020864d003a18dc6a4812f038a0b9c45f80570ba637fc80d87b10b72382c46e8f1912c9015e326801d0c6e25145018049075d0106020800d006a271402d879f1a5237fc0e28a70806b00d4162800c806b010401a8f490f62382c02b405b8082015e49b801d0c6e2bb44c34035861620343d88e0b00b600d427a81bb001a086408f804f1d863bac00e8637125a2bb44bf4035806a016c044830b101a1ec470580571b8e285a01ac30b101a1ec4705864d003a017476982191d860504020805b003a00d44348a40806b028c0bf803516d50176185880d0f62382c02d801d0c6e40b402b892115da25ea02bced30039010632d805b0526196c235805b003a22fc322805d00ae005c03688dd22be1eac27982f700823e4c06f80bb1289015e322805b003a05bc7b6879f0f5234a436d87ab1d4646e47a6805b09e6007431b87ab0582015c0a0869b00c247c450181c101c9018644181c5137d017600e88bf08d6016c01c805d238a16dc02087ed1fae019202ec8bf0c8a007431b83090b2609ac3c389028037006c199405b80a6007431b898b0b723da43cf8d7500b627346ae8a2d038a015c53d405b803a262c2dc8053106e01ac5164057a01a0072020c01d20323b4a013c63f0ae20d6c88e85a122cd008e03f8800803b007402b84f3027201f427c81250bae1154011863f1371008e087805b026900760118125004e048c00e81210582051c05a401d8046049401381230146015c09a826b003a01040f9830b132a06043228a38803b015c09a8023024a009c09180a308aa056402e84e702820074168405d8b46))) (q (q (ReplayFast.packedGroup 5 0x4e6a480ff0002010c6ea8003000a002406d807d060600940c8883300260062004c00300020304059804900fa030a001c303000e00040dd80091baa006c00181bb0a4e002c7d088aa80270004701830300fa037403a90a30bce004c7c780872121006685185e703f6033c88a80192146380c1f980d300b2468a004c003009e428c00440198a56005e051804c802b3f240038075000201846bf83fe801306ec027801b031a00c400f400180120034000830b019a004e02080b28003003400a80090182059c3228001027a006400380130282005c0c190a302fe024c06640138032004c01a40198032000427d801d00e900660048037003a0304029801502ce1914000813d0bae1a743db86a9001a006421991e70a02157c20a8028803b014c00e80150182059c3228001027a175c34e87b50e72003400481fb0126023404e8e870275007608f8015000204f451a80cc800300540068009003a00040a8401d802a002400e80530182059c7b287b70d521ecc3a88645001a11ac25484c5110a374c0138109061a1862014c0951bc1009e00a80c102ce3d943d9876d001a0c3400680090032007402983a500ae01b431a8bdd055a0ca40208782802b0034004801505ce0c3406c4023810a349a00ac023001a002403680410029008e01180c111bd008e011800d0c62235c342879f1a5237fc013827711b5008e011803700a5008e00484fd01820034136830d00da18dc020801511be00040598645011e479c1fa803b11aa03343b6909d0cca10543b087ed06161d3c4e9827b176500560048e1101660332009c1bb000d002e03f80e2801300e40048053002a103401c800d01820024029801523e61ecc0158167017a0034187810d01a200ca004c00d061a002c00480450052020c03b801300e2079412887170046038a009c0390182002c009806d0c6a00a419082e7049601140b8854f019a174427e869b06160d3426687b318d232cc5d6813702d21db41578072805303040058028808b03040058011005300cc02882e70051002e006812f001a35241738171007200342a785cd0d361ec4705868b038a00aa004c039001a03042a7817100160b9c0048033005207ec18785cd0d361ec4705868b07ba00aa014c171019a004c7eb80d0801300e4006810d002209b400480290076020c08c4029802204340068dd51d6e005c400400b80da0034005811f00e20b7401481e10872032201cc03700a600e406081670056220c0ee813c8027004c46f4039801a3f643cf8d2912d63d246ff80cd025e042a01bc4f3000d00c66bb8fb50022372200bc1bb0036149c00680170066000c0a38deb021a) (ReplayFast.packedGroup 4 0x294037833080130c3400180090a32338a004d0e921360044003830d05420654001800908ee08640da80eb05862fdc6448295177a3364065836f007a07340074009805e01c405f800a800f0c341368007213643a4096921f0002010c0fc8195005e002401b81950002010c096830d000617c40c78e6d016e002e07f80eb1912337c14f8bbd196633640e6811a80130c341368007025a04bc90f8001008607e40ca90e92136000c01b807d0421001e00380091aee017c01b8f6080132b84000830d0006372a003c12f061a000c0788000800700240038303000204bc03e802d0002001c097807d00120c0c4008009000e002c000812f00fa000c1818bc3007e04a2005c001000e031403a40098012001c062800080130044004800b0646008a005c00b025a0c0c0048011000e01c407f8075031e39b416a8edb017604bc15180a7054d002e181800a801305d4001830300ea11dc06e8011060601c403a82d5000e380c78880ff025a03bc6cf88a3025e0a8c00b82a6800f0024003400b800601d423b80dc8013002400183030376000406a801b0a4e002c81d88aa801313cc2868303009e487c001847716ed00160bb8078800704bc0018001060601f40028015100100166a480090002000c03e8005038a3c44701804301fe016c00980ad0101)) (q (ReplayFast.packedGroup 1 0x4186826d01ce01d40dd8001012241cc0024003800e136c1868003000203c4003830d001205d46bf8001000617a40524009800e0c3415080090042) (ReplayFast.packedGroup 0 0x340018075000203140018de10402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25882 : (runProg 6 (evenMask 217) (s25882,get4 s25882 0) p25882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h109 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4126 u86 86) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),(R Z5401 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2014,(R Z7280 u47 47),Z2014,Z2014⟩,Z2904⟩,⟨⟨(R u65 Z213 65),Z4493,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1311,Z5847,Z1311,Z1311⟩,⟨Z2220,(R (R Z7488 u64 64) u128 128),Z2220,Z2220⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4794 u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z6870 u46 46),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3547⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5146 u86 86),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1837 4),Z7059,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2705 114),Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5539,Z1137,Z1137⟩,⟨Z2044,(R (R Z7342 u64 64) u128 128),Z2044,Z2044⟩,(R u121 Z2930 121)⟩,⟨⟨Z291,Z4608,Z291,Z291⟩,⟨(R u91 Z1388 91),Z6718,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,(R (R Z7666 u64 64) u128 128),Z2241,Z2241⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z4845 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1643 96),Z6910,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2503 u128 128),Z3633⟩,⟨⟨Z875,(R Z5206 u90 90),Z875,Z875⟩,⟨(R u117 Z1907 117),Z7109,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2737 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4258 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,Z5659,Z1177,Z1177⟩,⟨Z2076,(R (R Z7387 u64 64) u128 128),Z2076,Z2076⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u4 Z345 4),Z4712,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1438 96),(R Z6760 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2285,(R (R Z7747 u64 64) u128 128),Z2285,Z2285⟩,Z3382⟩,⟨⟨Z599,(R Z4886 u78 78),Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z6945 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u114 (R Z2611 u113 113) 114),Z3707⟩,⟨⟨Z966,Z5265,Z966,Z966⟩,⟨Z1955,(R Z7154 u46 46),Z1955,Z1955⟩,(R u117 Z2782 117),(R (R Z3980 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4386,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1218,Z5743,Z1218,Z1218⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z7452 u64 64) u128 128),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨Z384,(R (R Z4766 u78 78) u86 86),Z384,Z384⟩,⟨(R Z1497 u125 125),(R (R Z6805 u64 64) u128 128),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z7791 u46 46) u47 47),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3465⟩,⟨⟨(R Z675 u46 46),(R (R Z5081 u86 86) u90 90),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1802,(R (R Z7021 u64 64) u128 128),Z1802,Z1802⟩,Z2671,Z3762⟩,⟨⟨(R u68 Z1010 68),(R Z5333 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,(R Z7198 u46 46),Z1978,Z1978⟩,(R u117 Z2836 117),(R Z4024 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4142 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,(R Z5412 u90 90),Z1087,Z1087⟩,⟨Z2024,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2024,Z2024⟩,(R Z2909 u128 128)⟩,⟨⟨Z228,Z4506,Z228,Z228⟩,⟨(R u91 Z1370 91),Z5864,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,(R (R Z7538 u64 64) u128 128),Z2224,Z2224⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z493,(R Z4814 u78 78),Z493,Z493⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6878 u46 46) u47 47),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2481,(R (R Z7836 u64 64) u128 128),Z2481,Z2481⟩,Z3583⟩,⟨⟨(R Z784 u32 32),(R Z5162 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2710,Z3840⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨Z1154,Z5556,Z1154,Z1154⟩,⟨Z2055,Z7355,Z2055,Z2055⟩,(R u121 Z2938 121)⟩,⟨⟨Z311,Z4653,Z311,Z311⟩,⟨(R u91 Z1392 91),(R Z6728 u47 47),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2248,(R (R Z7681 u64 64) u128 128),Z2248,Z2248⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R Z4852 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1653 96),Z6917,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3647⟩,⟨⟨Z917,Z5228,Z917,Z917⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7127 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2745 117),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4286 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,Z5677,Z1181,Z1181⟩,⟨Z2080,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z352 4),Z4723,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u61 61),Z6769,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2291 u106 106),(R Z7759 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3417⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4896 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1712,(R (R Z6981 u64 64) u128 128),Z1712,Z1712⟩,Z2635,Z3713⟩,⟨⟨(R u4 Z978 4),Z5283,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1965,Z1965⟩,Z2806,(R (R Z3986 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4402,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z5797,Z1235,Z1235⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z7460 u64 64) u128 128),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,Z3086⟩,⟨⟨(R u65 Z418 65),(R Z4773 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1505,(R (R Z6828 u64 64) u128 128),Z1505,Z1505⟩,⟨(R u109 Z2376 109),Z7803,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3498⟩,⟨⟨(R u15 Z706 15),(R (R Z5086 u86 86) u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1814,(R (R Z7030 u64 64) u128 128),Z1814,Z1814⟩,Z2684,Z3789⟩,⟨⟨(R u68 Z1016 68),(R Z5354 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1998 u47 47),(R (R Z7247 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z2857 u127 127),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4174 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5523,Z1093,Z1093⟩,⟨Z2028,Z7302,Z2028,Z2028⟩,(R u57 Z2917 57)⟩,⟨⟨Z250,Z4534,Z250,Z250⟩,⟨(R u91 Z1375 91),(R (R Z6165 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,(R (R Z7577 u64 64) u128 128),Z2233,Z2233⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z523,(R Z4821 u78 78),Z523,Z523⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6888,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2487,(R (R Z7843 u46 46) u47 47),Z2487,Z2487⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R Z5183 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z7078 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2724 53),Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4237,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,Z5570,Z1161,Z1161⟩,⟨Z2061,(R (R Z7361 u64 64) u128 128),Z2061,Z2061⟩,(R u57 Z2947 57)⟩,⟨⟨Z330,Z4693,Z330,Z330⟩,⟨Z1410,Z6734,Z1410,Z1410⟩,⟨(R u42 Z2256 42),(R (R Z7696 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3353⟩,⟨⟨(R u68 Z581 68),(R Z4857 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6927,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u114 Z2601 114),Z3675⟩,⟨⟨(R Z942 u27 27),Z5233,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1937,(R (R Z7136 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2755 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4302 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1195,Z5698,Z1195,Z1195⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7416,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4754 u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1473 u61 61),(R Z6775 u46 46),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z7768 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3428⟩,⟨⟨Z657,(R (R Z5057 u86 86) u90 90),Z657,Z657⟩,⟨(R Z1760 u106 106),(R (R Z7000 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2647,Z3719⟩,⟨⟨(R u4 Z986 4),Z5296,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,Z7179,Z1970,Z1970⟩,(R u53 Z2810 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4407,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5807,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2210 u47 47),(R Z7475 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3098⟩,⟨⟨(R u65 Z427 65),(R Z4780 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,(R Z6845 u47 47),Z1509,Z1509⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7812 u46 46) u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3527⟩,⟨⟨(R u15 Z711 15),(R Z5110 u86 86),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1822 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u114 Z2694 114),Z3801⟩,⟨⟨(R u53 Z1036 53),(R Z5370 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2005,Z7260,Z2005,Z2005⟩,(R Z2881 u64 64),(R Z4036 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4184 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5529,Z1129,Z1129⟩,⟨Z2033,Z7310,Z2033,Z2033⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4546,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1381 91),Z6581,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,(R (R Z7604 u64 64) u128 128),Z2237,Z2237⟩,(R Z3209 u125 125)⟩,⟨⟨(R u4 Z548 4),(R Z4838 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1635 96),(R (R Z6900 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2495,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2495,Z2495⟩,Z3596⟩,⟨⟨(R u65 Z845 65),(R Z5194 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z7092 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2729 53),Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4243,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,Z5581,Z1167,Z1167⟩,⟨Z2066,Z7378,Z2066,Z2066⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z335 4),Z4700,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),Z6742,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R Z7737 u46 46),Z2274,Z2274⟩,Z3372⟩,⟨⟨(R u68 Z589 68),(R Z4873 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1666 1),Z6937,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u114 (R Z2607 u113 113) 114),Z3684⟩,⟨⟨(R u91 Z954 91),Z5254,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1949 u46 46),(R Z7141 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2762 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4308 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1213 96),Z5721,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2125 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4761 u78 78) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,(R Z6789 u46 46),Z1485,Z1485⟩,⟨(R u109 Z2330 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3455⟩,⟨⟨Z664,(R Z5069 u86 86),Z664,Z664⟩,⟨Z1782,(R (R Z7008 u64 64) u128 128),Z1782,Z1782⟩,(R Z2661 u113 113),Z3758⟩,⟨⟨(R u68 Z999 68),Z5307,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,(R (R Z7187 u64 64) u128 128),Z1974,Z1974⟩,(R u63 (R u53 Z2821 53) 63),(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4414,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1294,Z5814,Z1294,Z1294⟩,⟨(R Z2215 u47 47),(R (R Z7482 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3102⟩,⟨⟨Z440,(R (R Z4787 u78 78) u90 90),Z440,Z440⟩,⟨Z1519,(R Z6853 u47 47),Z1519,Z1519⟩,⟨(R u109 Z2438 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3534⟩,⟨⟨(R u15 Z719 15),(R Z5129 u86 86),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1831 4),(R Z7050 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2700,Z3826⟩,⟨⟨(R u117 Z1062 117),(R Z5387 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z7274 u46 46),Z2010,Z2010⟩,Z2891,(R Z4043 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4128 u86 86) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R Z5408 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2018,(R (R Z7282 u64 64) u128 128),Z2018,Z2018⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z214 65),Z4498,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1313,Z5848,Z1313,Z1313⟩,⟨Z2221,(R (R Z7511 u64 64) u128 128),Z2221,Z2221⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4795 u78 78) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R (R Z6873 u64 64) u128 128),Z1553,Z1553⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7832 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3550⟩,⟨⟨Z758,(R Z5158 u86 86),Z758,Z758⟩,⟨(R u4 Z1838 4),Z7062,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2706 114),Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5552,Z1146,Z1146⟩,⟨Z2046,Z7348,Z2046,Z2046⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z301 15),Z4610,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1389 91),Z6722,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,(R (R Z7672 u64 64) u128 128),Z2242,Z2242⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u4 Z560 4),(R Z4846 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1644 96),(R Z6913 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2504 u128 128),Z3639⟩,⟨⟨(R Z887 u50 50),Z5223,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u117 Z1909 117),Z7113,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2740 117),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4266 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,Z5673,Z1178,Z1178⟩,⟨Z2077,(R (R Z7391 u64 64) u128 128),Z2077,Z2077⟩,Z2999⟩,⟨⟨(R u4 Z346 4),Z4714,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1439 96),(R Z6761 u47 47),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2287,(R Z7750 u46 46),Z2287,Z2287⟩,Z3385⟩,⟨⟨(R u15 Z602 15),(R Z4887 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u65 Z1698 65),(R (R Z6958 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3708⟩,⟨⟨Z970,Z5278,Z970,Z970⟩,⟨Z1959,(R (R Z7162 u64 64) u128 128),Z1959,Z1959⟩,(R u117 (R u114 Z2784 114) 117),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4388,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),Z5747,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u42 Z2158 42) u46 46),Z7456,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4768 u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z6809,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3471⟩,⟨⟨(R Z676 u46 46),(R (R Z5083 u86 86) u90 90),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1805,(R Z7024 u47 47),Z1805,Z1805⟩,Z2674,Z3763⟩,⟨⟨(R u68 Z1012 68),(R Z5336 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R Z7199 u47 47),Z1984,Z1984⟩,(R u117 Z2844 117),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4156 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5413 u90 90),Z1088,Z1088⟩,⟨Z2025,(R (R Z7292 u64 64) u128 128),Z2025,Z2025⟩,(R Z2910 u128 128)⟩,⟨⟨Z242,Z4520,Z242,Z242⟩,⟨(R u91 Z1372 91),Z5866,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2225,(R (R Z7556 u64 64) u128 128),Z2225,Z2225⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u15 Z500 15),(R Z4815 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2482,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2482,Z2482⟩,Z3585⟩,⟨⟨(R u96 Z803 96),(R Z5174 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1854 68),Z7071,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2717,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4233,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,Z5567,Z1155,Z1155⟩,⟨Z2058,Z7357,Z2058,Z2058⟩,(R u121 Z2944 121)⟩,⟨⟨Z317,Z4660,Z317,Z317⟩,⟨(R u91 Z1393 91),(R (R Z6730 u64 64) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u42 Z2253 42),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3341⟩,⟨⟨(R u68 Z574 68),(R Z4854 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6919,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u114 Z2597 114),Z3651⟩,⟨⟨(R Z938 u27 27),Z5230,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7132,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2751 117),Z3879⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4294 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,⟨Z2081,(R (R Z7397 u64 64) u128 128),Z2081,Z2081⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u4 Z353 4),Z4724,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1470 u61 61),Z6770,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2292 u106 106),(R (R Z7762 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3418⟩,⟨⟨Z653,(R Z4898 u78 78),Z653,Z653⟩,⟨(R Z1735 u50 50),(R (R Z6991 u64 64) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2639,Z3715⟩,⟨⟨(R u4 Z980 4),Z5293,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2807 53),(R (R Z3987 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4404,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z5798,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z7467 u64 64) u128 128),Z2189,Z2189⟩,Z3092⟩,⟨⟨(R u65 Z421 65),(R Z4775 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1506,(R (R Z6838 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u109 Z2377 109),Z7806,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3505⟩,⟨⟨(R u15 Z707 15),(R Z5103 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1815,(R (R Z7031 u46 46) u47 47),Z1815,Z1815⟩,(R Z2690 u50 50),Z3795⟩,⟨⟨Z1023,(R Z5356 u90 90),Z1023,Z1023⟩,⟨(R Z2001 u47 47),(R Z7253 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2859,(R Z4033 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4178 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5525,Z1098,Z1098⟩,⟨Z2029,(R Z7303 u46 46),Z2029,Z2029⟩,(R u57 Z2918 57)⟩,⟨⟨Z251,Z4538,Z251,Z251⟩,⟨(R u91 Z1377 91),Z6329,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2234,Z7583,Z2234,Z2234⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u91 Z529 91),(R Z4822 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1590 91),Z6892,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2489,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2489,Z2489⟩,Z3593⟩,⟨⟨(R u1 Z817 1),(R Z5185 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1862 68),(R Z7079 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2725 53),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4238,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1162,Z5577,Z1162,Z1162⟩,⟨Z2062,Z7365,Z2062,Z2062⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R Z332 u79 79),Z4694,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6738,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u42 Z2258 42),(R (R Z7704 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3355⟩,⟨⟨(R u68 Z583 68),(R Z4869 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6928 u46 46),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u114 Z2602 114),Z3677⟩,⟨⟨(R u91 Z945 91),Z5247,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1945 u46 46),Z7138,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2756 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4303 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1203 u32 32),Z5702,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7421,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4756 u78 78) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R (R Z6778 u64 64) u128 128),Z1476,Z1476⟩,⟨(R u109 Z2323 109),(R Z7779 u47 47),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z658,(R Z5059 u86 86),Z658,Z658⟩,⟨Z1765,Z7004,Z1765,Z1765⟩,Z2649,Z3721⟩,⟨⟨(R u4 Z987 4),Z5303,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,Z7183,Z1971,Z1971⟩,(R u63 (R u53 Z2817 53) 63),(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4408,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),Z5808,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),(R Z7476 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4781 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1510,(R (R Z6847 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u109 Z2428 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3530⟩,⟨⟨(R u15 Z713 15),(R Z5111 u86 86),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1825 4),Z7038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2697,Z3806⟩,⟨⟨(R u53 Z1038 53),(R Z5371 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2007,(R Z7261 u46 46),Z2007,Z2007⟩,(R Z2883 u64 64),(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4190 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,Z5535,Z1132,Z1132⟩,⟨Z2034,Z7323,Z2034,Z2034⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4596,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1384 91),Z6653,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2238,(R (R Z7642 u64 64) u128 128),Z2238,Z2238⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4840 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1637 96),Z6901,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2498,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3603⟩,⟨⟨(R Z859 u113 113),(R Z5201 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u117 Z1900 117),(R (R Z7094 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2732 53),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4244,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1169,Z5582,Z1169,Z1169⟩,⟨Z2070,(R Z7380 u47 47),Z2070,Z2070⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u4 Z339 4),Z4701,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6744 u46 46),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2275,(R Z7738 u47 47),Z2275,Z2275⟩,Z3373⟩,⟨⟨(R u68 Z590 68),(R Z4874 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1674 1),Z6941,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u114 (R Z2608 u113 113) 114),Z3686⟩,⟨⟨Z956,Z5255,Z956,Z956⟩,⟨(R Z1950 u46 46),(R Z7142 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2763 53),(R Z3910 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4374,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1215,Z5733,Z1215,Z1215⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7448,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4763 u78 78) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1487,(R Z6790 u47 47),Z1487,Z1487⟩,⟨(R u109 Z2334 109),(R Z7787 u46 46),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3456⟩,⟨⟨Z666,(R (R Z5074 u86 86) u90 90),Z666,Z666⟩,⟨Z1787,(R (R Z7015 u64 64) u128 128),Z1787,Z1787⟩,(R Z2662 u113 113),Z3759⟩,⟨⟨(R u68 Z1002 68),Z5308,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,Z7191,Z1975,Z1975⟩,(R u53 Z2822 53),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4416,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,Z5843,Z1300,Z1300⟩,⟨Z2216,(R (R Z7483 u46 46) u47 47),Z2216,Z2216⟩,(R Z3103 u128 128)⟩,⟨⟨Z452,(R (R Z4788 u78 78) u90 90),Z452,Z452⟩,⟨Z1520,(R (R Z6855 u64 64) u128 128),Z1520,Z1520⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7824 u47 47),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3540⟩,⟨⟨(R u15 Z722 15),(R Z5134 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1833 4),(R (R Z7052 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2701,Z3829⟩,⟨⟨(R u117 Z1064 117),(R Z5398 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2011,(R Z7275 u47 47),Z2011,Z2011⟩,Z2895,(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4134 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z5409 u90 90),Z1079,Z1079⟩,⟨Z2021,(R (R Z7287 u46 46) u47 47),Z2021,Z2021⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z218 65),Z4500,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1314,Z5850,Z1314,Z1314⟩,⟨Z2222,(R (R Z7530 u64 64) u128 128),Z2222,Z2222⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4796 u78 78) u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u15 Z1567 15),(R Z6874 u46 46),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7834 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3563⟩,⟨⟨(R u15 Z762 15),(R Z5160 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),Z7063,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u114 Z2707 114),Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,Z5554,Z1151,Z1151⟩,⟨Z2052,(R (R Z7352 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2934 121)⟩,⟨⟨Z304,Z4612,Z304,Z304⟩,⟨(R u91 Z1390 91),Z6726,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 Z2243 42),(R Z7675 u47 47),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3317⟩,⟨⟨(R u4 Z563 4),(R Z4847 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1646 96),(R Z6914 u47 47),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2505 u128 128),Z3642⟩,⟨⟨(R u114 Z894 114),Z5224,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7115 u47 47),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2741 117),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4278 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,Z5675,Z1179,Z1179⟩,⟨Z2078,(R (R Z7392 u46 46) u47 47),Z2078,Z2078⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u4 Z347 4),Z4721,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,(R (R Z6763 u64 64) u128 128),Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R (R Z7753 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3413⟩,⟨⟨(R u109 Z644 109),(R Z4894 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),Z6964,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,Z3710⟩,⟨⟨(R u4 Z973 4),Z5281,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,(R (R Z7166 u64 64) u128 128),Z1961,Z1961⟩,(R u117 (R u114 Z2785 114) 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4394,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),Z5748,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z7457 u46 46),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4770 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),Z6820,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3491⟩,⟨⟨(R Z677 u46 46),(R (R Z5084 u86 86) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1808,(R (R Z7026 u64 64) u128 128),Z1808,Z1808⟩,Z2675,Z3784⟩,⟨⟨(R u68 Z1013 68),(R Z5337 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,(R (R Z7201 u64 64) u128 128),Z1990,Z1990⟩,(R u117 Z2845 117),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4169 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R Z5415 u90 90),Z1090,Z1090⟩,⟨Z2026,Z7297,Z2026,Z2026⟩,(R Z2911 u128 128)⟩,⟨⟨Z248,Z4528,Z248,Z248⟩,⟨(R u91 Z1373 91),Z5869,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2228,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2228,Z2228⟩,Z3203⟩,⟨⟨(R u15 Z506 15),(R Z4817 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2484,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2484,Z2484⟩,Z3586⟩,⟨⟨(R u96 Z804 96),(R Z5175 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),Z7072,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2721 53),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4234,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,Z5568,Z1156,Z1156⟩,⟨Z2059,(R Z7358 u46 46),Z2059,Z2059⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,⟨⟨(R Z328 u79 79),Z4666,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1394,Z6732,Z1394,Z1394⟩,⟨(R u42 Z2254 42),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3351⟩,⟨⟨(R u68 Z577 68),(R Z4855 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6922,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u114 Z2599 114),Z3671⟩,⟨⟨Z940,Z5231,Z940,Z940⟩,⟨Z1924,(R Z7133 u46 46),Z1924,Z1924⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3880⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4298 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,Z5688,Z1186,Z1186⟩,⟨Z2082,(R (R Z7410 u64 64) u128 128),Z2082,Z2082⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u68 Z361 68),(R (R Z4751 u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1471 u61 61),Z6773,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2293,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2293,Z2293⟩,Z3422⟩,⟨⟨Z654,(R Z4899 u78 78),Z654,Z654⟩,⟨(R u114 Z1744 114),(R Z6997 u46 46),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2645,Z3716⟩,⟨⟨(R u4 Z982 4),Z5294,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1967,(R (R Z7172 u64 64) u128 128),Z1967,Z1967⟩,(R u63 (R u53 Z2808 53) 63),(R (R Z3988 u78 78) u90 90)⟩⟩,⟨⟨⟨Z175,Z4405,Z175,Z175⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5799,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2191,(R Z7470 u46 46),Z2191,Z2191⟩,Z3093⟩,⟨⟨(R u65 Z422 65),(R Z4777 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,Z6843,Z1507,Z1507⟩,⟨(R u109 Z2382 109),Z7810,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3506⟩,⟨⟨(R u15 Z708 15),(R Z5106 u86 86),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1816,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1816,Z1816⟩,(R Z2692 u50 50),Z3799⟩,⟨⟨(R u53 Z1027 53),(R Z5360 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2003 u47 47),(R Z7254 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2878,(R Z4034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4180 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5527,Z1100,Z1100⟩,⟨Z2030,(R Z7304 u47 47),Z2030,Z2030⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4542,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u91 Z1378 91),Z6549,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2235,(R (R Z7587 u64 64) u128 128),Z2235,Z2235⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u91 Z535 91),(R Z4823 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1633 96),Z6896,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2491,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2491,Z2491⟩,Z3594⟩,⟨⟨(R u65 Z840 65),(R Z5187 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2726 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4239,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1163,Z5578,Z1163,Z1163⟩,⟨Z2064,(R Z7367 u47 47),Z2064,Z2064⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z333 u79 79),Z4697,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1418 u27 27),Z6739,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2267,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2267,Z2267⟩,Z3357⟩,⟨⟨(R u68 Z586 68),(R Z4871 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,(R Z6929 u47 47),Z1659,Z1659⟩,(R u114 Z2604 114),Z3680⟩,⟨⟨(R u91 Z948 91),Z5249,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1946 u46 46),Z7139,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2757 53),Z3884⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4304 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),Z5703,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4757 u78 78) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1479,Z6783,Z1479,Z1479⟩,⟨(R u109 Z2325 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z660,(R Z5064 u86 86),Z660,Z660⟩,⟨Z1770,(R Z7005 u46 46),Z1770,Z1770⟩,Z2659,Z3729⟩,⟨⟨(R u4 Z989 4),Z5304,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,(R Z7184 u46 46),Z1972,Z1972⟩,(R u53 Z2818 53),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4410,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1280 121),Z5811,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,(R (R Z7478 u64 64) u128 128),Z2213,Z2213⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4782 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1517,Z6851,Z1517,Z1517⟩,⟨(R u109 Z2429 109),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3531⟩,⟨⟨(R u15 Z716 15),(R Z5112 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1827 4),Z7042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2698,Z3808⟩,⟨⟨(R u53 Z1039 53),(R Z5383 u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2008,(R Z7262 u47 47),Z2008,Z2008⟩,(R Z2884 u64 64),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5537,Z1134,Z1134⟩,⟨Z2035,Z7334,Z2035,Z2035⟩,(R u57 Z2928 57)⟩,⟨⟨Z281,Z4601,Z281,Z281⟩,⟨(R u91 Z1386 91),(R Z6657 u46 46),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,(R (R Z7651 u64 64) u128 128),Z2239,Z2239⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4842 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),Z6902,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2501 u128 128),Z3613⟩,⟨⟨Z864,(R Z5204 u90 90),Z864,Z864⟩,⟨(R u117 Z1903 117),Z7098,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2735 53),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4246,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,Z5584,Z1175,Z1175⟩,⟨Z2072,Z7383,Z2072,Z2072⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z340 4),Z4704,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6745 u47 47),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2276,(R (R Z7740 u64 64) u128 128),Z2276,Z2276⟩,Z3375⟩,⟨⟨(R u68 Z592 68),(R Z4884 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z6942 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u114 (R Z2609 u113 113) 114),Z3691⟩,⟨⟨(R u91 Z958 91),Z5261,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1952,(R (R Z7144 u64 64) u128 128),Z1952,Z1952⟩,(R u117 (R u114 Z2780 114) 117),Z3966⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4376,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1216 96),Z5735,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7449 u46 46),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3052⟩,⟨⟨(R u68 Z378 68),(R (R Z4764 u78 78) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1495 u125 125),(R (R Z6792 u64 64) u128 128),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2336 109),(R Z7788 u47 47),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3458⟩,⟨⟨Z669,(R (R Z5076 u86 86) u90 90),Z669,Z669⟩,⟨Z1789,(R Z7018 u46 46),Z1789,Z1789⟩,(R Z2665 u113 113),Z3760⟩,⟨⟨(R u68 Z1006 68),Z5310,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z7193,Z1976,Z1976⟩,(R u117 Z2833 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4472,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,Z5844,Z1302,Z1302⟩,⟨Z2217,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2217,Z2217⟩,(R Z3104 u128 128)⟩,⟨⟨(R u42 Z459 42),(R (R Z4790 u78 78) u90 90),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z1521 u32 32),(R Z6860 u47 47),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2454,(R (R Z7826 u64 64) u128 128),Z2454,Z2454⟩,Z3545⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5141 u86 86),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1834 4),Z7053,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u114 Z2703 114),Z3830⟩,⟨⟨(R u117 Z1065 117),(R Z5399 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2012,(R (R Z7277 u64 64) u128 128),Z2012,Z2012⟩,Z2897,(R Z4122 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4136 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R Z5410 u90 90),Z1082,Z1082⟩,⟨Z2023,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2023,Z2023⟩,Z2908⟩,⟨⟨(R u65 Z219 65),Z4502,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1368 91),Z5863,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2223,(R Z7536 u47 47),Z2223,Z2223⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4797 u78 78) u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u63 Z1568 63),(R (R Z6877 u64 64) u128 128),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7835,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3566⟩,⟨⟨(R u15 Z765 15),(R Z5161 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1851 68),(R Z7064 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2709,Z3839⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4218,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z5555,Z1153,Z1153⟩,⟨Z2053,Z7353,Z2053,Z2053⟩,(R u121 Z2937 121)⟩,⟨⟨Z310,Z4614,Z310,Z310⟩,⟨(R u91 Z1391 91),(R Z6727 u46 46),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2245 42),(R (R Z7677 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3331⟩,⟨⟨(R u4 Z564 4),(R Z4850 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),(R (R Z6916 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2506 u128 128),Z3645⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5226,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1913 117),(R (R Z7117 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2744 117),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4285 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,Z5676,Z1180,Z1180⟩,⟨Z2079,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2079,Z2079⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z351 4),Z4722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1450,Z6764,Z1450,Z1450⟩,⟨(R Z2290 u106 106),(R (R Z7758 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3415⟩,⟨⟨(R u109 Z645 109),(R Z4895 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1706 u113 113),(R (R Z6970 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2634,Z3712⟩,⟨⟨(R u4 Z976 4),Z5282,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,(R (R Z7167 u46 46) u47 47),Z1964,Z1964⟩,(R u117 Z2787 117),(R (R Z3985 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4396,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1231 u86 86),Z5750,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u42 Z2160 42),(R Z7458 u47 47),(R u42 Z2160 42),(R u42 Z2160 42)⟩,Z3076⟩,⟨⟨(R u65 Z415 65),(R Z4772 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1500,Z6824,Z1500,Z1500⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z7802 u64 64) u128 128),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3496⟩,⟨⟨(R Z678 u46 46),(R (R Z5085 u86 86) u90 90),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1813,(R Z7028 u47 47),Z1813,Z1813⟩,Z2683,Z3787⟩,⟨⟨(R u68 Z1015 68),(R Z5338 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1996,(R (R Z7237 u64 64) u128 128),Z1996,Z1996⟩,(R u117 Z2848 117),(R Z4031 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1092,Z5521,Z1092,Z1092⟩,⟨Z2027,Z7298,Z2027,Z2027⟩,(R u57 Z2914 57)⟩,⟨⟨Z249,Z4533,Z249,Z249⟩,⟨(R u91 Z1374 91),Z6149,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2230,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2230,Z2230⟩,Z3204⟩,⟨⟨(R Z517 u27 27),(R Z4819 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1581 96),(R (R Z6883 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2485,(R (R Z7842 u64 64) u128 128),Z2485,Z2485⟩,Z3589⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5176 u86 86),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1859 68),Z7073,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2722 53),Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4236,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,Z5569,Z1158,Z1158⟩,⟨Z2060,(R Z7359 u47 47),Z2060,Z2060⟩,Z2946⟩,⟨⟨(R Z329 u79 79),Z4668,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1409,Z6733,Z1409,Z1409⟩,⟨(R u42 Z2255 42),(R (R Z7687 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3352⟩,⟨⟨(R u68 Z580 68),(R Z4856 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6923,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u114 Z2600 114),Z3674⟩,⟨⟨(R Z941 u27 27),Z5232,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1931,(R Z7134 u47 47),Z1931,Z1931⟩,Z2753,Z3881⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4301 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1189,Z5689,Z1189,Z1189⟩,⟨Z2083,Z7412,Z2083,Z2083⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1472 u61 61),Z6774,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2294 u106 106),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3427⟩,⟨⟨Z655,(R Z4901 u78 78),Z655,Z655⟩,⟨(R u114 Z1750 114),(R Z6998 u47 47),(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2646,Z3718⟩,⟨⟨(R u4 Z984 4),Z5295,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,Z7173,Z1968,Z1968⟩,(R u53 Z2809 53),(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4406,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5800,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R Z7471 u47 47),Z2198,Z2198⟩,Z3094⟩,⟨⟨(R u65 Z424 65),(R Z4779 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1508,(R Z6844 u46 46),Z1508,Z1508⟩,⟨Z2388,(R (R Z7811 u64 64) u128 128),Z2388,Z2388⟩,Z3517⟩,⟨⟨(R u15 Z710 15),(R Z5108 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1818,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1818,Z1818⟩,(R u114 Z2693 114),Z3800⟩,⟨⟨(R u53 Z1032 53),(R Z5369 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2004,(R (R Z7256 u64 64) u128 128),Z2004,Z2004⟩,(R Z2880 u64 64),(R Z4035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4182 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5528,Z1101,Z1101⟩,⟨Z2032,(R (R Z7306 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z277 u86 86),Z4544,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1379 91),(R (R Z6565 u64 64) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2236,(R (R Z7596 u64 64) u128 128),Z2236,Z2236⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z541 u79 79),(R Z4824 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1634 96),(R Z6898 u47 47),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2493,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2493,Z2493⟩,Z3595⟩,⟨⟨(R u65 Z843 65),(R Z5188 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),Z7085,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2728 53),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4242,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,Z5579,Z1165,Z1165⟩,⟨Z2065,(R (R Z7369 u64 64) u128 128),Z2065,Z2065⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z334,Z4698,Z334,Z334⟩,⟨(R (R Z1419 u27 27) u32 32),Z6740,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2273,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2273,Z2273⟩,Z3359⟩,⟨⟨(R u68 Z587 68),(R Z4872 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R (R Z6931 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u114 Z2606 114),Z3683⟩,⟨⟨(R u91 Z952 91),Z5251,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1948 u46 46),Z7140,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2761 53),Z3885⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4306 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),Z5705,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z7442,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4759 u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1481,Z6784,Z1481,Z1481⟩,⟨(R u109 Z2328 109),(R Z7784 u47 47),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3454⟩,⟨⟨Z663,(R Z5066 u86 86),Z663,Z663⟩,⟨Z1776,(R Z7006 u47 47),Z1776,Z1776⟩,(R Z2660 u113 113),Z3756⟩,⟨⟨(R u4 Z990 4),Z5305,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z7185 u47 47),Z1973,Z1973⟩,(R u63 (R u53 Z2820 53) 63),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4412,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1291,Z5812,Z1291,Z1291⟩,⟨(R Z2214 u47 47),(R Z7480 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4785 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1518,(R Z6852 u46 46),Z1518,Z1518⟩,⟨Z2432,(R (R Z7817 u64 64) u128 128),Z2432,Z2432⟩,Z3533⟩,⟨⟨(R u15 Z717 15),(R Z5113 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1828 4),Z7047,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2699,Z3823⟩,⟨⟨Z1044,(R Z5386 u90 90),Z1044,Z1044⟩,⟨Z2009,(R (R Z7264 u64 64) u128 128),Z2009,Z2009⟩,(R Z2885 u64 64),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z5538,Z1135,Z1135⟩,⟨Z2038,Z7338,Z2038,Z2038⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u15 Z290 15),Z4606,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u91 Z1387 91),(R (R Z6685 u64 64) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,(R (R Z7659 u64 64) u128 128),Z2240,Z2240⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z4844 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),Z6908,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2502,Z3620⟩,⟨⟨Z869,(R Z5205 u90 90),Z869,Z869⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7108,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R (R u53 Z2736 53) u61 61),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4248,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,Z5656,Z1176,Z1176⟩,⟨Z2073,(R Z7385 u47 47),Z2073,Z2073⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u4 Z341 4),Z4710,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6747 u64 64) u128 128),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2278,(R Z7744 u46 46),Z2278,Z2278⟩,Z3376⟩,⟨⟨Z595,(R Z4885 u78 78),Z595,Z595⟩,⟨(R u65 Z1692 65),(R Z6943 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u114 (R Z2610 u113 113) 114),Z3696⟩,⟨⟨(R u91 Z961 91),Z5264,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1954,(R (R Z7151 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2781 117),(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4380,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),Z5736,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2151 42),(R Z7450 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3072⟩,⟨⟨(R u68 Z379 68),(R (R Z4765 u78 78) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u125 125),Z6796,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7790 u64 64) u128 128),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3462⟩,⟨⟨(R Z674 u46 46),(R (R Z5077 u86 86) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1796,(R Z7019 u47 47),Z1796,Z1796⟩,Z2666,Z3761⟩,⟨⟨(R u68 Z1008 68),(R Z5328 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z7197,Z1977,Z1977⟩,(R u117 Z2835 117),(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4480,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,Z5845,Z1305,Z1305⟩,⟨Z2219,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2219,Z2219⟩,Z3158⟩,⟨⟨Z461,(R (R Z4792 u78 78) u90 90),Z461,Z461⟩,⟨(R u96 Z1530 96),(R Z6865 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2472,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2472,Z2472⟩,Z3546⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5144 u86 86),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1836 4),Z7058,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2704 114),Z3831⟩,⟨⟨(R u117 Z1067 117),(R Z5400 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,(R Z7279 u46 46),Z2013,Z2013⟩,Z2901,(R Z4124 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25882 ok25882)
