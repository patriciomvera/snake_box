import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s18639 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035923578652721198) (lf 90117) (lf 90117)) (node (lf 1071953480082866318) (lf 5682236762817187397644) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135805324288199) (lf 120960775290942) (lf 135805324288199) (lf 135805324288199)) (lf 3375461)) (node (node (lf 11476770955) (lf 125351037190230) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 990906276626694156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175177933) (lf 15301910628)) (node (node (lf 12147957909) (lf 138003474448404) (lf 12147957909) (lf 12147957909)) (node (lf 5973352521) (lf 6125039689778361270292) (lf 5973352521) (lf 5973352521)) (lf 2007221) (lf 1080959575597105180)) (node (node (lf 1319057) (lf 1022418281623388198) (lf 1319057) (lf 1319057)) (node (lf 1080978823225868432) (lf 990893083426488346) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3162391) (lf 13690830902))) (node (node (node (lf 1204363) (lf 8855355988668131672116) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 666609714825691148) (lf 3959857203) (lf 3959857203)) (lf 7584161865) (lf 3252619)) (node (node (lf 1171471) (lf 1022395190134030348) (lf 1171471) (lf 1171471)) (node (lf 139100906021045) (lf 6125012664882062114830) (lf 139100906021045) (lf 139100906021045)) (lf 1974385) (lf 1026919680013271092)) (node (node (lf 5973155865) (lf 1130491477735243802) (lf 5973155865) (lf 5973155865)) (node (lf 13758980235) (lf 990895282047123476) (lf 13758980235) (lf 13758980235)) (lf 1693418338862694456) (lf 125351036895260)) (node (node (lf 56628540203047) (lf 124809335144496) (lf 56628540203047) (lf 56628540203047)) (node (lf 990910679371776148) (lf 990893083829141536) (lf 990910679371776148) (lf 990910679371776148)) (lf 3227943) (lf 13690945612))) (node (node (node (lf 122887) (lf 1135019264605519926) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 693631312589963276) (lf 103915996995749) (lf 103915996995749)) (lf 892971) (lf 3383707)) (node (node (lf 5436219409) (lf 138003474382860) (lf 5436219409) (lf 5436219409)) (node (lf 1450145) (lf 7674638246268285353998) (lf 1450145) (lf 1450145)) (lf 958547) (lf 125353251864666)) (node (node (lf 10404368996933625331722) (lf 1022407286104293408) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 121509793800333) (lf 6936804516513626652694) (lf 121509793800333) (lf 121509793800333)) (lf 1720444884832141422) (lf 131948912230428)) (node (node (lf 7046832169) (lf 1130517868296405052) (lf 7046832169) (lf 7046832169)) (node (lf 1558312547387064394) (lf 6936768496512700645414) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3440955) (lf 15301640288))) (node (node (node (lf 1253509) (lf 102261024538682) (lf 1253509) (lf 1253509)) (node (lf 34638307581975) (lf 6789149493632830849036) (lf 34638307581975) (lf 34638307581975)) (lf 1958091) (lf 125351036682245)) (node (node (lf 10403094675) (lf 1130522263255973902) (lf 10403094675) (lf 10403094675)) (node (lf 8412634141899923931268) (lf 8560262105793049591822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056371) (lf 126452763705446)) (node (node (lf 10805764239) (lf 1130522264463933472) (lf 10805764239) (lf 10805764239)) (node (lf 1712209) (lf 7674566195271317061658) (lf 1712209) (lf 1712209)) (lf 3178765) (lf 11677384750)) (node (node (lf 3154468875) (lf 1022435875822960708) (lf 3154468875) (lf 3154468875)) (node (lf 1859747) (lf 990910677089189936) (lf 1859747) (lf 1859747)) (lf 3211601) (lf 95663954509870)))) (node (node (node (node (lf 286727) (lf 8855473078959908634670) (lf 286727) (lf 286727)) (node (lf 62125695688745) (lf 6789041407241773760524) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076870068535266394310) (lf 990910678565584966) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424615)) (node (node (lf 11476885643) (lf 1035953265466703962) (lf 11476885643) (lf 11476885643)) (node (lf 1126003273486450858) (lf 6124985643284297842702) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1957999) (lf 16912523388)) (node (node (lf 84023517546404981246148614) (lf 1022408384944848918) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14564270279) (lf 720657308400746516) (lf 14564270279) (lf 14564270279)) (lf 974935) (lf 918833285130780700)) (node (node (lf 11476983971) (lf 1022425978204897318) (lf 11476983971) (lf 11476983971)) (node (lf 6107586579) (lf 990900780007997466) (lf 6107586579) (lf 6107586579)) (lf 3326231) (lf 16107044918))) (node (node (node (lf 1597587) (lf 98964502954036) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 8559955859918876213260) (lf 12148170899) (lf 12148170899)) (lf 132506789404873) (lf 3449251)) (node (node (lf 11745222795) (lf 1022405085738827788) (lf 11745222795) (lf 11745222795)) (node (lf 69823216705591) (lf 7969687072256372719630) (lf 69823216705591) (lf 69823216705591)) (lf 13577312605488510795824) (lf 98964973010996)) (node (node (lf 14563877015) (lf 1022418280818081818) (lf 14563877015) (lf 14563877015)) (node (lf 44535388872717) (lf 5903651740395191353366) (lf 44535388872717) (lf 44535388872717)) (lf 1007675) (lf 102260353220636)) (node (node (lf 8486285992611741450374) (lf 138001057824824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269854576788) (lf 990900780410650656) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3260721) (lf 13691240524))) (node (node (node (lf 1171591) (lf 6443188278) (lf 1171591) (lf 1171591)) (node (lf 103915996881045) (lf 8559982881516640485388) (lf 103915996881045) (lf 103915996881045)) (lf 909355) (lf 3506559)) (node (node (lf 14026940559) (lf 1130491476929937422) (lf 14026940559) (lf 14026940559)) (node (lf 13356277955) (lf 7969822180245194080270) (lf 13356277955) (lf 13356277955)) (lf 811091) (lf 138546787336197)) (node (node (lf 18143888236565) (lf 1130500274231050272) (lf 18143888236565) (lf 18143888236565)) (node (lf 8117504253868195217548) (lf 990895282181341206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072817) (lf 125351037190172)) (node (node (lf 12416524455) (lf 138003474776124) (lf 12416524455) (lf 12416524455)) (node (lf 16980353229) (lf 990895283255083046) (lf 16980353229) (lf 16980353229)) (lf 3547567) (lf 131956697071716))) (node (node (node (lf 1384593) (lf 1026922976333479994) (lf 1384593) (lf 1384593)) (node (lf 1515577) (lf 7674638245168773726220) (lf 1515577) (lf 1515577)) (lf 2056395) (lf 126452897726492)) (node (node (lf 12013723795) (lf 1022399588717477908) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821732469624815622) (lf 7969669061156398088212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224480056518695862450) (lf 442396)) (node (node (lf 1269911) (lf 1130531060557086752) (lf 1269911) (lf 1269911)) (node (lf 62128917192777) (lf 990882088310046746) (lf 62128917192777) (lf 62128917192777)) (lf 3162383) (lf 11677728814)) (node (node (lf 12550758539) (lf 1022435875957178438) (lf 12550758539) (lf 12550758539)) (node (lf 64328208785445) (lf 936849882932035640) (lf 64328208785445) (lf 64328208785445)) (lf 3178841) (lf 95665967775790)))) (node (node (node (node (lf 286739) (lf 7527109350565335220276) (lf 286739) (lf 286739)) (node (lf 1369155862660448272) (lf 990869992742436876) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 62129454243941) (lf 3285391)) (node (node (lf 9887580933094851559428) (lf 1080989262411497568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126002723126591642) (lf 5682272792713718054926) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7449927727) (lf 95666572050478)) (node (node (lf 2214797335) (lf 1022424877619511318) (lf 2214797335) (lf 2214797335)) (node (lf 15638012101) (lf 8560009907512451268628) (lf 15638012101) (lf 15638012101)) (lf 8523800631) (lf 1026919677798285340)) (node (node (lf 125906229436579) (lf 1044959919260631078) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584277) (lf 6789140497428692369440) (lf 14161584277) (lf 14161584277)) (lf 3211553) (lf 12482986042))) (node (node (node (lf 172037) (lf 8855473082258443518004) (lf 172037) (lf 172037)) (node (lf 33538930286643) (lf 675616914080448524) (lf 33538930286643) (lf 33538930286643)) (lf 1080992019110461640) (lf 3375485)) (node (node (lf 2214731791) (lf 1022418279878557708) (lf 2214731791) (lf 2214731791)) (node (lf 12685090977) (lf 990879888481452046) (lf 12685090977) (lf 12685090977)) (lf 16175177961) (lf 1026922978548154426)) (node (node (lf 12416458905) (lf 1022425977399590938) (lf 12416458905) (lf 12416458905)) (node (lf 12249124497688531337228) (lf 990876590483390486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1711436586065756268) (lf 1080966172666970140)) (node (node (lf 2751782949) (lf 1130517868027969592) (lf 2751782949) (lf 2751782949)) (node (lf 12618104419557713788950) (lf 1044956070567280672) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3522871) (lf 16107044950))) (node (node (node (lf 204817) (lf 8456503350) (lf 204817) (lf 204817)) (node (lf 9002839869819446395028) (lf 6936696424625011425292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 109412288176133264657432618) (lf 229381)) (node (node (lf 14027071633) (lf 1022418280012775438) (lf 14027071633) (lf 14027071633)) (node (lf 11953832472922519257092) (lf 936826793187852302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2007267) (lf 125351037239301)) (node (node (lf 33537051025429) (lf 1130506871300915232) (lf 33537051025429) (lf 33537051025429)) (node (lf 8707854109071898083468) (lf 990900779739562006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3514795) (lf 126450683084828)) (node (node (lf 15637749925) (lf 138002668585022) (lf 15637749925) (lf 15637749925)) (node (lf 193520556769312) (lf 990910676418101286) (lf 193520556769312) (lf 193520556769312)) (lf 3162439) (lf 15436071014))) (node (node (node (lf 1646761) (lf 1135009369001033786) (lf 1646761) (lf 1646761)) (node (lf 11511025036863824265240) (lf 7969822179145682452492) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7584194661) (lf 138547525812252)) (node (node (lf 7748434236364146507923) (lf 1022408384810631188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 6493947549655459119124) (lf 1646665) (lf 1646665)) (lf 8389566565) (lf 737308)) (node (node (lf 1318945) (lf 1022420480512458788) (lf 1318945) (lf 1318945)) (node (lf 101553901350691461164236816) (lf 792718200973688858) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3293455) (lf 102266661453876)) (node (node (lf 26941189316623) (lf 124809335406672) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003074085041039229124) (lf 990910677626060856) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391835) (lf 837765196658720814)))) (node (node (node (node (lf 1204357) (lf 837768495193604148) (lf 1204357) (lf 1204357)) (node (lf 16174686353) (lf 6124985642184786214924) (lf 16174686353) (lf 16174686353)) (lf 7584161895) (lf 3482023)) (node (node (lf 79174300680324) (lf 1080989263351119972) (lf 79174300680324) (lf 79174300680324)) (node (lf 68723570860061) (lf 675618013592076302) (lf 68723570860061) (lf 68723570860061)) (lf 16175194287) (lf 95666438127662)) (node (node (lf 3825410069) (lf 124809334931478) (lf 3825410069) (lf 3825410069)) (node (lf 6107537483) (lf 6936804515414115024916) (lf 6107537483) (lf 6107537483)) (lf 7852597305) (lf 98964502642716)) (node (node (lf 8412526037914533249156) (lf 1022431476434206768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16443449493) (lf 6789194540624220913696) (lf 16443449493) (lf 16443449493)) (lf 3195173) (lf 131953878499386))) (node (node (node (lf 1220741) (lf 1026922976333217846) (lf 1220741) (lf 1220741)) (node (lf 33538661720085) (lf 6125012663782550487052) (lf 33538661720085) (lf 33538661720085)) (lf 1080992019110232232) (lf 3473789)) (node (node (lf 3288473613) (lf 1022425976460066828) (lf 3288473613) (lf 3288473613)) (node (lf 1548449) (lf 747675607630135310) (lf 1548449) (lf 1548449)) (lf 16175145137) (lf 1135009369739460666)) (node (node (lf 1269787) (lf 1130522264061280282) (lf 1269787) (lf 1269787)) (node (lf 121510062301381) (lf 7969714098252183502870) (lf 121510062301381) (lf 121510062301381)) (lf 16980484317) (lf 1026932871938015260)) (node (node (lf 3288670245) (lf 1044959920468590648) (lf 3288670245) (lf 3288670245)) (node (lf 6510288969) (lf 990893084097576996) (lf 6510288969) (lf 6510288969)) (lf 3277113) (lf 15301640282))) (node (node (node (lf 1253511) (lf 918836584605384762) (lf 1253511) (lf 1253511)) (node (lf 34638441930791) (lf 990879888347234316) (lf 34638441930791) (lf 34638441930791)) (lf 1941707) (lf 98959536390151)) (node (node (lf 1543675923) (lf 1022425976594284558) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 7969885230639977381902) (lf 15369543875) (lf 15369543875)) (lf 2023651) (lf 8456503303)) (node (node (lf 33537319477261) (lf 1022425977802244128) (lf 33537319477261) (lf 33537319477261)) (node (lf 1958097) (lf 6493974574551758274586) (lf 1958097) (lf 1958097)) (lf 3227913) (lf 1080989262411497500)) (node (node (lf 8560118009301034123428) (lf 127558583386174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 843875) (lf 936845484885524528) (lf 843875) (lf 843875)) (lf 3342663) (lf 7527082325669036064814))) (node (node (node (lf 1812045835) (lf 1135009369135480890) (lf 1812045835) (lf 1812045835)) (node (lf 1531963) (lf 120955674804236) (lf 1531963) (lf 1531963)) (lf 7315693645) (lf 12483338298)) (node (node (lf 10182836929063844724740) (lf 1022425976996937748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7047028807) (lf 7674539170375017906196) (lf 7047028807) (lf 7047028807)) (lf 2072821) (lf 16107044892)) (node (node (lf 10625756950164750401552) (lf 1022435873675477028) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16174948553) (lf 990888685379911706) (lf 16174948553) (lf 16174948553)) (lf 3227925) (lf 131953475846196)) (node (node (lf 96218744414351) (lf 138003475005528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892455) (lf 990910677894496316) (lf 1892455) (lf 1892455)) (lf 3318163) (lf 95665968037934))))) (node (node (node (node (node (lf 155653) (lf 95665968119854) (lf 155653) (lf 155653)) (node (lf 1071953480082833550) (lf 5903597691702104670220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135805324288167) (lf 127558113624126) (lf 135805324288167) (lf 135805324288167)) (lf 3424613)) (node (node (lf 13624254603) (lf 131948912263254) (lf 13624254603) (lf 13624254603)) (node (lf 94905178115550791936065562) (lf 990910674673270796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16980484325) (lf 15435874309)) (node (node (lf 810731505810817156) (lf 1044959918052671508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7047094345) (lf 6493974571253223391252) (lf 7047094345) (lf 7047094345)) (lf 2023543) (lf 95665967710236)) (node (node (lf 2617548835) (lf 1022420480646676518) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 990895282449776666) (lf 1728595) (lf 1728595)) (lf 3211543) (lf 737334))) (node (node (node (lf 1335435) (lf 918833288486420532) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 7674512144379207122956) (lf 3959873587) (lf 3959873587)) (lf 7584161833) (lf 3375481)) (node (node (lf 1215980696489771014) (lf 1022398488668962828) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16980091061) (lf 6493947546356924235790) (lf 16980091061) (lf 16980091061)) (lf 62129454063665) (lf 1080962874132037637)) (node (node (lf 10268893333) (lf 1022407285701640218) (lf 10268893333) (lf 10268893333)) (node (lf 1663171) (lf 120956211675156) (lf 1663171) (lf 1663171)) (lf 1024123) (lf 131948911968284)) (node (node (lf 88858040197222780681601030) (lf 138003474677808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1098999269854691476) (lf 990895282852429856) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3178801) (lf 13690994764))) (node (node (node (lf 188423) (lf 6443155510) (lf 188423) (lf 188423)) (node (lf 99517816152213) (lf 7674539165976971395084) (lf 99517816152213) (lf 99517816152213)) (lf 909411) (lf 3408255)) (node (node (lf 9731956877) (lf 1044959917515800588) (lf 9731956877) (lf 9731956877)) (node (lf 103366442483872) (lf 990888684574605326) (lf 103366442483872) (lf 103366442483872)) (lf 958515) (lf 125353386082394)) (node (node (lf 12550627475) (lf 1130493677161185312) (lf 12550627475) (lf 12550627475)) (node (lf 130305886822541) (lf 7969822184643240591382) (lf 130305886822541) (lf 130305886822541)) (lf 14093884496544902529086) (lf 138546787303452)) (node (node (lf 7046897705) (lf 1022435875286089788) (lf 7046897705) (lf 7046897705)) (node (lf 1558312547387064346) (lf 990888686185218086) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3506491) (lf 16107044960))) (node (node (node (lf 1384581) (lf 1080966172667199546) (lf 1384581) (lf 1384581)) (node (lf 93696104730989123407855654) (lf 747674508118507532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1958059) (lf 125351036682247)) (node (node (lf 12013707411) (lf 124809334865934) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1044956069359321102) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 126452897923174)) (node (node (lf 1319063) (lf 124809335013408) (lf 1319063) (lf 1319063)) (node (lf 62127843418185) (lf 7969714100451206758426) (lf 62127843418185) (lf 62127843418185)) (lf 3195149) (lf 102266258800686)) (node (node (lf 12550791339) (lf 124809335308356) (lf 12550791339) (lf 12550791339)) (node (lf 1876069) (lf 846777889176649784) (lf 1876069) (lf 1876069)) (lf 3244369) (lf 1026916379263418414)))) (node (node (node (node (lf 155659) (lf 9298194936729743179822) (lf 155659) (lf 155659)) (node (lf 1369121227842846736) (lf 639588117061419020) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781695141208057757862) (lf 990910679236673616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383)) (node (node (lf 13624369291) (lf 1080989262411497562) (lf 13624369291) (lf 13624369291)) (node (lf 1126003273486450842) (lf 666610814337318926) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7584211047) (lf 1089662)) (node (node (lf 83573018345606) (lf 1130500273559961622) (lf 83573018345606) (lf 83573018345606)) (node (lf 15638012103) (lf 7674566191972782178324) (lf 15638012103) (lf 15638012103)) (lf 974903) (lf 98961818288156)) (node (node (lf 1351717) (lf 1022431475763118118) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 990906277566218266) (lf 1728707) (lf 1728707)) (lf 3162395) (lf 1032246))) (node (node (node (lf 1597603) (lf 1035926877187604532) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 5682272791614206427148) (lf 12550824099) (lf 12550824099)) (lf 132506789404841) (lf 3473785)) (node (node (lf 1433743) (lf 1022407284762116108) (lf 1433743) (lf 1433743)) (node (lf 69823216705583) (lf 990876589946519566) (lf 69823216705583) (lf 69823216705583)) (lf 16175194345) (lf 125353251864630)) (node (node (lf 10805780629) (lf 1022420479841370138) (lf 10805780629) (lf 10805780629)) (node (lf 12249124497688531386436) (lf 6125012669280108625942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2072827) (lf 102260621656092)) (node (node (lf 1035920284480454790) (lf 1022424879901212728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48934106488855) (lf 8560181050895361425440) (lf 48934106488855) (lf 48934106488855)) (lf 3309873) (lf 737366))) (node (node (node (lf 1237127) (lf 125351037190198) (lf 1237127) (lf 1237127)) (node (lf 6936804533563976614036) (lf 6125039685380314759180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 811083) (lf 3539327)) (node (node (lf 10805715085) (lf 1022407284896333838) (lf 10805715085) (lf 10805715085)) (node (lf 14161600707) (lf 990893082621181966) (lf 14161600707) (lf 14161600707)) (lf 811059) (lf 138546787336199)) (node (node (lf 18143888236557) (lf 1022418281220735008) (lf 18143888236557) (lf 18143888236557)) (node (lf 8707800064226900869260) (lf 936831191234363414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2064624) (lf 131948912263196)) (node (node (lf 15637749927) (lf 1044959920737026108) (lf 15637749927) (lf 15637749927)) (node (lf 16913244364) (lf 936839987327385638) (lf 16913244364) (lf 16913244364)) (lf 3195205) (lf 138553766936676))) (node (node (node (lf 1646737) (lf 1080966172667232314) (lf 1646737) (lf 1646737)) (node (lf 3825655861) (lf 990888684440387596) (lf 3825655861) (lf 3825655861)) (lf 2056363) (lf 131948911755271)) (node (node (lf 14161207443) (lf 1022401787740766228) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504451858438) (lf 990874391325884436) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1024117) (lf 12482723868)) (node (node (lf 1269903) (lf 1022408385884373028) (lf 1269903) (lf 1269903)) (node (lf 12396644407632368042000) (lf 6494001596149522546714) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3211535) (lf 131953073193006)) (node (node (lf 837765199679471754) (lf 124809335324742) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 107598678076773038304280644) (lf 972878680487870520) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227993) (lf 837765194645454894)))) (node (node (node (node (lf 548883) (lf 837768493180338228) (lf 548883) (lf 548883)) (node (lf 11879702697) (lf 5682263784414951669772) (lf 11879702697) (lf 11879702697)) (lf 7047274597) (lf 3375473)) (node (node (lf 81000833945388945089052676) (lf 1080990361923141728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548349) (lf 5903633721598635327502) (lf 1548349) (lf 1548349)) (lf 8523735087) (lf 1080959577006932014)) (node (node (lf 3825410071) (lf 1022425977131155478) (lf 3825410071) (lf 3825410071)) (node (lf 14564335817) (lf 990882087907393556) (lf 14564335817) (lf 14564335817)) (lf 7986798647) (lf 1035926877187244060)) (node (node (lf 125906229469349) (lf 1022418282294476848) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832836805) (lf 990882088712699936) (lf 14832836805) (lf 14832836805)) (lf 3244321) (lf 12483035194))) (node (node (node (lf 303109) (lf 1080962875072053300) (lf 303109) (lf 303109)) (node (lf 33538930286629) (lf 7969669056758351577100) (lf 33538930286629) (lf 33538930286629)) (lf 1080992019110461608) (lf 3391869)) (node (node (lf 3288473615) (lf 1022420478901846028) (lf 3288473615) (lf 3288473615)) (node (lf 1548473) (lf 738668408375377934) (lf 1548473) (lf 1548473)) (lf 16175177937) (lf 1026922978682372154)) (node (node (lf 14563942553) (lf 1022431474957811738) (lf 14563942553) (lf 14563942553)) (node (lf 114912724082829) (lf 6125039690877872898070) (lf 114912724082829) (lf 114912724082829)) (lf 14020088513050675347516) (lf 1135009369000722460)) (node (node (lf 3288670247) (lf 1022435875017654328) (lf 3288670247) (lf 3288670247)) (node (lf 1777753) (lf 8560036937906308562980) (lf 1777753) (lf 1777753)) (lf 3178809) (lf 16912449622))) (node (node (node (lf 598033) (lf 125352782102582) (lf 598033) (lf 598033)) (node (lf 9002857884217955877012) (lf 720652910354235404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1958125) (lf 1089564)) (node (node (lf 14027202705) (lf 1130504671069667342) (lf 14027202705) (lf 14027202705)) (node (lf 11953940559313576148996) (lf 972855590743687182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007251) (lf 125353251864672)) (node (node (lf 33537051025421) (lf 124805307678752) (lf 33537051025421) (lf 33537051025421)) (node (lf 1712331) (lf 990906277297782806) (lf 1712331) (lf 1712331)) (lf 3383707) (lf 138546787385372)) (node (node (lf 12416589993) (lf 138003205521470) (lf 12416589993) (lf 12416589993)) (node (lf 193520556703776) (lf 990893084902883376) (lf 193520556703776) (lf 193520556703776)) (lf 3227975) (lf 16107159664))) (node (node (node (lf 7379454317793767374980) (lf 102263037886522) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416622761) (lf 990893082486964236) (lf 12416622761) (lf 12416622761)) (lf 8389533805) (lf 11678031918)) (node (node (lf 1220629) (lf 1022418280415428628) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 6789095454835348815892) (lf 4899528773) (lf 4899528773)) (lf 8389566517) (lf 786460)) (node (node (lf 53328528777241) (lf 1022424878559035428) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027432137) (lf 7231916395095520575514) (lf 14027432137) (lf 14027432137)) (lf 3326223) (lf 12080300084)) (node (node (lf 34637904994319) (lf 138003474939984) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003074085041039229092) (lf 1044956072177893432) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440987) (lf 8855355985369596788782)))) (node (node (node (node (lf 1138823) (lf 918833286473154612) (lf 1138823) (lf 1138823)) (node (lf 1080961229026295952) (lf 6493920523659648335884) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7047274537) (lf 3424627)) (node (node (lf 918813498284261508) (lf 1135032458879664228) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 68723570810909) (lf 7305586271203111387150) (lf 68723570810909) (lf 68723570810909)) (lf 1958119) (lf 95665967710215)) (node (node (lf 5972893717) (lf 1044959918186889238) (lf 5972893717) (lf 5972893717)) (node (lf 6107521091) (lf 7674674278363839266836) (lf 6107521091) (lf 6107521091)) (lf 7047159865) (lf 5771804700)) (node (node (lf 1026919682161262724) (lf 1130517867491098672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14832672917) (lf 7674638256163890004000) (lf 14832672917) (lf 14832672917)) (lf 3227941) (lf 138550948364346))) (node (node (node (lf 1351813) (lf 1135009369000722486) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337380) (lf 6493947545257412608012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1080992018976014504) (lf 3506557)) (node (node (lf 5435957261) (lf 1022431474018287628) (lf 5435957261) (lf 5435957261)) (node (lf 12416589985) (lf 990883187016384526) (lf 12416589985) (lf 12416589985)) (lf 132506789224625) (lf 112156226453511)) (node (node (lf 50029725442067) (lf 124809334964250) (lf 50029725442067) (lf 50029725442067)) (node (lf 114912724033677) (lf 990879889018322966) (lf 114912724033677) (lf 114912724033677)) (lf 16980353213) (lf 1080976068271767580)) (node (node (lf 3825541157) (lf 124807186726972) (lf 3825541157) (lf 3825541157)) (node (lf 6510288921) (lf 990895283120865316) (lf 6510288921) (lf 6510288921)) (lf 3309881) (lf 16107044954))) (node (node (node (lf 1384583) (lf 918836585008037946) (lf 1384583) (lf 1384583)) (node (lf 34638441930775) (lf 8560009903114404757516) (lf 34638441930775) (lf 34638441930775)) (lf 1941675) (lf 112155286536199)) (node (node (lf 1812111379) (lf 1022431474152505358) (lf 1812111379) (lf 1812111379)) (node (lf 13758963909) (lf 990900779202691086) (lf 13758963909) (lf 13758963909)) (lf 2023603) (lf 1035953267681312868)) (node (node (lf 33537050976269) (lf 1022431475360464928) (lf 33537050976269) (lf 33537050976269)) (node (lf 1712271) (lf 6789122479731647971354) (lf 1712271) (lf 1712271)) (lf 3260681) (lf 1080990361923141660)) (node (node (lf 1400875) (lf 138004279394366) (lf 1400875) (lf 1400875)) (node (lf 1876195) (lf 972874282441359408) (lf 1876195) (lf 1876195)) (lf 3375437) (lf 8855247898978539700270))) (node (node (node (lf 1812062219) (lf 112156629188684) (lf 1812062219) (lf 1812062219)) (node (lf 34638710399003) (lf 1044912086343729164) (lf 34638710399003) (lf 34638710399003)) (lf 8389501005) (lf 13691297868)) (node (node (lf 10182836931263069331460) (lf 1022431474555158548) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 5436416069) (lf 7969687075554907602964) (lf 5436416069) (lf 5436416069)) (lf 16980549813) (lf 16912449564)) (node (node (lf 1297089471455625232) (lf 124809335046180) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16174948497) (lf 8560081968405024210970) (lf 16174948497) (lf 16174948497)) (lf 3277077) (lf 138550545711156)) (node (node (lf 792729753094504590) (lf 1044959922616074328) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 57731273252903) (lf 1044956072446328892) (lf 57731273252903) (lf 57731273252903)) (lf 3375457) (lf 95663954804782))))) (node (node (node (node (node (lf 548869) (lf 8855464071760653877294) (lf 548869) (lf 548869)) (node (lf 1071952929991475342) (lf 6124958620587021942796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128108608413863) (lf 990910678431367236) (lf 128108608413863) (lf 128108608413863)) (lf 3457381)) (node (node (lf 10403045515) (lf 125351037239386) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124557991190806554) (lf 1044956069225103372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15906676941) (lf 16107217008)) (node (node (lf 10256632912558071889926) (lf 1022401787874983958) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7047159881) (lf 6789122476433113088020) (lf 7047159881) (lf 7047159881)) (lf 1040503) (lf 98959670804508)) (node (node (lf 11208532131) (lf 124805710331942) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 972862187813453850) (lf 6107619411) (lf 6107619411)) (lf 3227927) (lf 786486))) (node (node (node (lf 1597579) (lf 98962489655348) (lf 1597579) (lf 1597579)) (node (lf 12550840499) (lf 7969660049559096819724) (lf 12550840499) (lf 12550840499)) (lf 108807456308923179341512744) (lf 3408249)) (node (node (lf 9961448974183116652550) (lf 1022399588180606988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 138551150198964) (lf 6789095451536813932558) (lf 138551150198964) (lf 138551150198964)) (lf 13577312605488510992464) (lf 1080962874132037639)) (node (node (lf 10805780631) (lf 1022408385213284378) (lf 10805780631) (lf 10805780631)) (node (lf 1663115) (lf 990906277163565076) (lf 1663115) (lf 1663115)) (lf 1040507) (lf 138546787041308)) (node (node (lf 88859811120685952419553286) (lf 1044959919931719728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1098997070428668052) (lf 120957016981536) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3211569) (lf 125358016593996))) (node (node (node (lf 319495) (lf 126450683002934) (lf 319495) (lf 319495)) (node (lf 103916265447573) (lf 7969687071156861091852) (lf 103916265447573) (lf 103916265447573)) (lf 1007727) (lf 3441023)) (node (node (lf 10805715087) (lf 1130485979371716622) (lf 10805715087) (lf 10805715087)) (node (lf 4765294659) (lf 828740400922951694) (lf 4765294659) (lf 4765294659)) (lf 974947) (lf 126452897726554)) (node (node (lf 12550627467) (lf 1022408385615937568) (lf 12550627467) (lf 12550627467)) (node (lf 130306960629901) (lf 990893083158052886) (lf 130306960629901) (lf 130306960629901)) (lf 1720444884832141374) (lf 8456421404)) (node (node (lf 11342766245) (lf 1130522266342981692) (lf 11342766245) (lf 11342766245)) (node (lf 1558312547386998810) (lf 6936804525309719674918) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522875) (lf 16912449632))) (node (node (node (lf 1646725) (lf 102263037804602) (lf 1646725) (lf 1646725)) (node (lf 93696104730989123407855638) (lf 6789194529629104635916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1859787) (lf 125353386082332)) (node (node (lf 14161191059) (lf 138003474399246) (lf 14161191059) (lf 14161191059)) (node (lf 12027664485213765386246) (lf 5903633724897170210836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1859763) (lf 11677319196)) (node (node (lf 1319055) (lf 138003474546720) (lf 1319055) (lf 1319055)) (node (lf 62128917192781) (lf 990879889286758426) (lf 62128917192781) (lf 62128917192781)) (lf 3244301) (lf 11677646894)) (node (node (lf 11745452171) (lf 1044959921273897028) (lf 11745452171) (lf 11745452171)) (node (lf 59930430971973) (lf 7674692312553558081592) (lf 59930430971973) (lf 59930430971973)) (lf 3342673) (lf 1080959575597170734)))) (node (node (node (node (lf 286731) (lf 1035923580263383086) (lf 286731) (lf 286731)) (node (lf 1369155862660497424) (lf 7674485122781442850828) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076870067985174806694) (lf 1044956073788506192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178857)) (node (node (lf 7453250302387237781643) (lf 131949851967578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126003273486385306) (lf 7305577264003856629774) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 8523751535) (lf 95666571755566)) (node (node (lf 1253401) (lf 1022418280549646358) (lf 1253401) (lf 1253401)) (node (lf 14027399365) (lf 7969714097152671875092) (lf 14027399365) (lf 14027399365)) (lf 8523800679) (lf 98962086723612)) (node (node (lf 10773132748219717271556) (lf 1022435873809694758) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728659) (lf 990910675612794906) (lf 1728659) (lf 1728659)) (lf 3195163) (lf 112162668904506))) (node (node (node (lf 7158066364012550996100) (lf 8486529193584326639668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 5903633720499123699724) (lf 12550824083) (lf 12550824083)) (lf 132506789388489) (lf 3187075)) (node (node (lf 1187857) (lf 1022408384273760268) (lf 1187857) (lf 1187857)) (node (lf 69823216672815) (lf 6493974567954688507918) (lf 69823216672815) (lf 69823216672815)) (lf 16175194321) (lf 9060728886)) (node (node (lf 12416393365) (lf 1130506870898262042) (lf 12416393365) (lf 12416393365)) (node (lf 12249124497688531386380) (lf 6493947550754970746902) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056379) (lf 102261024309276)) (node (node (lf 1035923583015338118) (lf 1022425979412856888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834326425623) (lf 990906277968871456) (lf 47834326425623) (lf 47834326425623)) (lf 3424565) (lf 786518))) (node (node (node (lf 1368199) (lf 131948912263222) (lf 1368199) (lf 1368199)) (node (lf 9002857885867424759972) (lf 6493974566855176880140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 811051) (lf 125353386082309)) (node (node (lf 11879456909) (lf 1022408384407977998) (lf 11879456909) (lf 11879456909)) (node (lf 8338874188302428700867) (lf 846754799432466446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 679987) (lf 8456454149)) (node (node (lf 33537319477275) (lf 1130504672277626912) (lf 33537319477275) (lf 33537319477275)) (node (lf 8707854109071898132620) (lf 972859988790198294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162371) (lf 8456454172)) (node (node (lf 11879653541) (lf 124807723647038) (lf 11879653541) (lf 11879653541)) (node (lf 53332287299617) (lf 972868784883220518) (lf 53332287299617) (lf 53332287299617)) (lf 3260741) (lf 15301853284))) (node (node (node (lf 1384601) (lf 102263037837370) (lf 1384601) (lf 1384601)) (node (lf 3825655849) (lf 6936804511016068513804) (lf 3825655849) (lf 3825655849)) (lf 1663147) (lf 138546786828293)) (node (node (lf 12013756563) (lf 1022405086275698708) (lf 12013756563) (lf 12013756563)) (node (lf 15503777987) (lf 5903651739295679725588) (lf 15503777987) (lf 15503777987)) (lf 958565) (lf 13690830876)) (node (node (lf 1237135) (lf 1022413883442593828) (lf 1237135) (lf 1237135)) (node (lf 12396716465226405969936) (lf 747682204699901978) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3244303) (lf 138550143057966)) (node (node (lf 1433647) (lf 1044959921408114758) (lf 1433647) (lf 1433647)) (node (lf 107598678076773038304280612) (lf 120958627594296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145) (lf 8412553062806469427246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274923874838855732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686383) (lf 5903624713299868942348) (lf 16174686383) (lf 16174686383)) (lf 57731273498697) (lf 3441009)) (node (node (lf 9887797105876965343236) (lf 138546921832544) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33539064504349) (lf 6124994650483552600078) (lf 33539064504349) (lf 33539064504349)) (lf 16175194343) (lf 1135002772669693998)) (node (node (lf 5972893719) (lf 1022431474689376278) (lf 5972893719) (lf 5972893719)) (node (lf 15638077641) (lf 747678906165018644) (lf 15638077641) (lf 15638077641)) (lf 7986667575) (lf 1080962874132037660)) (node (node (lf 810740302977712260) (lf 1130504673351368752) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14832836757) (lf 747685503234785312) (lf 14832836757) (lf 14832836757)) (lf 3277089) (lf 125356808634426))) (node (node (node (lf 565253) (lf 102260353220662) (lf 565253) (lf 565253)) (node (lf 33538930286613) (lf 990874390789013516) (lf 33538930286613) (lf 33538930286613)) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 5435957263) (lf 1130506869958737932) (lf 5435957263) (lf 5435957263)) (node (lf 12685025441) (lf 7305649321597894688782) (lf 12685025441) (lf 12685025441)) (lf 16175177905) (lf 1080966172666970117)) (node (node (lf 14564139161) (lf 1130517866014703642) (lf 14564139161) (lf 14564139161)) (node (lf 112713566560397) (lf 6789122477532624715798) (lf 112713566560397) (lf 112713566560397)) (lf 1711436586065756220) (lf 112156226453532)) (node (node (lf 3825541159) (lf 1130522266074546232) (lf 3825541159) (lf 3825541159)) (node (lf 53332287348809) (lf 990888686051000356) (lf 53332287348809) (lf 53332287348809)) (lf 3211577) (lf 1032278))) (node (node (node (lf 79791760605869320014184452) (lf 126452293746742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424645268) (lf 7674566187574735667212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1941731) (lf 229383)) (node (node (lf 7674638256168252850316) (lf 124804099719182) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11953940561512800755716) (lf 120955809021966) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 2007219) (lf 126450683084807)) (node (node (lf 18143888187405) (lf 137999447212064) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712327) (lf 990910675344359446) (lf 1712327) (lf 1712327)) (lf 3178761) (lf 8456503324)) (node (node (lf 15637815465) (lf 15235514430) (lf 15637815465) (lf 15637815465)) (node (lf 1585320401054597152) (lf 846773491130138672) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260743) (lf 16912466044))) (node (node (node (lf 1138699) (lf 1026922978078392378) (lf 1138699) (lf 1138699)) (node (lf 12416622745) (lf 990895281510252556) (lf 12416622745) (lf 12416622745)) (lf 7584194637) (lf 12080685108)) (node (node (lf 83417800140907063963435012) (lf 1022420479438716948) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5436416071) (lf 6936669407425293664276) (lf 5436416071) (lf 5436416071)) (lf 7852564533) (lf 15301640220)) (node (node (lf 53328528777233) (lf 1022425978070679588) (lf 53328528777233) (lf 53328528777233)) (node (lf 16174948557) (lf 7674638252865355120666) (lf 16174948557) (lf 16174948557)) (lf 3178773) (lf 12080332852)) (node (node (lf 34637770711055) (lf 1044959922079203408) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003056068993060733092) (lf 120958896029756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490139) (lf 95663954772014)))) (node (node (node (node (lf 1204359) (lf 8412634130898297126964) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 6789068428839538032652) (lf 1466419) (lf 1466419)) (lf 7584161893) (lf 3506547)) (node (node (lf 112159649513604) (lf 1080990362862747750) (lf 112159649513604) (lf 112159649513604)) (node (lf 12685107381) (lf 990874390923231246) (lf 12685107381) (lf 12685107381)) (lf 16040911023) (lf 95666572345390)) (node (node (lf 3825475609) (lf 1130531059885998102) (lf 3825475609) (lf 3825475609)) (node (lf 1679563) (lf 7969822183543728963604) (lf 1679563) (lf 1679563)) (lf 1693418338862825560) (lf 6040240156)) (node (node (lf 1026919682362613892) (lf 1022435874480783408) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16443285653) (lf 990888685782564896) (lf 16443285653) (lf 16443285653)) (lf 3260709) (lf 12483280954))) (node (node (node (lf 1613957) (lf 112156226453558) (lf 1613957) (lf 1613957)) (node (lf 93091568025198314593337364) (lf 6789095450437302304780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 909421) (lf 3539325)) (node (node (lf 3288604689) (lf 1022435872064864268) (lf 3288604689) (lf 3288604689)) (node (lf 1515697) (lf 6936768483318561112078) (lf 1515697) (lf 1515697)) (lf 16174948529) (lf 1026932874152804428)) (node (node (lf 50031738724379) (lf 138003474497562) (lf 50031738724379) (lf 50031738724379)) (node (lf 121510062301325) (lf 8560009908611962896406) (lf 121510062301325) (lf 121510062301325)) (lf 139104127525053) (lf 6040502300)) (node (node (lf 7046766629) (lf 1022424880169648188) (lf 7046766629) (lf 7046766629)) (node (lf 12691792317210438467608) (lf 990910676283883556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3359035) (lf 16912449626))) (node (node (node (lf 1646727) (lf 918836587021303866) (lf 1646727) (lf 1646727)) (node (lf 31339772698647) (lf 6789140486433576091660) (lf 31339772698647) (lf 31339772698647)) (lf 1958115) (lf 9060401180)) (node (node (lf 1812127763) (lf 1130517865209397262) (lf 1812127763) (lf 1812127763)) (node (lf 125907840344261) (lf 990906276760911886) (lf 125907840344261) (lf 125907840344261)) (lf 2056419) (lf 1080989263820882020)) (node (node (lf 10805797007) (lf 1130517866417356832) (lf 10805797007) (lf 10805797007)) (node (lf 1630351) (lf 6936696432321592819738) (lf 1630351) (lf 1630351)) (lf 3293449) (lf 131949851967516)) (node (node (lf 3154468899) (lf 1022425980218163268) (lf 3154468899) (lf 3154468899)) (node (lf 1892579) (lf 120958090723376) (lf 1892579) (lf 1892579)) (lf 3457357) (lf 95663283421230))) (node (node (node (lf 9597722763) (lf 1026932871938129996) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665770) (lf 990899679556829196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16175177957) (lf 13691314252)) (node (node (lf 10268876947) (lf 1022435872601735188) (lf 10268876947) (lf 10268876947)) (node (lf 5973286981) (lf 990876590349172756) (lf 5973286981) (lf 5973286981)) (lf 2007269) (lf 1032220)) (node (node (lf 10625756950164750401552) (lf 1044959919126413348) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 132505178579145) (lf 6936804518712649908250) (lf 132505178579145) (lf 132505178579145)) (lf 3293461) (lf 12080627764)) (node (node (lf 1071953480082866342) (lf 127558584336488) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 108203214782563847118798918) (lf 120959567183934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225) (lf 1080959575597465646))))) (node (node (node (node (node (lf 155655) (lf 1026916381008625710) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 6493893502061884063756) (lf 1450033) (lf 1450033)) (node (lf 135805189808295) (lf 990906280519008326) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 11476787339) (lf 131948912312410) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648923) (lf 5903624714399380570126) (lf 103916399648923) (lf 103916399648923)) (lf 16980484301) (lf 16107044871)) (node (node (lf 10256777027746147745798) (lf 1022405086409916438) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13490512069) (lf 6936696429023057936404) (lf 13490512069) (lf 13490512069)) (lf 974951) (lf 837768490630152220)) (node (node (lf 11476967587) (lf 1022424878693253158) (lf 11476967587) (lf 11476967587)) (node (lf 6107586627) (lf 120956614328346) (lf 6107586627) (lf 6107586627)) (lf 3277079) (lf 15301640246))) (node (node (node (lf 1335443) (lf 1080962874132348980) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 990873291277369356) (lf 12148170915) (lf 12148170915)) (lf 132506789404901) (lf 3424633)) (node (node (lf 1215997189231337478) (lf 1022401787203895308) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 34638576148527) (lf 693632412101591054) (lf 34638576148527) (lf 34638576148527)) (lf 13577312605488510992432) (lf 1080962875676033076)) (node (node (lf 12416393367) (lf 1022413882771505178) (lf 12416393367) (lf 12416393367)) (node (lf 1679437) (lf 990910675210141716) (lf 1679437) (lf 1679437)) (lf 1007707) (lf 8456159260)) (node (node (lf 783718705347707014) (lf 1022420481854636088) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1098999269451923604) (lf 990899680899006496) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3244337) (lf 138552156323916))) (node (node (node (lf 581639) (lf 8456421430) (lf 581639) (lf 581639)) (node (lf 101716973625493) (lf 990876589812301836) (lf 101716973625493) (lf 101716973625493)) (lf 909387) (lf 3473791)) (node (node (lf 11879456911) (lf 1022405085873045518) (lf 11879456911) (lf 11879456911)) (node (lf 5570601027) (lf 7305739393590442262542) (lf 5570601027) (lf 5570601027)) (lf 974931) (lf 131950455947354)) (node (node (lf 102264984453258) (lf 1022413883174158368) (lf 102264984453258) (lf 102264984453258)) (node (lf 8707854109071898132676) (lf 846759197478977558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1720444884832075838) (lf 6443188252)) (node (node (lf 11879653543) (lf 124809335242812) (lf 11879653543) (lf 11879653543)) (node (lf 12765696388194831515674) (lf 846767993571999782) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3350935) (lf 1032288))) (node (node (node (lf 1253521) (lf 102261024571450) (lf 1253521) (lf 1253521)) (node (lf 93696104730988573316399126) (lf 792710504392294412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1859755) (lf 126450682527751)) (node (node (lf 10403111059) (lf 1044959917650018318) (lf 10403111059) (lf 10403111059)) (node (lf 12027736542807803314182) (lf 6789077440436839301140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1728691) (lf 12080021532)) (node (node (lf 10403111055) (lf 1044959918857977888) (lf 10403111055) (lf 10403111055)) (node (lf 62127843418129) (lf 8560009910810986151962) (lf 62127843418129) (lf 62127843418129)) (lf 3260685) (lf 11677679662)) (node (node (lf 12550758563) (lf 1022431477910601798) (lf 12550758563) (lf 12550758563)) (node (lf 57731139018789) (lf 990895284463042616) (lf 57731139018789) (lf 57731139018789)) (lf 3424599) (lf 1135002771930923054)))) (node (node (node (node (lf 548875) (lf 1135002772065714222) (lf 548875) (lf 548875)) (node (lf 11216124826914795094032) (lf 7969633027961332547596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1908841) (lf 1044956074325377112) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 1155085) (lf 1035953265466703968) (lf 1155085) (lf 1155085)) (node (lf 9224218816401005428890) (lf 990873291411587086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8523735143) (lf 837765197262700590)) (node (node (lf 1677910037) (lf 1022420479572934678) (lf 1677910037) (lf 1677910037)) (node (lf 14564270277) (lf 990879888884105236) (lf 14564270277) (lf 14564270277)) (lf 8523800663) (lf 98962489376796)) (node (node (lf 88255274414891845003001860) (lf 124809335062566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564352149) (lf 6493992592248802672672) (lf 14564352149) (lf 14564352149)) (lf 3178785) (lf 12482953274))) (node (node (node (lf 106501) (lf 8855464075059188760628) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 6124994649384040972300) (lf 1482805) (lf 1482805)) (lf 132506789388457) (lf 3219847)) (node (node (lf 1140973581) (lf 1022413881831981068) (lf 1140973581) (lf 1140973581)) (node (lf 12685090993) (lf 7674566188674247294990) (lf 12685090993) (lf 12685090993)) (lf 16175194289) (lf 102263641784378)) (node (node (lf 14563877013) (lf 1022424877887946778) (lf 14563877013) (lf 14563877013)) (node (lf 12249124496039062568972) (lf 693636810148102166) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2072701) (lf 1026922976333217820)) (node (node (lf 1384489) (lf 1022431476971077688) (lf 1384489) (lf 1384489)) (node (lf 12618104419557713788998) (lf 990910676015448096) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3424567) (lf 15301640278))) (node (node (node (lf 1630343) (lf 138546787385398) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424759956) (lf 6789122472035066576908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 614443) (lf 126452897726469)) (node (node (lf 14026940557) (lf 1022413881966198798) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 990895281644470286) (lf 1613893) (lf 1613893)) (lf 111830139851395718072385586) (lf 8456454151)) (node (node (lf 15944730714125) (lf 1022420480244023328) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707854107422429315212) (lf 120956345892886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3416479) (lf 125351037239324)) (node (node (lf 12416524453) (lf 124807857881150) (lf 12416524453) (lf 12416524453)) (node (lf 193520556769360) (lf 120957419634726) (lf 193520556769360) (lf 193520556769360)) (lf 3342661) (lf 131956831289446))) (node (node (node (lf 1646745) (lf 1080966172667281466) (lf 1646745) (lf 1646745)) (node (lf 3825655833) (lf 828739301411323916) (lf 3825655833) (lf 3825655833)) (lf 9224444023323630321834) (lf 138546786828295)) (node (node (lf 14161240211) (lf 1022407285298987028) (lf 14161240211) (lf 14161240211)) (node (lf 1035937878814244998) (lf 6125012668180596998164) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 958517) (lf 704540)) (node (node (lf 87971266216078) (lf 1022418281489170468) (lf 87971266216078) (lf 87971266216078)) (node (lf 12396716473473078722576) (lf 6789194537325686030362) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3260687) (lf 11677974574)) (node (node (lf 34637904994343) (lf 1022435876628267088) (lf 34637904994343) (lf 34637904994343)) (node (lf 128108474179749) (lf 990906279579484216) (lf 128108474179749) (lf 128108474179749)) (lf 3359067) (lf 9297996778346138517550)))) (node (node (node (node (lf 1138821) (lf 9297996781644673400884) (lf 1138821) (lf 1138821)) (node (lf 16174686377) (lf 6051198665889813790732) (lf 16174686377) (lf 16174686377)) (lf 57731273498665) (lf 3457393)) (node (node (lf 9887797112474236461060) (lf 1035953267077333092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 68723570860085) (lf 6789077437138304417806) (lf 68723570860085) (lf 68723570860085)) (lf 1974511) (lf 95665967710213)) (node (node (lf 2214797333) (lf 1022435872735952918) (lf 2214797333) (lf 2214797333)) (node (lf 15638143177) (lf 990888684977258516) (lf 15638143177) (lf 15638143177)) (lf 2023654) (lf 1135006070465789980)) (node (node (lf 1026913085091496068) (lf 1022424879364341808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564237461) (lf 990883188224344096) (lf 14564237461) (lf 14564237461)) (lf 3326241) (lf 126456320278586))) (node (node (node (lf 1155205) (lf 102261024309302) (lf 1155205) (lf 1155205)) (node (lf 31339638464533) (lf 5903651734897633214476) (lf 31339638464533) (lf 31339638464533)) (lf 1049465172316979368) (lf 3441021)) (node (node (lf 2214731789) (lf 1022424876948422668) (lf 2214731789) (lf 2214731789)) (node (lf 1548465) (lf 6936723447322287325198) (lf 1548465) (lf 1548465)) (lf 16175145169) (lf 1080966172666970119)) (node (node (lf 7969822190145161576596) (lf 1022435873004388378) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 121509793849485) (lf 720658407912374294) (lf 121509793849485) (lf 121509793849485)) (lf 1711436586065690684) (lf 112156629106716)) (node (node (lf 7046766631) (lf 124809335210040) (lf 7046766631) (lf 7046766631)) (node (lf 6510288983) (lf 7674674287159932289060) (lf 6510288983) (lf 6510288983)) (lf 3227961) (lf 786522))) (node (node (node (lf 1187975) (lf 138546921832502) (lf 1187975) (lf 1187975)) (node (lf 31339772796951) (lf 7969714092754625363980) (lf 31339772796951) (lf 31339772796951)) (lf 2056429) (lf 1105948)) (node (node (lf 1204243) (lf 1022424877082640398) (lf 1204243) (lf 1204243)) (node (lf 13758931139) (lf 990899679691046926) (lf 13758931139) (lf 13758931139)) (lf 2056439) (lf 126452897726560)) (node (node (lf 33537319477269) (lf 1022424878290599968) (lf 33537319477269) (lf 33537319477269)) (node (lf 14027382927) (lf 6125039693076896153626) (lf 14027382927) (lf 14027382927)) (lf 3211529) (lf 1035953265466703900)) (node (node (lf 15637881001) (lf 16846127166) (lf 15637881001) (lf 15637881001)) (node (lf 827491) (lf 990895283926171696) (lf 827491) (lf 827491)) (lf 3293511) (lf 810743594062610478))) (node (node (node (lf 1006739467) (lf 1080966173606936634) (lf 1006739467) (lf 1006739467)) (node (lf 101716906541208) (lf 972854491232059404) (lf 101716906541208) (lf 101716906541208)) (lf 8389501029) (lf 1089590)) (node (node (lf 10182728842672787832836) (lf 1022424877485293588) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5973286983) (lf 693635710636474388) (lf 5973286983) (lf 5973286983)) (lf 16980549861) (lf 15435874332)) (node (node (lf 1297054836503805968) (lf 1022431475628900388) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027432081) (lf 7969786158045244817434) (lf 14027432081) (lf 14027432081)) (lf 3195157) (lf 12080382004)) (node (node (lf 97318524477583) (lf 124809335472216) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003074083391570215076) (lf 990906279847919676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539291) (lf 1080959575597432878)))) (node (node (node (node (lf 1597575) (lf 8486421107193269551156) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 6936642381429482881036) (lf 3691421747) (lf 3691421747)) (lf 7047258153) (lf 3539315)) (node (node (lf 112159850864772) (lf 1135033558391292006) (lf 112159850864772) (lf 112159850864772)) (node (lf 16980091067) (lf 5903651735997144842254) (lf 16980091067) (lf 16980091067)) (lf 1958063) (lf 918833289090400308)) (node (node (lf 5972959257) (lf 1022405086678351898) (lf 5972959257) (lf 5972959257)) (node (lf 13758980291) (lf 990893083023835156) (lf 13758980291) (lf 13758980291)) (lf 1693418338862825528) (lf 6442893340)) (node (node (lf 1368103) (lf 1130522265537675312) (lf 1368103) (lf 1368103)) (node (lf 1098999269854691524) (lf 7969822190140798730272) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3162407) (lf 13690912844))) (node (node (node (lf 1105927) (lf 1080976068271767606) (lf 1105927) (lf 1105927)) (node (lf 93091568007182266614972436) (lf 6936669403027247153164) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 893003) (lf 3359103)) (node (node (lf 5436088337) (lf 124809334849548) (lf 5436088337) (lf 5436088337)) (node (lf 1515681) (lf 792711603903922190) (lf 1515681) (lf 1515681)) (lf 8892402629997261095088) (lf 125353251864662)) (node (node (lf 10404224881745549475850) (lf 1044959918455324698) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 130306155323533) (lf 6936723451720333836310) (lf 130306155323533) (lf 130306155323533)) (lf 9335178535360133824700) (lf 125351037157404)) (node (node (lf 3825606697) (lf 1022431477239513148) (lf 3825606697) (lf 3825606697)) (node (lf 14564262040) (lf 1044956070835716132) (lf 14564262040) (lf 14564262040)) (lf 3391803) (lf 1032282))) (node (node (node (lf 1187973) (lf 102260621885498) (lf 1187973) (lf 1187973)) (node (lf 34638307680279) (lf 7231862344203410636812) (lf 34638307680279) (lf 34638307680279)) (lf 2056431) (lf 6442680327)) (node (node (lf 10134659219) (lf 1022435872199081998) (lf 10134659219) (lf 10134659219)) (node (lf 15369609413) (lf 990910674807488526) (lf 15369609413) (lf 15369609413)) (lf 2056403) (lf 1135032459349426276)) (node (node (lf 1319067) (lf 1022435873407041568) (lf 1319067) (lf 1319067)) (node (lf 1071971074081079438) (lf 720660606935629850) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3326217) (lf 138546921832476)) (node (node (lf 3959808043) (lf 1022431477776384068) (lf 3959808043) (lf 3959808043)) (node (lf 1859779) (lf 990906279042613296) (lf 1859779) (lf 1859779)) (lf 3178833) (lf 95663551856686))) (node (node (node (lf 10403029131) (lf 8486529206778466173004) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 990900779068473356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980517101) (lf 1089632)) (node (node (lf 12147925139) (lf 124809334915092) (lf 12147925139) (lf 12147925139)) (node (lf 7047028805) (lf 8559982885914686996500) (lf 7047028805) (lf 7047028805)) (lf 16443547829) (lf 95663954444316)) (node (node (lf 1319065) (lf 1022413883576811558) (lf 1319065) (lf 1319065)) (node (lf 132505178579089) (lf 828746997992718362) (lf 132505178579089) (lf 132505178579089)) (lf 3326229) (lf 12482723894)) (node (node (lf 8781442908838841073806) (lf 5534662810227242549260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 108203214782563847118798886) (lf 120960238354494) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145) (lf 1135002771931217966))))))
set_option maxRecDepth 524288 in
private def p18639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e01780968c3f148c64c45db8a4e176a1ecc3d9194118760ab8a3e8c33010c645461787b2326a308c52516b90ea601983a88c0f04b461642818a520a021f5c3d707d503d601880f487fb0f641fe418f8066063a0c6c03303190b4601a82d085a700d41694095805e0252048c02f0121024e01780928213010c08441078086041a082c043020903e601880f8814b010405240a78082029a0d1c045034503ee01880fa85ab00d416a41a5808a069207bc03101ed0b9e02382e685d3011c17442e5808e0b92175c04705d51516292854487ff0f641ff45d58c82181a2e6c6110b991676308859c8acf18442b345a98c2216a22b7c6110add174e30885d48b4318842d045858c4216122bcc6210af1172631085d28b6317242d844518c321142301c6190c2d17e631486268b5b18a42d645cf8c52180a2e3c5c70b9d17962e385e48bb3171c2ec45ab8bf216aa2e5c62f0b951636317858c802b18b400a459f8c5a167a267c61f099d157e30e84ce80ab157c02a455d8aba01522abc55700a915562aa805484fb14a413e42858a520a1213fc52904fd0a0e29482828a6f148c29b43c58a4e0f121e0c52707810f0e29383c2878f149c1e343ed87ae0fb262fc0cd013110ce295843298ab0f6c62f4c43893e315261fc52d188530d60e28c3e985300e46144c2b807230d2594c1d71855153603f8098834f01340d341ab809a06aa0d6c04d03590bbe02782ee832f00ec0cb409d806e0272166c3df0599040e01c8102881b0f74206410b8096042a04dc0370135027e01b809e87e70f6c1f943f587b60fd2205c3dd081510261ee8408832b00ec0ca419d807606720ccc03b0331066e01d819a85c300f417042898a5a0a22145c52d05150a36296828c851f14b414743f787b60fda29fc52b0a7d06a602681a8802b153400a436f85ea0dba516ca2d15ca053c5944ca589d203c4651c46708ca023462e4ca1891e0ffa64fc049009a07fa5accba707ce2e4a591ca79164605545d24a9f829205545234a87953e280c0a78a868c033044300451387b2124428981a107fd2d5e27884770a67148c2994b03829e247a580cb591606053c52645358a4614d2525cb571496053c5804b5d870a0f0a528ca3f14a2053c5ae4a3f8292055451f41df8a52077c153827c992306c44c846059922015204bc0551922025a2b4c6190c09028e020862d0ad2028a64ec0410145326e24783fc8ab318842ac80548b2f17940bc85c70b2d0dbe1b78c7b98f6015263fc05518fe063264cc4f108ee0f5c128824f03160a4c1f68533192f180c3148636992b17a42c0c62d0b01321e0bc8c870b0915de317857699271df414b879c9923158c2ab4c8f8b2605f2646c5ab0bf215c2645c0d9020d32062db85a690af0ab43f7483b9076320442b45af8c5216ba30dc6290c36133a2f5c6210bd532263168568990f18842c94c85854e215a2b1c62f0ac5320e1548c8185561f9a361c0d100e51b0636186c100e531fe2cc85568ab701542ad85ec98f731ec2ac4c7d8bd631ee31085e298f30124102459b8c42166a63bc13500e5086610c821700e5134e24c8200875306e40c643a18742134c1d442cb85960b241cf45c58b8a17242fb45ff8a520aa42ff45e78c52179a63ac5c90b89182e30c860a989f14a41548c4e8a6314342478540898f14c42634c7389aa08ac1cf82d7005931c624f846e98a30dd41af463f862201ca2c5c62d0b1518ce2ca860f8ab601522dbc6210b6d16ee2fc85ba87630e141d845538aa615022f8c48d0a81114630784508a9f153c31945538a4e18fc32185530a9e18c42f88c51087e14da637c52d03c60a32636c1e308dd31ae16f834698d3135427383a28bdf19042f744c78a4e0f141e18447098d151e2928546983b14b460e45ff8a221512298c5230c7e190c2a9854f0c6217c429845518aa217fa298c3c5078610fc260853098cf09a410382c28a870e2c1c6802c852314b414843258926149428882ad0a850c8e1928323005931962928531188e318e292850d091e150a630c1d5086d317e0e581c507e506a61ee83e1035117d62a885f48c6b18d42f8431f86420c7c0164c23984617c2304c6090c89131e263854098bb0f7c1f0802c8bbb18642ee4c5b9822184a62cc5250a85315e1ed84f709060fca62ac0ab03c60802629c0a106bd311e623863e8c1318a43044c518a4e0f042608534989f088c13e4c4d88e6312e29185308a8314942a045db87820cb42f786410bb531262f78c478c8218c22adc6110ab5095601d81c5030a0662125c24b09aa0952622c0b702ed039607280e309d1310e1128288988300e40968072987f06140cb4c3d8a02093a61dc95905ea256a61cc18903d530de02681c900e530d60708102986706fc1384c2981c204b4081400d83720034000818d1852082a618c4b7070130be027830b00e530b60708247020530ae18a84b70871026601b8098985316942ccc62f0b31309e0e2804d030a06aa2e8c62d0ba116f632085bc984b306c1e74c238a9e190a610c0ab040116fe29285bf0b86153c2a886430bea150422383c4983f089412943f187b60fc260ec28b051a135422d853e983730442fd4c1987b60b7c1fb4c178c86305631a85be982714942f785f10aa6153c31886430a6210f42a04c118c8218fa219c4f90a7d10c621880710865) (ReplayFast.packedGroup 6 0x20ba695c3111a5537e62ae85bb04e137de0dd825b04e1063e0d88183031d160e2c180f69beb174c307800505c937ce05e8d8a942700d417e860e8c3b1874509814d143d24ae4958159029a229a6f8c3ab123537be45d83cd1179375e6f5814d1bad37b60428c5c9bd724dc1e689329bd3272c0a6893e91df23bc4b789a7047223ca46dc0b111b5379e251895a9bcb08d408c80f49bc7043c6e8c0d9020920be12c8270905b0f6c1ee882d083220ba6e7cdcf13ca0bec4fa4c919ba232444be418d80220632683c2391a0d378625c84309bbf047c08b88fc9bbb183c2bd80f6925724ac0a588b29aa715646a9409180f20242690c3db07c234826edc0c10166236a6ecc3c905c123be6ec88f5046623ba6ecc235046e25c26ebc9bf079a270a6eac3dd07b615242184dd3867a026a6e8c1bd036e25aa6e7c30305fe277a6e6c18318fd372e05b80bf1175370e6e188b302aa23d26e1c1571b8536ce0b98db29b931d5c49f4dc7848e224a6e2c9f5079a27ea6e1c159114537066e089a5036626426e0c1c1036e25fa6dfc3091b5136f647e83cd11f536ee4ab8149125d363647c83ab11d1316e2388c5a8eaf0f6c1ee8756992b044408b8917024623f23adc107192a0ef23abc75b083210743ab4831882620c2091c1231b1936e664480a49b33353c2c7489387b60f846cc475187b60f743a884130e9d22464db851b13ed223e448888f083a224a448c413083222426dbc3e712ad36d60238043122536ce05e862e8eb70f6c1ee875b08261d626d8c3dd07c206aa6d7c9f1079a27da6d6c3db07c207440cc4dab870a0f0a6d4c3dd07be0bba19cc3391b4f0c341704d938072364a6d2c97d120608dc4dc4da380aa171c16a4da187b60f7438a871308221c426cfc643182a09fa6cec3db07ba017402d84349b3722fc0aa88fe9b1715646c54d99839e06626cbc117036e35326cac94b128208dc4764d9381c201fc62e4d9189ee14fa2a3c48d0a8d156e2ad83bc9b1f114c22d82009b1b037c0814d8b8b2605ea6c4c1c90355346606f812302152f060fa8bc0997b0e1468c422b8456079c1444409881a32f42044d8787ee07441f84d6389da358a6c2c4bd0585360e2888c589b03357c3114d7f874a0d041d14d7d8a1e0e146624c99993228fa6bdcc4b1af332bc28e45d58baa18c26bbc50f0a81323e2ac8c8e9aeb107428e4d7380fe0a326b8cc750c96316260cc4fd183135be05c820b012235b62b185a49ad70f242194cb58a3a32d41fe427d98b2112413e4d6986220b826b3c2cf06553596246847506ca1292103c207094d316e2468505083a316c62c4d619ac2191a68dcd1b0c89358e20e83ea9ac3180c2534d5f982215026aec2df074d316e62d84a481d708dc0c640e9821603ac07484e88ae7004c0058c9d05ca17642b94d5b9a9e15521a8c45308c20d2a1a4c35108b20d226acc345066e11ba6abc0bf0b2e0daa6aac22b03ce0a3a2bfc2f3058a03dc2bf82d09aa7178c1b54d51824e072413b4d4f8b0204126a6c0b7005e010c06c85570aee352e0aa80f69a93036c0a480f68b1317642c44d4780da0efa6a2c0d30701350e03383be9a83041400881a28aff171c2bf4d3f82660efa69ec07b014534ee17c85589a7309cc161433f89f614fa199c333067e11ba69bcd3319390a1e076807f050e051a69ac0cf013d34ce2bc856c9a6303b42744d2f81b203da121c243020534b60e281a69a570fbc21d4d2981b6053c07b4d2780fe026a692c077193a024c2b1856a9a4703d42c18106899701dc05244c5898a132c60bcc59182e09f2690c1cd033134061918d009a3f073c0cb463f807a18fa68ec60f00aa161c2ec810900260b9268dc5f90a3d346628483b7075d345e28085430749345621e8c589a2702cc0588b9a9a2301ec64e4d0f817e02d45564d0d8b0a04120d2c1b30349318e18089f497c327a44c683fb13f5185e5ce8be1079a2f7a304c50d18c6182430b4d0b81e200b2314c3070c5134262fc86449a0f060c0c64d05920608e44be4c1b98360f4a681c0cb013d160e2bb85829a03126c2374cff8186027a67ec4eb0a6933ee2b3857a99f314142a24cf7843e186a67ac32308dd33ce6258c470a8933c627f83f099df112c1e04ced80fa00b2404c4931011326623d8c98982713cc60984c699d708941474ce98c12144a673c225051533960f4828c99c7078c6654ce1853613cc29a46338c6605da66fc4eb18e53376111827e99b701ac1704cd980ce0e0266bc225049d335611284e898f70c0c0e18c7b06d9334e28284eb1989334623b84f11895333e0f381e90a853336040809899970a7461f4cc598260f0421f8447198933262fe85fb0a9e3044625843d0a81331e60883c1088e1502662c5411987190c2a78c4a99830ecc28e4cbf988e14ca65ec1cb034d32ee31a83c099730b442e38054996f13b41f54cb58baa188a659c13905150b7624282dd07e132c60f182048abf17d42af4c8b8906322a657c54f0c4932b627684130a3d32ae09681029953078c1444ca781ca040a650c0bd193715742d5820e993331242994c8b89ee0fc2635c48518d531ce23d8c4a985b121427e82df07e12d76275847b147e31246254a3f870a0c641e0464183aa10d2317c55d0b560842316c3b70a3918a616482ee8c4f00542aa4621845a31ca1b7c04706dd)) (q (ReplayFast.packedGroup 6 0x1294254832d079e0f4c211842101720eec31945bf86621bca1ebc4ef1ca50cc61eb828585520da42a386490aa208ec6b582850e8e1cd41b2843d0e790a1615483690a8e191c2b4823b1ad61edc14285bf18b6358c1b280350d760b1a142c7b705520da42a38643182a191c30185dd09f208ec6b584830f421234154822308ea0d94252840f07e20b3c198832b089e35c40a982848b7f1edc15483690a8e19242a8823b1ad621f41b283cf076e22021b4c5490df20da41ebc2a90a16088c29e43698a921eea136c26f04da18ca163c2a90a8e191c2b486450a16088c29483d709da358472c8c5b1ac6186c060826f04da0da41638cb88a7b04f42df853c9ae72e940ac8a7899bb13b46ba45ff861e0e9a29ec2850892113c7124533820201ca262c2cf074d0fce3bc82950df108ee149827d04760fcc2ff443d876e0f3a1f9c643182a0a4c29986fa84fb142c275843c847b02ac0ff423b85260a8c11d84ef1b3d08ee15182930552088c285827d0bf216b4262838309f2367c1358e53047a08ec290840f01e6062c1d983a30a7a0fcc2a485ff0c86305466e8e711ae61bd409e87b89ce31eec09e86f89b3f0aa411185490eea1b9c3bc813d1b3e151a62cc13d1ce1313e24b848106ea0adc25f45338552337409e87bc887b088c154843d0a66313c62c4e99892a102a245c159150510e6245843898b310f462c4c4f8c6211242de8c4e9d2f09cc0cb44ff857a13fa74ac04b009205ba677c6370c62186c2f78cee998712346614e9383420ffa747c5050be1308e3088c231aed39d604481469cbf149c2a086451d1e190a68ac61b0be60f02633c47d07e1312e68a8c4a87b3104c1ec4439883239d463384a6832b065472f84389d2313441ed8c3504990fce27b83f29d1f186c31a8cee98db125c1ba84be898b149426245c19912029a267c3751d0239ba13ec5c104f9131626284cf0c3631d413ec64504f9131622684c4893312646364e8d890200f401b8e889d17109c25f4e6f89020dd47374e8986ea0c741a54d31811234c251bc15b146d3a1e01e803b07ed359e2078d669d0b103c25f4e8389be138c3614e819bfe0d7a73fce03013904fe06d813e9cfb053c52c4e7b809a013c206434389160d0a73cc31906590ffe24584190a0e0ffa197c44f03c20cbc01786269cef12141f84e758832141c28f4281878e113c1404e7380fe051a643c0bf190d34c669881469ce30f1c225861a9cdf0c741a64cf78a1633da27fc24b049e073427f81969cdb2c8453a8155174539ae0ad8ba2868710642534335866a0d0c2374e6997022e840a58a729ccf033404f4e6588a611841a34d679ace0fc2731c0cf0a99398624f81fc912f106444b443988720fca72fcd8700e20c440ca83f29b0f0fdc6c381949cbb078c1484cbb9aee0e1465d86429cb701fc04e4e59883a346c2a34d61891a11c42a3841d1ac1395e20985129ae713d420e8e52810302740408d729cab107465fc2ad1ca634242a34c59997e3162729c26b0a16147a10cc1d5043103de08b80f69a030f74680462189ce1882661c4731985042617b81089c170bcc7054df5808e37d22edc3190bb535c62888d709c7f0c1471f4c8781ba321a6fbc1111bed35360888d4c898b110c2624e3b823238ea092c04b0249394605a8d10812b02e404a4dfb822a37ea683c1b11a0d325608f8c949a97045c6a54d25815e3492075c1bb01d532b62838cac873b07441ce44fb854213ea727c1331c21006607f80189a5707446954e21839638826b1c4711ac5393605784ca9c9707340cb4d13816a344a687c0c11a1d0f6628683d88c33043c30c46078072181a724c0b3041e36e66dc85a29bff01f46ff4d6b890e35aa61ac03b1869360e24f80ab040935c61548d71189d330e6618d829a5b08a46964e47885a0b72722c13d078938961e28c179846316221ec43d0882305a63bc1d318ed34760e6819488770c5425d81d508750fd627e83f48433086421c439d862238921c8c391073a13a2084c047075634746fa80030b0e0422721c043022a1562678c19519e2065a720c49f06bd38fe0e181210ab138f6066854c9c7708dc07d4e39819e0cf4693408981160224237409b819e026a71bcc55035534b6113802c830b061469646c3892e0c74240846e824b04943614cd58a5a33526a1cc890b0232740058104840701ac6a141fb8406118c0fd4d918906364227dcc3f09f6116c29f4e358572093a719c21509a538c616084be8b0703642c14d2f821e34ba717c47d07e534c60778d309c5b01dc7164c19890a3062716c0af012538ae01080989c530444706409b8676026a6e9c0cf1ba537f618b8dfc9a2f011c6ee40198042007400c80271a2d389e2c385d305c937f60998dfc9c4b0fbc21b4403880606aa711c13504ed388620281aa9c3f0c2c1774e1d8682026a6cccd9902ed386e065809a9c3301e40494dd185ea0b92643c111190e041a2c1c10f0b06374270bc0771c2b02bc64e4e1383a230ba708c313077d34ee0238d3a9c1f006400e8072802f005c00d80729c1b010c3194e0b808e0b1465c4c31862a30c2704c1d7086d352608b8d489c0f03bc0a34e05848a30a2701c081010611ba07bc03102fa16442c985770ab2001c07b4e0183ea02926eec0311bb937fe06180989bfb00dc06580729bf70eac083482f836a) (ReplayFast.packedGroup 6 0x309c69081fc882b0f741f0861b035a0a5c29e878b0e060f6c36c898b04b609644848d9f12fe31e44068697100e1a6c40784150c360f741f081ad0e061e2c4c5825904b6242436c8d9f18f2214a20ac1bf09ca134412482b911e2187c4a28119082a10446504c7992fe1c0c0f9816d1199262e30d83db07ba119c3818ccb0f160f840d6829713021a64403880d1316104c743498b87c21b641ed8d228db30f7430d83e1035a0a5c36c89810e061e2c2338ccb0d321dba36cc2970e061e2c63c840f1bda00cc26884e5049a09441ee83e10c3606b412c81bb0db226341ca898e8db30f741ed84310f161c0c12c81211bc20ae425b897f128a262c1e683010db237ca63cc3dd07c2186c0d682970e061e2c6f38e868c370a5c22e846709ca0f741f084d103da186c64f81fd040206ac61389bb035e093412889d91bfe0ae46f389a5127e230c4b38079029635ba30dc297056e186a44ec9b91b4a096c44e461b88ba119c27284d10c3609346cf81fc8a7b1e2c381829707b60f7463c8549054610c429e861b1d0f26e412c89909bdb25bc4be8259137625aa63cc3e107b6066c14b83dd0a9210c429e8ded0a7627f23e8c3dd07b610c2381c78b0fa20adc3814c2187ba0f840e381aa8d5b1ab4026845d08ce31e4356c4e50d591c0e381845d08ce30824ecc03907c20f7c04280e100591c0e381876e93770f741f081cb03551f463e889ba90ab163c0bb47d190aa1c0c27287d113b1324e27289d9930a32a43b7498599261f5242ac70310a70f74268829709ca09346138d9f047a1dba3f8c90912360fec489423d88ba119c11e47e99b26015c2a647d187ba0f6c2a4853d08622762381c70307ba0f840f681ad03422612051c07b0146163a381c3dd0fa10a5e37187e9052e1c0c15387f113090a5e14b84e50566119c14483db07ba21d420987968fe30f7438187e903421f423f4c29707b60f74429841310a91a6615386988e070a5c22e82bd08ce1b8c0fe83db07ba203420988068d331e5c0d087f0852f139415984670512117415e86e303fa0afc14b83dd1322272c4d2896713b21a740f787f10fd21a6413d8261127e246c0738c5d00fe3a1c381489d8246246a44bce5d13cd14f644b83db07ba14f444e4c6398c60c1418189ee98c7318c4fd4e8985f20bdc4fd433987b60f7c19c4e5d93ea0fec4c5418f92e6063c4c346e387ba0f846c446ad9ce2397234ec6ad0dc6068434e4e8782b2230a6dbcdb712cd39c60a1814518b90a5e1ee83e103ae06ac22e846707b610c415e81fd0a920f6c1ee87d50f9a1f443b782970f1539ae18b8e5896072c0c475c155029623aa72cc1d51a81379e1ed83dd1bce1f32657c3db07ba075c6574e579afe0b824dfc8b3137a0ca44df4caf862210da656ccaf1959394e4a0894b0466253a581cb0311d9391e18b8d409c4b01ac0348d409c2706ec0df896c9bdb1344272824d137225f44e582330ef90cee19d82e09bcf104c3e84db79b6e2502061c0c300e537360e581a8912f10741ed83dd112d367e1ed83e11c9535d64b38de7128d35c64bd83e713c535b60058d4a9acf039c6f64d6191ce27640fa8990977708d411b8bba9ab70c546a04d5380ba01641df4c51892e013c024831d18a1353e01d8e1285930c7419d82c906bd325e1128c969a830f741ed84369a4707440cb44099aaa0a2c14684d509b608b422d846303d2361c20482c90059162614f8d6a875f01fc0164257875e0ec417382570b12041265ec2e3197918b6284862c9a3703046a9465b830e07aa1f5c4770cb60faa31cc46d068d0f6631c86370c1617e41ec8259195933d66a785b3186532d62098cb4998f17bc6634cd3863232ea392c1930e4933162828e8f1a123372263c13d098d330e2ce85b899830bb42044c97853a0a2a24cc4810931305e60b86109917141468d8e8e984b3a3c1b28c2498ef0e146694c718046009c0a34c5b81560d7a625c1b11b9922662c285a11a81031e187803d0092031c63b475b863a0dd41a3455f8a4e28fc1c2855e8e7312bc70146bb83c631c232dcc9719a1114618c84508c37139474844998a5a12622fbc1551cd514ce23e85328bab120474445bf808a356a2a3c427185914f6209889889530a543be444d8be617dc30d8c75089a0a0a24ac3dd092a12fc1c1ce0318bd0cfe24382c6865b120c74342c785460cfa14bccd10baa395a111c2cf081e322a0efc22303bd0a1606c8d2284fb0b24170419383260a14154850b04461ef429e86fa84db125c1af423b815605ba10ccd6d0415064e13e82990de209f414c86550cae194432982970dce13ac196823b0552142c1638cf30dda33146648cc3095211dc1c185010df209b437a8e470766306416f8c2d03260e942138101048e08640398181058514ce24a8e8a84db142c28e85210a360f441e780bf060609b2254c6250c46153c6088c4a88f713f461682df081e33041cf4421892e33d21ddc4a10a950da608a875a84cf01140218266866314041cf83a305b614ca196c32d04fa0a64379432d850a1f12163c47b19e50a1611d82a91ad60da424685470c8e19242b485dd0c06154414283310b7e0eec1968c5b1ac60d9401a865b058d0eee14285bf06620aa41b485470c8e180c2ee848d09f208ec6b584830dda11d418c83651ace1292196c7390cc6198423a831906ca))) (q (q (ReplayFast.packedGroup 6 0xce44b14235800e0ebc19c823489471174232835e875f0284003845d08ca0bbe1ee862906bd0ac627183db07be13441888e56852f14ec1e5423582be258a0ffc04919d907de25e8d44838f07cc72440f5825e3842008c3db07ba223a003c0070a960f741ed843113ca1d5c4f1801101ea27844ab851b057e26aa003c549000d06c606f8c5c800f278c1e5837508ca11541a5800708ba0f741ef8e1f1d01001e4f1800711ee0e544f2845d08aa278428d89ab031e0dd415e84be831f15241e5413199fe0d7a092c4b7086103d600388f701ea22dc3f48125125d03d60ac80f4824b053407ac53b137903ce26882b90a7d0246067833d013d023e02489d88023001c1ca88f6800f023c00380f31b76063c45b895713c638e407a8997017a04944d58091023205a448880d9002203e2079c18f116e00dc07a80f308ba138c23384e507ba0f841ef81b1009a04c40d6820100fa058468541b181ea265c09289ab139a024407984e509a2261c11e81ef04b238d43eb418f811e001c0aa895702b60a5a098c45d08ce0f741f0815d040206b207ac08f000e03d445b81550d2d03d6160808f000e38f46dd408f824a26ac0df81bb132e367c4b94007811e04944d58119000e244406c809101ea1b640084091824a26ac1ed83e1045e04c2008c04313be04944d5811900620f741ef857b0c1e0bc417a82ee800f023c4ef8125135604640188091031e15ec0d8800711ae01042ab8599002225cc11b818d01e902961f083df006e0eba008c08f13be001c46b845d08ce0f6c22a83e11b3e265c6918c3513ca12fc4c381ff094607c43804007831e15ec0258125135604641ed83e1000e25cc01d8d67125e036c05280f4800f063c2bd808f13be06c4048812513560464018823701ea001c0088c7e831f023c36c818e8353071c0fb81a8831f00c404789df012204944d581190c1e01144c3812513560f6c0c7825512e608dc32c418f81e613941ee84d1184e0942048c2f105ea14f2047c08f125e036c09289ab0232024411780f50afa16ec07984e509a209441ee8c27130e20bc4e64091811e24bc06d81251356046411a80f50aee16440488957031e1a6c4cb418f824a367c047892f01b626ac08c823501ea15ec2ce83dd082a30844f2818f097a0abe20e883081230b04047892f01b604944d58119046a03d42bd8567132e0abc04888b6855f34d419e89e2846b04944d583db07c204c611b819b12e5023e09289ab0262255c0478235052f0ae44de408f8262255c2d088b7055e04944d581190562235c4e68297011d0ac6098815d12ad0abe05c82c1132d04c609880bd016e0ac44cb4131824a26ac08c8177024a26ac09889730b4a08bc15745a587b60f840cd42af824a26ac2c88577023203ea098c5910aee38ea092c3dd0b4a0abc4cb82bf12ae045c092869b0b2604c459489e48d3702f40bb4131855e265c0e082bf12ae02f408b813100621aa42ac4125824a16940aa88b70b4338e44f142b19c7a22da092c69b12ae16842b1892f024a22dc0a780910576265a048c0b9012104964978125100d04c6022880c824b04943b780db0b4215dc0a880f5045e08e44498972824b04c42d280cf006e16842cc811b021e27844888313186e04944c381cf12e60ac468389bc901b1b8c4c3480792ae1a6e49785a10aee35222d2c03113be169437189870db20abc4cb82bf12ae045c4e681b3008a07bc34d8c9a8edf0ac44de47039c8615b2157c6e3130e16842cc870312e6341c15789bc8e07074c370c3db07c2065a36cc9df0363030405a80bb0361169617885a48b431b8c2d04135826a0efa354c3dd07be0bc42d286a913ca0be4177c2ef13b91aa60eb8d5a8b4b0f6c1ee85a48b4316844e645a59c12373a2d0c9870b4207bc15e89968b43261c2d282bd132e06cc2d089df0182083c34dc3db07ba1284251843113c916864c382bd132e06cc022803107ba2ca44f285a10d52155c05e869a8d53045c34dc2bf12ad1a6602281b70aad023e46b808f099634cc07a46978582255a30dc0a7113215b22d0c2f105f214f66d489dc882b0f6c1ee8de08363235c45b8997034701f462f40a5845e066a047c45d08ce023c1028c210401023e46b89cd052e01dc05780a50ada168400883dd07c206b44c3808f1222037406c8261125e23dc0d181b5036226ac3038972811f035c047804b02d224bc65180db007223da14bc3dd07c207b40fa8296814b0f741f080a51c0207b414bc1ad130d09e64dc897d0466272a0fec0b1017a233a0cfc48d091e1f3a0b3c3dd07c21a640fe8167033e1a5c0d589bb00c61ab430d419f8d3207b420a853d0526324a0b3c1fd0d321e2c381829708ba119c272819f04c20964102879d121a059c14841fd8d32105429e878b0e060a5c22e846704f2261434d819f04b207f415b89a68d37105429e8279052e1c0c3c589850d2e308422e869908ce080415282c3134e058412d890e8d2f1a6422e84670d2e07f234cc78b0e061a6434d869d854e1dba34cc76f07ba1a743c5870308ce139434c81a105221b84738469b87ba0f840d6841507b6066c3c58703052e119c272898112d6096c484804b0f3a0a440918e7111e208dc3544697856e260a30dc703082a186c3c5829707b60f7440c879710ea104c44e461f88ba119c024804d0409186e22e846707ba) (ReplayFast.packedGroup 6 0x1c18682e1064e0d5c69288de818b27dc04289f1017e001c1ed83df08aa01b4232834d05c20c1c17882351b5e047c06283bd0bda17ac2c982b106de22fc4f5802f02960564023893b138e183c70281c3136d0dbe05f817c8563001c1ed83df08aa11941a682e1062227f2062c08513e2001c1ed83df08aa01b4232834d05c20c1c1888071046a27f406281c3136e0f741f08dc7035632420e9c8ab1b8e22c2062c0c5005e07646e3851b1161031608f81d313d60ac4062892a856302fc6d7875709420dba0e9c9eb075605a448c406d810a001c19d806d01fb02fc4f8406d800e01b419d89f101fa08d419380851bbe0ac46318daf1aad03f603682b1010a03f44fe415d9276052447f40fd91fe055c4e380c585662242036c00706761174232806d011e364c027835e807f00fc1ed80c50826106c3268054818b00fc1ed83dd0db6193c20f805480db01b4003833b056202146d7859d1b8e0314091810301fa1a1c0428c9518c636bc00389fd03a60acc0ae41d387ba24dc4918905006606f4021855b075618a449840c58b3a021412280c5127605760a689c6818b11542ce8dc7000e0cec1588c63010a36bc22e80c5097e1a5c0ae811f13ed057622e8455000e0cec25f8dc7010a05740e98c910b2e33fc1938d5713e1165e46585971199074e0e98db08d2f074c1ee83e1127e24dc491811f037a165c0d589248b2f00cc2cb40c5856203146e44597808a323a062c00706760ac40428daf0eae03120d8c04b03610316003833b010a00f41f083df13f6031408f804b01be00b403e85968b3b0ac42ce40fd867603f2343c757018903f6010845d08aa317c25f40c5810a001c1ee8629018901b600382b1007a138c1ed83df09a201bc036805900ce0b8419883a301fa32ac2ce459782ba239a158c00707ba18a4158437186020dac63e83bc856327ac4fb800706220ac4042833b1b5e0dc46a082f7008e047c02d81af03a207546c98927124600cc6f9437193ee0bdc0238085023e001c18882b1067636bc1b8814d138e159c4bd80331a8206bc6c5437185ee011c042811f000e0c4419d83711a8206bc0e8868712ed0dc617b8085023e0f6c1ef800706220b8419387d10942165c1b846878066323a320c0bd016e22ba2d2c5a50aae158c04988be8b7f3a244f4830513d9169608f8111122d15f6023804513110abe08f824f823a26ca0ecc033005e22aa0aec085014605e2092c0bf11b5031649f89f51236321c050c9fb1be227b2042c007010a049405082af018a012401e84e507ba0f841ef84d10afa0ae42df8397061e0b0403982bf02ba093c01685a5015206b40ec45bf857e167644889fc8b0724dc49f851b125114fe38d81930e510abe04280a1024a001c29f82b9055d14fe19c859c855f0afc1cd84e509a2093c2d288ef055e240c4e58dff1186056c37342af87ba0abc41640a1824a0214050800711c60e4c46f88e7057e146c468453d84b6160a092c0a1000e049429f853c86d303741b4453f8736238a29ec0070142049429e83111cb2233c65788d107b60f7c207845d09c6119c26883a31bb223541008dcd119a07bc12c87e707d61f8a29ec39311c504960b28084818f0f6c1ee8124810b028400388c7010a0c4472c8caf0a7a001c05088c7018e02141888d411296251c0df895b018223b408c803107be0f6c18882e1009200f4232845507c2072c0e8894512823654022853f12be0e4c1a6807d005a035c07c857b0c1e36a461d453f808a251c06088ed00620c0462540858a7a0214063c39b12c502164b3895b060623b429f88a901761a1c04281190236252c063895e810b19044a081a9128a01144b381bd006600f42ab8577010a34a448f40858352251402483e107be02146b3802d120e035c2df826112a51a1e4ad853f115202ec4768967060619044a081bd0066012401e845d08aa251c6ba84bf0d0e1a5c6b38907021e18ba34bc8a916061be232cc4e309ca38f4078453f8a7e33fa320c96312ce19044a583930a36257a320c3db07c2347a30fc34119fd159e1248dac82c30f841ef804900fa00b40aec4e309ca05840ae80f0875f01dc72440a181420eba29fc34112c50ebe00383af07b60f7c18682e107ba0dd4193833b1a4a10c43ab88c289770c3425d82e085df0f6c1ee82ee89770c9c69242ef8976190211ac4e307b60f7c26882e1061e0e8a050c007046a028422e846505de258a11ac2350142001c22e84650a7e159c177c33905dd177e2ef8151029e22ca2efc8a302a623d22cec45d08aa38c22bec03d09c60f6c1ef806f00da016403381330afa0b822b3c0a108ba11941ed83df0b760d7c18680d105c2159c099859c8acf24ec050846508ba16ec1af830d01a20f6c1ef82e11cde058c32c816708ce1394148803d00f6159c03981af13d622fc4fb8919005e02bc70a82f70e05159e1ed83df05c2115402d8567058e177c09e86af0d721acc2788d7c8bbf187c6ce804d00b60f6c1ee85de8cb31394271803d09b2137426883971aa632922efc6c70d221b0436284111ac116ee1ee86288a7f001c1ee86290a7d168669e85de8b3b00f4271806d00b215f6198856789c6134416d83a30256383c081453f88ca001c19d845d18a50cee1ed83df061a0cea1f5c4f107d5039e1ed83df00fe0d0466d8e1c814b012c07380a48a7b)) (q (ReplayFast.packedGroup 6 0x1b419c89ef017e318c0868937012a039c45e4095800a0214003806d0672377c47e89ef017e025c01889fb13d234ec2c9809502f9025e04a8085000e01b419c800513de02fc03c826918c60f6c1ef830705c20e6c19383411bbe23f41b588bd015205542f1865f0ab1025600383dd0c5201e404a8005117a001c036833918c600fc04b40c9800e01b419c80850736377c6de855702aa158c049800b1bb9025e042800700da0ce44f780bf0736377c6de8d4d021a245c0b48dea812b0214003806d067200144f780bf00f2318c1ed83df07360d046ef8dbd05c201ac183803f021a349c6f54005800e01b419c80850192021400283cd00f2001c036833918c6025c01f811f07b60f7c04a80310aae01542b185770bb206c4170806b035604346f580fb1a4e22ea07dc9e702aa352c6a680fb0026245411782e91aa2225a0d8c00700da0ce404283cd064e0d0445d815502f335b40494095810a0014003806d06720e6c6de400580f2001c036833918c6025c01f8095010a047c1348005064e0e6c0d881d3015215642ad859303b2228c6c6816911d605e20ecc03f023e09a4054855b021a07643a8815511720eac0b488a483b3229c475875083a701b40038339012e0014193813188ba119409841b1800e0ce4042812519fe372a002c06d000e0ce46318095012e00120bec15502f903de0a58e18815300c4019802f03a6228a01fc6e30af90016042811f000e0ce401e83db015203dc0d5836b0bc617942bc803f000a0e6c47c80311a92015449880411b6a359c46c40058b9234ec00282e708261b420d5c085023e001c19c89e7008e0eac48a8169126604341cd88fa821b05240d540f7800e0ce404280c9815a04946e5807d1c3902a608f83bd0bd2174405480bf017a04944f3899905d606a472e40a9877a17b41b88df513cd025600383dd0c52021408f800700da0ce46e28095118602a44fa80bf18c627b4023802f191d02564f68047010a001c036833913ea02fc6e2811f18c60e6c481803101ed01e6003806d0672318c04283db07be0abc04a8079019227ec4fa88c31b8a02fc1cd834112060b84018830713da011c07bc55b0aae02842bb80a51a9224fa064c00700da025403c8085055e0ce463183db07be0e6c06489b3135e22c447983cd017e0d0401882e1060e26b4023855b0aae0eac2bb890d1a92029449440c9800e01b419c839b021a025403c8085055e318c07b806d000e0e6c19c80850a3627bc05f80c88357036c6ee410d8062146c47e40f7800e01b404a80790082146c45e861f11bd03260368085000e155c2bb851b11fa22f46a480e7126d02561ed83e1035e02540e181bd032e25ba04ac1af07ba0f844dc81b50356264203cc079010a02dc003806d0672318c04a80a9073603dc48140a9810a001c0aa839b120502560368085000e02540548155073623ca054c0790ea10256003806d012a146c1cd88fc812b01e404281550ea101e604282af000e01b419c8c6307ba371403c8dbd012a26cc05480c58c5227a2054c1c3010a055405b802f07b60f8402385570aee03ec71d822f033625e204ac085000e01b419c8dc500f236f40aa80b7005e0abc631803d079a26bc0e18095012e279c02385570aee11742328d2f122a012c6b3835e812f16ec0034095810a0554003806d067202dc6f580950b76279a04ac0db1a2d01e6003839b00db01e427184d107460214036814b02b227dc49d89c71c0a26dc04a851b13f90256042807909c6134400380c5061a0e8c0a5893b011e238c03b8159138e38144db80b707b60f7c170832705de26ec2b389a1131e384c0f88219012901b603688be80f3031406380c500da0f741f0807900d2034c0d5833080f30214064811f07b60f7c00380c5061a0b84193806d07ba0f8403c8641082206ac0d788bf015218a42df8db5012d02a6042806d018a0f6c1ef8007061a0b8406484d1082222fc1ee8c2703b20f840d581af035a01e4320811f064e138c1d1803d036201d4054809306de0432208c07900da0cc645f8dc1010a01b432080c9023e0f6c1ef8007018a0c34170832707ba18a42df857d012d01e6064806d07b60f7461083310096013c33486650cba1fc405083ab082e01e445c43319842001c062830d07b60f7c170806d007a0cc445f807998420214064811f07b60f7c00380c5061a0b8419384e309a20e8c1ee802f016e18a42df857d0aae158c0498e2d00f2238c047893a821b0434302433189c60f6c1f081af19220cc40cc436f87b60f7c18682e107ba0104331866711ce10441ba866a821b0c1408688e6856307040dc81bf12fa371c4dc410d87b60f7c25d800681930f6c1ef8007018a0c34170832709c613441d1806d010a22f405b841f0ac2322415882ef133a032446f80b7137626340f884ca81930314003830d0562138c26883a307b60f7c170832700da22f404280b7083e158c2c8804901920dbc08682af03ae18fa1b7cc4501090ac6062806d117a0ac41b78be10835107e0498e2d00f2237c047893688370f7437b436f818a01b445e82b10b7e27ec4f48047010a02dc01783db07be001c18682e1064e138c26883a3007a013420d88df0192023c0d48937133a01e40e080930b4a1594091836f0661106e05b802f07ba0f84716856503560dbe0d781c9055e34ea158c3db07be) (q (ReplayFast.packedGroup 6 0x1234253405f8536194a01ec48d19a500de01b867b0cfe1a2c01e805f0d0a018c33c8065842a310a031c68b032619da02fc479091a107402f403d807a018c369403d807a018e05280f10a9500f601e80370d161af403180f309d6337c31b85f90c5a1afa031c6bd0dba1234030c47500bf0d94252861318223a3a01ec0370d16018402f8039007600f40318065081e0fd435e86d301ce1b741c083650d56064c3588ce30d4209dc1358bb7163608e42a5829f17c9039e01e803b07ea039a079c5490dbd039e10a868b0d56064c62186b0806f00dc01e80e70baa152a078c03b007a13f423e83f681cf00dc01e83c9090e0c741a740d9961a295c0a78b6281af139c1d340c9961e39f45b240c596b22ec2061ca1f160e052c57a40ad823a2c72054c4ed1969029627b832c812f0134024846d08c2081204ac1cb0616101421a408f860e09f203ec1111b3101e61c7839909d101b622a80f280a301440368d35067a37fc03c807c810b001416784e309a20e7a03ec9a10166238a036c06d00f30b0403c406d80da01e4028803702c20212036c07900a201f40568e2b025613941ed83e109a201b408180851c960ad4126407d80f2014403e806d057602166ed88cf016a266203ec051015a38aa03cc051000e01e403e895b016a0304463894700da023c32c407d80a201e40038e3912c501e6028807900da05ba03cc079000e01440108dd312c501e6003805112b602d46ff88c680db00dc1f083df03fd014e00282cf09c613441d2405180a2014c05d800712b602e4160899880a7014c02880b9015e0d6c467405385820144057800706b6231a028c0511172001c4548053114202cc03e4053800e22a41ab808480a3001c454805102ca2282028c06d114a014c00388a9016622bc451805102be0ad445388b30bbe0a1411782391a4222aa029c0b5117602cc45780791186001c45488a301b20014162805100a60eb40af82b5114e177c03d8d2f0afe15d42bd858b0b9a050416983e50bb501b6452806d075622f404a88a1016a03d445d4095800e22a41ad80859176030403ec2c1115d01b603688bb018222bc00382c1115101b600388a9000a0b14452805100a601b445080b3115e01e4461815f114e037408385870ba60ba41fd80c880db001416288a5011e229c06e806c800f02dc05880071b960d6c4504007800e01f40d1812480db0144029806c80fb02c41ad809111c501e618a82ee80db389c0834007817a02fc0fe8641133201f46e989a0800b001c0428095000a02a43204005810a025c08b8007000a0e4c1cb80d700da366c0bb406d800e001404b8085067601e405280e71a9215ec03680c50ad60e4c1878da913d6011c094804b022e00c401e89f105ea394430788e3035e030a03cc0070676021404b811700620254002839300f215ec4f889a11232010c6df89eb05ea183c0e081bf13fa32bc4db4079810a025c08b8031012a001c002839307b627c44d089190086036469780f900f236fc11789eb05ea03c430785871bc60acc4db823704ba25ec12a898e81e30f6c1f081af037206644bd40d7810a025c08b8031012a001c0028393072e0f6c1f085910b2a15dc0628d9b00da0cec05289f11232010c06c80f91b7e08bc4f582f50c1e06bc0cc897b03722682062c007000a025c04285771a920e4c1cb8235064e031469780d701ce029448c40e7800e00141c9893a81af001c0028393117d03162b1857702f102560628007000a0e4c1cb8235064e021404b88bf016e02544f580e701ae24ea04ac007000a0e4c06288bf08aa0e5c11a8465069a025419383571a4a238a073c085000e00141c980c5117e02dc1878455072e08d4232834d05de27f404b81170062025419382f901ce238c71685650ac634ec34c81c3131e1b8c4db40e7800e00141c9830f08aa0e5c11a8465018a0d3417789fd117e025c042803d009206a46b3898f1b2e246206bcd4919f603da064cc2111590316003800507260e5c47f8e3d000e00141c98085018a0324471893b1a9215d46448e50818b021408b8e3d019a001c19d8095000a0e4c1878397007a138c272804900fa06a462e80d701e204a46d480730afa27ac0d781d5018a377417a82f913e90326003800506760e4c4f840c5800e02a619d8005072603f40424097800e00141cb839311fd0256003800507260e5c0428d9b1c7a01b203cc007000a0e4c0428157138d01b6003800507260e5c0ae8084800b001c002831107ba0f6c6308007000a32bc03c8085000e01b419c83db07be001418882e10682372c193839b1bb2103c1ee809513de23f445e89b3131a26740188155037e011404b80c905ea031204bc74f07d61d4a04ac00700da0014188808507b60f7c17083410736376401e846709ca134404a8dc31a82074412882a50522016c7384095800e01b419c8005081e02141ed809507d61d3c04b80a8812b0f7c1ed800700da00141888dd9067202143a9809501530f344cc4097810a001c036833907b60f7c002831105c20d046e583270cc61d3c33083cd135e22ec0df80c9076a1cfa04ac085000e01b419c83db07be001418882e10682372c1938dd90cde19b43a983cd135e22ec0df80c9076a1d0a03cc9bb000b00140d7807907b60f840cb86e319210016003806d0736001447e80851bbe01e404b803f000e) (ReplayFast.packedGroup 6 0x6820f0c319078213340f082ad0f1107863bc81790f11077641f82ad0fe5068610f817984d60684131406389ee120c14f822b02f20f646b5806307f6051424d81db08da361c16c802d0092013c02b840b18620d7a0edc49b0a5a0a2418884db1cf505e60f181dc80c70a2c146806309b6118c73d406398de0cb200ac29f1ad607f41e1838510f6112c1e1838503fa0fdc2468319002a088c3238325053e08ac27b848300c500561fb829f08960f0c1c281fd045613dc24180150c8e0c94031c7f503c6077471b8178802b0d9c1b183f7053e141423a844b07860e241c38385099a132426081fd091a120c1ed85dd0c060d3c0ed8343002a018c3fa81dd853e08ac24183db0a5a32a424e84db045a11bc73d82ea80c70d9c1b184750a0a0ab419286450b5e17e413381ff03ba108c104806283bb07740f08235006a189a0ffc26f07f90056282882b0d061b5436b826b03522004156832503fe07840ee8645084600542d785f90aaa0ff613281150a410d0e301860b06ce11d4749841907fe0ff41a181b31ba2175c2d5820a88970f0c1c281fd10850f0e0fe878503fa0fdc246829f1ad60f0c40d8319197620921e1c3f7091a13bc23c41fd87ee0a7c1958d6b03fa0e143cf41fd853e0fdc6b5832b0ab2156c225848d074e190c31a86470c16191429283c303fa04e434f8c6f0fb20cb4749881e8ab70fdc24683a70c8618d419583c502720a7c6aa8d6b09ee120c145828d1b0e08b40f482d90cfa00b22acc3f7053e0cac6b58780835308ac0d483fb05d50cae18c848d06560e9a0aec74d0e3a14443a3829f0a921d2c74786450bf21cf41db815d0e92364461283c90e69155e0a881531429030e52880c286df07c41b7454383261d72297c2d70059149e01682d70ba90cae1b282230c8d00de01b81a8844711d430185dd0656088c252451599d20c92186c30d1a890da61808368873f1354273839e8237046c08f81211609144e0218d43193a00042aa43ad87de30d20e5c18503960eb2286c3cf03620f4227fc5150e4d127e24f8c5a899f04f414185c50c21106e57b8b5f02aa290220bc4170835132e288850d0a1e2112262c5110dd1106e20d879c8977053c0a58b0888fb0c7424d835e88f3087c2888e5e88a701340e5807288a31234249876a8733177431a85510731113e38f8447855a1b9221fc3e7081101ae0358071043510f60558d8e88371d8c156877e882f105c20d4435806a00cc0178a5e884f109c4398851054e200a213c4270fd60ab441b442785560aa43f04421827a308a131c51104c5005e00b8e0f028d107e41c85130fd9106e34e878a882f0aac15487608677305431a813d1c8a0f0c227833a8823144c37b44098dea10243e587870f9a064c3ca829f0a921f2424687c10f720e9c32386430c92177431a8551073235ac3d24399863211d41b283990789102620487b8881b089c0cb44098f9a13ac6be87ae880b13a41cf82cf00090fde1fb85490fa61f1c201c7bf00521ed21fdc22d02860a2a1fbc29f1ad61ea21fac54910650fb627685cf0bf20fb428f818b04d209321f5c26b0a1614821f2c14500590f6662a81a680df01bc66c43c7986a0f1c61341d783a2075c0cc43c7884e319a1dec5ff07450ed6247848d10110e76695839d09561032006c0b3037207cc105800d1b710eb61268227034d0e9e282854087330f4c0a58e78836302fc290851d036231ea1c7c447088634521b8c45908c20cdc7018e1a86df06cc30d436b8c9233e213fc4cd04fd0d5e27c83a482ff06040bf8072869f149c22842cd85ce0b3219dc4cd05050ce6089825b19e90cc605e807c806f00dc356432f806e39c2196c03708110c8e01b8420863f00dc6964315806e333a188c0371a010c1e01b8ca485f300dc65142ef806e1882175c03706450ba601b831e85cf00dc2a142e5806e30da170c037185d00b601b802c80e700dc039428589260a12169c4e3098a001215dc47709da33441ec8c64856b044c08242af856e13fa0d1c261034501f606e807c850b143c60b4205892e08120d4c52d0d75036e06d81a884fb072c20140f98a0203e212ac50119ad094e2808cd4849b140412642518a02094a11ac441065d08662938cee840b0c7426741ff89de32fa0fec4ef19ed042608a810883ef00d470541d99d1e18046b141d588a611641af41d394b22eb41948ba68363047c08e852083570c4416f8436835305446f241a383de06cc44c41998a020942007c56f0ba6327400782e482fb00bc05785548137026c6e983a082f302ac24f8cb082c30c4c0fb415d876e33720a0c1f303e22f3a092cac3157607bc56a402986ca28fc2f785fb087900960128029028d043605980b91421041e08a811317e102960a580a481fb1404114825281f7045408340f98542307a07bc5c318ea17d431e83c7087e14da079c25b1bc5029601780b71c51017e236834a806f00dc345403b82aa052451d40398a12157a01bc0390076029433b868100be00dc27686851caa19d201dc03b0d1103c62808c1e80bf00ec2a48688806f00dc339403b80761284297854a8077017c2758505006e1a4c249803b18e6357c318405f81e200dc33980390d0219d402f8b570c623044192867680771a14746867a807319dc28080390076064c0798c1f0cf103ce14e867881cf17c46238c4c80c7))))) (q (q (q (ReplayFast.packedGroup 6 0xcb40bb858f191217ac1e68b5315ba167c5f745eb9506385c56f45e994e229dc12d8a328bcb02dc0588a1087e70fcc3cc45e39ae62fd2239c4730df509961328bb08a8b350c2c744cb899615122efcd8f0866152a035c06b1a890aa608f82a88b9b17340ac8bae8bbb078c71945db8e72317a2ecc46f1c06196a2ebc1c9031116be2d787328ba730045ff83cd1749147e2828d810a3d11fe6b48da7097d00f63e187b70f5a00f43d142cb90ce218442d803d10dd051660e8145028610cc23f84f91ad605ac27d822b005a0b9c16583a303aa01bc61545d196762ea41d58bae8ac3123461141078ac2041c59d437f97f22e8c1e68bf686fb0dfc1be80728b9f04441114387823e0f345c5838715b917365418e5b1719172626a8e5b171515f62be88708b7f12b42df4363800a0d8c0fb8974865f119c272832f052116664078c8510f10d462cc83511a6117161bf80d487270f2c1c985d48283050459d45438e62150c39143c387862ac22e1c859032620f22d7c7250ebd15f62d788948427084c2be45c1838206e40d98bb28afb15f40f781f3140915f62be8a0a8427084c0a781f183e207bc0f98aa083e32a9c0f88b6c8427084c58a81f115150d361a684ad08dd16fe259846e8b770c5c18984be8a7b2e84587853d167516d600282ff05e627b22d8c45d07b611541f08d9f1a4612fa2d7c193109d08a6113822903d60c8a2d6c48118d90ebe0f983ae8b4b11dc204459f84b6350a2cecae31a4a2a122ccc45708d20d2a054c507015102b608b80ac899b022c0a341f9810e07e210fc117043d0dc6234837084af133412b45679202159c4b24597808e010456d40bd817a02fc5ef4479808e11e22c5c6eb03261ba22bfc1f3041702cc0538c8d041515f60f88a628af72ac46928a588af302c405e8ac28aef13f46ae436786ce2e3c0dd8b9883f307e461c4575813201a40cb456f8326212a2b3c1491279159638e81930e55123e2b2848f161e053457e448f8aca055c247456596422e8c0a48b828ac304740888b448abf35ac67f455b9392053449e45599c7a0ff22abcb21163e08cc58944c988e210220cec40d03390a360708146847f08fc146447588ea052c0a48a1c87b30f6457c855716c10f661ec85570296288a1ecc3d916150aa60de8632831306240d3403b80762c0211fc0bd047d09ae154826a893b13cc64c423786260e02092c0770445032611b80c881cb0394092849d17b9108e5eb84c917390dbe18e848706990c86089836e80bf116c02f408d86420232121c243084629d40a58b8288470534211452f8a5e2e7223cc04316a11096212855915fd00ee23c803b0296286a2acc1551491155e0a4815514850f0e1e18a8e8a5f29ac0aa8b168a1711542328346881b103461e44f785d214bc166417984560fec0bc440d881a092a26acbad17ee056454044c982b229aa24ec1f51785123e0a88b64863f0c7c61e44838a12142c2838844889720441b2881286df09741b742638086098a11bca9f15fa052c51340c380a236d4002860f03ee112c2dc89cf12ea26b448982371bed018e03180c30aae28dc576447980762bc223aca3d02aa2bca038c0711a8d112e00288f911e604740fb44258292052c514442382b2291a121cba314b2054c5b24141946a055457540e58282049203cc12f01ca090c03c43ff97622a140ac8bfa87fb0ffc1fe8b0e87ff39b40ac8157144d0ff62fb8a588623107420c887e821f0c4408743e79622296c0a78b6687b3053c52a43d780fe381a1e1c15514210f065a08be304c22f12166c2cd00590e9e08c8ddc817702ec1d34263808e098a087c10f15ca044c58240bb817a02ea1d3c0bb018202e452a4031806200cc0178a16868700144d2843f12d90c2618483be837b0d0c0de42d389a20b4a03ec25b00f9035e26a80d68713116c31c438780f6088a1a7c043069d0aa605e82a884d709ac1544311822e0c421b3c1b9037e2e42135c0c104d50d8e01983e705fe368a0bec17d191239321a7c04500822a520decbb9037a2fca1a1c1bb03862efa19cc04300822a4a056c11b0159043e08c8117021e2cd205dc0bb016e02fc53440bb949a02ec5cd428d851a2ab40578a4c865b0cb419c80bb016a280a19cca55015e2aba196c0b7017e02c45064311823a044457342a99a26343c560428d816e02c4503426f862e0efa135c0b3155d099e08b817684cb30341e68c0e84c7010454d423f816602e450142358b82163a111cc9d1912215210fc111023e2ba20d2c59f0349084e0f781f31511082606e833883ff12043ad41fd8612078609483be83bb0aa415587de83531154232834a834302ec2aa8c891c2d06560ca8bd303722ee20cac1bb037e2ed20c6cb97036a2e820c5c0e11ce904160dd825b1bee16cc2da85810b320634082417999ca00b2031c0c302b2187200ac0150f6e00543ba806307ee3a3c1fb829f1ad6005403184ef0a0a19142fc87ab076e1484612826b1079018e00a829f0a92120c1fb83db07c6209c443884d09de087c282826b00c61ff415683250c8a192c2d885ad0bf205e4131826507ae14840db840f076e0ee42128c570c1a062c2c08619047d018e36381a8802b0a7c1158d6b09ee152424183f7002a018c3e78e370342078c0ca82131cc106863b5848f074e191432185af0c6a0784410883f03ba) (ReplayFast.packedGroup 6 0x5ba0a7c4eb1af233f2092c129092e04920a2c38f184504fe09781258b760efa084c29f1839041e097830881fb136c07440fb883612ec5298149144103765828a4f029e2d6a059c0b30641024e049826c81b729b458c814f16f9034e14882a4817f001416781a8817b134427284e3080902de2728d9f04a102c60e8819c814f06fc31740a3885e10b4039409b80f6071a04ac095016602bc51d4095954602e4500409388b2118425f408588b6118c25f407d84b60ad2000c085000100f66b5803c806701fc1464001800200cc2a48d6b007a1f1a037c13d170501ae276841d091a3a3c645864704d2180c10382c280670004037803318de01f46ff816d00d6090c227875480fb05bc68c848f0de500ce03e8dff04861d54396816d015600cc035407d811e2e0c5fc8ba3159e047c05880a302f501be0b58139000205a404d822b00fa2fe45d18b49159e2fd4037811f0162098412d817b17922f9c2c781c9191202540d3407d8de6024c67187b70f5a1f1c3c2807d0ed1026e0478bf917462b3c5fa811f016205ec2c78c89084e02560f680a681271f1414d8776811f1bcc3e282990f2501f6156828480df2fe45d1811f17462d2456780b10a8a05ea035c35b06ba2ffc5c38c01169e2ff41d5836880670aac37f400f896a0b0a001c2bd0499000606d800f00020dfc15e85d3000605ac0b6835d1bfe30741218339017a0f3405f8b55171a01f45f840038002036c6c8800302de35ac21981d5011e34641d040038002003c2e982bd06fe036c2a48d91027205a413b8107008200cc196836f0342135421981d50b9a0f341808b3b1742096c001818d0386025413240339c7a003a000c00f01b615246c8835b01a602dc00080fb02dd00062958d910a920d6406980b701ba0d6c1aa8597087605a415e8107037a026c29580dd0b2e364421d8549006600041fe8d6b00de0c34615839f049900066c8843b037a041c29580dd0bca15241778595142601ac19380930b3a000418282a880d73514186806b05e229f456b81ed02f900ce5fc848b0065026e5d78ab1174a2e8452c80af013503ee2a482bd1ad60c341d0839f049a048a06ec0d3066502de0e68e4b186a086c0c38d828137026c12d810900060c145d5409b8a362cf2001cd430a2615542b680031a1900ce1118235016e088c11a802f02ee026c2c98ae115b200cc564409b824a08d2019c1c31a75003e007837f0c2e00cc0b4816d04d609dc2e98d1903e6123c053856b191216342c7809b16ca2c3c13d807b027d026e1338387164d00ce06d800f06fe026c0b5835d015630742e980330abe090a019c033017b2d942e8827b0e5100ce30b80bd05de163c2c08033079a2d4c5c580dd180d00ce0e981850065026e0b780db001e09dc6c8820b04d6185c2e981f3014e15b40d1800f06fe055c0ac809b079a135410f8b2481372c9c10f8a82801f036c2a48d91001e05a468c848f06f60de2007c35b06aa026c5d78b3b15622e742e88ba901660bdc00785870ae603ea04dc35b06b20d5406d852b013606ec067824281370d6c06d854901fa026c2f185df028a105a07ec35b0af2026c1bd80fc813701fc10f809a819f033c199437b876e1bba1bcc6f90dfa0bd66628408806711e46058b5518122ef408882f5006606e4319420b8c2e09ac13b85d303e6029c2b68c890b1e0bbc0d1cbaf167604540d18b97186a2e4c0dc820a85df17ac0bb4223823a04445a140fd95062d5456f80770b9d036e17780fd02da0de41bd82bd1a3209dc1bf848f04462d945d68ba1161e01ec05a8d3701b5088e0588223070e01ec5c6437b8b5e0de2111c0b104460e1c08e8bf086f30bbc0b683790ba6185c135827703e6029c2b885ab0a96185c250820c86f303f417782c31a32123c0b6854b024e0de41bd82e503f60394372427784ee2b7a177c0fd02de37fc12182ee84e7259413989f286732a045f78b8b175a2d4c05b807c866734d4666833285df03f40b7835d05de08142a541bb8bd606ea198c55b12c909ce1e689f883a72ebc0e98b5504c22f420e9cb5506622e320ddc57902ee163c64485810376088c688800b171a2e246fd8b3083772aac56f8a9d15b6037606e8dfa81fb05a407e821f0a7a03f410f816b04e6174c1bf813907120af40d084d50a960af419684b90b9a09941e6827714b20ce45d08e17005e38fc2b641a1820e167c5d68a590af62ebc558833917420c0401781d30342070c0dd43898ba60dfc09c86170586181c614822f05de17242e683cd04ee00345c942ef8dde1bec3788b5d0dd909ce13980fc812715ec2f281770b22158c1118093142109ce1398d850a9509ce614854b04e60de41bd8c40843f038403f8e5b028e08ac2f482ef09ee0b5c1448355071103f610f80fd0a7b39bc2a540fd81fa087e0b58e5b07fa14fc2e9832d0a7a0af430b85ed043d14f62cf853c8a7f396c1fe816b06a614fc2d7c4bd0a9514fe2a582c30a7e17742b2c58b0df914fe29f852d0dca16fc2eb80e48a7f1bf42d7853f18ee15922f6c27703e6029c2b885ab0776083213bcadd079a2ac207ec3a105be0b5c03f8e3d0a9a0b0c03480670bd231c40a3819701fa09da2f4c22b075b0fec0164235941e28cc2f480b11a8621520ddc1bb031a09941d68b92843f2ebc56f821f02ee07cc11a45eb823e04445aa459f820e)) (q (ReplayFast.packedGroup 6 0xad63ee83b70fc10ab6089812116710aae59b8a3102962cba0f0c5bb03c106ee0fb8958831b071c13b410d9806300428d8bec81d70d4c2df4047821a083c64d85a3191206ec53f8e4d15b500260238041001206340758a8c855306841e54285931e246447180b3136d05461428bf481b7054406d41ab8b5a06ac2ea41a18baa0e6c737417987ca05e20a2c1a1028904de09b8d4e851b0a341e08b4704ba2f1a152c2df09fa0e920a4c39b01c213341a540d98292036214dc42507cd0a565a68ad317d62f340598bda83df27fc04d8a2a82f7109c0f78631182205ec67c887282a305440a9815b15e5054650e815114790a361e0825b04b22cfa142cbe717ae2b3c53a827f837e0eba062c0c5081109ae1d78aca84cf2f9c5c0815314e5028e0518c2c84c3159c3614257895a033a11acccd09a508c659d8a3502962cc20f7ccfd0af9073621381cd07a506860f781a083472f8c0d18bd4839b17ec0e98c1109d60732111c3cd029a24e2110c949079a05345bb42198a920e4a0e9c5fd0bf6153c6088535039b20ec0de8599064a1fba08dc11b149506ee17982f7180905565c38ba5029629e20a4c149144a052c57d414982aa0524522411b823628640a58aee823705540a48a38823325344b4851b12c102b6056811b023102a60dd8267015106c66b58d0282332e7c08c811d161903ae0758ab4834f24ac4a741a3959a2d1c0598bc6834307cc55b418d808e0104563417d845631c20a2cbc1157901960958ca6805300a403285490f6a05143d587b11d1e190c6b58293053e0cec3c741458f6a00f43d587b102770a043cf406580521dcc2a580290f6a07343d587b30a0a304c2a9813d09261e3c03287648157141427580e6805300a4055813b0a9200f40a282930a1e05f41c28cc7076e17ec1e883cf029a0d842b08c230c220fcc35384930be608ac1fd87db0bce0bac65e849e82fb1dd40a2c549052a05f42878385198e188c2fd8525076e13bc0a2417d8f221eec1db801505e904ee0558549027600f401480ab0a1e1dd41c28cc70bf6188c1db83d1079e05f41938589031a205435286a3034e06c20c6c48d08421dc20bec03d0052143c055813b0eea0e1466385fb076e0f3c0be8779091a1084225417d876e00543bc8cc5184a207209dc0ab0a9200f401480ab034213bc1db850f03460c9c0e98385031a04ec66386b70d6a05f20e9c03d039213bc1db850f1d1e331432285f90a3a103c616856f10d1068e01e80290156068427781a3031a1e6409dc50f076e0e1466386230a3a17ec1e783030a42106409d41a3834607260e4886a83470edc61285c28343152400a829f1ad613bc1db850f03420e14663862307d61e241db850f070a331c2fd83cf0c46147418183d102e2148430984c9087204ea0d0c7bb198a309443e40ab805202ac3bd8c770ee902ae014803d0a1e14941db84ef01560a6c3de8385198e17ec311814587a214840a68231028902ae0d18029007a02ac2a5417d8bf6188c28640ab89de143c05587bd02fa1e6a055c4970a1e31dc0d080ab042a363c14241a38a5a00a4277803d076e143c2a584a1092e01940d18327063a3144240832f08de07a40f381d304320e1466386230a3a103c2d68c4f0bb60fec29342198d921b2c3ff84930a82191432485f90aa214320e9c52d063a125c628832f090211bc0f381e909de0edc2878ce1050a18dc62f85f90baa147420782d7189e0eb20d1c50f034631dc13581d283471ef40d0cce10c6230442a084930ecd04ee2878385198e17ec1e88173091a3a3c2b08cbb1cbe191409d831b0bce095a054c2990ee100a6014877d07ee0a3428484ef04461efa014c77d00521efc3ea81a30f3900a601e8029064e059c296854b094231443618065044207a40f383fb0a120edc27780a919c218dc31d82190bf2154436686cf0a1902a6016880f034213dc44d82e305da227c24880a884330e1431882190bde08746598daa84430984627840f09de18b4312854f0a6a1f52014c03d046a0884414882300520fd2111c79d02fb0e140be422187ee1524111417d844205f2111c4ef051a142413f822104461efa0bec13d02f908d613082350f7d0a36254879c807313b401c428589de0edc2878ce1199218dc1e785f906c23a14316428184ca3a3a13fc86d10ee00a442e426b89261db20c6c221031907360e687b28377099c0dd881684cf0a5414d879a84cb191c32183990c9108d611a877c84c31f5414d877c846b1f5424e87a8844704f41c2817d82fa36aa10fc951125a27140a583cd116a0cf44e0420b80460682103cb9d16f2052c53541df963e2e840aa8a7283ab28ec5b9832916e9074e3d98cd30f4d073614d87728393064c42641bd990616620ddc2950ef506a6275851c81d3049c07441a389d6142411081a319c1069e261818c834718c42f786370a460e1462c417b8b7a17bc0bd813d04fe0a020d0c48503450676665831504a505ee3fd81df109100f63e3817b007a338c64b87ad02721da424981a0807b00f42a4819c83470b7c0d1419d8f8a1edc3d6819d0eed068e27e8d86806f0c7401b403d8a9605ec14f803c8343308c3db419d89e635f20c6c13d099e1124611417d8a52113205ec4d9017905ee3c987c702ef064c3c240dd88ea0372041c09f0132033c6ac83350902020c1a3415786b6) (ReplayFast.packedGroup 6 0x1f404380851c5e134c01e808b082e174a045c009020e0e5c131843509aa0ffc1818423038236cc062408781c212ac2588e7480fb12b4259818a80eb25944e481591181018e00480290a92018c1fe83cb090205f403a82bd095e0abc12a80ec80eb002403183fd02fa00a42808549079612041618d3904ea05ac2e2807d185a065c078825106ea136c03a407d890212ac03e80f101da094203ec4b700fa30fc0f3805f05be065a03ecc71002e10b40cb4075802e0b6c1a8400985720022023c45d08aa078201dc05d00b63502010c25b1865002e005894b0226241a005c111023a2432004c02100121174232803b02da002c68c805280770adc004802905460acc22e84e508aa0f741ef822f007616c425f81991c3e128c0b58dff055201d201dc45d08ce0f741f0835b06ea080414b81ad050a2682004c2b9001100c621a80468033077c28b400b825207f4708835e80130a4c01482a3053a002400582450492006401d808708be01f41ca82b70a961284045816d040200c4048817b013a25244aa892111920d9c04d409d813a027c1e689b1037e266a04fc99f037e26d204ec09d079a266c4e889350136237204ec99f1272274c04d88e0811700a4151854b02de37fc154407d88d2117c22b80290492091414e82a3052608bc15b854b00fa05b41008375068e0e5c139817a80fb0adc03e4087807600a400482a30d86152a03ec16f1bfe01d201dc0190052002c124824505460adc01d854b079612844b2893d134606544eb809b0296239467f88c0807700a415183cb007501d61038e6902aa01f4118403b856e0064014800b0492091400482a30a9612840ca80871bfe095c04e803b00ea00f430b818d0ba5021e0ca8029045e081c734815500fa08c40b6803b040e00f4075857f04ed00ee07a8107007609b203ec11304122d940828b688077118422c813e803305a400580e100520a740b58249048a00241518293045e006415b854b09a61284240807d0066051c11f801b00ea00ec1ca8101073605241be843506c212dc0d7811902f605cc043809f0116096c48581c71189022e41d84eb03a60f3c1dc808a813f26540e388d2811737e428d80431239021e4d489d30a36276a03ec54b0902038403e84cd073600cc2df834a80fb152c24080e10066051c045834c803300a4151854b00520a8c1e5800b01c20a740b58249048a002425082b70032051c03a803b832a275c47281c7134500661e58e5b02d2038463881470036022c2df84a1005208bc01e832304da12c4083861704ee174c0f9807c80170adc01482a30a9600ec0058dff02de002400c8087068a00a428081251d0635fa043c02905460f2a01dc00b003200a414e82a30a020f2c2a683d7040635fa00cc019004300a4151854a80330024005801904c2002c159801900520a742a680691ce60a1c63880ef033215dc0cb40199bfe396c04f809d0042019c085816e801700a4151854b05660adc01482a300160f2c04380dd01f6002401d801902da134c36184e1033206141c9811b0426036412c82b48033021c01482a300160f2c00c84d709c206640b7823b0baa16b41ae81850739006601480090546006400540878016002401482a3056e05a40b583cb0052006422f846909c206642e28375072616b409b835e80331b0c1e54009805200640048ccd00ce37fc14e803302de037c085401980123334231846b08b639fc01482a3010e0d0400c854b08c611ac22d8ccd00ce37fc1c1829d056605bc056846308d6116c73f83411bfe14041758198815b140407e401980520a7473982030031021e01482a30a9611ac22d846300120e0c067846d1cfe0d1c6668e0300520214159820318d206640c383ef0ae9002615b80bb00520a8c00480318552152a004c2b3007a00a4151829d017604342a584a1007603ec11780dd037e05041138241001205b404381f9021e07ac15581ed04e20ab42d980b902ea160450a80f314590026018803b01ba06fc01e84a101f6118c22d823f02de078406c80ad02ae07b40fd820f0b4e16ac2cd851b07720a6c2ae8e210011050601d80dd037e3a54014822f033205040b6808703f2043c177865b0556046c0f6851704e20fe40d285b2828300a40cc81870076037401e854b01f63a54231845b02de078406c815703ca07ec0a082ee82af06fc25081eb00ea071c54383cd07b212dc28d829a821b118c235845b005214041e5808902d634c40768c7103d607ec08681990a96071461a83750a6606aa086c2751b12101c23e837306ee0b9205dc2b7021a00a40058245053a0a8c117854b0192128468c8e69040e06fc0b7827d03f20aac13885b90b52055c05d8210821b00a4005829d0219077e097830904de102a086c46b08b6118c0c540c988c6116c09f407d847e01f406481bf041e168c644810d04b628d47268a9c80fb08fc03e80c997da06541358a7280fb09f4156400b805203240b58169056e0a8c2a584a100160acc0ef400b87862c8c29781f300fa06fc00581c685df11ac280819909d2061c17342eb88da118c235845b0bb20f1c0fd42ad837e083c640827084fb0474156414181ba118c22d827d03c20a6c28d80d880fb14bc0df8b23047e083c2d3858500fa0502076c4e101da39d2155c2ab04b609645178b2b02962cca155c2ab04ba298c5ca814b16d9))) (q (q (ReplayFast.packedGroup 6 0xc6cf84bd057a09343ab82790dcd00460188013001600141678dcf000600446cf803f072a00cc0318c210192034c2a480a50eae3712008c00300620094009800b07b60f84013803f072a392c019846709ca0a3c00282cf1b9e093461080c901a601040318011011501060918051000a00d402a85c7059e399c19382d50c6636da01fc2bd0015000e0148025001613940014031804a002c0188d9f016e0af447786e6806313941ed83e10052392c1284025856e002a009c4150015004604f80848017004422e846707ba00940b8800b06c205942a4820102ce141401e83b518361502005c011002614ec01281b108aa11741ed83e1097e0afc05f800b0052066c060875704f1002e00580110a7600940d8815f02ca03fc17c40258022002c00985490a76059c161800507b60f741348dc70812067c018897d07d2147a009cdd50023002c22e846709ca0f7400881710026009401f8361072a057c15f828902ca080401e83d30bf630440b3853109961e5c0e6827b0b0500fe22a845d004a12fc2a5403187b60f742048413083a1f3a012c011018e01d2009c2b90023002c1ca80410586004c020800b07b60f741348dc700c600441aa8091007e0d0c1588409004a1bec37b8cad19a100960438063000e00940ac83cb023e230c19383628023002c22e846709ca115425f8289004e00443ab89cb1b8a023a013cd9300a500466f48dd70021004e020800b000a00d427283db07c2031c03c807f008e00cc0408d23049a00c409189bb0026009c3198e5281030f6c27283e10052348c1264047818e011c029c0bf0795011e1ed83dd1c120c2c0638dff09450106005804108ba115402384bf0122068414b404780160024063804702ce119c27282910b15011e00282cf08ca115414b8d93069501060048005059e0f6c1ee84310eae26944b382b1056626e408e80411b9e0d542da4041800e001401a8e0d123618cc020816d11cd002e00580530a92011a029c53b0017014c005845d08aa02042dd8d3e81030204023c3db07ba10c402380ac81030ae4005404789ca0f6c1f080cf0335002e00582c300a6002c04e8dbf0b6a00fc2a580470dc637040408051000a00d427282510052018c05c8632815b139412880290eae272c68286e6813b002c02984e507b60f7418b8d411c12075c0e8802911de004e1ed83dd0e2e1c4438987050576059a005c0531b7e02742da8009000a00d41ee82b3015a0a5c0b4832700a2002c6da80bb184e370465c81f7002626b41d388f8817736d400580510b6a001401a803106c6030c4b340ad80a6027426c845d09c6139426e845509a2152c25f804701220d6c183409d80a60c5c6a083db07ba38242188047001601440e884e503ae06bc6df8005018e02ec04e8297015a0c9c0dd40d3808a26444c0851b1319033e0408c3c814b001401a80a48007367c001407587ba0f7c0b28074819b0f6c20440c98192070c0db8980819326e40da8990818b001416783db13fa35c420440c18e121c543878da106ca27d205dc00505e60bec4f340b9822e044447440ad815a001401a829702d20c9c06140ad822e047447940a5800e323a04fc0791bd602940918915079a245a04ec46709ca034a031c00507b6018a045c005059e119422a834b0e6e023c4df4087800a0f6c4b8843f139502166f788a881030014167845507c2073c678407f800e256c0608946806300c470981b912dd00ce019824f12bd01e600282fb05fa27ba03ace1f0945018e4a0843f12cd0096012895e80bf20ec0de885680870ae461e40338242047c4a540319c26264a013c04500862422012c8bd02b2270a00fc92b034e22a40a9891e8033017402b8380801f003c004802902d2339c0078169009600240148025004e14ac27083310796007c15e8018803f00240b4852b06620f2c19e84df08d6115c0b68029045e134c1618031072a091c00f821f0066088411188c912aa00344a14033926a05344ae4031805214040928d7e804f00940138e670902176a013c00f1a3200940078169001200a42478031067a120428082c3024e03a4056810b0a2e094401385331a461252018c009001e05a40c7848e804b003c0b4800901090066066824d187a040462f80a30046392a007c00f003237fc0b74019801e0024014807f003208940a182890102116c2318ccd1cc638f425f8057001208ac01482e709ee094c20085168033003c03f80090052006401980251ce6007418f80ef1c7205ac280854904ea0f2c6bf8337061209b200fc08f02f5006601980090ab20024161807f1c0e00a428083a3077a04d2007c009010a007c10b8063001200a42a48087001e0f2c1cd805f020230fc018400f803e0af400480290a02007c10a807500c6038400784af0972022c126818500f200641f88001009e3a6428b839080f3392c1158e74803300a4280801900f1022e1128e74810f12f400f4085810a018a00fc0630012007c042c24300fb1524154401f80c61524154801e8063120407081470292006c1be401f8012018c1618029025a34e403e8c3f08da05ac00f808501aa0b84136401f805200241618d3900fa30fc671818902d60d3c03185010192118c22d8607096e38bc21185c1094200f4000801f009e16b423f80c501ca05cc018407d8012018c161860700521404250816b00ea) (ReplayFast.packedGroup 6 0xcfc015402180321be474786450bf21414616840f0a3a0dec3794019805e006420482df03fd00662c5802f03fe0b6c16b82cf040a39bc24b831d0a0a0f8c240852d008200c401980170dca079c010801900d2124c00e85410b5a08b4323840f086e10042b48027196e13e423b86fa805f1bf4374802f0b1613ac05586f9090200dc3728447064a01d432385a50c1630b42a3840f082100be1e486fa805700bc383802b000a1c5a017c02f0e3100ae386871918ee1c2a012c05f0b31006625a8050802f333402a4015836a060c11983a9198609c2008c0670202082c04c400780560092002c005002a0a7c6b5854907ee141401e8011002e132401e80070f3e1cf44408029044a107403d8d64800f01941db8647198a180c00340178f9e220c44584ed0826005a008c29f07f600441c580051ad615241fb80190f9e14c432185170c6a00d40148741147e1cea00cc005002a145c204829f07f600441c5803507ee13e4295806b198a076403183b3059e0d5a003c87d110a222420c8d64800b0124002829f0866116c1fb8505002a35ac2a4802902120a240ae8139043a001c2a085f108861d643a080390e75001e32186350031001614f822b07f600440028c6f0516136c0274005853e0fec29c8007009200a403681e30272005414f8d6b0a920fdc01e802902ba001400c404989f6325c00a829f0456012c0708ccb08da07a4024404b844a0a7c61e8e9701f1012600e839b05da0122002c5f30bea179c324836b0a8217c424988050fca1fdc27683b7070a001412f83b0802b0a7c6b5854907ee005467180530096140c02b8139003217d432484510a81015e14f8ce70029014e1fb87b7053e35ac2a487a10f7630941db87aa809f126c66040178c5a34242984011802e0042026c0170145012e00b80528003005c0004047802e011a024c017059900b600b8dfc8043005c18a401f802e0ba200ec0170059006e00b8072803336ac1e283190f3d005e32b8029002e089400c8081009e01242a582a100b20a2200bc01b0572005a00dc05b0102015c02e821b0cae006c04c804d003a01240258147002e0afc00f84170041017600c807e80b3118c236835e80330214040865700520064041833e802f016402b80490096016c02e801702dd020e042808101050216040854a81070f2400c40818cae0204628800c81030ae4001865680cb3a3c032407f809e012404b8e4080d711c4035407b87da185203cc1bf0386129a03bc5490a8501d62888cf280df002400640658a621f3a017c1930e09008603a807902a62dc45978aa701662db200fc04d00420a34346400d80060b040148003001a15240af8ce702ca007a010c145057e068a00fc04d03f60f2c07286910d1e019434a400d80060afc03780030052057c0b181650302020c2a48ce7011e340c2508501045e0b040068077005e054c0ad8095003e06fc10885a70b6e00845c28b2f0772390a010c27f15522a440908020803f15246738af116e22cb45bb8b7904b6146c1cd8b7b1862075400f884080ef152403b83cb14d501de1178501001a12840df807700f2290453b8a0b00f639240f681cb0a3629ea03bc1bf03de0824089825b012a0204500400d8942036c03a807f00ee28f4532809b001a099c0d98a5d07360f1c530407782a602bc03b8b6f03e636e4106408380061524681816509420b041e58150810307cc156407f954a054c504407994ce28c450580b314c501d6537815316fd01be001813304de01c40018133061205940bf83130582024a036c4c509fe1d12032c29900dd003e2758d7a8007000c00740638006019202ac0030105014e001819c80a3000c2ed4047800608a2022c00306e101060018498807f000c044403b80061b0a01ac00304a500ce0018e028063000c2374027800613a2012c2d9032d007e14c878c80272b1455c825d153100461158178801707244464005800a397a003c22b03b50016222838e8007001c002800b02660ecc0b8800308ba115400889fd0582004c00f85bb097e0d8406882bf00e60cbc4db80c5038a059c4ea898f047a109c12c83d50a0a1464664883a803f152c009c005000601b2008c0030016001427283db07ba0c5c7238e0903a201b419781670572271c12680a90b15001e26e80031aa602f2002c00b0006001416782d3000e03d428540078016004c0b080030026001400582d3025e00444fe82ff12c6001c01a89a1003e371c4db811d0dc201a40e28237131e128402280a6803f000c00282cf1ae20332009c00300160b4c00189f1025e00444b180051b7e27ac0098329026222fa009c005058a000c4f889fd05fe001c1ed83dd06220b442e585e106d900460018963000e0f6c1ee8e6b0862389418b8e470942382422981af136e04740088003000a0bcc6df89ea8023000c4c780451342001401a862e8017137405e8003800601740088d3f002614ec001805b07c20f6c0cb801109ca002c15f824d0051004e00880030076016c00282cf09ca11541f08013057e0ae40148cf104990046001805900ba0efc001805700360264008800a8027000c1ed83dd0ce21994334800b09d633442838413076635e2008c00300b2015c02d805d08ce1394004801f0512005a005c03b009e012c1ed83dd0cba199433484130141000e00582c1004a004c00584e50022)) (q (ReplayFast.packedGroup 5 0x437e8011004a35da008c4eb0c86153c6398010804b124c62186e48037009c012801a80a72d2c5e58ad117b202cc5f440518ec61e5c43285151069003e0d4814f001e18ac14c84770c16107c3cb401d80de0072027c07d0039000e001801c809b08d400e404b809a0072023c26d0039010e10c801c8077134c00e4007800e007201ac5ad003900c60ff801c805f39bc00e402b80760072013c42b00390096214801c803f125c00e401989020072005c3750039001e27080468003007415b82c1000e000400c800a800f00642b2801f000e08ac68e802b042e388c0058026803f00642b2802501c2007a012c019000e040c0058030800f006410b82bd097212d42b2852d0456325c12a8225006a0384003824c804716841b64017802e0afc09980290a02008c69f807104de0b7415c840c804700a400b82bf1a7e0c3c01c80d70085008609e84c7189200ba00bc181002e0b0409583bf003a01b437983b302e20f442fd8c110dfa150424484930b7610f43724017872a393c0148501072e00941a48017004239dc1a48099004601c40cb4017857200941cb83491cca0afc014824d09c2005c00e402585720036006801c800b00140124049800a202a020c0050df500fe002880e807300141e540378242045454b4031825600c2013c0270aad00d625784b5007d00ce00283ba80230044376402d806600b2017c5350a6e1304261844101ee0a0a00ec0050a95002e002802f079500160028029006d00160028035054635ac0058193003a1e0401c8035032615243c44039806a00dc14081930f05007600581770069002e1518d6b006a15241658037054635ac01a85490072010400e800a808315243cc8035054635ac74782650f1900e601a885f0276218a00ec01d10b100de01b8589007100de01b86ec8073162c01a4037800a15243798037006a00e40c9871d006e1bcc01a832b0a8500e601a873106561caa01bc00500ee00d4379848d006e10740304037806a001439781930e4100d63e38549006a100c3e940358f52121c1e482c700521bf2019c1f116d607d4551401d876e3092003c01d000e33c2018c12f000100b60f88b70804f2eec5dc823917cd00860e8802c803f038c14540198582000a008c6fd00321be401780210df611cc0138c2d081e306416f848d0a0a3a3c27586470c8a180c2fc84a50a3a11ec1b083b3071a31ac1a483a1003e00440c88102804f102401086fb09e2006437c84c501cd00860178021081200c427a80268063006437c80210992102424686510caa0c9c74781d9083a3314645864702420bf430184a5094e01e41bd8d1a804300bc01084ef004f) (q (ReplayFast.packedGroup 3 0x340c15f8c3d09c200aa005c0090006002c007802f0019003e004800d000a00a40048003057e30f4273824b001600040218035054a02c2005c0cb199900160018005009e002a002c12b019600f40148c97002e0b040b2804d001601140b1803901220c9c0258047006a0ae415f82e3081e006c0e58d4f00260014241800f076e0094028829900420772009c03300a6068c14a8027060200b400e8ab9158a2afc5598013006e005200ec0b50045002e00e800302560b040b280cb003e0ae4006800b00620c7401a82c9008e006c70f401d805e0072013c763053200fc3048048804b219442382a70ff1004602086ef0aca) (ReplayFast.packedGroup 1 0x44001815f001200140148003001e00040058ceb001a059400c808d00760afc0038c3c801f0014014800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18639 : (runProg 6 (evenMask 217) (s18639,get4 s18639 0) p18639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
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
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h46 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h111 h124 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u103 (R u79 Z2436 79) 103) 111)
  have u109 := (R u111 (R u103 (R u79 Z2442 79) 103) 111)
  have u107 := (R u111 (R u103 (R u79 Z2445 79) 103) 111)
  have u127 := (R u111 (R u103 (R u79 Z2447 79) 103) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18639 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5293 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1179 u95 95),Z6715,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2647,(R (R Z7787 u46 46) u95 95),Z2647,Z2647⟩,Z3775⟩,⟨⟨(R u65 Z207 65),(R (R Z5790 u107 107) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1471,(R Z6870 u46 46),Z1471,Z1471⟩,(R u117 Z2782 117),(R (R Z4166 u22 22) u86 86)⟩,⟨⟨(R u106 Z482 106),(R Z6156 u46 46),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u4 Z1836 4),Z7069,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4780 u78 78)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6406,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2082 u112 112),(R Z7349 u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3422,(R (R (R Z5090 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z6739 u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u60 Z2683 60),Z3854⟩,⟨⟨Z281,Z5954,Z281,Z281⟩,⟨Z1533,Z6919,Z1533,Z1533⟩,Z2859,Z4290⟩,⟨⟨(R u4 Z566 4),Z6236,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1907 117),(R Z7133 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z4807 u78 78) u91 91)⟩,⟨⟨Z935,(R Z6478 u46 46),Z935,Z935⟩,⟨(R u106 Z2184 106),(R Z7440 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3501,(R (R (R Z5130 u22 22) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5452 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1319,(R Z6770 u95 95),Z1319,Z1319⟩,(R u53 Z2725 53),Z3881⟩,⟨⟨(R u4 Z353 4),(R Z6016 u46 46),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6976,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u57 Z2917 57),(R Z4626 u109 109)⟩,⟨⟨(R Z621 u15 15),Z6294,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1968,Z7238,Z1968,Z1968⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4872 u78 78) u107 107)⟩,⟨⟨(R u4 Z989 4),Z6548,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7568,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3593,(R (R (R Z5172 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5552 u107 107) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1358,Z6807,Z1358,Z1358⟩,(R u117 Z2744 117),(R Z4025 u78 78)⟩,⟨⟨(R u65 Z418 65),Z6084,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1761,Z7029,Z1761,Z1761⟩,(R u121 Z2941 121),(R Z4706 u127 127)⟩,⟨⟨(R u79 Z736 79),Z6332,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2030,Z7301,Z2030,Z2030⟩,Z3372,(R (R (R Z5058 u22 22) u86 86) u91 91)⟩,⟨⟨(R u53 Z1039 53),Z6610,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7678 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3690,(R (R Z5215 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5303,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1189,Z6720,Z1189,Z1189⟩,⟨Z2660,(R Z7823 u46 46),Z2660,Z2660⟩,Z3787⟩,⟨⟨(R u65 Z218 65),(R Z5823 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1495 u95 95),Z6888,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2806,(R (R Z4182 u22 22) u86 86)⟩,⟨⟨Z517,Z6182,Z517,Z517⟩,⟨(R u68 Z1853 68),(R Z7073 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u60 (R u57 Z3002 57) 60),(R Z4787 u78 78)⟩,⟨⟨(R u65 Z849 65),Z6422,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2102 57),(R Z7379 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430,(R (R (R Z5098 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5396 u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),Z6746,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2698,Z3861⟩,⟨⟨(R u79 Z321 79),Z5970,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1566,Z6927,Z1566,Z1566⟩,(R Z2883 u64 64),(R Z4310 u127 127)⟩,⟨⟨(R u68 Z581 68),Z6250,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1937,Z7173,Z1937,Z1937⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4817 u78 78) u107 107)⟩,⟨⟨Z966,(R Z6500 u95 95),Z966,Z966⟩,⟨(R u106 Z2188 106),(R Z7470 u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3548,(R (R (R Z5137 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1331,Z6777,Z1331,Z1331⟩,(R u53 Z2729 53),Z3885⟩,⟨⟨(R u68 Z367 68),Z6044,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1689 65),Z6987,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2926 57),(R Z4641 u109 109)⟩,⟨⟨Z653,Z6304,Z653,Z653⟩,⟨Z1972,(R Z7253 u46 46),Z1972,Z1972⟩,(R u128 (R u96 Z3305 96) 128),(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R u68 Z1004 68),(R Z6556 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2391 106),(R Z7593 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3620,(R (R Z5179 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5560 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1394,Z6823,Z1394,Z1394⟩,(R u117 Z2749 117),(R Z4032 u78 78)⟩,⟨⟨(R u65 Z427 65),Z6102,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1789,Z7048,Z1789,Z1789⟩,(R u121 Z2945 121),(R (R (R (R Z4753 u22 22) u78 78) u86 86) u91 91)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z6344,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z2047,(R Z7316 u46 46),Z2047,Z2047⟩,Z3382,(R (R (R Z5066 u22 22) u86 86) u112 112)⟩,⟨⟨(R u117 Z1069 117),Z6634,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2580,(R Z7699 u95 95),Z2580,Z2580⟩,Z3725,(R (R Z5221 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z6727 u46 46),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2667,Z3823⟩,⟨⟨(R Z249 u22 22),(R Z5839 u112 112),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1499 u95 95),Z6901,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u53 Z2819 53),(R Z4224 u109 109)⟩,⟨⟨(R u4 Z551 4),Z6202,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1860 68),Z7080,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z3012 57),(R Z4793 u78 78)⟩,⟨⟨Z899,Z6442,Z899,Z899⟩,⟨(R u106 Z2171 106),Z7400,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3470,(R (R (R Z5107 u22 22) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5408,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1289,(R Z6755 u95 95),Z1289,Z1289⟩,(R Z2713 u124 124),Z3873⟩,⟨⟨(R u4 Z339 4),Z5986,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1644 96),(R Z6942 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u128 Z2896 128),Z4398⟩,⟨⟨(R u68 Z589 68),Z6266,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1950 u46 46),(R Z7184 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R Z3179 u46 46) u64 64),(R Z4822 u78 78)⟩,⟨⟨(R u4 Z973 4),Z6512,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2212 u47 47),(R Z7484 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3579,(R (R (R Z5161 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1338,Z6783,Z1338,Z1338⟩,(R u53 Z2736 53),(R (R (R Z3977 u22 22) u78 78) u86 86)⟩,⟨⟨(R u68 Z378 68),Z6058,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1734 u42 42),(R Z7003 u95 95),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z2932 121),(R Z4649 u112 112)⟩,⟨⟨Z658,Z6312,Z658,Z658⟩,⟨Z1976,(R Z7274 u46 46),Z1976,Z1976⟩,Z3337,(R (R Z4884 u78 78) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z6580 u95 95),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7623 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3642,(R (R (R Z5186 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5570 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1415 u32 32),Z6834,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2754 53),(R Z4044 u78 78)⟩,⟨⟨Z436,Z6118,Z436,Z436⟩,⟨Z1818,Z7056,Z1818,Z1818⟩,(R u57 Z2951 57),(R (R (R (R Z4760 u22 22) u78 78) u86 86) u109 109)⟩,⟨⟨Z758,Z6362,Z758,Z758⟩,⟨Z2056,(R Z7334 u95 95),Z2056,Z2056⟩,Z3388,(R (R Z5074 u22 22) u86 86)⟩,⟨⟨Z1135,(R Z6658 u46 46),Z1135,Z1135⟩,⟨Z2607,(R Z7723 u46 46),Z2607,Z2607⟩,Z3735,(R Z5234 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5339 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1228 96),Z6735,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u60 Z2671 60),Z3830⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5859 u127 127),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1510,(R Z6908 u95 95),Z1510,Z1510⟩,(R u117 Z2836 117),(R Z4250 u127 127)⟩,⟨⟨(R u4 Z560 4),(R Z6218 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1879 53),Z7118,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u60 Z3067 60),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z914,Z6470,Z914,Z914⟩,⟨(R u106 Z2178 106),Z7423,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3489,(R (R Z5111 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5425 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1305,Z6766,Z1305,Z1305⟩,(R Z2717 u124 124),Z3877⟩,⟨⟨(R u4 Z346 4),Z6002,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6962 u95 95),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u128 Z2903 128),Z4416⟩,⟨⟨Z599,Z6276,Z599,Z599⟩,⟨Z1961,Z7197,Z1961,Z1961⟩,(R u128 Z3198 128),(R Z4843 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6526,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u60 Z2259 60),(R Z7518 u46 46),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3585,(R (R (R Z5166 u22 22) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5524 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1346,(R Z6789 u46 46),Z1346,Z1346⟩,(R u117 Z2740 117),(R Z3987 u78 78)⟩,⟨⟨(R u1 Z389 1),Z6074,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u106 Z1746 106),Z7017,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2936 121),(R (R Z4671 u112 112) u127 127)⟩,⟨⟨Z666,Z6322,Z666,Z666⟩,⟨(R u111 (R u103 Z2011 103) 111),Z7295,(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,Z3353,(R Z4890 u78 78)⟩,⟨⟨Z1018,(R Z6594 u95 95),Z1018,Z1018⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7654 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651,Z5196⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5586 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1447,(R (R Z6852 u46 46) u95 95),Z1447,Z1447⟩,(R u53 Z2759 53),(R (R Z4134 u22 22) u86 86)⟩,⟨⟨(R Z464 u42 42),Z6142,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u4 Z1828 4),Z7062,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 (R u106 Z2978 106) 121),(R (R (R Z4764 u22 22) u78 78) u86 86)⟩,⟨⟨(R Z780 u15 15),Z6382,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u103 Z2062 103),(R Z7339 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3415,(R (R Z5084 u22 22) u86 86)⟩,⟨⟨Z1167,(R Z6676 u46 46),Z1167,Z1167⟩,⟨Z2613,(R Z7759 u46 46),Z2613,Z2613⟩,Z3756,(R (R Z5284 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5297 u112 112) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1180 u95 95),Z6716,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2648,(R (R Z7792 u46 46) u95 95),Z2648,Z2648⟩,Z3778⟩,⟨⟨(R u65 Z208 65),(R (R Z5792 u107 107) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1472,(R Z6874 u46 46),Z1472,Z1472⟩,(R u117 Z2784 117),(R (R Z4169 u22 22) u86 86)⟩,⟨⟨(R Z487 u78 78),Z6162,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1837 4),Z7070,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2999,(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6410,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,(R Z7358 u46 46),Z2083,Z2083⟩,Z3424,(R (R (R (R Z5094 u22 22) u86 86) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5362 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),Z6742,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u60 Z2684 60),Z3858⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z5958,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1539 96),Z6920,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2878,Z4297⟩,⟨⟨(R u68 Z574 68),Z6238,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7141 u46 46) u95 95),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4809 u78 78) u91 91)⟩,⟨⟨Z938,(R Z6480 u46 46),Z938,Z938⟩,⟨(R u106 Z2185 106),(R Z7449 u46 46),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3545,(R (R (R Z5131 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1322,Z6773,Z1322,Z1322⟩,(R u53 Z2726 53),Z3882⟩,⟨⟨(R u68 Z361 68),Z6022,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z6978 u46 46),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u57 Z2918 57),(R Z4628 u109 109)⟩,⟨⟨(R u79 Z637 79),Z6296,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1969,Z7243,Z1969,Z1969⟩,(R Z3233 u64 64),(R (R Z4874 u78 78) u107 107)⟩,⟨⟨(R u4 Z990 4),Z6550,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7574 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3595,(R (R (R Z5174 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5555 u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1363,(R Z6809 u95 95),Z1363,Z1363⟩,(R u117 Z2745 117),(R Z4027 u78 78)⟩,⟨⟨(R u65 Z421 65),(R Z6086 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,(R Z7032 u46 46),Z1765,Z1765⟩,(R u121 Z2942 121),(R Z4708 u127 127)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z6334 u46 46),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z2042,Z7302,Z2042,Z2042⟩,Z3373,(R (R Z5059 u22 22) u86 86)⟩,⟨⟨(R u117 Z1064 117),(R Z6614 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2560,(R Z7688 u95 95),Z2560,Z2560⟩,Z3691,(R Z5216 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5305,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6722 u95 95),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2662,(R Z7833 u46 46),Z2662,Z2662⟩,Z3789⟩,⟨⟨(R u65 Z219 65),(R Z5824 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1496 u95 95),(R Z6892 u95 95),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u53 Z2807 53),(R (R (R Z4186 u22 22) u86 86) u127 127)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z6188,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u68 Z1854 68),Z7076,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u60 (R u57 Z3003 57) 60),(R (R Z4790 u78 78) u107 107)⟩,⟨⟨Z864,Z6426,Z864,Z864⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7384 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3441,(R (R (R (R Z5101 u22 22) u86 86) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5398 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z6748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2699,Z3862⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z5974,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1568,(R Z6928 u46 46),Z1568,Z1568⟩,(R u128 Z2890 128),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z583 68),Z6254,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1945 u46 46),Z7175,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R Z967 u91 91),Z6502,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2198,Z7472,Z2198,Z2198⟩,Z3550,(R (R (R (R Z5157 u22 22) u86 86) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5482 u91 91) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1335,Z6780,Z1335,Z1335⟩,(R u53 Z2731 53),Z3886⟩,⟨⟨(R u68 Z371 68),Z6046,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u65 Z1700 65),(R Z6988 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2927 57),(R Z4643 u109 109)⟩,⟨⟨Z654,Z6306,Z654,Z654⟩,⟨Z1973,(R Z7259 u95 95),Z1973,Z1973⟩,(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128),(R (R Z4879 u78 78) u109 109)⟩,⟨⟨(R u68 Z1006 68),Z6562,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7599 u95 95),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3633,(R (R Z5181 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5562 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u60 Z1398 60),(R Z6825 u46 46),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u117 Z2750 117),(R Z4035 u78 78)⟩,⟨⟨(R u65 Z428 65),Z6106,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1790 u39 39),(R Z7049 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u60 (R u57 Z2947 57) 60),(R (R (R Z4754 u22 22) u78 78) u86 86)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z6350,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z2052 u39 39),Z7320,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3384,(R (R Z5069 u22 22) u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6638 u46 46),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2581,(R Z7700 u95 95),Z2581,Z2581⟩,Z3727,(R Z5228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5333 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1213 96),Z6732,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u60 Z2668 60),Z3826⟩,⟨⟨Z250,(R Z5843 u112 112),Z250,Z250⟩,⟨Z1500,Z6902,Z1500,Z1500⟩,(R u53 Z2821 53),Z4238⟩,⟨⟨(R u4 Z554 4),Z6206,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1862 68),(R Z7091 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z3014 57),(R Z4794 u78 78)⟩,⟨⟨Z905,Z6450,Z905,Z905⟩,⟨(R u106 Z2173 106),(R Z7407 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3471,(R (R (R Z5108 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5414 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1299,Z6759,Z1299,Z1299⟩,(R Z2714 u124 124),Z3874⟩,⟨⟨(R u4 Z340 4),Z5990,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6950 u95 95),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u128 Z2899 128),Z4400⟩,⟨⟨(R u68 Z590 68),Z6270,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1954,Z7189,Z1954,Z1954⟩,(R Z3180 u64 64),(R Z4824 u78 78)⟩,⟨⟨(R u4 Z976 4),Z6514,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2242,Z7499,Z2242,Z2242⟩,Z3581,(R (R (R Z5163 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5498 u91 91) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1339,(R Z6784 u95 95),Z1339,Z1339⟩,(R u117 Z2737 117),(R (R (R Z3978 u22 22) u78 78) u86 86)⟩,⟨⟨(R u68 Z379 68),Z6060,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1736 u42 42),(R Z7004 u95 95),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2933 121),(R Z4650 u112 112)⟩,⟨⟨Z660,(R Z6314 u95 95),Z660,Z660⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z7279 u46 46),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,Z3341,(R (R Z4887 u78 78) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R Z6584 u95 95),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7639 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3645,(R (R (R Z5189 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5571 u112 112) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1431 96),(R Z6835 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u53 Z2755 53),(R (R Z4122 u22 22) u86 86)⟩,⟨⟨Z440,Z6126,Z440,Z440⟩,⟨(R u4 Z1822 4),Z7057,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2953 57),(R (R (R (R Z4761 u22 22) u78 78) u86 86) u112 112)⟩,⟨⟨Z771,Z6370,Z771,Z771⟩,⟨(R u103 Z2057 103),Z7335,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3390,(R (R (R Z5079 u22 22) u86 86) u107 107)⟩,⟨⟨Z1137,(R Z6660 u46 46),Z1137,Z1137⟩,⟨Z2608,(R Z7728 u46 46),Z2608,Z2608⟩,Z3737,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5356 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1231 u86 86),Z6736,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R u60 Z2675 60),Z3837⟩,⟨⟨(R Z277 u86 86),(R Z5862 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1519,Z6910,Z1519,Z1519⟩,(R u117 (R u103 Z2844 103) 117),(R Z4251 u127 127)⟩,⟨⟨(R u4 Z561 4),Z6226,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1888 53),Z7122,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u60 Z3072 60),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨(R Z915 u86 86),Z6472,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2180 106),Z7428,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3491,(R (R Z5113 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5429 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1310,Z6767,Z1310,Z1310⟩,(R Z2718 u124 124),Z3878⟩,⟨⟨(R u4 Z347 4),Z6006,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1649 96),(R Z6967 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2904,(R Z4483 u109 109)⟩,⟨⟨Z606,(R Z6278 u46 46),Z606,Z606⟩,⟨Z1963,(R Z7198 u46 46),Z1963,Z1963⟩,(R u128 Z3200 128),(R Z4845 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z6534 u95 95),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u60 Z2261 60),(R Z7527 u46 46),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3586,(R (R (R Z5168 u22 22) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5525 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1347,Z6791,Z1347,Z1347⟩,(R u117 Z2741 117),(R Z4003 u78 78)⟩,⟨⟨(R u1 Z392 1),Z6078,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u106 Z1749 106),(R Z7018 u46 46),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z2938 121),Z4676⟩,⟨⟨Z669,Z6326,Z669,Z669⟩,⟨(R u111 (R u103 Z2012 103) 111),Z7296,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,Z3355,(R Z4894 u78 78)⟩,⟨⟨Z1023,(R Z6596 u95 95),Z1023,Z1023⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7655 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671,Z5204⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5673 u107 107) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1450,(R Z6854 u95 95),Z1450,Z1450⟩,(R u53 Z2761 53),(R (R Z4142 u22 22) u86 86)⟩,⟨⟨(R Z466 u42 42),Z6146,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u4 Z1831 4),Z7063,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2979 121),(R (R (R Z4766 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z6386 u46 46),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u103 Z2066 103),Z7341,(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z3417,(R (R Z5086 u22 22) u86 86)⟩,⟨⟨(R Z1176 u95 95),Z6682,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2623,(R Z7764 u46 46),Z2623,Z2623⟩,Z3758,(R (R Z5285 u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5299,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1181 u95 95),Z6718,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2649,(R Z7808 u46 46),Z2649,Z2649⟩,Z3780⟩,⟨⟨(R u65 Z212 65),(R (R Z5817 u109 109) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1473,(R Z6879 u46 46),Z1473,Z1473⟩,(R u117 Z2785 117),(R (R Z4174 u22 22) u86 86)⟩,⟨⟨(R Z514 u15 15),Z6170,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1838 4),Z7071,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z6414 u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),(R Z7365 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425,(R (R (R (R Z5095 u22 22) u86 86) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5383 u107 107) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1268 121),Z6743,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2689,Z3859⟩,⟨⟨(R Z304 u39 39),Z5962,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6921,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,(R Z2880 u64 64),Z4299⟩,⟨⟨(R u68 Z577 68),Z6242,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7159 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z942,Z6486,Z942,Z942⟩,⟨(R u106 Z2186 106),(R (R Z7457 u46 46) u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3546,(R (R Z5132 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5476 u91 91) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1326,Z6774,Z1326,Z1326⟩,(R u53 Z2727 53),Z3883⟩,⟨⟨(R u68 Z365 68),Z6036,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u1 Z1663 1),(R Z6983 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2920 57),(R Z4632 u109 109)⟩,⟨⟨(R u79 Z639 79),Z6298,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1970,(R Z7244 u46 46),Z1970,Z1970⟩,(R (R Z3234 u47 47) u64 64),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨(R u68 Z999 68),Z6552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7578,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3596,(R (R (R Z5176 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5558 u107 107) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1364,Z6818,Z1364,Z1364⟩,(R u117 Z2747 117),(R Z4028 u78 78)⟩,⟨⟨(R u65 Z422 65),(R Z6088 u46 46),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1787 u39 39),Z7038,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2943 121),(R (R (R Z4751 u22 22) u78 78) u86 86)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z6336 u46 46),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z2044,(R Z7303 u46 46),Z2044,Z2044⟩,Z3375,(R (R (R Z5064 u22 22) u86 86) u107 107)⟩,⟨⟨(R u117 Z1065 117),Z6622,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2572,Z7691,Z2572,Z2572⟩,Z3696,(R Z5218 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5306 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1206 u22 22) u32 32),Z6725,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2665,(R Z7838 u46 46),Z2665,Z2665⟩,Z3793⟩,⟨⟨Z225,(R (R Z5834 u109 109) u127 127),Z225,Z225⟩,⟨(R Z1497 u95 95),Z6894,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u53 Z2808 53),(R Z4196 u91 91)⟩,⟨⟨Z546,Z6190,Z546,Z546⟩,⟨(R u68 Z1857 68),Z7077,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3010 57),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R Z885 u22 22),Z6430,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7388 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3443,(R (R Z5103 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5403,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),Z6749,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2704,Z3866⟩,⟨⟨Z334,Z5978,Z334,Z334⟩,⟨Z1571,Z6934,Z1571,Z1571⟩,(R u128 Z2893 128),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u68 Z586 68),Z6256,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1948 u46 46),Z7176,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨(R Z969 u91 91),Z6506,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2204,(R Z7475 u46 46),Z2204,Z2204⟩,Z3566,(R (R (R (R Z5158 u22 22) u86 86) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5484 u91 91) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1336,Z6781,Z1336,Z1336⟩,(R u53 Z2732 53),Z3950⟩,⟨⟨(R u68 Z372 68),Z6050,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1706,(R Z6992 u95 95),Z1706,Z1706⟩,(R u57 Z2928 57),(R (R Z4645 u109 109) u127 127)⟩,⟨⟨Z655,Z6308,Z655,Z655⟩,⟨Z1974,(R Z7260 u95 95),Z1974,Z1974⟩,Z3317,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨(R u68 Z1008 68),(R Z6570 u95 95),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2472,(R Z7600 u95 95),Z2472,Z2472⟩,Z3637,(R (R (R Z5182 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5565 u109 109) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u60 Z1403 60),Z6829,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u117 Z2751 117),(R Z4041 u78 78)⟩,⟨⟨(R u65 Z430 65),Z6110,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u103 Z1803 103),Z7053,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u60 (R u57 Z2948 57) 60),(R (R (R Z4756 u22 22) u78 78) u86 86)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z6354,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z2053 u39 39),(R Z7323 u95 95),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3385,(R (R Z5071 u22 22) u86 86)⟩,⟨⟨Z1129,Z6646,Z1129,Z1129⟩,⟨Z2582,(R (R Z7701 u46 46) u95 95),Z2582,Z2582⟩,Z3729,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5336,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1217 96),Z6733,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2669,Z3828⟩,⟨⟨(R Z251 u22 22),(R (R Z5852 u112 112) u127 127),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1506,Z6904,Z1506,Z1506⟩,(R u117 Z2833 117),Z4248⟩,⟨⟨(R u4 Z555 4),Z6210,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1863 68),(R Z7098 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z3015 57),(R Z4795 u78 78)⟩,⟨⟨(R Z911 u86 86),Z6452,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u106 Z2175 106),(R Z7414 u95 95),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3472,(R (R Z5109 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5422 u91 91) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1300,(R Z6760 u46 46),Z1300,Z1300⟩,Z2715,Z3875⟩,⟨⟨(R u4 Z341 4),Z5992,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1646 96),Z6952,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u128 Z2900 128),Z4405⟩,⟨⟨(R u68 Z592 68),Z6272,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1957,Z7191,Z1957,Z1957⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4841 u78 78) u109 109)⟩,⟨⟨(R u4 Z978 4),Z6516,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2247,(R Z7508 u46 46),Z2247,Z2247⟩,Z3582,(R (R (R (R Z5164 u22 22) u86 86) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5502 u91 91) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1340,Z6787,Z1340,Z1340⟩,(R u117 Z2738 117),(R (R (R Z3979 u22 22) u78 78) u86 86)⟩,⟨⟨Z384,(R Z6066 u95 95),Z384,Z384⟩,⟨(R Z1738 u42 42),(R (R Z7005 u46 46) u95 95),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u121 Z2934 121),(R Z4655 u112 112)⟩,⟨⟨Z663,(R Z6316 u95 95),Z663,Z663⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z7283 u46 46),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,Z3351,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R u68 Z1015 68),(R (R Z6586 u46 46) u95 95),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7643 u95 95),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3647,(R (R (R Z5192 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5576 u127 127),Z175,Z175⟩,⟨(R u96 Z1432 96),(R Z6844 u46 46),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u53 Z2756 53),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨Z461,Z6130,Z461,Z461⟩,⟨(R u4 Z1825 4),Z7058,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2955 57),(R (R (R Z4762 u22 22) u78 78) u86 86)⟩,⟨⟨Z773,Z6374,Z773,Z773⟩,⟨(R u103 Z2059 103),Z7337,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3412,(R (R (R Z5080 u22 22) u86 86) u109 109)⟩,⟨⟨Z1146,Z6666,Z1146,Z1146⟩,⟨Z2610,(R (R Z7737 u46 46) u95 95),Z2610,Z2610⟩,Z3739,(R (R Z5278 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z6737,Z1235,Z1235⟩,(R u60 Z2677 60),Z3840⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5865 u127 127),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1527 96),(R Z6913 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2845 117),(R Z4252 u127 127)⟩,⟨⟨(R u4 Z563 4),Z6228,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7123,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R (R u60 Z3073 60) u64 64),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨(R Z916 u86 86),Z6474,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u106 Z2182 106),(R Z7430 u46 46),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3493,(R (R (R Z5114 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5446 u91 91) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1311,Z6768,Z1311,Z1311⟩,(R u53 Z2721 53),Z3879⟩,⟨⟨(R u4 Z351 4),Z6010,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6972,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u128 Z2905 128),Z4490⟩,⟨⟨Z609,(R Z6280 u46 46),Z609,Z609⟩,⟨Z1965,Z7200,Z1965,Z1965⟩,Z3204,(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨(R u4 Z986 4),Z6538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2264 u42 42),(R Z7557 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3589,(R (R (R Z5170 u22 22) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5531 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1349,Z6795,Z1349,Z1349⟩,(R u117 Z2742 117),(R (R Z4016 u78 78) u107 107)⟩,⟨⟨(R u1 Z398 1),Z6080,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1750,(R Z7023 u46 46),Z1750,Z1750⟩,(R u121 Z2939 121),Z4678⟩,⟨⟨(R u79 Z733 79),Z6328,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u111 (R u103 Z2021 103) 111),Z7297,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,Z3357,(R (R Z4900 u78 78) u127 127)⟩,⟨⟨(R u53 Z1036 53),Z6602,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7656 u46 46) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675,(R (R Z5213 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5681 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1469,(R Z6859 u46 46),Z1469,Z1469⟩,(R u117 Z2780 117),(R (R Z4144 u22 22) u86 86)⟩,⟨⟨(R u106 Z470 106),Z6150,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u4 Z1833 4),(R Z7064 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 (R u106 Z2980 106) 121),(R (R (R (R Z4767 u22 22) u78 78) u86 86) u127 127)⟩,⟨⟨(R Z784 u32 32),Z6394,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2068,Z7343,Z2068,Z2068⟩,Z3418,(R (R (R Z5087 u22 22) u86 86) u127 127)⟩,⟨⟨(R Z1177 u95 95),(R Z6694 u46 46),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2634,(R (R Z7778 u46 46) u95 95),Z2634,Z2634⟩,Z3759,(R Z5288 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5302 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z6719,Z1182,Z1182⟩,⟨Z2659,(R Z7819 u46 46),Z2659,Z2659⟩,Z3784⟩,⟨⟨(R u65 Z213 65),(R (R Z5819 u109 109) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1479,Z6886,Z1479,Z1479⟩,(R u117 Z2787 117),(R (R Z4175 u22 22) u86 86)⟩,⟨⟨(R Z515 u15 15),Z6174,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u68 Z1848 68),Z7072,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u60 (R u57 Z3001 57) 60),(R Z4785 u78 78)⟩,⟨⟨(R u65 Z843 65),Z6418,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2100 57),(R (R Z7366 u46 46) u95 95),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427,(R (R (R Z5096 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5393 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),(R Z6744 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2693,Z3860⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z5966,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1564,(R Z6923 u95 95),Z1564,Z1564⟩,(R Z2881 u64 64),Z4300⟩,⟨⟨(R u68 Z580 68),Z6246,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1924,(R Z7163 u46 46),Z1924,Z1924⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R Z964 u91 91),Z6494,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z2187 106),(R Z7464 u46 46),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3547,(R (R Z5136 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1328,(R Z6775 u46 46),Z1328,Z1328⟩,(R u53 Z2728 53),Z3884⟩,⟨⟨(R u68 Z366 68),Z6042,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u1 Z1668 1),Z6985,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2921 57),(R Z4636 u109 109)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6302,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1971,(R Z7248 u95 95),Z1971,Z1971⟩,(R (R Z3235 u47 47) u64 64),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R u68 Z1002 68),(R Z6554 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2320 u46 46),(R Z7588 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3613,(R (R (R (R Z5177 u22 22) u86 86) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5559 u109 109) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1367,(R Z6820 u95 95),Z1367,Z1367⟩,(R u117 Z2748 117),(R Z4031 u78 78)⟩,⟨⟨(R u65 Z424 65),Z6094,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1788 u39 39),Z7042,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2944 121),(R (R (R Z4752 u22 22) u78 78) u86 86)⟩,⟨⟨(R u79 Z742 79),Z6342,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2046,Z7305,Z2046,Z2046⟩,Z3376,(R (R (R Z5065 u22 22) u86 86) u109 109)⟩,⟨⟨(R u117 Z1067 117),Z6630,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2576,(R Z7693 u46 46),Z2576,Z2576⟩,Z3719,(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5312 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1207 u32 32),Z6726,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2666,(R Z7844 u46 46),Z2666,Z2666⟩,Z3806⟩,⟨⟨Z228,(R Z5838 u112 112),Z228,Z228⟩,⟨Z1498,(R Z6897 u46 46),Z1498,Z1498⟩,(R u53 Z2817 53),Z4200⟩,⟨⟨(R u4 Z548 4),Z6194,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1859 68),(R Z7078 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3011 57),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨Z888,(R Z6434 u46 46),Z888,Z888⟩,⟨(R u106 Z2166 106),Z7399,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3469,(R (R (R Z5106 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5404,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1288,Z6751,Z1288,Z1288⟩,Z2705,Z3868⟩,⟨⟨(R u4 Z335 4),Z5982,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1643 96),Z6940,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u128 Z2894 128),(R Z4388 u107 107)⟩,⟨⟨(R u68 Z587 68),Z6262,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1949 u46 46),(R Z7179 u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3158,(R Z4820 u78 78)⟩,⟨⟨Z970,Z6510,Z970,Z970⟩,⟨(R Z2210 u47 47),(R Z7479 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3575,(R (R (R Z5159 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5492 u91 91) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1337,Z6782,Z1337,Z1337⟩,(R u53 Z2735 53),Z3954⟩,⟨⟨(R u68 Z373 68),Z6054,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1712,(R Z6997 u46 46),Z1712,Z1712⟩,(R u57 Z2929 57),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨Z657,Z6310,Z657,Z657⟩,⟨Z1975,(R (R Z7261 u46 46) u95 95),Z1975,Z1975⟩,Z3331,(R (R Z4883 u78 78) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z6574 u95 95),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7601 u46 46) u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3641,(R (R Z5183 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5568 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u60 Z1404 60),(R Z6830 u95 95),(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R u117 Z2752 117),(R Z4043 u78 78)⟩,⟨⟨(R u65 Z431 65),Z6114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1815 u107 107),Z7055,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u60 (R u57 Z2950 57) 60),(R (R (R (R Z4759 u22 22) u78 78) u86 86) u107 107)⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z6358,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z2055 u39 39),Z7332,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3386,(R (R (R Z5072 u22 22) u86 86) u127 127)⟩,⟨⟨Z1134,Z6654,Z1134,Z1134⟩,⟨Z2602,(R Z7719 u46 46),Z2602,Z2602⟩,Z3733,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5338,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1226 96),Z6734,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2670,Z3829⟩,⟨⟨(R Z254 u22 22),(R Z5856 u127 127),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1507,Z6906,Z1507,Z1507⟩,(R u117 (R u103 Z2835 103) 117),(R Z4249 u127 127)⟩,⟨⟨(R u4 Z557 4),Z6214,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1864 68),(R Z7114 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R Z4797 u78 78)⟩,⟨⟨(R Z913 u86 86),Z6462,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z2177 106),(R Z7419 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3475,(R (R Z5110 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5424 u91 91) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1302,Z6764,Z1302,Z1302⟩,(R Z2716 u124 124),Z3876⟩,⟨⟨(R u4 Z345 4),Z5998,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6961,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u128 Z2902 128),Z4407⟩,⟨⟨Z595,Z6274,Z595,Z595⟩,⟨Z1959,(R Z7193 u95 95),Z1959,Z1959⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z6518 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u60 Z2248 60),Z7516,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3583,(R (R (R (R Z5165 u22 22) u86 86) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5508 u91 91) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1344,Z6788,Z1344,Z1344⟩,(R u117 Z2739 117),(R (R (R Z3980 u22 22) u78 78) u86 86)⟩,⟨⟨Z387,Z6070,Z387,Z387⟩,⟨(R u106 Z1743 106),(R Z7012 u46 46),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z2935 121),(R Z4656 u112 112)⟩,⟨⟨Z664,Z6318,Z664,Z664⟩,⟨(R u103 Z2010 103),Z7294,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3352,(R Z4889 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6588 u46 46) u95 95),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7648 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3649,(R Z5193 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5583 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6851 u95 95),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u53 Z2758 53),(R (R (R Z4130 u22 22) u86 86) u91 91)⟩,⟨⟨(R Z462 u42 42),Z6138,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u4 Z1827 4),(R Z7059 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2977 121),(R (R (R Z4763 u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6378,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u103 Z2060 103),Z7338,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3413,(R (R (R Z5081 u22 22) u86 86) u112 112)⟩,⟨⟨Z1161,(R Z6674 u46 46),Z1161,Z1161⟩,⟨Z2611,(R Z7755 u46 46),Z2611,Z2611⟩,Z3741,(R Z5281 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5358,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),Z6738,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u60 Z2681 60),Z3841⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z5868 u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1530 96),Z6917,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u117 (R u103 Z2848 103) 117),Z4268⟩,⟨⟨(R u4 Z564 4),Z6234,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1903 117),(R Z7124 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u60 Z3074 60) u64 64),(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨Z917,Z6476,Z917,Z917⟩,⟨(R u106 Z2183 106),Z7439,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3498,(R (R (R Z5129 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5450 u91 91),Z88,Z88⟩,⟨Z1312,Z6769,Z1312,Z1312⟩,(R u53 Z2724 53),Z3880⟩,⟨⟨(R u4 Z352 4),(R Z6014 u46 46),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6973 u95 95),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2908,(R Z4598 u107 107)⟩,⟨⟨(R Z620 u15 15),Z6286,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1966,Z7217,Z1966,Z1966⟩,Z3209,(R (R Z4870 u78 78) u107 107)⟩,⟨⟨(R u4 Z987 4),Z6546,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7562 u46 46),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3591,(R (R (R (R Z5171 u22 22) u86 86) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5551 u107 107) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1353,Z6798,Z1353,Z1353⟩,(R u117 Z2743 117),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u65 Z415 65),Z6082,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u106 Z1755 106),(R Z7027 u46 46),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u121 Z2940 121),Z4686⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z6330,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u103 Z2026 103),(R Z7298 u95 95),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3359,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z6606,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689,(R (R Z5214 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5693,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1470,(R Z6865 u46 46),Z1470,Z1470⟩,(R u117 Z2781 117),(R (R (R Z4162 u22 22) u86 86) u112 112)⟩,⟨⟨(R u106 Z476 106),(R Z6154 u46 46),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u4 Z1834 4),Z7066,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2981 121),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6402,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2072,(R Z7344 u95 95),Z2072,Z2072⟩,Z3420,(R (R (R Z5088 u22 22) u86 86) u91 91)⟩,⟨⟨Z1178,Z6714,Z1178,Z1178⟩,⟨Z2635,(R (R Z7783 u46 46) u95 95),Z2635,Z2635⟩,Z3762,(R Z5290 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18639 ok18639)
