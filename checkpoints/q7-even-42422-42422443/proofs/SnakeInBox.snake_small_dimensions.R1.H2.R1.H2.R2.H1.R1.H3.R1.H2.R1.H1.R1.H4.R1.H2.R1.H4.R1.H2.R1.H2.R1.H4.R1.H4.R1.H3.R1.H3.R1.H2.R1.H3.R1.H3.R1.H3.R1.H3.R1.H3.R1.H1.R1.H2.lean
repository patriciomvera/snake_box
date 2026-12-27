import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8560081975002093977638) (lf 90117)) (node (lf 7046766629) (lf 810743596881182766) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 137998776107030) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363505) (lf 1044913185855340558) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1384581) (lf 1144009971790233646) (lf 972885277557686332) (lf 1384581)) (node (lf 62125695672361) (lf 9150548929844295155764) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401673) (lf 140754334040102) (lf 5973401673) (lf 5973401673)) (node (lf 1693419987324829752) (lf 999903580813508628) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10403094675) (lf 139646903238734) (lf 140752388325468) (lf 10403094675)) (node (lf 34638710399027) (lf 131948912312398) (lf 34638710399027) (lf 34638710399027)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 999906879482658838) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 1144046255808168048) (lf 120956615032972) (lf 120956615032972)) (node (lf 98531217821732469624815622) (lf 1022405085738827788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 1153025967607234572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440975) (lf 972865486348288032) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1138823) (lf 95666437472263) (lf 855780690384846896) (lf 1138823)) (node (lf 12550791339) (lf 95663954706478) (lf 12550791339) (lf 12550791339)) (node (lf 712787) (lf 1022431474957811738) (lf 712787) (lf 712787)) (node (lf 974947) (lf 8117504219226196017166) (lf 974947) (lf 974947))) (node (node (lf 11476770955) (lf 1035926877187244039) (lf 127558247841852) (lf 11476770955)) (node (lf 3959840787) (lf 9150620987438333214772) (lf 3959840787) (lf 3959840787)) (node (lf 136354006106264) (lf 124808529051704) (lf 136354006106264) (lf 136354006106264)) (node (lf 2056379) (lf 693636810013884438) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 1035947767908483079) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1035945568885276758) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 140752387751958) (lf 3227941) (lf 3227941))) (node (node (lf 6509830169) (lf 98962489376812) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 124809469067276) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 5903633721598635327502) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 8117450185926272122912) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155205) (lf 6442811397) (lf 999920075367219248) (lf 1155205)) (node (lf 26941189316623) (lf 1080959575597514798) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531274456747098180) (lf 1022424878290599968) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 2056403) (lf 693635710502256660) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723237347941498886) (lf 102261024309253) (lf 999920076306743358) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 9150548933142830039098) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 118753900298300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140203773386943) (lf 999889287296352278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972959257) (lf 136347495694341) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 8855464095949909688410) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243941) (lf 999877191997177868) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 936833390257602586) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 6443089964) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 925805) (lf 7969687072256372719630) (lf 925805) (lf 925805)) (node (lf 3514795) (lf 8560280130087163756576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 837765197128482862) (lf 122059749982264) (lf 335879)) (node (lf 105015105904807) (lf 837768493180338228) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804250415303) (lf 1022424878559035428) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 8117306064141126238228) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 999920076843614278) (lf 9731956877)) (node (lf 16577454247) (lf 9371972912422530613306) (lf 16577454247) (lf 16577454247)) (node (lf 53332555735073) (lf 972881979761164350) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178761) (lf 855766396733718550) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 1144050653250650208) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 6493992581253686394892) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 999920073890824218) (lf 3506491) (lf 3506491))) (node (node (lf 10847144907794660253702) (lf 126450683084844) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15906611409) (lf 81370504724500) (lf 15906611409) (lf 15906611409)) (node (lf 8523735119) (lf 1153012773601722382) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 855774093315112996) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 122056931246118) (lf 548871)) (node (lf 11342766245) (lf 9150395804158429397038) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 124809469149206) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419347121) (lf 8117423154432903200782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1646737) (lf 98965106835508) (lf 122059078811708) (lf 1646737)) (node (lf 11216124826914660876304) (lf 9150566944242804670516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120967257) (lf 1022424879364341808) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 999907978860085268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 117656804655190) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051498) (lf 1117018059967332430) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 130307766132933) (lf 1044959921408114758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211543) (lf 999907978994302998) (lf 3211543) (lf 3211543))) (node (node (lf 4228128795) (lf 810743593928343596) (lf 4228128795) (lf 4228128795)) (node (lf 1035937878814244998) (lf 1022413881831981068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052578913616040) (lf 1153040261258608652) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244369) (lf 936836688792485920) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 136348502523909) (lf 972874282441343024) (lf 1204363)) (node (lf 837765199679471754) (lf 1116988373153202222) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 138003608715290) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 999917874062229518) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 1080962874132037639) (lf 7674737351848366751806) (lf 11476885643)) (node (lf 12148170899) (lf 9372062981116543303732) (lf 12148170899) (lf 12148170899)) (node (lf 1558296054712582170) (lf 16846143544) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 25502122044) (lf 999883789738131478) (lf 25502122044) (lf 25502122044))) (node (node (lf 14429659287) (lf 1117012563281772634) (lf 14429659287) (lf 14429659287)) (node (lf 1423171021246464044) (lf 9150611998930776129622) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108203214782563297027211302) (lf 138003609256028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 7969714100451206758426) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 1116991671687872556) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 140754333827084) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7305586271203111387150) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 999907979665391648) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 125353386082348) (lf 104457765879864) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 8855464071760653877294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531274456746983444) (lf 1130522264463933472) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 1728691) (lf 720657307998093332) (lf 1728691) (lf 1728691))) (node (node (lf 95667109314694) (lf 1026922978682372154) (lf 1153049060707205182) (lf 95667109314694)) (node (lf 99517816152213) (lf 8486484160886587736122) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 138003473989692) (lf 6510321755) (lf 6510321755)) (node (lf 9408965512754617893054) (lf 999890386807996438) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877015) (lf 139646433230855) (lf 14563877015) (lf 14563877015)) (node (lf 12819243169) (lf 9150621008329054142554) (lf 12819243169) (lf 12819243169)) (node (lf 66528037642343) (lf 666609714691473420) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 140747823611930) (lf 3375413) (lf 3375413))) (node (node (lf 125906229436579) (lf 139646433083436) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794251) (lf 1022438071222370318) (lf 1794251) (lf 1794251)) (node (lf 892973) (lf 720654009731645454) (lf 892973) (lf 892973)) (node (lf 3457381) (lf 1153049058693939232) (lf 3457381) (lf 3457381)))) (node (node (node (lf 335889) (lf 981880385204600878) (lf 140751984590904) (lf 335889)) (node (lf 131403384938639) (lf 9150422829054728552500) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631447) (lf 1022438072698765348) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 1153018271562596372) (lf 2040055) (lf 2040055))) (node (node (lf 10805715085) (lf 8926265422) (lf 999917878491414608) (lf 10805715085)) (node (lf 135252682358950) (lf 9150666026733141884986) (lf 135252682358950) (lf 135252682358950)) (node (lf 1585320401323032608) (lf 138003609010238) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293449) (lf 972859988790181910) (lf 3293449) (lf 3293449))) (node (node (lf 10805797005) (lf 1080990363466727526) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 999890386136907788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 1153049058291286042) (lf 3350935) (lf 3350935))) (node (node (lf 11745419427) (lf 1035953265466703916) (lf 11745419427) (lf 11745419427)) (node (lf 14832672909) (lf 1022431474555158548) (lf 14832672909) (lf 14832672909)) (node (lf 17114734831) (lf 8117360104038119899150) (lf 17114734831) (lf 17114734831)) (node (lf 3457393) (lf 8117423166527531106340) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 999907980068044838) (lf 286739)) (node (lf 15637749925) (lf 8043618181331607306286) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192777) (lf 140754333909014) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7379454317793767374980) (lf 98962489376773) (lf 122059749982268) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 1080962874132398132) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 138003608895536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445854497302812360920) (lf 8560262109091584475156) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7748434236364146507923) (lf 1117010364392734806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 1144040757645852750) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108474179749) (lf 1022438075651555408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359007) (lf 1153035863883120662) (lf 3359007) (lf 3359007))) (node (node (lf 1812127759) (lf 1026916379263352876) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 1022421578413490188) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1153049057351761932) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 140748226265120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 98959536521223) (lf 999903582692556848) (lf 1597587)) (node (lf 26941055082509) (lf 8855401021365870575662) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 140754333941786) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 1153042460416114702) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 1116991672695062580) (lf 7969930293024530235454) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 1035930175722340410) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 104460248924220) (lf 122610379350219) (lf 122610379350219)) (node (lf 210015244697710) (lf 7010483406417541988374) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1677910037) (lf 1144034160575987719) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 127558584352872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 999890387076431898) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 981886979388424236) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1022405085873045518) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 999881590177972238) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 999913477223612448) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 126452897726508) (lf 14898659384) (lf 581639)) (node (lf 97318524510375) (lf 9150620984139798331438) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419557713788950) (lf 138003608764448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 7674566191972782178324) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 1080966172666970117) (lf 140752388128836) (lf 3288473615)) (node (lf 134152566751380) (lf 1026922976333529146) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202699612375) (lf 127550328954940) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249018097) (lf 7010555464011580047382) (lf 17249018097) (lf 17249018097))) (node (node (lf 972865490711134356) (lf 1035953267681312868) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12752126112) (lf 9372063002007264231514) (lf 12752126112) (lf 12752126112)) (node (lf 62129454227529) (lf 1153003977374351372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211577) (lf 8560145018799807512602) (lf 3211577) (lf 3211577))) (node (node (lf 8412526037914533249156) (lf 1117010363385823276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027415749) (lf 140754333843470) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 999895885305741348) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760605869320014184452) (lf 1026916379263352839) (lf 140753058463800) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 1026919677798498356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571270) (lf 140752723410980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 990873288056438804) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 126450682937349) (lf 8560280156475442823248) (lf 14027071633)) (node (lf 1107989973884518550) (lf 117654187327566) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 843875) (lf 1022431477776384068) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 140747555176470) (lf 3244301) (lf 3244301))) (node (node (lf 14832328845) (lf 1144040758115811430) (lf 14832328845) (lf 14832328845)) (node (lf 13490495683) (lf 9372026979807314968678) (lf 13490495683) (lf 13490495683)) (node (lf 136905372803301) (lf 999895883695128588) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 999889287967440928) (lf 3293509) (lf 3293509))) (node (node (lf 8486285992611741450374) (lf 1080990361923141676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990906280788394124) (lf 1044959918052671508) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 17114718383) (lf 990869989521555470) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 1153030367264423972) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 999917875672842278) (lf 1138821)) (node (lf 3154485291) (lf 8855274920576303972398) (lf 3154485291) (lf 3154485291)) (node (lf 16174948553) (lf 124804904976410) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 8117459183229922230286) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5033271307) (lf 1026919680013271092) (lf 1044953867785797692) (lf 5033271307)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 119311374549144) (lf 15234203704) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153058410315186392) (lf 140752387735572) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182836929063844724740) (lf 119853210615815) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 981902372954128470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8707908163813707907236) (lf 140752723771472) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 999920073622388758) (lf 3244321) (lf 3244321))) (node (node (lf 1288063580436119574) (lf 837768490630152236) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 999880490666328078) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 999903581618815008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 8926117932) (lf 1153030368069730352) (lf 106501)) (node (lf 90673421238059478307651620) (lf 8855419035764380090414) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6241853509) (lf 124805307629600) (lf 6241853509) (lf 6241853509)) (node (lf 2023651) (lf 675621311992741908) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 963872583899070522) (lf 8117540274411494113342) (lf 1187981)) (node (lf 31339638579221) (lf 963872581281824826) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610245001371) (lf 108858295500860) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884563640382) (lf 8117288050842128351254) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214797333) (lf 125353386082400) (lf 2214797333) (lf 2214797333)) (node (lf 17114325179) (lf 1080983764853325914) (lf 17114325179) (lf 17114325179)) (node (lf 8781695141208057757862) (lf 140753059471464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408175) (lf 1153018271965249562) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 1080966172666970156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 124804099670030) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 6493947546356924235790) (lf 1663147) (lf 1663147)) (node (lf 3408225) (lf 999917875270189088) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 136348368306220) (lf 140750239547448) (lf 1630343)) (node (lf 97318524477583) (lf 9372062977818008420398) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 1022413883442593828) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1153009475469443092) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1116994971229945914) (lf 1153035867104346182) (lf 5435957261)) (node (lf 12819259559) (lf 1144016568389992506) (lf 12819259559) (lf 12819259559)) (node (lf 17047478490) (lf 17181728828) (lf 17047478490) (lf 17047478490)) (node (lf 3227907) (lf 82467399073814) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 1080989263955099748) (lf 6107389979) (lf 6107389979)) (node (lf 17181311136) (lf 1117019159478976608) (lf 17181311136) (lf 17181311136)) (node (lf 66528037642281) (lf 7674566187574735667212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326265) (lf 1153035864151556122) (lf 3326265) (lf 3326265))) (node (node (lf 56628003266595) (lf 1080983764853276716) (lf 56628003266595) (lf 56628003266595)) (node (lf 14832722061) (lf 1130491477332590612) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 8560027918612425900046) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 855774093315080228) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384583) (lf 1080959577006932014) (lf 990896377800671292) (lf 1384583)) (node (lf 1450033) (lf 1144013269854961716) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 1022425978204897318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 972858889278554132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 131950455947342) (lf 999920078051573848) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 1026940568519524430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892579) (lf 138003609059396) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 999903580947726358) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 1117024658043895920) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 122055186415628) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227975) (lf 1153012774809681952) (lf 3227975) (lf 3227975))) (node (node (lf 3825541159) (lf 1144046255204073516) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472298741900) (lf 1022405086409916438) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13577312605488510992432) (lf 936826793187835918) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408249) (lf 140752387866660) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 1153018272770555942) (lf 90119)) (node (lf 3825606697) (lf 8412526041208705155118) (lf 3825606697) (lf 3825606697)) (node (lf 61028197523471) (lf 1022424877619511318) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 140747018305550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646725) (lf 1144009971924451374) (lf 990899676335603772) (lf 1646725)) (node (lf 62125695672337) (lf 9371909858729212428340) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901719) (lf 124806381371440) (lf 8120901719) (lf 8120901719)) (node (lf 141303956300009) (lf 1153025968144105492) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 139646433083399) (lf 140753059430504) (lf 12013707411)) (node (lf 34638710399003) (lf 136347495694414) (lf 34638710399003) (lf 34638710399003)) (node (lf 13134568226422340206660) (lf 1022438074980466758) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293461) (lf 1153029266813255702) (lf 3293461) (lf 3293461))) (node (node (lf 120957017686156) (lf 1144050653720461432) (lf 120957017686156) (lf 120957017686156)) (node (lf 127008023060679) (lf 1130491476795719692) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 1153029266142167052) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 122056528560160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204359) (lf 9060483077) (lf 1044931877552980016) (lf 1204359)) (node (lf 11745452171) (lf 1026916379263615022) (lf 11745452171) (lf 11745452171)) (node (lf 745555) (lf 1022435873004388378) (lf 745555) (lf 745555)) (node (lf 974931) (lf 999913476015652878) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 1035926879402246196) (lf 17181687868) (lf 10403045515)) (node (lf 1482931) (lf 9371981916323250487348) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 124809065988152) (lf 1794139) (lf 1794139)) (node (lf 7315628093) (lf 7010456384819777716246) (lf 7315628093) (lf 7315628093))) (node (node (lf 5838675991) (lf 1035947770123173978) (lf 5838675991) (lf 5838675991)) (node (lf 4094124085) (lf 1080981565830070358) (lf 4094124085) (lf 4094124085)) (node (lf 65427854647335) (lf 140752723837016) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260709) (lf 1153049058022850582) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 1026919677798285356) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 138003608600588) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 6493929531958414721038) (lf 2056429) (lf 2056429)) (node (lf 3227993) (lf 999906880153747488) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1220741) (lf 9060483116) (lf 1153042462697816112) (lf 1220741)) (node (lf 34637904994319) (lf 1116988373153349678) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531274456747098132) (lf 1022425977802244128) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 2056371) (lf 999883789603913748) (lf 2056371) (lf 2056371))) (node (node (lf 783705509597364358) (lf 102261024309255) (lf 8560280146579838173246) (lf 783705509597364358)) (node (lf 33538661720085) (lf 9371909862027747311674) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 124809065988156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 1153011674626949142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5973155865) (lf 136348368306272) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 9150612001129799385178) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 1152999579327774732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 972862187813437466) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 125351037091884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 1022425976594284558) (lf 5302214667) (lf 5302214667)) (node (lf 7584194605) (lf 999883789201260558) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 1153042461624074272) (lf 3375461) (lf 3375461)))) (node (node (node (lf 139269) (lf 837765197262700590) (lf 140751447654456) (lf 139269)) (node (lf 96218744414351) (lf 8412553066105004310580) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 1022425978070679588) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 1153011674492731412) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715087) (lf 117656804573262) (lf 1153042464174211142) (lf 10805715087)) (node (lf 16577454231) (lf 8855473085556978401338) (lf 16577454231) (lf 16577454231)) (node (lf 53332287299617) (lf 1022435875420307518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 882787994900594710) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1144039658134208519) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 7010501415318493364236) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 1153042461221421082) (lf 3522875) (lf 3522875))) (node (node (lf 11745435815) (lf 131948912312364) (lf 11745435815) (lf 11745435815)) (node (lf 14832771213) (lf 124804502355988) (lf 14832771213) (lf 14832771213)) (node (lf 8523735087) (lf 792711603501269006) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 990882084149493796) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 140748628918310) (lf 155659)) (node (lf 11879653543) (lf 9371756733043346669614) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 138003608682518) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 999903580410855438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1384601) (lf 963869285229969460) (lf 140750776483900) (lf 1384601)) (node (lf 11879702697) (lf 9371927873127721943092) (lf 11879702697) (lf 11879702697)) (node (lf 6510288921) (lf 1022431476434206768) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283609) (lf 999913476418306068) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051482) (lf 1144039658134208590) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 130307766132901) (lf 140752723689542) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227927) (lf 1153030366324899862) (lf 3227927) (lf 3227927))) (node (node (lf 2214780943) (lf 837765192095219756) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 124803965452300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 999920072951300108) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 972865486348320800) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335435) (lf 95666437472300) (lf 122057602334768) (lf 1335435)) (node (lf 26941055131661) (lf 1144009971320078382) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 1153040261392826382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13624369291) (lf 1080962875676033076) (lf 8117459209618201296958) (lf 13624369291)) (node (lf 1532083) (lf 981886979388588090) (lf 1532083) (lf 1532083)) (node (lf 12765561280206010400794) (lf 127558583386168) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 208914457788476) (lf 8559982887014198624278) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14429642899) (lf 1117012563415990362) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 9371972927815693402198) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 1044959922884509788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 999887088541499418) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 1144013269854748716) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1022398488803180558) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 7674521152677973508110) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 1153030366995988512) (lf 3391835) (lf 3391835)))) (node (node (node (lf 122887) (lf 126450682658821) (lf 108856349261880) (lf 122887)) (node (lf 91277957880799342247591950) (lf 9150611976940543574062) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1761367) (lf 1022438072430329888) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 720657308266528788) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 1035930175722176517) (lf 999917877686108228) (lf 1187857)) (node (lf 134702322458773) (lf 8855419042361449857082) (lf 134702322458773) (lf 134702322458773)) (node (lf 761947) (lf 14898978876) (lf 761947) (lf 761947)) (node (lf 141304358969585) (lf 1153012774138593302) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10805780629) (lf 139647037456480) (lf 10805780629) (lf 10805780629)) (node (lf 17248542897) (lf 9371981937213971415130) (lf 17248542897) (lf 17248542897)) (node (lf 66527500755017) (lf 1153002877862707212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 7674701303260138422298) (lf 3424565) (lf 3424565))) (node (node (lf 125906229469349) (lf 117654187327532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 138003608616974) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 7010483402019495477262) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 1153012775078117412) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598033) (lf 981880382318559239) (lf 140752253059128) (lf 598033)) (node (lf 131404458745999) (lf 9371783757939645825076) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 124809469263908) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 81367887446036) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 9060483150) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 135252682358934) (lf 9372026955618059157562) (lf 135252682358934) (lf 135252682358934)) (node (lf 1585320401054597152) (lf 1044959920871243838) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 990874387568099350) (lf 3326217) (lf 3326217))) (node (node (lf 14832378011) (lf 1117019160351539302) (lf 14832378011) (lf 14832378011)) (node (lf 6778560579) (lf 9372026978707803340900) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404841) (lf 1153012773467504652) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 738678303577374752) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427555) (lf 1080989262411497516) (lf 127005338427555) (lf 127005338427555)) (node (lf 15906414733) (lf 1022435872601735188) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 999895883829346318) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 999903581887250468) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 1153030367398641702) (lf 548883)) (node (lf 15637815465) (lf 837765194645454894) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632502259728) (lf 1022405086678351898) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303419117745) (lf 999906878945787918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1138699) (lf 98964972765236) (lf 140751447654460) (lf 1138699)) (node (lf 16174686353) (lf 1116991671688233012) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043081) (lf 1044959919931719728) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284712) (lf 1153040261795479572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 1144031962157006934) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 1117024657037197390) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705543946405) (lf 124809469624400) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 999917874599100438) (lf 3490079) (lf 3490079))) (node (node (lf 4228079639) (lf 1080959575597105196) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 1022424876948422668) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 5903624714399380570126) (lf 909411) (lf 909411)) (node (lf 3391829) (lf 7674701306558673305632) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 98965106622508) (lf 1153025970023153712) (lf 1597603)) (node (lf 33538393350157) (lf 9150548926545760272430) (lf 33538393350157) (lf 33538393350157)) (node (lf 981902380672499858) (lf 1022407286104293408) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 1044957168870948878) (lf 2007251) (lf 2007251))) (node (node (lf 1206973497100812292) (lf 1144013270325116980) (lf 8117504245614475083838) (lf 1206973497100812292)) (node (lf 12550824083) (lf 1080966172667134010) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 124807320944700) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563640382) (lf 7305631311597431685142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214797335) (lf 1144034161180262490) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 9372062999808240975958) (lf 8523341871) (lf 8523341871)) (node (lf 135805189808295) (lf 138004280361064) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 1153012774407028762) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 102261024309292) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1022407284896333838) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 8559964868217642598414) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 8560226086891635212320) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1171591) (lf 131950321729580) (lf 127550328635448) (lf 1171591)) (node (lf 105015240155307) (lf 9371981913024715604014) (lf 105015240155307) (lf 105015240155307)) (node (lf 12618104419007622332438) (lf 1044959918857977888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136355885383860) (lf 7969714097152671875092) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 5435957263) (lf 1080966174076698682) (lf 7969930297422576746566) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1035930175722487866) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139652943790294) (lf 127558583386172) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291852528) (lf 7969786155846221561878) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1269787) (lf 1080989262411497477) (lf 1269787) (lf 1269787)) (node (lf 17181425840) (lf 1117018059967332448) (lf 17181425840) (lf 17181425840)) (node (lf 62129454227497) (lf 1153006176397639692) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227961) (lf 1153025968546758682) (lf 3227961) (lf 3227961))) (node (node (lf 1026919682161262724) (lf 1144031961552699436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027415693) (lf 1022399588717477908) (lf 14027415693) (lf 14027415693)) (node (lf 7584211047) (lf 8117288046444081840142) (lf 7584211047) (lf 7584211047)) (node (lf 3178857) (lf 8560081973902582349860) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1106053) (lf 1035923578652311557) (lf 891817184522125372) (lf 1106053)) (node (lf 8781505959783715651726) (lf 1035926877187457076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191327264458147414166) (lf 140754334023716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023655) (lf 140747420925972) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 126452763508814) (lf 1153042464845299792) (lf 14027202705)) (node (lf 66524279119897) (lf 1026938369496236110) (lf 66524279119897) (lf 66524279119897)) (node (lf 811075) (lf 1022435875822960708) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 7674701301061115166742) (lf 3260685) (lf 3260685))) (node (node (lf 10805747853) (lf 1144040757645852679) (lf 10805747853) (lf 10805747853)) (node (lf 15369543875) (lf 9372063008604333998182) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388489) (lf 1153018271025725452) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 1153011675298037792) (lf 3342661) (lf 3342661))) (node (node (lf 1384489) (lf 1117019159478976556) (lf 1384489) (lf 1384489)) (node (lf 1062963874826322060) (lf 140752723279892) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1974385) (lf 122055320600590) (lf 1974385) (lf 1974385)) (node (lf 3506547) (lf 999917875538624548) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1153040263003439142) (lf 1204357)) (node (lf 3959791659) (lf 9150422825756193669166) (lf 3959791659) (lf 3959791659)) (node (lf 16174948497) (lf 84669039607834) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 999907978457432078) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812062219) (lf 1026919677798285319) (lf 140751984590908) (lf 1812062219)) (node (lf 3557187619) (lf 9150611980239078457396) (lf 3557187619) (lf 3557187619)) (node (lf 136354006220952) (lf 16844816440) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153058410180968664) (lf 1153049057888632852) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12147925139) (lf 119855827910746) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 8855419057754612645974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003056068993060733092) (lf 1022438076188426328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 8560280124589605617686) (lf 3277089) (lf 3277089))) (node (node (lf 1288063580436119566) (lf 98961281417260) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5436416069) (lf 1130522263121756172) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8559955861018387841038) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 1153025968949411872) (lf 3473751) (lf 3473751)))) (node (node (node (lf 172037) (lf 9060335660) (lf 1153035865627951152) (lf 172037)) (node (lf 90673421238059478307651596) (lf 9150566940944269787182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6241853461) (lf 87967574491168) (lf 6241853461) (lf 6241853461)) (node (lf 2023635) (lf 7674521155976508391444) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 981886979388424197) (lf 999917877283455038) (lf 1171471)) (node (lf 33538661834773) (lf 8412679170193105797178) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 124807857881148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358953183) (lf 999887088273063958) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825410069) (lf 126452897726560) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 1117012562409160794) (lf 1564847) (lf 1564847)) (node (lf 9076843046387410583718) (lf 5903597691702104670220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 122056125906970) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 1116994970222805036) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 78071969841166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 7010456380421731205134) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440993) (lf 8560262115688654241824) (lf 3440993) (lf 3440993)))) (node (node (node (lf 57349) (lf 139646903238700) (lf 140750642249784) (lf 57349)) (node (lf 131403519221927) (lf 837768491972378676) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881991) (lf 124805576065060) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 6493992585651732906004) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1144016568389681157) (lf 999917877820325958) (lf 3288604689)) (node (lf 12819259543) (lf 8486529196882861523002) (lf 12819259543) (lf 12819259543)) (node (lf 17047478486) (lf 17181925436) (lf 17047478486) (lf 17047478486)) (node (lf 3416479) (lf 990874387568066582) (lf 3416479) (lf 3416479))) (node (node (lf 12550627475) (lf 1117018060839911524) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 1144040757645852768) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 7969714092754625363980) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 999917874867535898) (lf 3359035) (lf 3359035))) (node (node (lf 10846892702916925472774) (lf 1117012562409111596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14832771269) (lf 1022407285298987028) (lf 14832771269) (lf 14832771269)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143)) (node (lf 3342697) (lf 990882084149461028) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1646727) (lf 1116988374025961518) (lf 122058541875260) (lf 1646727)) (node (lf 26941189365801) (lf 8043744285419708792884) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 1022431475763118118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264484952) (lf 990873288056471572) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3422724115) (lf 136348368306254) (lf 8560280160873489334360) (lf 3422724115)) (node (lf 1405189058262794264) (lf 1035947767908483150) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 8560145016600784257046) (lf 3178773) (lf 3178773))) (node (node (lf 87971266199692) (lf 1144046255204073477) (lf 87971266199692) (lf 87971266199692)) (node (lf 56630687899719) (lf 1022398488668962828) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 140746884087820) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 999895885037305888) (lf 3293511) (lf 3293511))) (node (node (lf 7046766631) (lf 1144050653250650156) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 1022408384944848918) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 972855590743670798) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424633) (lf 1153049058962374692) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 1044926379994841126) (lf 155655)) (node (lf 7046832169) (lf 8486313017503677579310) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 1022425977131155478) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057856689) (lf 7674701296663068655630) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253521) (lf 837768495663366196) (lf 122058944577596) (lf 1253521)) (node (lf 11215841098488869093392) (lf 981883681256456244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769431) (lf 96763667513392) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 999906879348441108) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14161191059) (lf 139647037456462) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487963) (lf 139646433230926) (lf 33539064487963) (lf 33539064487963)) (node (lf 13134568226422340206628) (lf 124809469542470) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3326229) (lf 7674737329858134196246) (lf 3326229) (lf 3326229))) (node (node (lf 2214813719) (lf 1144050653250650119) (lf 2214813719) (lf 2214813719)) (node (lf 127008023044291) (lf 1022407284762116108) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 1153035863212032012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490127) (lf 140748226232352) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335431) (lf 126452897726469) (lf 140749299974192) (lf 1335431)) (node (lf 12550758563) (lf 1035923578652573742) (lf 12550758563) (lf 12550758563)) (node (lf 679955) (lf 1022438072027676698) (lf 679955) (lf 679955)) (node (lf 974899) (lf 1153035863346249742) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 1080962874132037637) (lf 140753058463804) (lf 11476787339)) (node (lf 12550840499) (lf 9150666023434607001652) (lf 12550840499) (lf 12550840499)) (node (lf 1558296054712647754) (lf 124809334456376) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 25502253148) (lf 7674539171474529533974) (lf 25502253148) (lf 25502253148))) (node (node (lf 5838659603) (lf 1080983766262743130) (lf 5838659603) (lf 5838659603)) (node (lf 4094124077) (lf 1117010363385905238) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563847118798918) (lf 140754334449752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 720660606801412122) (lf 3309861) (lf 3309861))) (node (node (lf 1297089471455625232) (lf 1035926877187244076) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 1044959917515800588) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 675618013457858574) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 1153029267484344352) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 125353251864620) (lf 140752387964976) (lf 1351813)) (node (lf 25841409253391) (lf 1144009971320225838) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531272257321074708) (lf 1022431475360464928) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1859795) (lf 1153006176934510612) (lf 1859795) (lf 1859795))) (node (node (lf 79174434898054) (lf 102263641866298) (lf 1153042463637340222) (lf 79174434898054)) (node (lf 11363464596172608782372) (lf 981886979791339578) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1810525) (lf 120952923586620) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 747680005273993238) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893333) (lf 136348502524000) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 9371972930014716657754) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498697) (lf 5903624713299868942348) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260721) (lf 990876586591354906) (lf 3260721) (lf 3260721))) (node (node (lf 88255274378863047984037892) (lf 126450682937388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521091) (lf 1022431474152505358) (lf 6107521091) (lf 6107521091)) (node (lf 893029) (lf 8559982882616152113166) (lf 893029) (lf 893029)) (node (lf 3391845) (lf 1044957170078908448) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204805) (lf 95666437734446) (lf 122060286918712) (lf 204805)) (node (lf 105015105904783) (lf 8486340042399976734772) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804250415255) (lf 1022431475628900388) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 1153012774004375572) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456911) (lf 119855693643854) (lf 140752388145222) (lf 11879456911)) (node (lf 16577257623) (lf 9150620990736868098106) (lf 16577257623) (lf 16577257623)) (node (lf 1585320401323098192) (lf 1022438074443595838) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227913) (lf 891795194289553430) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 1144039658738401380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 999889286625263628) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244349) (lf 1044957169676255258) (lf 3244349) (lf 3244349))) (node (node (lf 127005338443943) (lf 136347495694380) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906513037) (lf 1022424877485293588) (lf 15906513037) (lf 15906513037)) (node (lf 7449731119) (lf 792711603769704462) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 122056797028388) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 999903582021468198) (lf 286731)) (node (lf 15637749927) (lf 837765193437495342) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 1044959918186889238) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 8560145012202737745934) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1646745) (lf 981883683739484212) (lf 972891874627551292) (lf 1646745)) (node (lf 11879702673) (lf 1026919677798645812) (lf 11879702673) (lf 11879702673)) (node (lf 8120901657) (lf 1022435874480783408) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 1153035863748902932) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 1080981567373705302) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455803985946) (lf 1080990361923141710) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 134705812644037) (lf 140754334302278) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 8117504223624242528278) (lf 3277079) (lf 3277079))) (node (node (lf 4228128791) (lf 981880382318559276) (lf 4228128791) (lf 4228128791)) (node (lf 1035945575462789254) (lf 76972458213388) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 1153042460281896972) (lf 893027) (lf 893027)) (node (lf 3293521) (lf 990879885126238240) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597579) (lf 95666571690028) (lf 140749300006960) (lf 1597579)) (node (lf 33538124898341) (lf 963865984212058158) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134419) (lf 140747823931418) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 999920073085517838) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 1116991672560844852) (lf 999907981678657598) (lf 7453250302387237781643)) (node (lf 1466531) (lf 102261024473146) (lf 1466531) (lf 1466531)) (node (lf 1558295504352788506) (lf 17181728824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 208914457788476) (lf 1153006177068728342) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 963853893275631750) (lf 1144034160575987717) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 9150621006130030886998) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 140752723869788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260711) (lf 1153009475872096282) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 102259816349740) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 7969669057857863204878) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 7969930276531855818784) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 126452763508780) (lf 118753161871416) (lf 188423)) (node (lf 91277957943850287122169870) (lf 9371972905825460846638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 1130524463487221792) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 7231844334202947633172) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973581) (lf 1035930175722176519) (lf 8560262135479863541828) (lf 1140973581)) (node (lf 99517749035156) (lf 9150566947541339553850) (lf 99517749035156) (lf 99517749035156)) (node (lf 794717) (lf 15235530812) (lf 794717) (lf 794717)) (node (lf 17249067257) (lf 792716001547780118) (lf 17249067257) (lf 17249067257))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 17248542881) (lf 9150666044325327929434) (lf 17248542881) (lf 17248542881)) (node (lf 66527500754985) (lf 675616913946230796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 7969849208440028119066) (lf 3473717) (lf 3473717))) (node (node (lf 810740302977712260) (lf 1026938369496236076) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504387) (lf 1044959917650018318) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 7305631307199385174030) (lf 1974509) (lf 1974509)) (node (lf 3408231) (lf 792723698129174564) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598041) (lf 95666572099630) (lf 127558247841848) (lf 598041)) (node (lf 7010555477762724118670) (lf 981883680853704756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976533143) (lf 138003608797220) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 855765297222058004) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 125353251864654) (lf 1153040265822011472) (lf 14026940557)) (node (lf 135251876954262) (lf 9372062984415078187066) (lf 135251876954262) (lf 135251876954262)) (node (lf 12986944727638820388896) (lf 140750239850558) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178765) (lf 122055857504278) (lf 3178765) (lf 3178765))) (node (node (lf 10403094669) (lf 1117019160485757030) (lf 10403094669) (lf 10403094669)) (node (lf 6778593349) (lf 9372063007504822370404) (lf 6778593349) (lf 6778593349)) (node (lf 136904835915977) (lf 792710504258076684) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 738678303845810208) (lf 3178821) (lf 3178821))) (node (node (lf 15503515811) (lf 1117018059967332396) (lf 15503515811) (lf 15503515811)) (node (lf 15906611341) (lf 1022438071625023508) (lf 15906611341) (lf 15906611341)) (node (lf 17114718439) (lf 1153018271159943182) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 1153025969217847332) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 999913477626265638) (lf 548899)) (node (lf 1044931881915957412) (lf 8412553062806469427246) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12396716465226540187664) (lf 1022407285701640218) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107210014928) (lf 1153029266276384782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1006739467) (lf 98962489376775) (lf 990910671452045372) (lf 1006739467)) (node (lf 1080961229026295952) (lf 1144013269855109172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043033) (lf 140754334122032) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315284696) (lf 999920073488171028) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3556941843) (lf 119853210615813) (lf 3556941843) (lf 3556941843)) (node (lf 105015911211163) (lf 1144046255204073550) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 138003609157712) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 8560262110191096102934) (lf 3522847) (lf 3522847))) (node (node (lf 4228079631) (lf 1116988373152940076) (lf 4228079631) (lf 4228079631)) (node (lf 5436416071) (lf 1022425976460066828) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 666610814203101198) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 7969849211738563002400) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 102263507337260) (lf 999906881227489328) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 981880382721572910) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973368901) (lf 1022408385615937568) (lf 5973368901) (lf 5973368901)) (node (lf 2007219) (lf 140752387686414) (lf 2007219) (lf 2007219))) (node (node (lf 1206988890464952324) (lf 1144013269854748679) (lf 999913479236878398) (lf 1206988890464952324)) (node (lf 1482805) (lf 1116994970222968890) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 107758783856700) (lf 121510733439179) (lf 121510733439179)) (node (lf 210015244697662) (lf 7674566193072293806102) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3825410071) (lf 125351037239301) (lf 3825410071) (lf 3825410071)) (node (lf 1564859) (lf 1026940568519573594) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394310) (lf 17181728990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 7010555466210603302938) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 1026922976333217836) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 1022408384407977998) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 1153003977508569102) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 1153035864554209312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 131948911886343) (lf 17180360760) (lf 1237127)) (node (lf 97318524510351) (lf 9150666020136072118318) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110882003) (lf 140752723378208) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 8117288049742616723476) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 1080966172666970119) (lf 999913479773749318) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1080966172667281466) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967062742) (lf 138004279394364) (lf 14967062742) (lf 14967062742)) (node (lf 3162371) (lf 999895884366217238) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 1080989263820882020) (lf 6107127827) (lf 6107127827)) (node (lf 17181425824) (lf 1144039658134208608) (lf 17181425824) (lf 17181425824)) (node (lf 66527500738633) (lf 6051252709085342334988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 999907979262738458) (lf 3277113) (lf 3277113))) (node (node (lf 1026919682362613892) (lf 119853210615852) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14832722117) (lf 1022401787740766228) (lf 14832722117) (lf 14832722117)) (node (lf 8523751535) (lf 999887087736193038) (lf 8523751535) (lf 8523751535)) (node (lf 3211625) (lf 1153018272636338212) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1187975) (lf 1035923580733145134) (lf 936853181466918972) (lf 1187975)) (node (lf 8781505959783715618958) (lf 1080962874132250676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 91266109374502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023639) (lf 855765297222090772) (lf 2023639) (lf 2023639))) (node (node (lf 1204243) (lf 126452897726542) (lf 140752388227152) (lf 1204243)) (node (lf 1405154423310975000) (lf 1117010363385823310) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 811043) (lf 1022438074846249028) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453))) (node (node (lf 14832378005) (lf 1144040758250029158) (lf 14832378005) (lf 14832378005)) (node (lf 15369576645) (lf 9372063014101892137072) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388457) (lf 140746884055052) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 747685502832132128) (lf 3162439) (lf 3162439))) (node (node (lf 2751782949) (lf 1144040757645852716) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472298791052) (lf 140754333892628) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 62129454063665) (lf 140747018272782) (lf 62129454063665) (lf 62129454063665)) (node (lf 3252619) (lf 1153040262869221412) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 140752387883046) (lf 1335429)) (node (lf 3959808043) (lf 9371783754641110941742) (lf 3959808043) (lf 3959808043)) (node (lf 131955422724240) (lf 124804905009178) (lf 131955422724240) (lf 131955422724240)) (node (lf 9445818464106941382832) (lf 1153030365788028942) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9597722763) (lf 1035926877187244037) (lf 122060555386940) (lf 9597722763)) (node (lf 3557187603) (lf 9371972909123995729972) (lf 3557187603) (lf 3557187603)) (node (lf 1117012018962432152) (lf 124807723647032) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 5903651740395191353366) (lf 2089211) (lf 2089211))) (node (node (lf 12147957909) (lf 1026940570734198874) (lf 12147957909) (lf 12147957909)) (node (lf 1126002723126591642) (lf 9150566962934502342742) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 124809469689944) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 1153042460952985622) (lf 3178789) (lf 3178789))) (node (node (lf 1288063580033433614) (lf 963869282075574316) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 5973286981) (lf 1022438071088152588) (lf 5973286981) (lf 5973286981)) (node (lf 13355938164704931299370) (lf 1153002877996924942) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490135) (lf 7674728328156437577760) (lf 3490135) (lf 3490135)))) (node (node (node (lf 303109) (lf 119855693643820) (lf 999917876343930928) (lf 303109)) (node (lf 90673421238057828838834188) (lf 9371927869829187059758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973254165) (lf 124805307662368) (lf 5973254165) (lf 5973254165)) (node (lf 2023603) (lf 999881590580625428) (lf 2023603) (lf 2023603))) (node (node (lf 3154255887) (lf 981886979388424199) (lf 8560262132181328658494) (lf 3154255887)) (node (lf 33538930286629) (lf 8486466146488078221370) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 114355853721660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887647) (lf 1153009475603660822) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972893717) (lf 131950321729632) (lf 5972893717) (lf 5972893717)) (node (lf 2089151) (lf 1144034160576036954) (lf 2089151) (lf 2089151)) (node (lf 9076870067985174806694) (lf 639588116927201292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 140747823579162) (lf 3457327) (lf 3457327))) (node (node (lf 29140078338083) (lf 1144016568389681196) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 124804099702798) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 1153040262600785952) (lf 3473761) (lf 3473761)))) (node (node (node (lf 139271) (lf 139647037456428) (lf 122059078811704) (lf 139271)) (node (lf 105015240155279) (lf 7896044232040197341236) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653084887) (lf 90166597746724) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 738671706776043540) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 8560262136579375169606) (lf 5436088337)) (node (lf 12013854871) (lf 8855464078357723643962) (lf 12013854871) (lf 12013854871)) (node (lf 53332555800657) (lf 1022424880303865918) (lf 53332555800657) (lf 53332555800657)) (node (lf 3514795) (lf 122055857471510) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 1117018059967332359) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1117024657037197408) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 999887087601975308) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 8560262112390119358490) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513093) (lf 1022413882368851988) (lf 15906513093) (lf 15906513093)) (node (lf 7449927759) (lf 747675607227482126) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 1044925280483213348) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1187973) (lf 1116988373152940039) (lf 1044939574134423612) (lf 1187973)) (node (lf 26941189365777) (lf 963869282746941492) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 1693419988264484920) (lf 122055723286548) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1812127763) (lf 136348502523982) (lf 1153042465382170712) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 1117012562409111630) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859747) (lf 140752723673156) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1153025968278323222) (lf 3195157) (lf 3195157))) (node (node (lf 120957017735316) (lf 1144046255673950320) (lf 120957017735316) (lf 120957017735316)) (node (lf 56630687948871) (lf 1022399588180606988) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 8117423153333391573004) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 1153018272367902752) (lf 3342663) (lf 3342663))) (node (node (lf 3288670245) (lf 6862999539014284247086) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139599) (lf 82470016352278) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074417) (lf 990869989521588238) (lf 132507192074417) (lf 132507192074417)) (node (lf 3449251) (lf 792724797640802342) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 140748628885542) (lf 286727)) (node (lf 7046897705) (lf 8855247898978539700270) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 1022438071759241238) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419347153) (lf 7969849201842958352398) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1384593) (lf 98964972617780) (lf 140750642249788) (lf 1384593)) (node (lf 11216124826914795094032) (lf 8855419039062914973748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510288969) (lf 124806381404208) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456473) (lf 1153029266679037972) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 1035953265466703950) (lf 34638576115739) (lf 34638576115739)) (node (lf 13134568224772871192612) (lf 138003609075782) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162391) (lf 8117459187627968741398) (lf 3162391) (lf 3162391))) (node (node (lf 2214813711) (lf 1144050653854679160) (lf 2214813711) (lf 2214813711)) (node (lf 963880284776317062) (lf 1022408384273760268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579047833768) (lf 999917873928011788) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211601) (lf 855771894291857440) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 131950321729543) (lf 855780690384879664) (lf 1597575)) (node (lf 12550758539) (lf 1080959575597367342) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 124809469181978) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8117540248023215046670) (lf 811091) (lf 811091))) (node (node (lf 13624270987) (lf 1080962875541815348) (lf 999906882167013438) (lf 13624270987)) (node (lf 12148170915) (lf 9372026952319524274228) (lf 12148170915) (lf 12148170915)) (node (lf 1558296054712647706) (lf 15235530808) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 25502253116) (lf 7969687076654419230742) (lf 25502253116) (lf 25502253116))) (node (node (lf 10256777027746147745798) (lf 1080983766396960858) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094074925) (lf 1144031961552781398) (lf 4094074925) (lf 4094074925)) (node (lf 108203214782563847118798886) (lf 124809469722716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 1319065) (lf 1080962874132037676) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 140752723214348) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7010438366023221690382) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 8117459193125526880288) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 125351036813319) (lf 1153049059767681072) (lf 1613957)) (node (lf 34637770711055) (lf 8486529190285791756334) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531274456344330260) (lf 1022435873407041568) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 95667176464518) (lf 1026922978548154426) (lf 140752388079678) (lf 95667176464518)) (node (lf 11363464594523139899412) (lf 8412697184591615311930) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510321755) (lf 124809334456380) (lf 6510321755) (lf 6510321755)) (node (lf 9445881521099733975230) (lf 747680005542428694) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805780631) (lf 139646903238752) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 8855473103149164445786) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 6051198665889813790732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 122056125939738) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414891845003001860) (lf 136347495546924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1022435872199081998) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 1153006176531857422) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 140752387833888) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335877) (lf 95666571952174) (lf 1044953867785797688) (lf 335877)) (node (lf 105015105872015) (lf 8855274923874838855732) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631495) (lf 1022435873675477028) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 7969786154746709934100) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940559) (lf 119855827861582) (lf 1153049061244076102) (lf 14026940559)) (node (lf 104465551376534) (lf 9371981919621785370682) (lf 104465551376534) (lf 104465551376534)) (node (lf 1585320401323098144) (lf 124809469476926) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260681) (lf 936831191234347030) (lf 3260681) (lf 3260681))) (node (node (lf 10805797013) (lf 1080990363332509798) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 1153011673955860492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309885) (lf 140752387784730) (lf 3309885) (lf 3309885))) (node (node (lf 15503532199) (lf 139646433230892) (lf 15503532199) (lf 15503532199)) (node (lf 15906611397) (lf 1022425976996937748) (lf 15906611397) (lf 15906611397)) (node (lf 16175194343) (lf 7010555459613533536270) (lf 16175194343) (lf 16175194343)) (node (lf 3408241) (lf 140748494700580) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 1153025969352065062) (lf 548875)) (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 140752723296278) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 1153025967741452302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1646761) (lf 981883680853491719) (lf 990906273405468732) (lf 1646761)) (node (lf 16174686383) (lf 1035926877187604532) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 1022438073504071728) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 999917874464882708) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 1117010364258517078) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 1117019159478976590) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 134705812644005) (lf 1022435876628267088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 999913476552523798) (lf 3293463) (lf 3293463))) (node (node (lf 4228128783) (lf 95663954444332) (lf 4228128783) (lf 4228128783)) (node (lf 1035945575395639430) (lf 124803965485068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 140752387670028) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 122056528592928) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 98964972404780) (lf 8117423173124600873008) (lf 1335443)) (node (lf 33538393350181) (lf 8412679163596036030510) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569923) (lf 140752723329050) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 8560280120191559106574) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 1116991671687872519) (lf 1153030369009254462) (lf 1155085)) (node (lf 1466515) (lf 1026922976333381690) (lf 1466515) (lf 1466515)) (node (lf 122610379350227) (lf 17181925432) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089087) (lf 720658407778156566) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144034161046044762) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 9150666042126304673878) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 140754334482524) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1153011674895384602) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 963872580610506796) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022401787338113038) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 8117243010447808053262) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 8117504229121800667168) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 126450682658823) (lf 120952453562424) (lf 319495)) (node (lf 91277957943849737030778894) (lf 8855473078959908634670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713788998) (lf 124809469231136) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712114357) (lf 7305631310497920057364) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214731791) (lf 1035930177937129530) (lf 999920076709396548) (lf 2214731791)) (node (lf 134152566751396) (lf 9371927876426256826426) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810651) (lf 16846143548) (lf 1810651) (lf 1810651)) (node (lf 17249067249) (lf 792716001816215574) (lf 17249067249) (lf 17249067249))) (node (node (lf 14563942553) (lf 1035953265466703879) (lf 14563942553) (lf 14563942553)) (node (lf 17248428193) (lf 9372026973210245202010) (lf 17248428193) (lf 17248428193)) (node (lf 66528037642341) (lf 999881590043754508) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 999903581216161818) (lf 3178809) (lf 3178809))) (node (node (lf 1026913085091496068) (lf 1080981565829988396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 140752723230734) (lf 14698504331) (lf 14698504331)) (node (lf 1941733) (lf 7674566188674247294990) (lf 1941733) (lf 1941733)) (node (lf 3424615) (lf 7010555471708161441828) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598057) (lf 1026916381478387758) (lf 17181687864) (lf 598057)) (node (lf 8781505959783715651750) (lf 98962489589812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 1044959919126413348) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 972858889278521364) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 125353386082382) (lf 999920077514702928) (lf 11879587985)) (node (lf 135252682260630) (lf 981902372551442510) (lf 135252682260630) (lf 135252682260630)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1044917583901851670) (lf 3195149) (lf 3195149))) (node (node (lf 14832328853) (lf 1144040757645852677) (lf 14832328853) (lf 14832328853)) (node (lf 11953940559313576148996) (lf 9150666050922397696102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 7010555458514021908492) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 8117306070738196004896) (lf 3227973) (lf 3227973))) (node (node (lf 15503581351) (lf 1144039658134208556) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472298791108) (lf 138003608666132) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040911023) (lf 891790796243009550) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 999907979933827108) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1153035864956862502) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8486340039101441851438) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 1022413882771505178) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107210014896) (lf 7674737325460087685134) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812045835) (lf 98965106982964) (lf 122060286918716) (lf 1812045835)) (node (lf 1466419) (lf 8486529193584326639668) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 6644269112) (lf 136354006221000) (lf 136354006221000)) (node (lf 1121531563521933528) (lf 1153042460818767892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3556974613) (lf 119855693693018) (lf 3556974613) (lf 3556974613)) (node (lf 1126004372998078634) (lf 1144050653250650190) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003074085041039229092) (lf 1044959922079203408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 1153040261929697302) (lf 3211553) (lf 3211553))) (node (node (lf 4228046863) (lf 1144009971319816236) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 1022431474018287628) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 7674512145478718750734) (lf 909355) (lf 909355)) (node (lf 3408215) (lf 8117423164328507850784) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 102263641554988) (lf 1153029268558086192) (lf 1089541)) (node (lf 33538124849165) (lf 8412697177994545545262) (lf 33538124849165) (lf 33538124849165)) (node (lf 5570600981) (lf 1022413883174158368) (lf 5570600981) (lf 5570600981)) (node (lf 2056439) (lf 1153049057485979662) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 102263641718842) (lf 1153035866567475262) (lf 1155211)) (node (lf 31339638579237) (lf 1144016568389845050) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610245066907) (lf 124807723647036) (lf 122610245066907) (lf 122610245066907)) (node (lf 210015244632126) (lf 7969714098252183502870) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5972893719) (lf 125353251864672) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 1035947767908532314) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 17181925598) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359023) (lf 999895884634652698) (lf 3359023) (lf 3359023))) (node (node (lf 12013887651) (lf 1035930175722176556) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 1022413881966198798) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 5903651735997144842254) (lf 2056363) (lf 2056363)) (node (lf 3375457) (lf 8117540257918819696672) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 131950455947308) (lf 990896377800671288) (lf 1368199)) (node (lf 105015240155303) (lf 9372026949020989390894) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 140754333990944) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 999887088138846228) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 1080966174210916410) (lf 8560226107782356140102) (lf 3288473613)) (node (lf 134152566636692) (lf 1116994970223116346) (lf 134152566636692) (lf 134152566636692)) (node (lf 139652943790294) (lf 17180680252) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195139) (lf 1153018271696814102) (lf 3195139) (lf 3195139))) (node (node (lf 6107127819) (lf 1080989262411497479) (lf 6107127819) (lf 6107127819)) (node (lf 140750240481440) (lf 1080990361923141728) (lf 140750240481440) (lf 140750240481440)) (node (lf 66527500738601) (lf 7231844329804901122060) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 999913476820959258) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 1026940568519524396) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1022405086275698708) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 1153009475066789902) (lf 7584211023) (lf 7584211023)) (node (lf 3260777) (lf 90163980468260) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1253511) (lf 1035923580867362862) (lf 972881979022753852) (lf 1253511)) (node (lf 8781505959233624260750) (lf 1116991671688085556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1022424878693253158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 882786895388966932) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 131950321729614) (lf 1153049061915164752) (lf 1543675923)) (node (lf 1405189058262892584) (lf 119853210615886) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1876195) (lf 124809469526084) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8117423158830949711894) (lf 3162383) (lf 3162383))) (node (node (lf 14832377997) (lf 1117024657909678192) (lf 14832377997) (lf 14832377997)) (node (lf 1026930679425286276) (lf 16845135932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 855760899175579660) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 999890387479085088) (lf 3211591) (lf 3211591))) (node (node (lf 3288670247) (lf 1117024657037197356) (lf 3288670247) (lf 3288670247)) (node (lf 1062970471896088716) (lf 1022401787874983958) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577312605488510992464) (lf 855761998687207438) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 1153042461892509732) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1153049059096592422) (lf 1597573)) (node (lf 11745452195) (lf 981880382318821422) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 7969930266636251168782) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10403029131) (lf 1035926879268028468) (lf 140752253059132) (lf 10403029131)) (node (lf 3959840803) (lf 8855473082258443518004) (lf 3959840803) (lf 3959840803)) (node (lf 1117012018962432152) (lf 124807857881144) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056411) (lf 6493947550754970746902) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 1035947767908483077) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 9371927891819419615318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 138003609223256) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1044957169407819798) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 981883680853491756) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1130524462145044492) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 5682272792713718054926) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 7969876233336327274528) (lf 3178841) (lf 3178841)))) (node (node (node (lf 565253) (lf 119855827861548) (lf 1153040263674527792) (lf 565253)) (node (lf 1433647) (lf 1035923578652721198) (lf 1433647) (lf 1433647)) (node (lf 6241689621) (lf 1022421579755667488) (lf 6241689621) (lf 6241689621)) (node (lf 2056419) (lf 1153003977911222292) (lf 2056419) (lf 2056419))) (node (node (lf 5301985295) (lf 981886982408585274) (lf 1153040264614051902) (lf 5301985295)) (node (lf 33538930286613) (lf 8855401027962940342330) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 124808529051708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358756543) (lf 738672806287671318) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3825475609) (lf 131950455947360) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 8486529214475047567450) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 855768595756974106) (lf 3506479) (lf 3506479))) (node (node (lf 29140078370853) (lf 119852807864364) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214723) (lf 1022421578547707918) (lf 5302214723) (lf 5302214723)) (node (lf 7584194661) (lf 7674539167076483022862) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 999920074293477408) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204807) (lf 810743599364210734) (lf 140750776483896) (lf 204807)) (node (lf 131403519221903) (lf 8043618184630142189620) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881943) (lf 124805576097828) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 7010501419716539875348) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 1144016568389681159) (lf 1153040265150922822) (lf 5436219409)) (node (lf 12819161239) (lf 9150611983537613340730) (lf 12819161239) (lf 12819161239)) (node (lf 53332555800609) (lf 1022431477373730878) (lf 53332555800609) (lf 53332555800609)) (node (lf 3383707) (lf 140747555143702) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 1144039658134208517) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1144046255204073568) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205353373736) (lf 1153009474932572172) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 1153040262198132762) (lf 3473723) (lf 3473723))) (node (node (lf 10847144904496058220550) (lf 125351037239340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027366541) (lf 124804502323220) (lf 14027366541) (lf 14027366541)) (node (lf 7449927727) (lf 8117315068041846112270) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 140748494667812) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253509) (lf 1116988374160179246) (lf 140750239547452) (lf 1253509)) (node (lf 62125695688749) (lf 8855401024664405458996) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288983) (lf 1022438072832983078) (lf 6510288983) (lf 6510288983)) (node (lf 1693419988264353848) (lf 140747420958740) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10134659219) (lf 139646433083397) (lf 140752388292696) (lf 10134659219)) (node (lf 1531963) (lf 1144034160575987790) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925))) (node (node (lf 120957017735308) (lf 1144046255204073479) (lf 120957017735308) (lf 120957017735308)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 999903580276637708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408207) (lf 87964957212704) (lf 3408207) (lf 3408207))) (node (node (lf 3825541157) (lf 8043591159733843034158) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 124804636573718) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363537) (lf 122055320633358) (lf 141303419363537) (lf 141303419363537)) (node (lf 3506553) (lf 999895885439959078) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p34391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201c36d87e70bf609fc50491cb82c647a28cfc40f2257173455246c188f22aa43df84d1150229dc54986a1116213e427d864715420e3c1be8d0b0d7e0c7c25991e51a0512c623c8aa90f7e1a8425885bb0d8244aa258c7bf116222b425884b906391b7e23c8aa914ee1a842e885d70bca17745528a0915420d1433586cf0d8911e623c8a0924221eac36d8817242e2a842f784f923961ea436f880504421efc3508d7f097216ec8cf920ca32313c48c851cba39629da90bc65d0bb61ac290ac5b10c8a1302909c37d0a49484690981632421484e45888ad24260c74908d2111511484e90884cf151148468d09114a41f0394062510b88da0bc223cd10b241611e2906c5bd0d49482e885815309964694904c6db0f56481e21184a6a34b0ccc2f188170d6d442e8858a8909964692902c3b30121469619985e30d6e205c36d87ab22162a242119204a2170ccc2f188b1115a0c7426286b710261b7c40291a50d490c763509109063a442c15882b3237d48168d084a48dcf1b9c03851098d4216e411282272211480e38c87538fea1d4a900c0bf1c691d5e3da8756a3ff109c22851fd8a5e16128fdc5cd0c290c5e31e8316a3f3175435847e18bd6186a2cec7e10b3947de2f486c2a3eb17ac13751f38cda1b0a8dec6a10c920ac415991bd098547c621d90baa3df1a8425e8649063d47b636d8806a3d71b7c40286a6a3d31a8411083370635479e11085baa3c746ec2dd518f9fd6463c8f0c7a90dbe201435251b3902a1ea28c7c4a9094e16548d951298bc21ada3dfc7bf22520cd48634d7f866a35fa894c32b22511efe19a87bf1aff1a8415583188f7f054c54991e502c62a247f587bf23c622c40af8d7f0ba21adc55485f114ee03245049031817e382a7f5c813102e1b7c36d88050f5647826bfc7bf152647948f190c102e235fc83d86a1115a0aac2c083170da608944d48233046e40c47f5829103991efe54991e523c644a236ec6dd0f7d44a6350912914120ccc55482ab231e1602894c6a1225145e6038917905f947962648478a3c70cac0a9833915520cdc50485e30d6e204c40b86df0db620143d581631512478625491df8b1e1a928eec6a10635476e23f8450a3ab09e41a8449b8b9247543584497892e023424d447982c62a22239c4790c7611ca8ecc6a52346475e32e85db0d6514a62788528a3ab468c35551d3841a082428b51d189ee16ea8e7c4f909fa07c23eec6df0fba16728e6c59d100a20543ee51cb9512472c4d447b18dba1ec28e5c5c9099647128e4c5c90d4d471e350831ca3731a848dc51c58d4a470e40286df0f52204c89d5147a28e12928e0c8090f5546fe1e791bd879a00d28ddc3cb078e00d28a3d1470f5546e60ad831ca36f150429351b58f9e20628d9c6230d6146c627d84fd006946be3508335063546b632f86b0a35717e48d4c80710121f9a8d3d10f0fc946962e489a8a347461c40951a1878229da8cfc163233b132c544519b817e093a8ccc2ab231d1f3e3fe87cea32f08741245195843209fc12451938b5e16ac18b47df8fbe16728c8c37d0a51463e2d785ab066a0c5a8c6c421089d1ae619986b8a317102c2fb512b8b5e16ac89551898f52461e40a88048e7b1fac39e5185843a0cbc12786b923071cf43f5881aa30303240638029010a04b28bfc0ff023d45f63348696a2f70bec03891798eaa1b9e3f186e6a2ef0abc325810b05d545d61ae838884b7015c296825b03e10b5e0228209035e0742166c2cd0c6a0b5a081c1050206192a8b9c2a5062d45c633a812ca2df0a8c17551058ce644128b6c45508ba192a8b5c10f096e10ca298c4f90a6216ea8b4c1af039e073432882d0a2cf06bc0e7431580b20c523aec3250eb90c561b1838684c3098418a81b5045145961d383a907dd458e10182f48003003400081ff0385458625c85baa2bf0f242dd515d90061d028adc3a90839456602c83ad01211c7e401871e8eeb20043ba51578d3a198c8aa47618eb61d8436f86dd100a1ec4254858f0d5945562f8833f0d89454e19680bf033545461db8090a29f021424c514d8cce124c238514b902a1d6a8a4d12109c9451e36d8816a20f441c261512589de171c8925145854a0b528a1c47f09c9450627b8514a27f19d4325513d86a206ec13c8238a2471a7c891513b8bc20f043588623094944e60ac8310a243443c3db4b0d96e244845718b0d0dbe201426686a9064a27c2893c37300692c3619888131619448689091272272201436f88130d6e178c1a08a4ea27327c4266910ca26317248985127a23e088452789f10bc6172435b88130dbe201489382a5153e44c619386a6a24f1a8418c9127221944ae1558316a24f132489351218d4244aa3aed1310dbe2014890875d0db644de40b86b70b161a9a89ac817226720243ae51318eb6204c185912f8c4a1ad2586cb0d0d6d44b614c8308a2570cac1998a4f22530aac1108316a24f058c5a351258382141a891c3c90981448618685910d4d447e155911d8d420c5a88dc7a90f561b7c36d8805102e4466352858b0d61445e0ac821d094e18a418847df90121f7a88ac42309961292889c35d074e19341bb511182b20c32887c815102544362e486a4961b1784586510b8982192418e51098982441e21784310069441627c85ef03de14f22c0c66f0d9115fe2bf808f0b01) (ReplayFast.packedGroup 6 0x1641c5438f80b20e3a1c4c05907110e1e02c8386871b01641c646c78d3a1b1a362c69d0d891b0e34e86c28d931a7436445818d3a16020e7c045039d12fe34f84be897b1a7c25e431f8d420c7a261c69f098512ee34f84ba89831a7c26041b989fa06e21b3c4fb06cd032602980c88a7b13e429e412d80aa04b2063c053018d030e02980c2818b014c062411f8086047a28bc4f70a2d146e27b851a8a7713e429d453989f214e229bc4f90a6d14d627c8534839b01140e641d5808a07520e8c04503a1074e02281d286ef011c1bb43198d420c6228cc4f70a31147627b851ca513014c94445158b96145290ac69f2429473e02b91cea2af1b348ab5113808e444a952c32502b24a8e3b09110a54308cc1178d668dab1b5400b529f8186029494ec0a70b754a6e03881190dfa1b8a799cf331ef2061c6f052999c6e061c7b45297890a3c5a94ac38b09f60d9432552938b66089c112864b252310ac2168034a51f3e4484984e321354a362d985b1015a46c2945c5db0a4d4a26073928686c70d8c1c45287814e0312129c25304a20ba2934c4f903de49a2942c5c7038208e2941c05908e51a6e09482ec8d331a64316869aa5031a340a8527f87560ec41b34e5182921a52727c6690afa1a4a6c9ce511b260ffc72750b59c1642d41ff90ac80e701cc44cc28f105f0cec1a94807a21e1f0a039c043008a0b346398073008e1454937882f24e2201c42f8899110a22cc2e29279843a49ea403cc73105e49c4039926f008e145440385c924f221bc4638961043249ee197927ea4f331cc039926f105e201c0e0927124f62184440833124f149ee639927124f60cb419988dca4f701140e08fec900f49ec41546c18d82201a93dc07324f60cb441a482f80e620bc937d22f110a0c9c41a482f865601cc41785c924de217c4428219067a22cc93fc5e3230d49f609d917a905f20bc195927b80e6011c28a882b106a211489692738b8a1d6a039c07301020074041801f24e549e60228fec8e93171427787c30e92201428382c7087e1ab293bc5c50d4d49d627c9268a4e719a4155833524aa0bac8e781f10ace179c34c853508c60e1a938c66324a11cce3f58732a4df010c022926d9fce39fc1609054a4d70f0488a512d843a44b2934c5670cca493a933c1d724cb09e412452638ace467e2f38616a30f1a9c8c3919e8f071fac3c152618036006425c8164a4bf010c020801b0032060c0bd91eb896605923add1eb0eb54516021804505991f26021804522891d363e487eb0e9949762d7861aa4b70e849214737902a1cda92cc1c118bd490e9218070a4af01c492180b4a4ab0cd41745253822e45ea928c5e90d89493e2f385368f531ea440a87b709c948f62f5828f0c2d48b633486928a2b13dc28a522985560ba228ac64d0ae21452913d1c5107131ce9168041008e48a4913869d0b6a48f430883f7098a493c639885aa49f171434f8c731072471441e4c7380820114639523f8fd61f22639cc9518e608c45d4523da45a010402385b507e548ee2ed85248dcb1fd43728070a44b489403847c78f8e1ff4405522da47a48fc2d5861b245a1a7c34e86370c5e487c91d8694a49b095c0f8470790021c1a8aec69f0d3a45723f7c8090fde18aa925c4c9238949261ff844d11c548f6914922d2479233e4678323114548f631b862f247a1a5237ec8030df945762698d068ddf1bbc8ae8288a48f0c8c4d9524593560c8c4de5243a4661b8a920c719034948f620d857d247a48fe02b80550c6e190c176523d8d3e1a74048923b892a134c69b47438ea61d0a91cc05500ae0bc23f8c7fd0fe218aa3d1c7f50f451bde40086f6a46f16d41fa52358f0e48ce40186eea463053c0778090a45f0c94191882ea44f18dc31792270ae21a4a916c6370b5618bc2bd8615076a1a42915c0f10121489e91686370c5e1a4c2be857b19b6489c191922aa44f16ac35088c9118e489c9188090a457190c317922b245e0b42918c61b01e20d62917c32500862124048921f03520d62916c6430c6e1a8431792290ae2336c34a8caf029a0b445fa82bf14c648ae19289a2a45318dc3178692926f24dc49c8090a44f2324463921ea44b1b943fa87888e431fd4390522392c22594048522183ae0bb290fc2930522024290ec21b064a0c3290dc5eb04e5477e8ef9114a4330c343b184aca34310a41b2838685670acc15891ba8ec71d8c3b587b290271a7433585ed0d890c6e4098a6908f22aa418d85a70b46167c19c8317862e1b123ccc7fd0f311e163e08784a25f03cc048512b8ed61d8a409c81313511f463f587d0902716f419291eb04360c943ad881322562aa4198912f061144ae18d85a30b3e19bc19e86c4863744ac18d8aa90baa11e453491a106621ada8d0c31b155211e453485bd1026205440286df0d4d467e409875b0d661efe312830886372a4c26691a1151248645498a77233e1344540831b14d21efc40388090f72450a90cc5a30b3e0cf42c052118f72139a906d14b100947962fc827904dd468618d8a6909961efc40288150f52468425847bf8b7a1aac36fc32513511b6e21384a489630564254431b8b4e12c454484cb0b4e12c45448a7707821efc35f85bd06364784254431b8b4e168c0a9831a8d8320243dc44b195261b7c36084b1099a2a4c53b919f0b7a173455289a90d4a)) (q (ReplayFast.packedGroup 6 0x4552454c6590fe1229615681f08e5f0cb410e91388e2b0a8c167462b8c561afc35e935f0cde1a7425184c5185a13543d787b30f621cf43c18715101e1a9435485910b16163c2e285c9266a26e4191872f134e0bac174812b03c622940ba87fb0599229617481e9247216f492f83512376094c8e8935c8e5f0c8c52488a9114a29d49b2832d0e5d292617582e9024211a40eb9333149213dc9b6c6510c954cce0ac832d04924ccc9b5c27926d3067c1a853358f62203c35285c90d520a8c4dc8323134d18ae9af862a8e5f08740ac83c10bca02fc99a915308124cf40ce824f01ba0e540fb828902661cba9b1c159061d18ae262866f067a30b48aa862b26c54d9e1918325134d4d8e1aa835305d24cde0d4820b052930b69038159266d18ae337833d0d8a204c8aa87b1052e128c26a9363185a05645718ae9084613c432c862a985b1ec440787ad054613149b3936b26d21aa47a98c2d26ca0cb45718a670846122432c9314a6d32b54520936915214dae5748aa514aa4da619683231e7d4d9e0b58354a6cb28641918a06a6c70ab431a922d0d2a0d4c22f825b05dd4d7e155866f068648e49af9192a6c30704162535f898a1b3418c911d02a6057c0b8815b0b4e16e411292070f6246cc40787b70d4a17249ae89e310a627dc95c803508160dcc1f9519386860aac3379192a6bb17142e489eaa66712a49998198a6b71a948d186b4a6b319448a0534b8b924d2a9abc09d00694c8e2f89322a6ab199429e5353866e4cfa9a8c663269d11462418450a69f193c34a534d854a471a9a5c3270d594d261528318a68f3fac35a51958bca46529a2c543168d4d0e29f8536a68309e499e533f844245ca99ec0bf0bca093299dc18503123bd299cc08f011612828edc42123b54cde9558ab2a66b0f0405f85e508094cce38a87b2a66312a41e08b12a65f18b431a9193a3261b1218bc5f104420c5a996c22522391d0e3a18288a6570a94168532986720c62993c34b0d914c96789818b1c514c8e19f86c8a6431bf4370531f810a128298ec5cf06ed4c6e0b193198792133c26053178d82139a98ac7730f2a1fc422182b90cfd4c4e1d18207244b489420a52ff8cae4bfa988c5c50d494c3e05280c8a61b108c982530b8cbe11fc984d30109cd4c1e19b92caa60b132c97fd1df2236129440b92fea607062427353018f721edc8f6910f22314bfe2ca86b0a5fb14fc1bc8534a5f7468c35352f98366073297bc16306394bd61ae8386a5e74acc40752f18bda19ac29e8535041a1622977c4cb0b8a4712976cfb51f560ffc6eb52eb820e45c2974c43d1d314b9e3fa867b0f821fda972d1ed0f2d0dd62e7837522814b8e19882990d661fbc40b52e18f6218aa96fc0a301854b768f687f8a5b7150c33e52d9899211fc908d1df24214b5e264848923be1fe433f472f8e5e1b8a96ac29906154b4e05180c8a5a33f247de86791f090a1e371872f050d46068c09102a59f462435652cd8b921ab2965c22122394b2626783eea3bf47048f691dea58f193c16852c5824e1c1c36c52c3879212ea960c0a3241d4afe05180c4a57b0a341458090a577039c06352b98912131c27252b7830e13a295ac45b093d4ace36e84e4a28713348a152b19bae06346da52af841e0752956c2130b054aae21192a987821292952c441253f1dcc3d6528b891219ea92bc6e30e5e0a2292ad1410a321944926c20f039948ee07280c6a427132c8ef5195843216728c2d01b0a42437a8c0d06f0cf243fa8b5c35d071545a609f917aa22f048c09286d50db1441e241867a902b00e492b4809865a445a401c21b25492006029929e8ffb1a7c88347fb808a45a23fac66124250c5e34e83168fe7178c8c247ed89e24a2a34dc6670d351fae278923a8fd3015c92647e3855649523edc5d923291f5e02a91808f9711548b5450389de140a08cc03b023114962788524838b00f40e241c7807a071a0e1c03d03850dbe01f836e816300e405840b3807202ca05ac0390169049e02681268183012c06041dd809e07720efc04f03bd076e02781da83c3013c0f0437f80a20dfa1c0c0510701149e27885268f2720243c947c590121f12374c8150dd11f0640a87ca8e232054388472d8fc61cb2391c7e30e451bce3f186f28f171f8c3eb47458fc61d123bcc7e30f15005e3fa80168edf1fd43b7472b8fea1caa385c7f50e151bfe3fa86fe8ed71fd43bc47358ed61cd238ac76b0e291e763e0879c8e271f04389459d8fd616723ecc7eb0fd11e563fe87fa8e971ff43a547738ffa1e523b4c7690ee51ed63b487da8f4f1da43d3478f8ed21e3a3bec7690ef91d9e3da87d88e8f1ed43b3472f8f6a1d1a393c7b50e5d1c963da87248daf200c36b46d590021b52375c8010e4d18ae3f9862a8dd31fb431540718dd601c2371c6e900e11b8637180708db31b8403840178db2005a36bc6d7002d46de2e984f1236d1eae1988159061618a4186859b0c4a165c359881710121eac256450589de1412283c4ef0a0d0d8e02c8362a50f014c943527f89f649fa938c69d24e1494634e9250a41f014c907524f89f2493a8d0c059234147de34e91f6a3e71a748f9517180aa45c212dc20b04b5474e27b91d2a2ff010c8bf517580b245d2953c5e1235945ce3509172a2cf08248b34261815209828aac69d22a907c602b81f08717) (ReplayFast.packedGroup 6 0x34e46918679195951d6a428c4b28ea311aa42d48509c6138468d54859a22137c687548389ee13f410881d0a90333f421e8d22a8ff109c253547d89ee13ec1bb547b8ece1b8aa3cd233016151de6918d1909c63152a3ac4dd1889519e0219466a8e71504a38cc6f17e20b04655546f808216c402383f6a8db18e432384f909fa022c0f882eca8d71bac36c5469841607c2a33c101013e46c2a32c4f709f2518e046808b0b0551861db861128bf03cc20e51fd82c2057401a495d821a0592165c04d059636d2457c6e30eae458a299c59f0b4e09ca165c0511c3a14cc6fa88af0c9e19444c28e2b12ba0eb41d38e37059638524aec6510c9e013c6f080511c3a4f2470a91fd1c6e0b2e4ae8ddb087a0b2c6ce49858292118c1d5849c915f013c6f08df50a66014470e945b1b3a22bc715814908c60eac24e91130c9a1a3470a82d7130a38da457d45b1b3a014470e843d1c2a0e9ca2d8d9d0a66014470e911306ba4f2428688af1c6d47f610691fc92bb19e4280895ca7930d741bb48af8a6637d433c88af087a0b0470a8ddb0a260dda4c2cddb0582140444d4533809e37840288e1d17a214cc0a484630756127402a82e505ba1a4c297929488df11ac237864a8a67013c6f080511c3a2f445e7853308d611bc9e4487d8dfa0462299ce2b009e37840288e1d28be14bc2998e3705be07bc70788131bea19e443e83331309517e0278de100a238745e88bcf05ca0b74325869186ca0e3a299c52f0a661a42a2ed1712791516e0a2917ea8b306bc0e654578416084c29d5455855619cc175532d85624cb2a29c51d04224502344c6650d12192aa28cd791fca08c4815544f81d603cc1f9544d86aa184c1a8431d82c6133c18e54098912195ca0484e6a897038c96f54498c16180c2dd51bd8c9246f23fec5b9044a089c3fe5447884e12b2908c4c909124842a22c66905d5187e97d86b08c3b187c2cf861c8feb13c43fa4dc9832e3722a21c1470259442632484af096e442418f54418d4a4624954543f8d9a1b123d4c7a925514ade35292dd0cf512a620783c10bae170426486a5101a2014407878323661b7420292b7095150f626886c8a5cf175c278854925cd50ee3e08804a87320343ec85f6a37b130c1e791bca86f10a423852418dca4902974d0d125d243fa9b9c6a126e550d60f882e8a867035c14280b124661d02a18c5610bce1852a17c5e923e550b610881d4a857158c34b542989924b3c95454278d3a19bca12c2a30c95508e10d8308a84314fc13c85f8a83f19cc325541d8c7a0b3aa0dc7c50fcd50661db841ca82f153c2815415a21e1acaa09c2a902360b42a08c5cf07de0fdc8a080ed0af215dc048540f8c761a5aa06c66922dd502e19186a6a813448435851a7a34e1ac2a03c163280b10a498c5403899a1a92a00cb0d16ad4ff626693fca7ff15f40398090a7fb132c4ea53fb8d1a1a1c32553f98216042432553f7843e07ac9f7c5ef04dd4f2e9f786d8a6ab05249e543f98b3e16b41f943f18b064d542c443ed87f216941f843d987da0f642dd401380260dba9fac11905ea4fce3ab8702a7e314840ee53ef8dd6076c11f80c28a5714ac1c453ed8b4e16e41fa53eb80a2013478453e98bda1b229f3c4e321fd4f961cf8814a7c7021424f53e181da10729efc59f0b5a0fd29eec48908fe27429edc5f522054f660478087083946ae2e091aaa7af0e6437253d585464eba177c6730bde07bc29b42e785de18f417353d38a120dda9e8c10d0c954f3e108802f02060b2c392c50f03a1118623092f48e4301ac03783910e411bd6036806b00de070c39287030dea4f3608c800b01614f2e231812c8e430ddc27f81c50e421bc405a53c985ba192a9e3c6f101614f162888376a78711b41c353c1801602ca38ec1df0dd61c729dfc1ad03bd45ae1ae916b0ac60dda379c6f301654ef633686c4a777025406053b9a46602ca9dbc09d01c203129dac6470c720bb29d9c6b3226a0c229d8c20f03a146ae8d586a4a75f19a4174534789924d1a9d6c4cd0d514eae0d681c703be13fc28f8584a40b011c90253a9899a132c59b53a78b161aca374c6e90fed4e962f1821d230d4e8e1d08d168f1b1d9c3c64c7d9a0231f42908d20a7431b8c3b3855ea73f19748eb91b50fd545ae1d3916aa73b1e5440c539b835a070a9cccbf1058631ba9cbc5c50b9227329cac04700820fca315c4cf0c550a6e14d81bd058d4e4e1bc8406a7231084221538f81c6031a315c62b09b11c2608c86fd0e114e362f186b2a71706446e5462b899e18aa9c4c2ab05d54d1697291da8c5718ac4ec85c91672249c49284c523264ca49b786cd2712057c0ad81710b4e16e41128b4d101a203c01a923f0dba1224272840b07e60da41b8837306ba2d0497893450a054e26262910d13b14ca61559328a70f11fc27346f38de61c029c2c6570d690c5e1a28316a7074a4c88e53818cd24d3a9bfc2ab260d4df60f782f0a6f7041c09653798c461654252537784324cf29bac6b70b161a92888c21d22214dce155864aa6e3195c9ad47b38f661ec4895881d26654dbe155833522394d960e08504a6bf0564903533586661ad2999c3310d6e1ad42cb8625062144e61999138a60b108c32b9304a3a30c8c89651398bc61ada616c2a3258d1a26344853494930cd41aa462b894618ac26c49a78cde))) (q (q (ReplayFast.packedGroup 6 0x3b1e02b81ed00693afe07392be9a9b081c600c1430dc92ffe8b394ed0ca20dd2395c0e525bd06ae39581ab1dc60e7477483931dca562c24b4745a466550a395c1ab1dc60e7c777839d25ea3ba20d9d2f10afd06ae1c881b31dca0e6477783971dd206ac757814f2a8106ae1c881b31dca0e5477383dd03563a846008bff030e06246d28ee101ce4a2495d841d0bd609942dd4721839e00cc9e244578e8a1c6a0d5c1b31dca0e6477783951dce0e5c774839103561444108845688c3053c078920483bb199c23d41ab83663b941cc8eef072a3b9c1cb8ee9072206ac0ee808b08af3bc4306868f0b1107760d98ee507323bbc1cb8ee9072255020d5c1b31dca0e5477383991dde0774a30837303663b941ca8ee707be353475f80471d9e08c439081ab035a3b1c02b91fc83bb06cc77283951dce0f6c77583df1a9a3afc1cc8eef28c23b3c11893fc83670d74ac683df07b6353477581b31d42115c71c843b29e906ceac683db07be054c0c0839100d656341ef8d4d012e02cc8ba851f0de21cac0d98ebf00de562477483a51dde14bc76381ad03ba118411f82312b1e3b3aac4c3dd27920534ac485170ac61282ac4c14d22261282a7ad4f51dd1454610991508a5702ac05485ba88af0e441ae958d17fe30040d984571dd20e9477783dd0a56040475f8059008e0f442dd80a9006a06ac10f958f1d9e08c4230c35d03661c8475f445782020d7402c8047029a4f242308387023e0f441ee84570ca2145c325852b054e56242dd54f5a9ea3bb2ac7c0f30426184414a558d87223b9c1d08ee907463bbcac6916b092d56361d08ee92b17116c776554189424bd63478ef08a270a9c01a41b386ba06cc77383a3278a3bba0d9d58b06ba0164023839118022ffc1ee83db07a24f249e285131dde0e94774846125ea45d422b864b0366550401a810327a20602aa0cc0117fe55046d280a50b7617bc95d554181262ffc6008eef074a3ba422b864b0a3e353405d958d015216ec29885e70bde3b1c9ec81b300da01bc0e682b5059238e4aa086f10dfe1cac08c801103ba090476780f30529563605685af0a6e4db4a76558b86ba4f141ef8eef07463b9aac4c0a90069561e2e685baa457051c91555858cda49428fbc6cb23ed560e0af815b236156060728800aaff1224266867f0c461102abed1a90bf555ee319863b0d294f8e1d4838884eb02249f1426d84ea16bc13655798bb20932512c5f10bda2892abbc4f10ba61f72abac56305dd55ce19d82eaaae312fc260842909b555be36885670d31558e0a39563025a10c425d556da63a0fd2ab5d1b122260d7432582b1006955a6406923f0a0d559e155833505d5559607192beaac7051cab0d4d726f61302aafc42909a212eaaaec7131039556e31d82eaaab318d41755557869e1862973c66109064b9aaaac5c1281547c68f88e80aaa738a487483ff21b555462f38534aa9f45c4a6b864aaa9b11b4096554b8d9e49423d2c6e70f4a1242aa4d2332a15551e2e58516aa8b51ec2ad53d1821e4f42aa1c0952a8135b60668d6caa830334059553f8b9e145aa9ec1ad03b554ee01f839b0dcd54e61d58090aa6f014492055358efa01c2a99c6bf09b154c6345868527f154be04b950caa5b0eac0a7845b093154ae9eb95298de202caa93c09701b25496921950caa470b0417e552180520312a8fc0e701895476381875705f9546e0a784a0aa330ee4a7455178ce61612a74c14f29d1507e01781f1055e507a296c52d03e217ac2c355158a5e0eb41c4551387660ddaa88c3ad070d4db6151936caa1f0ec424c550d81b202caa85c09701655426063833f09b5541e07180c4aa0b15c42e58616aa074fe4096550185b60b8c32552718d9649c2a7fc3ab070d53f638b81a4a9f703fc096515984224562a7cc66f0d8d4f5e02893d6a79b48cc9e6547985f64fd43a8800b28f153de9fc94dea9eb0ed422d8386a9e7199c332838aa9e3117ca7554ef876a052422f8498a78b0ecc9e254ed84125162a75c14926f553a602080e90121539e12a825f0b75539607c82c10231538e1d6852f06c5538628782d6a9bf052422f812c8dc71b8c3ab82f4a9bb013c1cc85210dc6536e39381dea9b3022c04783770062047aa6bc469021604b2a6ac38d071e022401680c2a29f02248a754d3867a136aa68c1f5035a071aa67c41d299b17341fb54cb874e4bd28a8c0f322a153260f8802b0185531e01f839d0dcd53165cb84e31731530e67184e319bd530605191b0a97f308c2718c20a97b015402b93b48f53108c3d454bb994252e62718ca2a93f527c62d8c9905862f7aa5bc0cf178952d61f1949ca96717d462254b197ae04f462354af81b202d254dc2bf0276046254cc4f709f22a5c54d854915315276a4e8cfb0736345aa56c60f0afd52ae0a0813917d552560709494a9531b9c33c875505f9529e06a94a5812e02c29d8c4f709fa4ec2a51c14d0941528606f80d11789524627b84f90cf25242a47d48f1541527ea4f8be3057a2f6aa4fc2bf0582317a65fccbf09c6330aa4ec3a3073e33c2a4dc0d501ba2e5aa4cc6e50dc21bc49e6c6fd2799525e68b84e31a41525604e80c29a27313c68984e31a39524e5f584e317d152465508a9b291f1504552548d8a023102a45c0db24ad522661c84df1949521e31c864509f213ec1c484769a47) (ReplayFast.packedGroup 6 0x1a9c40688050fa246ccb4b8b379672587459b43718cde0cf417481e9008648e48dd85f10d3a16ec1118253006a0d441b3817502e606a41b8841d07e95a66337833d2a9544461969110ad2f0564b1c569589a257b2afdc2ad2bf55a4eaaf85ad23e550be268942ead23483490e568fa5ce2b52a37c4fb09fa4854a3791fcad1b10a426884c2ad17011402182d4ad1317c4a1ec66d287959ce33b84972ce62c9a3d9c1590f66129ab43d217089e2b4c1bc9104ad0b3ef478b81851ebd5a0e10481f09443178c5105415a82a2012510c5e114415666acc912cad03426c843843d1cfd59fe562930515b159f61d884a0acf70de4b2b567982c64d22b3bc3c92ceb133caaf52e795722ab49738ad2ace7120c84d56719c56062c78b566facc62b14556966d899647868f0926aa3e713448f9522182424882b28c5610c3129be53e8a6f151e1084241865b2ca159ae51a926b144159a6562926b1559599e05f8e28accb0f24267960ba632485421784312c1616ea9cac083008e010403e94cf2729598e1528344acc3054cb1c565f9c123bdc0c58f96acbb278488589ca868b0d14965565b898e4aaab2cc2a3023a0b42b2bc5ed0a691ba632d86e9220d595602380450a39594e0a4847aaca30df4227564f88421142b26c3c907e94d360b18221269957d6afa880cac9719ec21c8502885b04ac2168110ac93158417748a989e222a2b18c483220e58c422052938cea4a4a154c2a90b62192a154c2a70551591e23e963eac8b28f40f78b4aac870474a7d5641884257caa10c12103ae0bc20dcc02b055a06e40f481b10b5a571a0f5c1eb284158fe334864f0d2d58f62e783f2ac7714041b756398996481a255c4cb095558de09682eaac6b19348a3540f8c66503ab19c3a30dc958c629f8369228158be4f7854113e958b63328534ac5718d431e8696ac53173c7715627abda28e2b12c5e50b39588e02b80590a79588604781f0a46b48d4209561f835e07c2b0ec5d30a92196429354378cda50dab0dc1530339586607c8118ac2f1e243b7836eac2b173c28c561386865702b08c1592379583e9be8388abe713c4af9560d855a06e2b05c223043e00d2b04d16727a9581e3278714ac0b044c22156038b8e140ab00c4f10bba1672affc7fb059957f6214864aabf70abc01a55f986ee0fb2883c65b220d57de046808b0b1157d6399823aa837505ca0d85f6abe719843f853438bf2075c9a155f18202047aaf7d3b702fd5676ace93d10b76088c0b255ed8be20d1c2c044518cb61142af5c03102c957a69e88164a2bf17348af55e78ce2493aaf2ceed031637faacdcf832b363b7281ad041207a10e481a51bd8846449e1e084ac8ffb1ff48de91c687d7194489343d787ae0fac2dd55e38b7e153ca0b941b0bf157862cf85ad07dd577e1d88376abbb17642fc55db8cca14daaeccdfd1f1a062c77551278b9e45048938516abaf01c43c78412abab196c241867eaba70e8caa255d1829a047aae7c059070a00d2ae6c1490259572e0f793eea6fb19cc9be55c98a922d9a055c0ab013e0fd2255c423095547be8f785b9097d571e137920f04ed571601680c4ab87451c04783b32b85474e8e981f0ab87073428b55c1a23e16bc2c054538b8608ea8d6c3ed07ea011c8dd51278392449a8a3c51d28a607323f2d1ad084e451a3eec7dd0fc9499e2f3861924ce493aadfcfed046e3602a0ec62d283956f60f782e8ab7707bc33982e8a84317bc13794210a6d56e629f85f8ab6f4b4c06480a5238d06e610f81e9037156d61779105075a468418a84c0a37f171428242a98c920aa48df84c2ab6756bc8fe84bd097e10c4ad8c3cf006956be21783cd0975565e10c9284a3cb17bc17781ef0a7e479290cd2fb100a165cacb459582b21adc35a85970b2a188c90c5511a20a544417755ada262468c89c55ab8b3e18b436255a9864e086413f9131250a1cd639a8810a5f74bec35955a7a81648348e8542385320c84a1153ab83ea4eaa88bc04d222d4ffe2bd93fea8231934a0853838d424e0aacec5b52b3953760fd94dc8d1313e434453f582764fd2949c6a125254a5602c9294a6b3050c9ac4d4d874a3532a0fd1cf283d569632b861e8ff708243fd55898cda5622060c21301812ffe0228bfea457015491554e5827653929b6c4f726d914b6106852ca8df1684a3753f183f64fc28b5c3b322d5477e26591dea5b7196496d472584221c92ad1c14529f54e6e0fa939aa82f16fca0b546d829251b23fac5dd0fe950c62e59430a7870ea49e153bb819a4eeaad0c20f039d4d762e0935ca6a31b349a847ed8cba1fb23f5c65d0fd51fa610587e88fc719a43f147cb86c21f2a165c04b05954f261d393c8ab3f0ec4a3e53e98cd64fa2639c5a318e545d61d39174a2cf01148b3559da7a202ac0b2559b831637ca289c2a90a2546e68dd82b32371566689588110d5147de33191f6ab2f452c18455958792133c25f53b38b1616449d955938ae21b44326922cab2319cc29e558d817e179419986b310361cf43c1824f0b361022ac5c3b9094156262f693e908da14f2885d10503de442aa9fd53f06ed55061d080df0db153d61da849ca6b319e417d52f58ce214ea94ec04d026e1b92777c1cd26b2073a772c08f011217bc2f382949dc7193428b40c18c0a0a52007c00f01813b3e11182692539)) (q (ReplayFast.packedGroup 6 0x19d4214867705462c641744b35a89a0fd258cd5ff07924c640b6816706aa0d4436986130c120fd2408c803037a20444578ad8902306f44088b270cee125c58c904d152a0c8c14c86a9166a202a826c2b513ce120c21083252d56413440587730f2a2cd4221910705423d0e10393f499c3054c98c4b19837a19dc4088497164e2c6454a8299166a202c8ea4b358cb6120c21087952be61fc48838b5b19c214fc19682ef14892c660de82a310222c9c32d8483084219dc24b8803079213144f383252d5659cc66090771016201436987f1065a452c1838a451e860a3c58c83512ac60b9a408c1bd228e200c214931902a62cd454a832305320c3c895881123ab44c44f351478436279a59ac803037a10a498c86750cee0a8c1748b35100a2c8259ad14b1633054c4f395ff243a059c196835106aa291414786d29007200c19a8803037a2cd41558b190846132c97f84cb13ce172418c86a502a65a944024b198cee125c59e8b1909064dfc51a84d7066642ea59ac803037a2cd259bc5db0a512cd633a8b350846132c97f84cb13ce17243528805236649ac5824b3585562cf44ea86570b92447c9bf8319042e28d42f1833325f61acc193881b150a1cf417481d72bfe09240b391d494df0c9410d85c924f528fe1478350900706f451f832b067659fc0de8803037a132c59e8a350cae178c359881723da5aac9fe4a3f94de06f451f967e95ef0cc4191829927664864a054a3f837a2bdc51f842302b24bfcb1c87b1101e2c86b5589e695ef06f42658b3d066241ec19293fc94df06f426c4803947e108c97f89e7148a0cb44014a3f967a275432b8331115317249ad41bd837a22bc4544a2da6fe4cb40f848af82c635fa454c1bd068619bcaa588a905564dfc994932d2332054c0ad82e903ae53ec4578a2d03e228fc2e086a5101620141b891b32c722c6251fcb391646481c1b887ac945b022cb1b48af89964ff45428b37163244c41b8880a915306f41a182ab0cde19dcb4c919926de35fc983932d2b82169c2d98227261e054c0ad88a9115e28b42e086a5101a20143ec91b3240e59ac51f891715ee27542f2827f2b9e56e429a4a3f85d2075c59b4a2d95222c044f18a41064e02fc3158dfc915f19bc8b782e9025211b4aff936d02ce0d4410581f1052a022497848a9837a19bc1a182ab1afe056c983936f261e089c2dc85a72b824cb4b4c9239098a132c9fe939515ee2ce451a9383252200d42eb80bf04fe22a4542965d064e0dcc6f283ef2cd2506492a48a9a2de19442368b3506ce0da4af14525840622ba0dec33d03790fee1e4955e86e3196c24184210f321e5422792fd220d06f61b896a72d5a19bcaa583fb0a4a56242e088a9118226cc5308aad14262ae410c83272262175c13f80bf0842120c32d880d10161ccc39e87d90f321e54a298239049617ec2fc8451089e575406c81bd026a5372454cb2110161e643ca88a90842120c32d9107089e14fcb3d48a994fa497c51643fb8cde552c29295890b824b9c590880d101620143e887d90f3219dc24b83fb14de1084241865b05321fc44548ce1065a28fa292c66f2a9619dc2f8852503de56f417791052a2218d415682af075a532c01695c70b4e451c2c482e7011604b2292d68f2d4617042928b21a8162bc6b5589a08a4b170433b8497101a202c40287d10fb21e64537832305325abc1fdcaf113962c842eb821b0cb21524abb85f707f61492b57c4210906196c66087f0ad47278c5488b2316ae5aac14c96a2ad5b50f42d69674ad4f0dc433782a32d4e59bab55c32523915a9e151866f287a16b4174955f2d1a05bcaff56a5a366481aaccc3232b315a5e8d9926aa62b4c442acd1892c710eee10e832d04910dc6b4c8371067a0eecb5295890b825a5c21184cb23be1a943fc880b100a1dcc8d984a5240e1664b5384830cb6441caea8443262a1564b54c0f927e95a9e0ac8ab8ad4b0cf41dd84d52bd95a8eb20880aad43452c9b1569f82fa060c04f8164acbb132c9fe8b35146a56a454243bb87760dc4b4c95892cba17042659697958a28d492f8a84acbb56242e0965cacd3131405c91bb07ed5976b2e86a4ab87570cb2a8090ab13278c56a8a911482172492fc32d2b4d0eee1b896690cee5a644d395ed0be219bc34e82e905ce18d432382ad00aa516cac4812908da117cb4b834f05160a3492f80910776169cae38277014656769db817a877756740be817b07c6570c1f4857f07755a5e137826d06a2088ca835669ad3207bc0eb8b37099659a43d8880f0d4a17242e089e2acd35a5cb344b3793aa2cdc542943b22610dc61b8969d854619bcb4dc33d2cdf0ba4a7dd5ff023a53ec8b751cda6ba1a928cac63109ee459c1674371854619bc19e82e92bfe046c08e916f0d3a0dc48ca84f70ca24db4aa7859f0b014656b4c935d2cde473456289b3155a2b445099669078213bc8ca87aea39b4d7419293fd13aa278c4e089df131e1a942ec83c109de08748e6566fa6ba1a9cb2ec80d100a1cf48d996692d2e275459c8af7146a086c196827f26794db634e8651059e553c0e493e923a50dc619e82a30cde0ba4aff811b023a45bcb4c869d26465534234936d22ce0b3c318965d0b7a0dc2b2ec66f067a4c8c15182e903de075cb4c969b08960a8c337966f064a27544f1965d23be1f34b0e569bacde) (q (ReplayFast.packedGroup 6 0x10a4aaf90f326322ac45738ebf2252063c71848cd919a2b4aaa2d1ed2d794c2656984cd09d21ee4466d1ed2d7d0b1656984cd058a5afc40786dd09d22b4cb738ae7058a232c57286d12d91232e26684890cae4c22162d6e715ce2b4c26688cd119606840d182c5081655142f985cd0da22b9432b930d15920f2426783ef136e0da4886880b100a1dcc3ca910f2afe4a2c8a39312aa8b0b14b648ad2858b2b4c0d181a12dce2b9c26688cd11965bac33b96bf0da22034402880f15c61f6488786dd0b8247e4272862508fa121caa289b70baa17dc2a9853f22f658fc1628a64add72b4cb738ae7099a2b94b74c4890cae2c62b73cad3099a1b3c3668ae315ca17042449403101e1b742728ad30d9e5b22b72c3ab07155b8e3338696adc30cf422255e98a5657a2b6fc02902595b769919494adb7041cb6cc0a302c95b5e36784d8adab0ffc78856d3840e4902b68d3b71c0553e619e94f8ad9f38d40c58f20ad9b17843f256cb8cbe47e2aa2c5d50b8217ec2fb820501b65512b64cae3081e2ac2b63c40f0b825b1627286c10d495b0e3348694ad83195c35856bf899a5af688689b6ad77133c56456b98d6e5ade8ef8816ad6b108c22156b387925a32162d34b064e0704162880aad63109c95456afa37e1f1c98856ad864a427a2cac3310b29413627b904ca32b191c8ca563b873e58eab53d6952a21457e34f915ea6b3081c9ac56518b96594259bc65d166d4d962e39364a797013c9e5556b80b255aab52c5cd0c2d595e335965694f7056453d56a38846108458f5393a7264c4239bc21d0e6d5a5e2a7967ead1f158428c53938a864e4a98fc089263d5a1e3ec967f8bae103c2fb473f8ba617da29bc5ed0a6e595c0eb8379049e101c3c2873ea7274b7494547378bb2103c05f873709ca075c3de853d0f064e4a39bc0bf09ca093c39b87b68e0b1da43828118acf71f1c3525673881e17eab35c48909c959a61199432aca3179cb284b19a60213923fbc7f90fee47b48878b18acbb16b41fb51358bc250223d5c48509c916563d591350b2947c68f890c0ac8716942d68616ac6f0404ae845398bce14e22b4c5690ce2179c1c18534891b4a448dd848d00694dde13f9376ac6302dc1e583f4ac4b16dc13953438b9e46ec9a18034ac370db4920534386e60fba182d1ed24120c1435447db84fe4d0c3ed53b3a7664beaaf1c113059957069698e31096638d2a6ec5e70ce2158429a54158792133cab8529f80465372906c309241a1ab24e0c5e71381163694f858d0b265054352541b8a9e506a162c74b058950be367942eab63573c29e5589ad2e2012a7dc59f29f555de2e086a4a9f74f7c1fb83af0839537603b811ea8a7021414a543782c60c64324931aa83b0524ac541eb843e07aaa0cc4d127d14e9e19392fa9383172c4e0536d82a65012994c4d114414b6e2689436a547086c19296ab241a0c2294fc7ef0fe2205c4058b18a443195c8fc46e988421ba2896c32d2259413627c857f1a7133868b382ec96431084b18474d83824d943a682c6960b0cc4a1147e18bce19cc1b84505851e1f8215bc54325b60adc2824af788864a7c2524af18b7209ca3e1d14b0f852ae615182e8939750f42d6955e9383158430b48118bd61a7c2e6966490070c94b4892cc8e23069c1ab46c788a21eba25fc15909964a8a228c3c12c49111633784d50d8d06f6147826c824b3384188412388461eca07dc811066a20440de80fb0246195c195833b024a284c53085e3209a1aca092c65715ee28042f186b3102e47b4578412395b22a5419d8a4524be17244f340fb837a200c40880fb0cae0ad41958677097e112c2108483092e1ad440c87730f321e5422784512baa441c0288123024a081c26d839905ea4fd487f8755088611141a584c506d200fc1a690350dce036c7dc44bf837a200c40880fb0cae12fc40b91ed0e222ae4b5589ca8e2306f4401881101f6195c25f881723da0cec40e871310361cf4151832b085219d438885e313824c640a98aad017e067409082ed03ae093c10c89b2938347b4b5589c09443133c96149c18cea10a44e080bf26321fcc0a98b048e23284cb55898e897f0cac359833b144103ee1958ad90676291410e871116422c9c2418421056a202c40287730f2a452caea9107040e12fc22193f501f203ec18844bf898a0f2426d84bf13ce054c90e4711843a1c445904b05a4420672388c2a3100a1c44406873d0cea10a458280bf0bca093c0eb82ed0242586c98c52ff8b96450297ec1e905d14b9e32495fb079a130a93dc80b0ee6110a58cd3a70d49204640188af0cee2c6424b88110cae200c97e927b25fe108424192e706620ccc5308a1326da4d2c4d952e7899e42e293dcb19100606f497384cf24f54bf64088b190cae4bf497f842109064ca4198833314c2284c4d9913126db202c4028799221e5a1a994c4830cee2c6424b81bd09b642ea97fcab915ee29f297ec4c5037a2c6440192e724f70a8c316941d05a25a2cb2182e700ae06bc93d52e785462c64b37527b89b656ca246d5cf06e60d9a179c48d05e619fa92ad5af2b6212ea58cc803115e2c6291cc161079e130a90cc1e92b8d475655691478bc21ac258cc803099e200c40881bd0cae2c6457b8aad0bc21ac4826c81723da44c44d94b1988522c6453083312632054c3ae89a09633) (ReplayFast.packedGroup 6 0x4a1b8c24906230cec294401381f61944124831100260f1427683710d711c162e094028d73133424486b90bda18d43168af9067a13548859699146e2d04196873686e313b432882490622004c1e286b9099a193c268849709a212242f686350c6618b498c84cf21fa1afc85c832d0e0a1eec1b895bd145d1c1624490b90c6a18b4273818f1c4e56f496946b9899a17b43168ac709a22aec1b8880b221a26d2276c31104920cf49f443c589120ad490884ed100a46cc1e244ed8ca20c4426696992399004e18884ed100a500c2e08a3f09da201426687b70f220bfc24482b50846110c27384e50272004a276d1b309d90f16266842323be484cb1c84a50f72202c1e284e50ee61104221839b01f204e4382836e89db12242668249062217b432886350c5a0ce418c954b02a64734903880b101e28fc1b886dd09ca103c57c943d15e50c4627686510c660cd4570831102a605643a143118ca213b419a8ae106561ae2150c489101620143b9879522960c4431486250542110c9458f430cfd14a631a862d2b7913b632882490c5a14a45708ab903de293427680fb15c6133431988052366452c4048743a6322d12276c6510a522b8427681530d7327bc2c6d6912d5514a6276865104920ad431682ff267e45ccb3c9349149a27bc2d78b4502a61724265858d24122dac39c87e70bb21f6a276c651049218b42769679269227bc5a281530b92108c26586a5100a46cc25344ed89da2b82293c6050b7513b61968ab903de2932182c4cb241109264a984ed0ca22c1c1248b6715b6195c2f1832f0d66205c8f696ab13d10926583895309da194415a862d0cb2177c07d84cd09121ae44b1895f15c208741248ab903ae0cb418287cf0f2a14a4293867f0732153456987bd0e7a093c05f8b0a860b1cec3dd919726d6139a124c65109da09245838305167e03ec4a985f3099a1ae4570834b069a08fc15a8633099e4c6458592d3017e374c6f48dfd1be204fc0d1820322c60c943a146b98bbe196435c8489099a196415a881b103220743e887730f2a1b74945867f0a9a152c5b18ae715a52d8e028804f166d2cfe12489530c9e1b4a571d6ab13dd0c16583895309da19441828ac7167e2d1432c85df065e2d8c35943058ca213b44a98b07060a2b8c07d4b078c6a18b419a8d7f157228b4aff820b02ce0d42573c03b007e11222c6c4cb0be603ec244921123be06840d187b92572291c00943bb8c664c6a124c249066a0eea2acc55928050eee124862d157228b410583528493254c27686510c5a2b9c1dd8b6715b6195c2f1832f043a1acc40d8ab90e7a075c124827906a50eee4a984ed0ca20eec57080fb099a0ccc8ec85c913690eee328858d12a62b9c276862d157203ec0eb85df099a0d4c13c89ef221a203439e83ba8b1b13b410e8651065e475c40b91ed2d5603ec2669134860b132c2118b6715b6195c2f1832f0b1a0c143594ae3856a19649868ae295cf254c276865123e62b9c58392d695c7258c4af8ae2a5af27bc32b930d13ad2c1e10e832b0b920c949d28b07168947ce07d84cd12a619448f98ae1099e5ab44f751f381f6133419584ed0ca2195c2f186b3102e47b4a01910d0b2244d64e185e30cae1acc40d873d226a067c9a0835896c7205c8f696ab13ad0c161828816960f0cac4f78325097d2b9e5709305158d254e4a980fa95cb0cf43624ae38cb2122426692d723be1ee43fc928b0a9a152c569c4e709ca04fc06e86e2947f194431683392a964cbc51f8b408ecb0ce48b985af0d91004e21184cd275a443490983290f5a1d943b986ff0ede110c22081190736004a523c423101620143b991b308824aa488a839b082a0f14b0b4a3facf21afc31a863302c6471c2dc84c289db13b407d430589960c12276c65112a613b45238a4d099a194490b881723da44344c844ed92a612242668651147e19644ab8ad316d60cec1478ae31016203c3ca86dd251614fc9b484ec95c744344f744ed8bd613b420585cd0c312b4e327833b15a61b4c465819f06a92b4e19d88cb051e4da2564c5eb051e186251fc65116ce232c0cf8657099a0cec55e8a3f16192af62e086a5100a443c8fc49538912133432889532d322d8c2e086a5101e1b74272840f160d2ac622f849692af19642e08549256d254e3289699099a18d419e862d05d2075c558895312ae196424482b5157a1ee43fc84e709ca4a2c33f813f01ba152c2a686e2957b47b48e64ab18b825874a1d86a494cb06840d186e2942f0f04b6649b78c6a18b4b3748cda8f61572162c2c515a6133498488cd142e0cac4db8ae71592551455e49b7919a0b1456984cd2616232c55e8ae52d7e199c406880f247e1b74273847d27021a5434c8a650c9a14fc56d9365136d285e4669309058a2b4c50b8ae315922b9cb5f8805221e44a45584ae3858a2b4c26690c5157a4b64b5d4ac9ab0a5b2250bd309058a2b4c50b8ae71562103c57185e92dce2af48f996bd15915b9e4668ad3099a55169c395450f71285e56996bf100a443c50b48cda6120b1456984cd119a138c40b96e7099e43f488096eb218a285c19e8ae6942f44e419d8a16add706240c68f6329e23c72b73cac915625af62118ad3099a51042e489b6a6132b4cb5f880523664c24564965b15614c265699309119a1ee48a18abd102e0b1426683c9099e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cde1628795251614fc1778a0c862347f498c430d8e6e4dfc188830d002621c493b430d80260c341888b09a4ee20143dfd14b221e0cc43df431186221cde39b80130b8a0c34a018805221e2c243278b3f06621adc89485e314512cfe39b80130b8a500c438c805221e21c2188c73700261714a018805221e2c24188887190e20c32188c3250e6e004c2e29403100a443c186864f242e0c444f94b098e6e004c2e2830d2806201488791b3099a193c9a99139115e35fc51d8153240d292e8d186b6861b193c525830d13f52c1e0098af38b8a500a186c73700261714a018a4b0c9e1cdc40291b316120c3435c43bb88fe4e42186caf306d220148a591b30776292c32785cd0e6e13345838b510792054c4c38983063a133c57683ef07ee0c9410d830d1d7e05a46fe818f1f192c2e0b883ee95e720148d98a4b0c9e1cdc5798b0996a22c1eb2d8b1695e718cc35c931b02a6292c327880d247e004c2e28507037620148a5880b0ee61cdc2668aed064a086c18786292bc6111a39bc64f0e6e292c5b047378c9e2c0c3278af30e6e290c188921716b11cde3278af30bc21cdc56b832f0d6d1cde32780130b8a4d4c457833522e6290c59d82170e6d2be60a9821b06620c32579c81723da004c3279311098a25144a184cb16764bdc56b8ae3ad5627923dfc6b70d6a165c3df4adba842114a563c21d08a1294693584cb259d293619c954a94975a641dd47db88421f6a51fc81b22711c2607b81310e1128de19891288fb711fc22047b38e461d521ddc7b300261f6c2df864f0c660eeca01931124ee13148918163145f2b5c4a9c32513c90eee1dd87db0baa201488786b70f660cc44578871a42e193c16291390622286a3d9c3bb0fb6175400985bf0f66193c59d9403100a443c35b87b30776193c89c833114764dfc566480982a6448a3fbd6ab13ed1f6e009864f0b8a0eec35786d316ba500c402910f162644a41dd864f06621d0c57447b38776004c32785c50f66132c8e28b128f670eec32785d523be205c35b832b00261714265918f02a659b421186350f660c6455a47438c6a18b452483351afe059c3a147c18cbe4c323d9c7b307751e460b683f4897f175435b43bb8c9e0eec25f8b028d8f09fcabc45378d824e1a25fc3bb002612fc327863511fa23ec2669311100a46cc19e8537156a0c640a99639063a2bf229bc0130c9e1334988880523661f049af8afc8777004c2e2864f0d8e0eecb368b4c877714dc32786c707762ba2363c5370026171425f864f0c661b1c3c88ad70f764ca456047918b8a59b456646c7897e14dc3c886c7002617143278633067245cc10b87db0e6e4c6c59d47db8bae004c2e2864f0952103c1dd89db280609fcabe47918a6e12fc32787912cc62b5a3c8c64f0a6e004c2e284bf09521eec9a98acd2d2a2b02363c64f1436193c00985c50c6a0ce488e85af148604943dd8a3b287a28ca29bc64f0a6e2d740098791043a14dc2e284ef0fb61b1c93547db897e193c59d87c18792133caaf86350c5a5a6a3c8c5370026171425f864f2cda290c59d969506222c944f28b592d5620143e085410fe914de00985c5097e193c31684cd0f221f6c2eb84a9081e500c406880f0f061f6436e967f09ca14fc2a0847d0fee02fc196821d080e14dc1bc8b4925b62cb23fbc7f710122944519833d2831202631a862d068e5a54ade8b2c8fef28ec1778b488fb71e4426680130b8a12fc3278b2f0fb62954b4a91e116991f6e3c8864f165e004c2e284bf09de18b42f280bf065a087419e8ab903ae093c39c91c10fbe49ac1de967516991e4626680130b8a12fc327844b08fe125c3c887bb14aa0cb419e90b921761ef626784d48f77103ca0186c122851e4622584bf0c6a18b41a3966e8e8757fc55c44bf8c9e12fc5a88b6116ea12a458b44bf8c9e12fc1dd8aec897f193c25f832513f512fe32789fb0c9e2dd43a18a59065a087425f8b510c660cb498c81530b191d0e3278743099a2d823a1c64f002616fc1888b730c6618b4356880d100a1f448a5833b1572075c8db86250e86086c4fd4743861e4d8c0a9931916a11cfe2a0873e8e6f13bc2658451101a4c42092c4cb0026108c2e29440802718d4009864f0ca204945b6833d0c5a0ba40eb969916d21cdc5a188af0e862b7c406880f16121cf436e85d70f224c8c525832d043a466a3c8c4d116a62ca420791428e6f004c328864f024a2db4b4c8b690b82132c352880523664aac58441258c9e004c328873716861d0c402910f115e2b7c19891d716ca0c4452581250f211d0e32780130ca222bc3a18ade8f23193c00986510e6e2d0c4578adf0bc61acc40b91ed0e875aac4f641258c9e004c3288737168622bc56f83310c66189432e8b650622292c10e91a52266049239bc0130c9e194439b8a4b23be469239bc64f0ca2004c265842326a61ecc56f46b98c664c621e2d1b3229620221b8c5eb22bd092619f954a80270f1407d84cd0ca2004c88683711321004e009865701f6122440587950cfe4a2c266877315ce203c36e83c50ca20ad4124887109db081c24484cd09ca0e8c56942498026195c07d880b0f2a4a2c29f82ef04910f16009865701f6122426682490ca218b42f183c50fee1acc945881b102e207429f873d23da1b74a01910d0b2216f42e084e50816499c4f543c58666) (ReplayFast.packedGroup 6 0x4c27c9426901328bc8db8b3b099e092c56b82990646502c92f880b100a290c8a589e50436508c187896f10111d7eaf68a428553004c34f842909a219b4154968c83b346dc59d84cf145e2d84521894502a626dc4a98713160602fc0ce91b716762c0c1258ad716c2290c4a98713128a054cb498b2522a6179405f821d136e04846de875f0e7a1f440ec824e9b7b19bc1258ad723a217a454941d98bca02fc1258ad7043a26dc4a9878512824cf40fb80db1bd22d641be87f503b2102420383c3077e0e8c88b4b61934e28ba4a2d1b716760f244f291b71676130431989b7128a36f454949b784962b5c19889b716c136f61258ad705324a8a4a2d1b7167636f48ec863b128a0f24ab185e9145d25166de91d9128a18ec324817d059e568c6704dbda36e501459d4945a3b2251405b817e928b46dc59d842f0862107c5928945128600d40e485cf145e1474a658b0312a61e744d38a43019202fc8f08b590cc20df42298dbd030a37328f0c5ed03da56428ecd1b726322cea8dbcb0304962b5c4a987b12c21469605b83f68eb71d6c187519789f213dc2c25173a4060692517ca2f20f317244f24a2fa0f2092c517507996c245cc5b0907916c2092c56b9187043627924a9c24b15ae254c8cb519b902607c28cbc9e5101e47228b9c24b06622b5a89ac5c10d4d41e62f08b028497092c6bf502f8422073a158c2b1044a0c7a125c24b02c62cea7f4c2ab1be7004c1674b479bee3e1c0c58ee0962b3bc40c58e028497279458a8b610b920ce44a2894302b6057c99680352376132c5a3824b02de35f4549832714a22c0a6bec0132655092e057932d0496279483c8327046e08cc5498fe9205e45cc10781cf0b4e0dcc1fb4b478672092c4f28b471be60c9c54982a5226a35f40b682d0a26b0a940b782d09be741e40b88d76968f27942e483390c5a18d4009954b068a44745498b5d1486085c193934b04fe57d258ac15304962c542658fea962b44a45814ae78bba4642125c32b128a250c1258a9300260a948b9935314860ccc5b0866f252645bcad1932a84972b9c581824b0656447a286d65725e214341b3424b93ca0cac10b82211486179405f82ab0cde5a645ae827f2262203439e824b03ae0ba2573cb6126fe0ccc5214ad3813e00d2563c5c523b1289634f95fc936f0cb44d38a4292df0cacb448b25083e10bcaf9951116b11d9659f8b6108fe2cca38ec0132d1517a619e916e888339e421f9080884b37440cb8eb680bf1bfc00b805f02310c366fa8edf03163e12150c007038504960d6871d2735004e18680fb024a11044db8425061a004c15a862d05424fa4573853f2cae11b48b742a180260c34579880f0dba20343ec864f099a17142128489056a18b4563896f0b0216b42f48765058a2b4cb46815305422894b4b8a4e85430cb41504ad395f65a5c5a3496f89a2139457d840f12dd2b1eb4a8afb2d2e25beb4c8b468543087426682a0900317a48fd4441867a1092092c12510020c3400982b5098e1224211877308820db42218b692422477c40281390f7246cc95c920701ba03e408c87010ef210542a78ae69003004c4058af2894f05649b18629094d1cbe1929273243912b60ac83c1158e1d7c3d7872f0c5212b235cc1531afd194619289f88c9f196426693928aaf06c411445558b8a59b2212c425061a004c59f80fb0b8a500c266880d101648fc3b98795237e4a2c0dd86232bc6110a276c3c90b9a4b22212c42500260c342a784ed0aaa2d3c5af8af3100a46ccb2d8b148aab109400985c5061a150c276855516962d6ca0188052366596c58845558b9a109400985c5061a155c2a185550a7e13b432782b50c6218bc31685e7249e1944498892d167a2cfc89a94032c8a0bbc40786dd15fe136405f8ad320ca37cc98f88008ca318b429f924f00261714186863501f62cfc21184cb2806202c3b98443022657fa212c6331442004c2e2830d0a8613b43288b5b2806203c36e880b0f2a1dcc2668b3f232e153c5b885cd12de25cc1e485570aaa0ad4272840b01ba1ae425983ef06d255fc2208449027e109494d5197861a004c27685430ca217145ad8b3f099a466a328c6332632054c276830d0026153c316853f0ca214d42f385ef14ae2c542e8853b03ae18cc05f931b15d60874196824f0e7244cc90e89f88ca30c34009854f09da18cc3289196a3374c5ca0151978a7e4c6c98c8aeb02a627e41778a57065a1632328c65127920f242e692c90816004c2e2830d01f62cfc26696c4a26b133407d4df1a5ba1a9a573c4cd09122bcc405877315ce203c36e8795101a48fc2e2928b0a0646fc340862306da07fc2218ad3000a4fd26f4c33d10251fae2a187ea96d3132c9884b53847a035c11c4b4383fe46fa5a0c0df01b208ea59fc48901f52cd62e286570a86485c40d8819102e48fc3ca91ed2c964c42438c5e72bce14d40eb88708e8717842f18a0c8e6f04fc0d2920305e913b618680fb0e861cdc18684890cae004c15a86350b8a2bcc986935b2602202c19583330ee61e54b3c92cb15ce4a2c33f886b09d92c1e860818f1c591d0e39b86af0c9e18d431684c50e860cd46bf8ab926de1b4caff85a70b72059c0b68b3490e30de4ac641e1a8d6078239bc737102e47b45834737861a195c90b86b10d6a44e48a3858b06620c3439b880b2805)) (q (ReplayFast.packedGroup 6 0x25fc27c8b710ca2326461e8c8719a6081c09f80db0a8615148bd4b138e9a13dc5b584f916e218e43188b1316b20d2c5974b138b664dbc57584f716d6191c27e86310516073c4fc82cf16252d6627c86390c8e13f45a6d46905d11d362d9936f15d613dc27c874d0afd2d0634a83b925592cee6318d090a0233ba59bc10729812cbe34982750a8634e2592d4df1a612c0e2d9936f16062bac13a8b250e9b14fc27b8b6b09fa27e481785c72c0e2a9ca4f82990642044c3a64b25960609d42d9936f15d613dc5b586390c8e18c4349834d05d227e48b3919516270c9462f81c1154d2c0e27b8b6b09f22dc432780fa95d30afc1608fe295cf0ed420e4ae3876e465a56bcaa9153a150c5514aa58b824712549d217236a2cda52ac0fb03b1291e7e190fd09c643ca0f6c03303da0e22521c4e109be43b24fbcb3f0cfd2796afd913e8afb15ec2be80908db71b6c46249b7a1de38b41ff90e091c343d487283ff1c69236621492c28db714ec03b805900aa01ec36d88bf100210a423d88c98cce1282400c07700f612623f2c66d08521be236dc8b7099214ec02c847d07821b6c272840f11ae1f3447085e10fca471445c85c51192537416287ff8cba4c323e6c07700f647dc25046db8782016402a87b90f6e470488792a90db644ec20f88b911c219b423d453b8a7622da2b8d217058914ee29d84cd118914ee23e88c5136e14ec27f807700b2015c03d87cd100a203c88786dd09ce139406e840f11ae15c429c8499058a291c90b88bf09a223823e6d10d106d14ee464805900ae11f43e688e109b614ec46c86570f8a20643ca867b0a7e150c97a82c48a7701d403d853b083a232402b927513ca0b123e6c8c90b8a01d403d853b083a102c02c80530cd60b143e686630d961ffc45c837d1c3a02fc12488628fff1344b3688be8f9b19ac16288c500ee01ec23e88d9093e19642a184d10cf622fc3ff84c9256514ee03b807b0a7612823e2c5e12d8114ee464853b00ae49d416289e50d96231440085cd0a7e1f143e687f5117213442aa88be8f8b17143e291ed0a064c441b484c509920fbc1e488be93cb171446288e1242e205c8f694028a7723242e284ef118a016402b805311ae175c20789e511c227dc16286650a7614f429f868f0bde59fc71290d9202e218c3f38401048a1f7a4fbc5c5242e1504b43881a93cb231446b840f119201e403d866b058a160c2a086cd21ed26de03b807b094125e603b807b093919ae2f6866b2c4525de94c8fc892df062c7d383ff1f5d254e1ff8dae9283159cb1647f7808a45623cdc6d124591be602a805908f5120647c88f70069114ead18c2c88a3113479042a980b254e2152c5b90b4e4e5213ac27515d20a945a6897912ee0aa431592f6855309d457482a5169a25e44bb81630ff909d63fb8805221e09d45ba8331090109d613a8153054a2d34589845114aa17c419f943d165e0aa422995b516de19841be81d90df24b949d64453854a133c5a64451854a2d3413a8153067a0ce411f832d017e0aa46fb80c70fae038c77081851f0d0ce6b4685ad28790aa613a8153054a2d344bc8977064625041548aa484eb0ce41528b4d08a2295413a845309a21afc9698b13065a02fc4a08df688a709d4228833d16262954969832d206109d6229845114aa0ce41528b4d03b2134435f8b13065a02fc6dd92bb018e3d2c07182751e4e138c7a64453854a2d341e482a5169a0764b468b2f092e11fc7ad445193ee0c9410d81d9054a2d34af684d106721afc35d93ad165e2c4c40688050fa2452c187829705d256f40eb824b16dd0ce619c84511bd22dba228c32d043a08fc0ec851f162602fc22981d708a22cbc4a9879b0fa21fd424b847f1c5653548c2495396262cbc330837d0df3076423f918c88a30a942288b4c88a70a945a68b13017e177c11f824f0e761f3c1258b2f08a35a4cb5984c52b81101e8418e7b087a4252152c9f7054a2a940ec84c9269620148a591b3064e101c574821b094d101e2288a5503b213249a588052366101c8f4445183b213249a5880d064e172410c8b132852189c2284339934e2952152c1d913ee17242298ae9054a1be419c83190ebf054c2ac46f996ea1d7cb5b848088a727dc37c832b064a086c0ec84c9065a056452a876108a6129a37cc3250436076426486a9100a46cc8a583090c524aa4589400f80e21b943be86f9001e0dfa4a2c5c9274d25063378323154a004c15185e92b460b42229c7b1101e2504354911f08a62ba24a0c22113ee2ba4404c5c9064a1ab23c2c1871c151d7e9bf833314a912068948b1288a70c944fb440782a6058c5a684c926610f0e8eb91b50fd90efe1d4838a853f197c359424b8cc22b9a0ecd079236e2cec2678a2f0792557c59289530f3a1e141258ad7128220245ac81d92246054c58189e5064a086c1be85dd0cc213c4210918d08a61204b55858d101a202c0cb87330fa216743f884070fea46441e183bf053e2d040fd911683b320245ac81d913ca46dc59d959502a628bc1258ad70b1a0cb43af41d9a36e2cec31d8649083e133c0ec8a2f0792557c592866104962b5c4a9879d0d7e2c0c2ee837d08a6048417881d723221f348f68ae29013076451791b71676092c56b89e5064a202421791c9101a1cf4b538a43065a2c0c9bb86cf16b9202651788091526) (q (ReplayFast.packedGroup 6 0x5342be4c3fa98630fa8c5c5a90b42186c07893fe968318e427b84f90c622d04349518597f206445d8517d808613f427d80a3020200d28acc21b2419454e32382cf89ee13f431895a1059d44fe87e8cfea1c343846214d219a420e941d18d0e9a434e8c69051178462205287ecd170a4231ea870cc350a42314a83cc5c52ad24c426f8c4f909f60e223d2c44d0f493736119823718b1348e5cc843d16f532367d38c5296eb2dd46464ce38b66191c83c47c3a6ca1f0ca114c9987722fde109919696e730dc1178c3c96db4914193832514d52d9ea408bf296bb13140898182965f2e0461b823118652c966f8867c94a72fdc5d7818b182528be10681f08ca330cc61c82bd18790c461dc919681db0c4451780ed0c72191c56b834905d103b651780ed297a0c4431c85b30c8e13dc27c8631034e194417582e9165e1b44167936f164a2d745294b258c62191c16784f7135626f44f7885b293e0c8c2e280ff02e6317c64c8c8724be46c45c781ff012650ca328ca2f01da191c27b863106560d3419d8335059e19443188647059e2c945aed49f064e05cc62f8c8704622e3a597c5a909ee168427c861b0c2e0edc078820d27fe1612595c1ff0406316256bc4f909fa0a4414781f0945f03b43238631059e2b5c7f18a2f165e26aa517c6470c720c4456b828f0522473c174834b065616cc9b780ed145e18c40768647059e2c96535832519b12b5e2d9936f0c6203b432382cf062213dc27c835906a21b44195833b0ca228bc529ca9d15522a543278aa2945f13dc8988327100a317c8a581c128462b82328c9ef1356265c4de85c52b4d03b627b84fd03a613dc27e95a101da19446698a2f0c8e18c416885a1062216a430b8dcd01fe32ac6498203056a06ec31c84f72d5e459c174834d18a6036c39b84df164a3482517c5b326de13dc570832513dd25c631c86310d2e183434a49638c220d62076c3110c6214fc3cd80ec92c313dc27e95a08a9b13e427d8463071503b629f83110c7216a432384f70b4225c4517861915ae03b41da841b244651b40a4957281db14fc2d083110b5228bc30c841915ae14fc2d083110b5228bc30c84f712e22db44b094bd16aa153433c84851656521c915812b0252522491180ed01ce329c946895f896613622a6c3110a7e16842d4861709ee1864646854d0836488a2a6c4f709f22d9c2a6854b12c6257c18885f30c72191c0978b5d188e036ca45828714a608fc8e782e896bb18e4323834d028e0baa56bc5a90b4214fc1888a2f0c32102c30b84f712e22db4047808b16aa12842668489191a346c27b85b315ae311c1a6816b26de330c6718c2306062b8256bc4f706222d5427c8b670a9a152c4b1895f0be60684a4592f32219294e27b833515c20c946618679193128be27b897116da258429f8a53062125c629f831109f225c45178ad716e6294e31c864705220a3c5ae91cf14a6348a56bca2f0a860c4431c864709ee13e427e863105220a3c0e791cf21c20ba419a8aed059e0c9492c8ad696bb3f8c0a494bd0c7216a432385a105220a3c90f91cf076a0ba41a5861492e325c42a18982945f0c4429f85a10b521864a5e90fd130628bc58b84cd262220148d9965b16a2133c5ae50fd881613e42a18b5b099a4c4440786dd2cd5373627b93b51b9a0b5a870c9fb0a8627d283cd583238d3f8e31c864709f213f417587e927693e9ea468c3298c732fc61e4b6198de0af46694b2fa8b6527a328c64709ee13f43188b2e86231944a5e831116b22d846318fa719562fc409d8fe328e231bc0ff82f527ea1d4407a80f9246646c4615809f01462e94aa18bcc9fc713dc27e81d29f4f19441888b5909ee13f47d381d31fc53e9e27b84f91f4d3f8e188949e9b7b0a64a11821b03120c3a631c4f709f20114459896128e625c25b0c4f709f22d8404180810b052f7616093f496c313e41888b59290636f409094bd0ca2170427e84fb16c200d4095949f15462a545418661268a500a5b0c4fb09ee544c1888b59290614fc328949f0b8216c42d084f915462a542e99403101a02dc1f987d923152d66323863105a10c4632384f709fa18c41888dbd28b62cbe81782ce94a70d2c174431194a613dc0218113297a19442e0864509fa13ec3188b2f22fa11f45aa9403099a202c3b9844308460c445a24b2f965e19425a5c5b10b424692529cb4b0ca218e432384f909fa516c17593b51b7a0cec0f880870116047c014810101862d842a08b59154656a45294b61981a30ac0c88bcc969719445a58b2f965e318a5a5c6310c8e0b3c0dd9413297a2d8402191b102262d2a5aec4fd09f62d725a5c6510b62168427c80b707ee13142679311101a202c91f8773237e2f742a0847d2d6a2d2a5b0d59f16c13ebe1608c669f4f2a742a08aa28a0759ec2814b61a97a18c48be946516c2481410896069bef036c39b4dcda32a4ed26dec6390c8e0bac9da833b16d5318e369904c97bb1944318853f22fa2cba5bacbdd087a32225b8c17707dd2dbe6388cad05822fca5b5c20d239d2d8627b84f90112021c2c14b2f89f22cba5aed1fd24292d6627b84f92c5d2cbe597854f0a822dca597c4f709f257245b64b138c72191c12e825905d12c0e62994b3186d25fe634850119e925ee2d885a10e9b0ebc1fa46518b662c0c9b78aeb0e9a2c4c27b8b6b12f6) (ReplayFast.packedGroup 6 0x30e462986390c6211f433c8697140929c66298c3919de18e4318959f188e1a5c33c8961140b16a42d08b030c3209d22a3c00f18aa2f3c2a38d34938b13e4a478a988a8f038c06392bf0c72151c8aa84d88a8f133c90a400f8716003c2a3838b28fa0ebc27c917509f613dca8989c5011e567c05d8a051a160ffc68c4a05848618e42d485a10c621a5caab85a90b6613dc27c84fd069e0d345ac827303a2527c54c9195153e2a845028a8f081e17642df941a944707dc11982412865271668b83ff1a11151e27c917518860ffc678400f871613e4007854722ea310a2a3c38b19de0e2c65b8243144616c432285b30c8e13dc27c8bc11a122f9c538817702d2130465d91c714e6151c1628325138929ce4e18325155d151e01d83a301a6012c2a08547244a04c409e8c051a02307c6824a719782342451183a301a62f92511c4f906f345d467f400f87160de46788cef001e090e0b981751805003e65b8cef19ea337c5f4803b1a2e0e642d480bb009616cc27b8ca1040e04ec5388c8b04e65284121800f050e15045114a7199422fa468b80470c72191c27b84f90c62469463282d3058229cc538888921fa150c1058a770d2e0ec49184cf7887634441f49543172d33d61a68d1899e706541a48b908df713dc27c86fa98030e5c6004cf1988a33be1d7947c8df71844956437987160de437d8c4b196e567c6298c4701a6012c1f48b810072025405986f11a9a30e265bc4f709f6544a37dc3790df60e2a659cd1b089a301a37dc40b072a034c37d8be58c8e300c0b585b3238e133c0ba959f09ee13f427d947d2a26023c0e78be517aa2dec5f18bdb046e26fc0ac89ac97cb00ec02584f709fa073c5f28c1d171e330c6698c5f013602cc09e820124852f96318864705aa16cc8e3949f19391bee2d986470c6205a40bb8173238e331c5f682d109ee13f40e98cb318d10de61bc840b071613145f286fb180605a40b98bd5188251f2659c2c3193b296c192899a98830ec421d8c228df71bec6094c038b6216841fa46fb808e102c27e84fb18aa1bec8fe84cb18051bee27b84f900f601e402b86fb11ea43843478584980730f4473958318062aaa60fc45f09a92f9626286450b62054c26085b30c8e06545f291c7183e132c5554c1f82b2300e19289be97cb30f4659834d19b12f0627c91748a0717142814b93828e4dea569c055020e2b4a37dcc45188e015402c91b517f24924621438b87162f9467b8df10896300c6798bc108da33bc028839722fa05bc0ba8179183e32dc6208b93028200e406a86fb294e1bc43d186e50a9a138c6788cf5193945f61c58be5178203fc6f88c0322fa46d631c864519bb015402c8476980737c467b845f1783300c66e838b17ca2f0467ec5b10b4233f28bec043169646c26f8c38b17ca568c6018cdd1be248540b38bc09be3135467b4cfd82e60fda66ec38b17ca05d45e0cbc118813226029935698ef0ed4a514bc187162f940c2818b183e2c4c5e04b6181fe46c2396c13516c20bec396875498c303fca6f4b6b8c1a15fa589c05322f90efe27c84fb077d1bee11b8233236d153659f849087170e2c64e8113040607fc64491a518c10e2e66e8c9d0276153460180f7237e04645b580f7009a33c464e813b007613e427d86fb0e021c1c3738391072a33bc1c5844b024d153666e8cf1193a04ec01d80550a9a31dc3808df116262f0402586e10e3e487463082c129ca046460f80f50022070c56991f717252b4e27e84fb00822b4a589cc770e02015464e813b162631840228b37183e03e467e8118962731dc3808b13191233746788df10a9a015464e813b00760b04a728119183e00140088b370dc2010438f8b930462070a589cc9d0226469463094e5183e2c4c3954df181be037464491b5188131de66e8b6b18ed33ee1058259239d31de66e8cf10a9a327409d803b0c7216a42d086310dce0144027804b19de31dc5e08df1011e0eac1d691cf19e633ec34b82590cf2322430c85f504e937c601d8cdd19e2153464e813b0dce01446f88cee8a9b0e441d083950a9a33ca66eccdd183e03e464e91bf19ea4fd28fdc09701ae02c28dfccfd1939337666e8c410b6216848df816b07ed46fe66e81691881337666e80cf23f5337664e8cf519ba33f615f8cb699eb13dc27c81f3040e080c67d8c890c220edc2c14cdd993a04ec8df920319ba069490986f1243a33d41a58cfc99eb044c323863105a6318464e813b1912488c5c98171099a33d2911c03b046202c49e68831001a1bd4370521d89ee13f40e9811316b1484e90e8c9ca37f327438c921318c246fc15a9222a37f327408991a51912080c09d803b09ee13e427e84fb2906074467d808f27ae46fa911cc9d0226484c63091a51912080c38c921d8ea604ec17a52138e321d4c904c13b03fe0b0417a5203831e47ee75f8bc0a3ef08dc65b51f384ba4b7a8f0c4f709fa073a5b5ccf101b203745c98b6b188100569f88521002a0e028ecc0f70262049a8dfc38919dd46de6308961191146d61a78cfc8a9b153467751a58c8e18c416893b096e303dc94d4b6b8b6216845b84b6183f2076a571cb6119552b5e06780db176d20be2d485a115ae20bc5b58616905f20bc2d0923d0a0a0834571482f851e1b4441751958a86150413a5185a30a06140c38baca32318e431886930d2a)))) (q (q (ReplayFast.packedGroup 6 0x37c5c48b7b01ee01a48d28b8b293e4fd2124cba1166e2de40298b0b019618e42d4863f0b423afc06280c700322d841da841d0492599426c4b619a46002a59bcb0b16f62cdc5ce843f00152cde3a68b8101a22e240b58cf316fd2c2e3a68b8102ea21f600583690f2316c42d083f68e9b0354067874d29362de443e8b7d1d7e1e4243ec0d50e9a21f4a4d86fb174a033c5bc8cfb170e2c4c5ca852116c2014c59b8b0a96c3002c27b84f9008a25342808b84961703543a68b7f0e9a035443e80cf16f2526c585818917212c2e12e92ba8e9b21f406e80cb16c21d3404e8b0b18422b5c0c48cde9617002c1b485b10b422c2a5b0c4fd10fa033c27c93b716c21fa45df8b6515a606245d74b65977e06345d64b61819e4edc5b08b131786002c43e86fb179a13f427b95a1176614045da8521178e2f3431c84f709f218c434b8bb90cf22d925b0c87d1fc60ed400580cf276e2c4c5e1835b10fa1bec5e684fd09ee56845d98041019601540a4809104162ed42908b2f0ee258ea597c1ad00d2536a589c4f909f64f8a56bc25d01851bee1db86fa90fb21f49db8ad686f307cc102820106f12a8627b84f916d52a3e06d81a492f70e54373445787321b9a1c5c25d2929002e1c5959f071632dc005437989ee13f40e78c5885ab03948f941d188ee1352007d5490dc1002e1c5845703a2002c00783e91749003e1c5845703a2002c31c86310d2e003c1ed83e917322e5c5c5867909c607620e8c4f709fa07cc0e882070402073c62d41d183e613dc27e8cab040607fc6498c6f22a60742005c2d5001e25ec1c5845707b63484005800f01aa00e41c584f7279254dc684400b8716115c1ed800b05aa003c06a803912f634845e09537193d002e16a800f01aa00e431c86310d2e25ec1c584f700160de45f593c91a024f5c3788aa080170b5400786390c621a5c4bd838b08ae0f6c6908bc100160de633c81d88017002c68042d5801e25ec1c5845707b6348427b9497151e524c16a8ca300164f24680400b840e003c06a8039071601449eb86f100721b8437e84f709fa51f404780b3001604640e78fae85ab003c1c5845707b6525c547949301aa00e431c86310d2e25ec023864509f2138c6508679040e0de45898cff27ae1bc423f8cf728fa2f1403d808f166e0b5423b913f16592c4e5e0838a86f3003c1c5845707b6035427c94bf06f2025c01c952a951f003c06a803912f60e2c22b83db09ee4f240b794bf012e02cc3788a8f27ae34042718cfe951f2a3c10394b895c713dc27c919712e2160a550c0b32a86025c5e38b1318452a3e1038ca08a0701545b04457871613dc27d95130a050a160d284570509233e1cb92408a070e2c677850290fb036c06a8b888f2306145bf474580a2013c63c45479966340a281c38b0e8a478428185468e8b023ca3e4547801e1d344bd8d21290a0e2c2a38bcd17722ecc103803d248201445e08bc28a8f151c007874d12f6348443e87910e8a233c60a82bd1839233e690800f12f61d342a3948510fa1d143c8804b02da2b8c46796d28e8b012c6558c1918b608040b6803d0dc21d145c5497b8282205609f8ca28f23151c007874d1a4216c42d0887d0f222052467c03d00722e1243ec187001d20560258c2b1832233c60a8207007a45e22a3c00f290a0e2c27b84fd295651f49e4807b011e073c40a8187293e151c6128c4117a9151e323863105a616841c59631008e46c407a800f0e9a560ca7e887d0a8d20565e38bc908762eaa3a6c0dd296d151e5d58be717c62fa41ff8c9c8a070e2ca3e93b712f50b5631c864709f213f40f8826705d5003e1c58547102a2a3c007850305aa05cc2d085b10e9a51f254cd6d708390b56acf8053008e18e42d4864709ee168427e863128fa023c1d79631039e46c416a80f5069e186434b949f048632ac6498bf1138b080c9fa48cf984630ac33c8c188a0720542a3838b07b6567c2628a8f0c7216a427b85a109fa18c40bb817528fa023c1a78b590c321a5c0e8949f0486324c5d28cab19a631bc119850317e1090e27c8a99138a46542a78a9e801f2a3c40a8547001e0e2c12188cf2b3e0f6c5e38bab179a18e42d486470b4218c41a78bbd05a218645dc8697057e5242467c243179a233c5e48bab09ee13f41a78b59177a2edc5dc81d3057e2ecc117899f09922682467c04709f213f427d921523fa058c5de805700b22ed45e1852116b2233a121ccef04852a3e65b838a940b183420e4815801e0e2c27b84fb1762544c40a45038c8e13dc31881bb05820b4c28189a2902b33bcacf8c47102a2812538c2b528b5205640a8c4500a6011c27e84fb14e203645c0809d006a03fc7f14a7194e230cc67d8c35035a039440a959f188e2c4c6298c450746080401e8053008e13f427d8a8f1702027401a80ff17f204dc9e54a8f986a013c6098c53188a0e8c6198201007a025c54793b90dc12a3eacf8c47028630e240acc53188a0e8c5eb8aa11702036440a8a8f027630e2547ca71186633ec61a81ad009e314c100803d0dc248cc547950b18252a3e67d8c3501ca028c9e54815988a2a845c080d917ae314c1d18a711866080401e8053008e16a42d08b030c322cbc42a8a8f166e2fe40988814951f21545c08bd71826529437886e5027a2a3a550c3e92b3e312c5eb843b188d2a3eacf8c46940b) (ReplayFast.packedGroup 6 0xcbe19791d0886b214c00d8879008a29bc89888d31fd2229a190c045008e5a3a183c0130f91006e8a28321060e006c5ca801b060e1974426883d09960c1c21a9575108a489a41ec3211079006e00d83210b92239448b84cb269620148d984cb2556006c47448e586420c1c44684cb238a221a44fd1a32aed006e00d8321113e171447289252cda23da472c43500e71b44039401b899a0c1c190807d0082011c04185f30baa1704382880d100a1f648d9910f083a47e490b86b70c460cac00d840f11ca23cc25291e5077a24f62d383f280370c1c382880500fa020c2f9841d221e0c849bf85d50d6e203c36e84cd0d5e006c00c84e9031213640b28f56864301f4020804701060c842f984cf16f90c865d591cb228a0c1c49e88a710a6234c26683210532172410d833124192cd6326851a913f10d445686d1113d22b64aa864d16f1227e03984348fe30cc42c6471d9cae3a2c2718e8e80e7173403945f98baa17e22fbd34b0f8e449221acb97060e17dc5ce8b35100a443c3e284350a7e0bbc4794435860e17dc32b8b9d100a443c35a832b10161e54406923f172e2cd427788ad2c0619ec21a84390fe20a5cadd871d113d2eae02080470792133ca664b97860e2e74402910f242e17dc1838b9d100a443c3e28b97175659244794bab8bee0c1c5ce8805221e1f144764b9d915a17249bf9145170d2e5e18385f724421f1447b48ad915a0c1c2fb865723d2058c5cad30d107922b64568835228a48ba456c3070bee195c456861f8baa170430f48ad860e17dc32b930d0082011c41e8853079217341f983f701f62cfc20584c5163117de42c85c9060e0104023833b172a1a9c4068805247e1f64887921712d60bbc0f786730a7e2ae4456936512b6592413a85d523ca17dc2d385b908160fca5cac327228a22b25c8c43d219d2e1e89886a7064a22125bfc04d2589227e426889f164b0704b57494d8a92253248ec9250a9e24724c1c2c305822c92497c2331fa1243e2e086aa894f12c42cd84a691bb064475d47bb9ed60b0c7bf43479e4e4e2c7584307860e455c1a345898b8259b2294c5c10f750d1e8a288b3062b0d1c497807d0082011c04184cf07920c521a3c85b0b920c9c26586ad100a46cc4a3965b12010c1e9bf830711ba45141a3890f098a216c10d88b30532260c9a58805101e452c36e830f02a616240cf8528921f01fc0238083121e2dfc841843d094242525bfc07f008e020c21d843f09424202487c07f0086011c0418e771cf610e42508e788b13010c020817a8a53251c59f84e6886f04fc7374347a28a22cc190885a860f4dfc183801b0032059403e8041008e020caf6926109660c56a6783ec860f269c18386cf04ea250c3828805236623ec2e087bb2cb6243cb4a8928860f1b3c9bf807f00fa01040238081010614a446995ed068e19bc25080fb167e0c1c29885cf220a59548ad863507e6442c18a43078086011c04080830b12255417784ef12ce19642a1928b1d2243347ae90bd0ff210dc18387ee8a5303ec294880b0e092df620e83ec8a531e5429486590a924a2a294c08101060d1c2448a9711e60bbc294858916f3173cb2a48458b8a172442248558b924562423c5330a0914c602280470b9e595428c864d0b0d0d8e33a801305462892134c33105320c8c9d9426380ae0154324863b05e107b602b80530b7216b413b405faa2a095c297803303e10176aa183ff2469016e027804b27d63b246d8805b00ba07b46a785cd0b9e459c02f8ec11e3e2de476a823110aa211c5be85011e1e0f7478041ed80ba012ca4a8db080bf08341d6852f0b050176776804f1d92012c6d882591daa017402d804f1d9208bc76085cf22cd01760258db1009e3b2412c8ed5047e000c0309433276e353a02dc04b1b62013c76493eb1816302402d808900ba098c13485bb29c60bbc1b1405d809636c402d80870112013c76493eb18160174025930f1b6101760f681f10a62029c064405b809636c40278ec927d6302c5bf8b868013016c0048007000a000c02e82c300be4f1a5becb7d0bea3b525c3c0c3005a00ac05280a70a6258841c44b7f809636c40278ec91816302476780c496fb17cc0278ec9009636c45bdc25916f3082c072829496d717d41d1828696cb082c1a482e696c3080c6fb4a97899a5b1a124c74d0016092454b8bf902ee05cc603843f17a52a5e124800b06d216c42d08b6502f20fbc3a6824916ca05cc5b5816d16c213f427b95a100160da40b986fb191a191c0b685b3238e30f427c8cfb10fa2c4c870811b058a0c8c54b4b6b84922d940b6874d02e619142d88179098213dc27e8c3701a22ec443e811b03a6312c6198b7327f92d96124874d00162d940b4817117ae10fc6254b6584921d343228647022221f45b086450c8e04441248b6501a23f8c0c88c1696cb05dc005887d175610fc5e44b61a30a304a30bcc470c2e2f5a43ec04109fa13ec6444617887a002a124c74d00160da412480d70c2e3f8c61b887d02ea2dd231fc6390c8a18fc23b46178492036430b8d1901b21d3462280d7069e322a30bc24901ae033406583b516c2053c7f18bb700a61074a8d86170032031230bc5a90b4215f4368861696c30ed412480d70e9a032c61b841d0c26315259bc00b06d22c2e2d885a107e518fe1d4948684932c2c5be8249172e)) (q (ReplayFast.packedGroup 6 0x20cc29d883711dd21661bb83ee906f20dc41ec81723da2bca397c3310e5d20ce41e8833111220dc40b91ed226220ea41bc0592272485c47a910510cd20ce29d84cd0a7620f4410805300aa1f4c26d884d00b2103c41b88ab29ba228c90b881723da443441948378852014c02a85cf2c9a448c0b181692bb20c9c1918836909b3c34710804780b2011c4b7483d909a208441e88b706620f24ab881530b1a20ea41ec53b1042016402b805300aa216426d87d3107a238242cc4f706c5011e02c805300aa21641ff90e3008e3c1a42cc05900a6015478690f3008f065c1a68046909b20841e481632ae1211602c80550852213229dc82111d6211429d84da909b199c23b47f1828204fc33f453b8852016402a8a550cce11dc422931b2246210c29d81530fe1211602c8053108a20d442688e0908b217c02980551b62016470d807700f629540ee89090932209e226955283bb016402a842903b92086029805509b220844138845123623ac426883510b244a440b91c110be36c40c291bc90bf016402a818b10b73c241ff8f0e90b3014c02a8853831e06346d8484d80b2015c029834f069a42d4136833310d9211602b8055108a014c02a88e7099238b478c818b032e3efc1a690c0908b1f4c41ec83d106a0d34173483d80a6015427088399c46062c787483580b2014c7d88dd507fe3ea2415c4dd1f61209e26c894b1266241426387d29043136402c80531042238488084c911cd208626c805900a6238447547d380b2014c4db47c98e0a468cb65468185b6192a169c01305a5160e009945a8ad700648bb91e28aa315ac8cf4531846647ea28dd289018e031420e80a50bd6561a222c039001d10d66ba8d910cf236221dec39b007e037409f86e0864300e406686d8862b00e4183c6e501071bc4aa14081888a135a03fc2e7114a0baa03ec6570cba2d22023d0ab1c120ffc859404581aa542a021c03b00723512020c5c3043209fc11c40378032190c15991e6803f2cfc52a847f1581007600c91510d25006e26592cf095500668a280370f92006c0218045003e01fc18388130106007403e801910ea1704020887b0cb23a6c4c18ffa803b0114023851b2b56146200cc083003a020400d801f006e0c1c40981f1048e0062041c01f006e0c1c4098315003a011c04080830b06161c3e9859f2c69091e8648247203d01f600f8037060e204c03f8315064201044b5854112b501061838037062a010200cc01b003201f406187c9008601146ec8d9b05863802183c33d006d01fe01b833d062a0ef403f8955006e007c6f4830704ea010603e8041008e020c3e9841d07f10ef618a807f12aa01f4041841d086901fe18a801f006e02040418de90a61007e01b87c9062a01f4020804701061b3420e801f04ea0fb4262807f086a25542e783f3167e0ef41e48925084644548ef87ad0f621fe43b9880f0d02110c15f86a8886b011c020831507da13143e496af0382214a03fc07d01060c5401b841d008e010400f83f907da006c43c87c90a7e10d44aa85c5067a160492f862b11a5007e410807d01060c5401b841d0d9a1f2400d8041008e007c43d85c107da154429f843512b656a442c401f806e20842e088270a9e14fc03e8083062a107403f8041003e011c04083f9086a24dc1909657070e0cf4a1e84a91239209e410807d01060c5401b841d0d9a010402383ed0aa31314352880d0fb259fc2a8482180fa020c18a8037083a1b3400d8041008e219447b88fb0bb20fb42628821235609fc41c48218a7e153c21a88ec806f0c5401b807d010625f44808947083a103c01b85c1003622042ec8041008e0fb42629577101a1f642fd827f10b5207e2e0925e8fa7198ca1f47c9862a229c00d885f006e22cc03e80190106224c061841d110e103c05f84a90f92388c44684d111151f2644983150a52229a2aec66f068648a218ac037062a5a644594315ad3200dc18a45538cde2b922a8c0fb12850c864a683078a9e150c4b342a58a7e2cd2039cfd500e635ca141c81f097d01ce11b902c806f006c03e801d008e020403985f30baa17041908295054a20ac183885f22620c9c406923f0fb200dc43785cf2c6a569443d403780362084021804503824d942a785510aa615741418e5d0036208401b8045022e45ec7eb455d8086010401b80450bf6358472d8fcd01b2494a21ac045008e5852152c073064244e440b91ed2aee1314152936e864301cc2e084350aba451419088348d670c8c93c455d803620ac21ac0730b82175400d843510c20c9410d8331230d10d603985c10baa01140238a6f04fe45144428b872b52203446387d90b9e56e428c4321a45e49e214ec5e712810266192918680e702640398435053a195c32e896b0b9a0c8447d895b0aaa2eac4944435903a1b7440b91ed228a010402385cd065e49bc9b785b9054a0fcc262840b221a2954b358858865f4eb452a429d80360a749c686b30bc2219214ec01b266a0cc49868861115e21a204cc435100a452c887880b0e962034399923f003621e42f18827006e00740409145114e0cbc46988530b920864193883d09de07049b29125250a167411e8b53040a0db41b580990f9219dc3f181f10a3e15743e987b500e2045c163829b053a1b523e4c01b0f9221e241ec01b10f210d4402910f115a1f2613a86572669) (q (ReplayFast.packedGroup 6 0x8bc11b8d70925f24bc6b249d7a7ce43d24e6d17305f9270e11b89b58a0212c24d1c089011e0a5245ac8a116c622d24c8cea90316370a424c08f011612623e7c33313151b1619989fc8bdb0cb450544b1896217b419a89b48bdb17b44f784b10656277c36289eb0e7712fc40b91ed0e091b162f689ef09620cac39d89ed0d8a4e1239dc73b0d8b1b1440b473b8bda27bc258832b23ae44e44f4926913211b164ef84cd0bda27bc258832b109247b4a0191df0b16275c35b84cf28de1b1235ccfe120920b0473a44b193be133435c89b513be12c42f689ef06624314672812313ae1b149c284bf13da1b444f546c59032205c3b9830913460a8c168836302260eec4e646b98bda27bc4ef84cd115e35fc4eb81531fd62ee2258c5ed13de1b144f684b10d7226d2258c5ed13de195c262833122364d6c2c784b1099e275a362c4c50d8a1cec4d193d522ce581a39dc5ed13de4734402910f177226d419187be8d8b1b442f689ef06a60d54147816b02ea26446bf8c2d22720ccc4da89a30612205a153c2a7039d17b64ef833d0d8a1b3c36689ed099a473440687d926ba27ac39d89cd138659fc2a489e90bda50f425489d68e771b1436786cd13da13344f584852d8e270a362c66f067a1b142d7873b26de26d239dc33d102627a4b4c89eb134e1cec4f6857f0a92264419690c88e7719bc19e86c50b5253e434e873b03ae0ba4173863529ee1a5239dc66f067a1b144e185d1102627a44d38991043a53e419680bf049e1cec39c87cf2382092c4e684d12c22275a5dfc20324811b0627486c10d552ef60b58f7c8d73195c9bf899106662ef44eb86b9268d2ef6424831c977344e490b899104ee27a25dbc54126c9297e73e82c11fc909de2f78221068207bc8f495c7014609da4cfc99f064a297a44fc89f2d952ed61d9837786c20dda5d9c0f917b92ec607b8a9a8fe304dc1cb844d0a990c2619183088cff037433f867b0fe24c4a5d7c4f70c9a192a5d6cb870d6a1adc3d893789687081c5a14bab807604e406d86d896d708145b54b9d829a543a5cbc6650ac62e56326869296fb14fc5be4b87903a203c264937496fb299c4dc936515b92b7e56f8a6926ca26ea5bcc1430dc52d261768df3166b0824b0f4ae584fe5772571c89106462302528c1a9034e15f248fcffb1fe214847e548f18cc61a5244ec0eb052921ce08195d09097108c970926a904b00fc01d8b3f08911f1e42585c9104a1f1c19282c510e61a9426284cb1252247a439c84b0f8e0c9416288f1104a20148d9926b063a247a3e3c7c7113a212c2e488f1007200f48e4880d0e6608f410d8219058a21cc9a68a51123d1f1e42585c9007200f401f803b064e44c4406880b0e661dcc3a5823d058e086c10c8629058a21cc22384cb23d2058c48f45078b8a49dc3e3803d007e141a56bc0d703ee490c8fd4a4b857e4fd200cc0192321140e00c850293cb0064ac149838032338a2bec0190af90aa600c82a892fb00644f2448d803212324bdc0192b6125d600c93428ffb00643fe496f803257ea4b5c01924a9259e00c92e692b70064b05495580324a4a408c0191021254e00c9664929b0064ae743eb80320faa4a3c0192b65250e00c922a928300648dc493780323b1a289c0190a2524ce00c956a9253006497b431d80320c72492c01923f9247600c9150922f006488449018032504247dc019270523de00c929091e7006495e48ed803248c2159c019056523a600c921e91cb00648dd48d3803246c201ac0190069024600c8090918f08bc09248b39af608c47f348ad8b22165c52586a49157292c89a48a78be217b40f848a5934e466a451c019076a44ba449d2b1032e063c75e482180a22082446c05118011cb60fc872c91170edc571412583ea0492426c1311099222607c8a9a910f039456b4009846e0022442c1f52a7917a633785e8885b0abc21648818026596238ac0130e2921ee00994d890f3004ca0948758026509a168c01305a1194e009865280b7013402d47e589a21f92392c0130e4921be0a6869890cb16b4a7d48618ce6442a42cc4cd2615215e00c83b9042648c2426c0f702312116419852f8a5e4a5241bd4d728b920ce00994e0904303744bd48079f8e431c0c78e34861347b489982992816164418447d39e3a38c40c58fc28e5f19c4b11453ba442201ca0b45158a2a2602023c53b0e5e14ec482804710991cbe266894a808f14ec02c872f129624142078981053a25d4410805700a61f4c43784db008e21147188e191bbe1a3c2908e2e8e5f14ec482894b00ee014c03d89870942133459f884d10de011c713453b8a7620dc419882110c2103c1e495710e5e215c42c84cd00a6219242cc53b106e21844108833081e0f24ab8872f10ae009c03d84e1031a44a440b91ed10ea173442c4875a622256242bc86f09c221d2397c15302d2058cb2685cd12b2235c397885690eb016402980551b420ffc759486f80b2014c02a89531e0d21960238dd290c3218441b884d10662084013805500f60f24ab88865087e0ddc1f68eff02d2062c7ce4869831e065c75a486590420f24ab8802700f657e402c805300aa05b40b48e3b0316364a430c833004e014c03d886106ee3842430c82100a620dc71184db085221341b4912307da05b421f8d9690bf18b43198476909b014c02a884c906f) (ReplayFast.packedGroup 6 0x7e43714cef81ba33ba5dcc0531771345602b8090983f307460f818f031a367a688c1a90839342e68590f707324362685c3a3072a439a682c1a915cd33fe67f8d0b1a0933de67b8dce9a1703640698d3a9a0b35640668dce99ff035406e80cf1a7d00561cc801499f33cb46eb81911d7933de4348f9299eb062c6f54cf39c4a062c7884cf180a603840484cef819e38925cdcb9b1cb125364a6836699bf3d6466f8fb497b30d640a78bd899cb161c335809099c70e5486e4cdf830a3c4265dccbb09c2138c87d4cbba1e2137c8754cb7846202d2659c04b1b5131b611889b4989b3c8c0c58e369893062c78f4c03831638f25f7c18b1a9d2e6e71f818b1b39261627e85a10c8e3bbc169445780a2115a321c3a5295119062f9841c8c6f54c40964445a466000c05843bd8dfa0ef207ac64d2281011691e828f0a65010e07a8043088a34dc68a8bef01ba138c2708d1f1a520eac0a6816f0c8205e4a518c2909322e8c34784631a6632a4022805b027e310437840f59952010c2228d371a2a138c68f8ccf057e18dc605898526aa1a3c07a8f431a6518de66782bf02722ec40c6818b030a1c0c6748bcb18521d5c16a9163192111d60c28c288087010c62844458c8611d40218d370d3a314468a8d0709c2037402883951a521114654813f173634cc10386370cee45ec320c03b00722fbc0bc8ba28c6f190431b84a12ca6125a5cdc60f0d1e1b4a222cd15192232a4683839500a203743208637040604fc5cd847b0292128433b8c0317de05bc0bc8c29088a2e8a601c20301ba2e0a5cdc0dd0406341c1ca8051092e126433b814d17de2e0e01d927c8c8711d42d580431a6e1a742d1839107620ee432186190da619dc249915d00a2314468a8cf91a6632a406e803f040e45a2321c4750762010c69b869d0c82190c8a686d306960a3c2da85a318a233a41f9818f292a2f2a321c04308ea18bc2d183b9076245041c8808f0b6a190c8ae805118a2345467c8d3301ba138401f835b1a5232a409f820700e21da41f9963b02f231b416881d488eb010c6288d1509c6347a021c0431a2a11d40558d1f09ba34a40b5817502ee30a45f78ba3199e03e406c809701661bc437f8a9b195111d623a85b50b460fba23ac5b50b4605dc1f940ab829e543a021cccf00862e0c0b585a30d3e1a8408380ab02c9010e34e8d3700860d3c23a86d30cee2e6a5ecc1a901212e6e6488ca918522fbc15f8203111204eca8e44758c86010c69b863708ea0d3c5cd834d0b56168c30c8bd901d227a41744bd9974632446548c2917de33a411982bf02760ca2021cd37170634540cf8043069e11d432086370df22e6c321863705d203fc08f81a91be608240484b9b8d3a18dc2d585a30c5e2e6c30c86d309261a5a5cfc5b50b460fca5cdc6410c6e0ee41d68470970734dc1a68ad78c8618dc17544758c8218dc0a3814f08e911961cd952680872b5c0218465189e0b8c34095a295af1194628404388ca2e0c0bc804308ca0d2c7e34043808611945c1816f05be3ee46ae8f771ef63cac7c183a1009e050c56b82331f1d2e0e6018fbe88cb11941a6817521fe1374880446581fe05148b88173288605d41a684651a6a1a02232c40b0b4648da021c03b007e00e4021846517062e6c0b98c61069a363a340d45b00261a025cdc03b069a3a6422f94d297072e0c1a68e929707051c00580ff05b605cc5cd8cbb1b0d11960218039007e2e7c6248cb308ca356c0bc8fb688cb03fc01f800b007a2e7423284592ba2004c5c18179189a2f647b74b83802600fc0058039007a2e0c5ec8d5499673e840bc8d5698932e7c07f8043007e31246598fa329be3e7a624cc5129be3122659cb9f01fe051401f800b1966337c6014cb381fe00fc005803d173a119422c845f2ba23dc464fc01317b30b243254b9f808600fc005803b17b2393472981490762395c72c845f29be54c424f4043807613746598b9f196e3954021803f0076327a65bc03f001600e40a28cb71706357466fc58305b6553a65bc14500160b6c0bc8fbf189a32ea5cfccb702e6051c16d803f001600e40ba8d8b173e32ee2c1954e996f00e401d8cb6996700e401d80ff196632de65b834d1a9532de1a681771d2d32ce07f803f0076010c72a8c9f87d23932645cc8b193e08140fb9004993f322c7fe81fb2045322e0fc820704064002644d00703ee409263cc2bf05863f6225cc5bb097257a2620c2072c651d1e0ff95228653586418187030e8e0ca24aac2ab12a9308e7ca8e0703163bd260fcea31e4e062c6dd4c1d983a06540c481931b4130761a38187030a369a340c4590d01237660c88dd030a36c260ccf2b11ba375260bc1ff04063f52459cf1d087e3c0a039c073254222ca313cd9d1c8a064471f459d8b9208641e085e50c4e1674406910c8c4f189ca204c158f8a468c88640378c8e00da602c4cb2c724624966409984360262601c4dd1f7130060d881cc97d304f40a081431c912f9e01480c28153028c054827297cb00eca4c40158dd61dd400a4a05876e28125eec39b2c2e104a5eac51122cd2f4e9fc94429793053c24c48dd830e23725e3c08b28a52f1639e93768fdf0df43f7879723192f062718f589773039404849ef9f0a41a4271906293db1444a1649eb80aa015c17349e980ae083404849dfa29212fa497d451125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207436e881723da500c8a1939692c718344b147cf89b620aa362c3310d8a0c9c3e74f97a17242cc2718f969f1b0e54371482b90563fa2696cd2d1f19303e607909c9ff73e6485d84df2181114e2298a4699c3568ca064a478546581c3348ce09487290c5234f8b9f1644027fbc21f06e13fc640b91ed2d553e3684a8f8d09c6423a7f4cfe91f7d3fae20d8419012106c60d8820f1ddd34b669684df09c242327f4d0ef09c643e225ec4db0979290e5218fbd09ba3ed2415cfe910563ee27f4c4df09c243a27eec47f2aa53e2e7e384df21fd34b67c584dd1f11303e7c784df212d2f3e62a8d2d181e13840c58d191d7e2f3a303cdd5032e3aea2ffc5ff0c0d3f664e38a2914de2ad27cfc3311f3d146e073851a8c0f181c2dd4ef78b92086c3ad4daf9b5e06340c58e089b5f3bdc0c78dae9faf07cc03f4d7181b603546b84fd5840a080c8364fd3829a59f27e8c3b9076a1872751c3b11d453426005839f072634227e6c32d2b313f16267946e95ef108c57b47a9898e1ea27dbc423254a596a7d8d1c30d513ebe07b839916fd2e1e27386dd170d3e862e284b09f3f0ccc50c4f9d865a29127bfc4cd10053dbe94394e6878f0f1c1fa425f84be48ea1e3c3c72bf13db688090f509c23f1a7b5c5c1231d3d967df8f19031638b2756c5c12afa243a6d1cda31d5a064c0ca8db49d5b371c0cb8eac9b47383c77e81911ea534ee69d8da29ec70d6c1c9838098331dd41c049918be64f6246ec8dd13223062614cc511852061c5e54967a472259a78fcf1f18a13d8613f89bc9ebb5b3c7e34f598852448a7abd0c51e3a065c7184f4392de0baa60ecc1d1d9122ae2ea88aa9e6f1924174405d872a0172793d5e51f1d10de09c8436996f035c65b48dd82a623723a3c13b0e8d3c96264812295cb170c5724f218b8259fa190c04b0641017e109805e9bcf07d49df4dbb8cde36ea453c209114d0c5606683148ad727ac2b54a9981ce2a62438c67110e1017606c805c96d7037c5b549538d3e254a499c6a1126525ee338897a928316e44a04ce799ce309c0c48c4e9b7341ac74b8f6317663fda6d1cde71b46064c6dc4f1f99d206246144f0f9ef23b2c0c58de0960f2c1c7df4d598be63562786d27b0d5515e632685790d253c2626684cb12353c1e347958a9dff315c608818b17a135660738ae69aaf35646ab4ef3899a132c51a4edd87721a1c24e4af1a1ea4f6c822495b93ce09fc52243d795e2256a135c3a30ab509961b4800b04d609941eb4ed5827e04cc76e4ed18b3e169c1374ecfa9da4be41744ec99f8a3dec2fa8fb09cf740ac85085f5212139c61078eb49cc339ec73882bd1cc13b1e34586d29d83469c2fd4eb98b7e170c2584eb5854e075270cce191f7d3ace7e38f67030a3c82758c16d19f138ee03994a4996732cc71d94f8989331247e24ea581ae036481d4e7983fe07e47e54b95abbe4f145ca4cf59ef633d476a4e3b9c7639e40b68e3b1cf205bc0a68b9d09323a8e1da83ec962b2c547c84e799cf2125a626cc4d1f913a7e13392d29cf339e42f9914f15cd3a7606780d51a8539e619e8e789d17062c78e4e79a2ae3a2ca4a8e791c7653c46598d329d1739e471d84d50966060a679ccf31f6939e671d816902d602ac1f64e7586c210ca725d5a3068d38ee2f9914f15ce125c8ab88491c7632cc33194951cea392c67c4e759092200424b951902ee1a4c319912309a938ee71d84d49cdf04c409d8ede9c77133c89183ed2c9a10bc1d8931c9b7f05dcaf04a53a30a294a6d5cdab1d4a36fc0cb8f4a9b5739bc71d8daa9cdf06540c88ef29cbb0cf47264e5b864a0b12725c66329be00bc084833d1c9539567128f5903223c4212ec25d247539364d38d9a9c9722941744e499cd23a6c2fa8e8c9c8f061c7074e3fa08639a421f903699f333e471f8dc703163ab271fc187030a36d271dc1931c0938ce2b780909c333d840c28f189c2306340c78da49c033ae40cb8dd29893312471943cb87da00b41e5956c961724f40bc8b0a927b16842d883ee854f0a9c16842b386320acc49e91dc854f0a9c1664d978c8e19146cb4d618a260b42659c6cd092d31660268cb2983b316460e8d609bef56bc64348a7835e229a6b0ced5030a3cda6abcd571ac23f3410090229be3084c5dc4deb827e45e26f4c3ab0719377e7738df9032e41d26ecc325134936ee1a193889b6f0c8c4dd47bb8f76391c72482bd1c9536ce1918327135936a62e094392269369e0c6818b1c0932ce0288cb29b4313440b24d9f8b3e59724f9c54f13e5355e6b08d569a8f00ec01e80391a8d321e01695ea98b33d940c28f1e983b17d460e4b8980162e246438c931386316260fc3ab25690d1e60f83469b3719bc03f4d978222234a6c9c1931e4930767ab81851e1d21a66d588691de50d1e1a38c1d1b6e065c74e4d91830a06347a7428581b60a126b2cdab0bea36ca6b0c20503fa080c6ac8fdc9ab7012c04a80390dca1bdc378827f0161355e6ab8d5983e651646454d5783fe081c7e94d55845e12c237bc3210dee4eea6a7c71f038d353602b820b01211eee3dd82bf05823db26a2d2c70c7a4d3a69dcd3b1e6a065c74f4d3f9bda3ce40c88ed69a7706540c88ed09a67224c7078f9b03163bf209ec13b027a41a2321c2070c8510de5f484369a473a9c0c68f4c9a4300ac01781649a2f) (ReplayFast.packedGroup 6 0x3bd67b08a1c849b178c1264eb78cce55ec23b4ea98b4e49724dad0a11fca421449789b49d2b19d403f4e538276394a742cea9212d394e09a8e3897233a545c890f897d317d420b4437886e2fa47294e6da0ee412433c907c9ca73e0409d813f1ca5397e01d803f1d0938ce24a849301213696026804b1b4915b62b68e3298f331e472f82bd1cd912461d084908b8f07042e3823c8f57103c3d54eb58a9255dc8d48f209d5342442718f8e9593139433d840b0a7e2b22753c395244939de474835286eb19342bb837495b7563c34c424b86fa2034125880a84e717bc139423b8b8609fc10c823a8adf440474c843f21a107960f2856f2bb51e2e3c5855a84971f443cc8adb049503d61b480f4879f18f434a41ed879e0f340f680349c431b44a824c1fa4ee1a9c2e484b08ccb1994326942a8f1b053460f455f8746157c3c6841694bf297c82846f780961bda70cc5a50b5a1852705c01305a2309e31e86928fe318cc31d86928f9f1f3c3f88f989813309c0c28c0894f729ec52e4d91812a09046c84dd389122bd26e1c9eb1e852296337833d06a60ba410588a4944702545114dc180764c844444dad83f2080c8014d9f9d3a03346eb4917922e13026ccc03b007235221f2c08d07c9349e244847f1501345e15f8d1688a7114c7948f9503263ada68ecd271a3a3bd40c88e069a3b064c0ca8dac938b271468e81931b612f065e08f2c9b23080ca1949d793ae3f1a6c5c2111d6935f631886390d2d350606b82030a6115d62ba8573012111062208f9508823ca40ca8dd09a4f37047a681971d4d27160ca8d1c8a6308cc377853083d303e44e2409d813a52540f480349a4701440258e1a8f9f1fc43e74d1d9c163d3c0c88ef8997742ec78981931eb5313e33486950c6a0bb2601c3b313d11a0e15182d084a306d41288228884b1a0c2124b07a05637fc1209008938b0afc4e24785960e06243c24b079e9e063c6e147f18fe2364475449478b4e16bc30c49019e5a375c0ca8f9a8fe306240c28ef888a74cec691444188823d340c38e06888306240c78dc08173300c6cc40b5817202d44c1844109ae33344808d26888302d405c84d71a4e313c26f8d1c817351bc05ac4411afe110449484db0172114c84e8fbf21f205043f8816d2b46362c78c80d5034a1c5c9199543016a38b41199041031a0b5486047f1a6fe060ca4a8f651b3e2c1a229c44102be136c05c8cbb2b461fc49a989470192361c2294947928e29523f8c44126fe02e426d8441125232ecad1815f02b6047c9fe808501861fc47934bef9aba2fbc6a04d619c163be40c58f989977136c6b08cbb212e10ec73e4d619afa110265dc441125202e49fe87f1864e132c54244538da63d72220c4db08a63e3c2208f470fe205f2229c44102fa136c22984db088202e4aca8901a7fa0c946e947f1ab4606147764453ab463862220c7f10172295443c8441190e3484b4f88e5023a114cb03963f278a24024a3c6d119761a641ac811d0af623a23f8c0b91a52136c7c79097213a110421d8e7d0202568cb6c95e48883110405c84db14aa56bc0b089470a2635846f995a30392291a220c0b909b61fc2203c441080d1fc652a8d29213a425c7c78e210876050473e816d2b4635e477680d5034a288438c940f0f4645ac3f890889c43421484e8439212d3806368934e9b5f36bc700965e9ba7132c5624d878cd2559a694cd29064e491a694ca61064a2682220c441087210ec73b4cbb8da23512607c2990eb50666aae819894cf3d6c7dc81851e250f96042841c865308dc19440b987ca02e4ad1817c86270c4c71343e5817205fc9db83e48f9f3cac0c98eba87cb02e453388dc862738842718dd2817302e45338f8b10560c4c60795a30306367c1e983e5289a1b4c1a887cf1a52539c5834c0f90563afc7b243139b0e060cad18d8714ce20ac6078f8b01720c4c7fd8cbb27fa08cc7b8861328be0ebc78d84df08723e8a7b8d03d09be3dea189ca671b0e02e4607818319763e2c1a58f93066e0c4cadb8f709f270404b6c8f71a7fa08cc67a4d8794ce20ac1ef816d1b0e395c21f8fa29b3f041c19a969e9b0f137c7ec4cbb9aba137c6c34a678172134a3e7c0f32b1e0a54b15820b275d02e605c87ce918f0cc42abc9b9064e299a28ed0011f2e137426f8f9287e30e648694215802650920a8ccbb1f663f0426e8fba817302e426d9594817302e42ab84db1f1628843699461281d02e60ae85570172060c26d95af1f16251c51086d30c924f64a0783b7140a4684042811f1be606bc0e493c51b3e0fc205cc55707be02e40b683e509b63e2c51086d30c661924963815127c24f64502837503a905465108f8b0da618ec319851d02a20edc34b4151944219247c586d302ba0d44a07821502a2518c16f851f181e3f6481a8fe909be3dc47bb87bb118d3fa65c88e949fb33a3c87c843f21950856096809113d20852341c18d031e36b210ac21505da1a0c3694f1b9f72063478946438286190a717c48908fe28ca2ffcfc11c5e062c78d45579252155a1d4c3af07520d9a2abc7cf0aae1b447fe45578aae0f24ab8455788320f2434f816109b656bc7c58c0f128e288430685ff1fee06dc31985572a7e551ca66816d05a62db4205944d06563fa49c291291fb13e862e48fa0a0033e5c85884e11f293ff64b186989fd3)) (q (ReplayFast.packedGroup 6 0x1ee43db91ed221e22d436780ed242e376416248b589ee4732450c5a10032002c1b485b115420fca08cc63f0032185c08c888b89665b5a08cc5a10b52046400c863f0c2e30dc30c46179ec21b4a08cd0010c7e006400583690c8e2a8480282d12906527c30b8a55023232fc62f822f16e9215600c84f909ee15fc2d485a112c6186a269cd0f18b6134a31fc00b06d22d9a318c61516dd134e2698c35034a1c6c3bc841718f5134e005803f00e249043c7841718890066a5e8018859f0c9442a401989a618c400c82cf01e20ed4368841c8c630064269814f059e03c41da86390c620074349918b0839134e00c82cf01e218e43188695140a35f21dec2a119990b3e1df801902ee2cda150c00b09ee34c45d089c318d508065f5800a803352f415080190c7e0ef41df82a10402053431f864702f20b3c6f9820f11462cda167c20128b60b3a1dec0f30c262b9a167cfe30c7d080631f800b06d208043c8817d15a63f8a100c63f0542006416780f3076a191c1a58201092a35349d74201803218fc150868f059e0f8c8d28c65293e1b3426780f309f213ecb72884909ae225463588a1040234c2167c00b06d224f400583690b6216841f9863f00321b341a580b7099e05c4469842d09a6339a00cc63f0c8e0b3c31f86390c621a4c37d800b06d22c2c31f93b10c7218c434986fb0032002c1b4893d00160da42d885a107e601241de40198c7e18e431886930df60efc31f86390c621a4c37d8b410b420a8400583690b62513c1f9801927fe052443ec0b702e2365a3a3c00b09ee336469c8ba7138631c231fc6470c7e1d1c1688df300160da427b84fd1696046c0e7807911a51d1e27b84fd03a618fc00583690f2221f40b6921505420d64347888b27fa1d1c43e863f00160da449e879105422d2c281835902da48541da8a5290fb13dc27e81d300160a841ac868f0c7e222c43e843f17ad21f61ac863f00160da4150868f1aae1b3407683510656527c44587910cee00fc27c874d0b6605f4569887d03ae015c7e293a923ae0f0c40d839f0fa222d46f5843f17bd21f63a68d5717f6133443e48a18e9a19dc005803f09f213ec7e28e3309ae5b946538d091bd518fe150800b06d2191c2d084fd0c7e0d6434788a11be63bbc36893d891430a841ac868f0c7e0f8c1da84f709fa074c63288a102de516c2678a5291430d64368863f07c62e0415083590d1e355c27e84f703a6527c2678c650b66102c262847d06a21b3419580ed113621f427289df0f72477c543487d801600fc27b961b151918fe00583690c8e18fc58582d08c7f13dc27e81d30e46527c15083590d1e355c2d085a90c32131433b84f9099e0d44366832b01da226c31f8a870ffe2a7a31fc00b06d2527443e803f160637ac31f489b89ee13e444d8ac711410ef60b883bc9117002c1b484f7198e323c6958c6912fe35523a3cb73186519461178233170918fe6508c830bea32aa2d9c139027e2f7a1dec00b18aa34646388bf3185e32b40ff83bd29c90a8600583691afa0a842d9863f1116194449e463f8c8e022c1088df32be116ce6be85b30c7e19467fd9005054118fe4b894748b670a840a98d7d0c8e13f427d82d12906527c44b892513ca2a144d08d2918090a867fd82a1077f002c1b4893c854335f431886390d2a16cc32382a1238e1d1c44583b7042237cc267945b0c7e0efc5298bf9188e304c3288c43089a29ea529ca531532302244acbc319f61d123a3c2a10e47002c1b48b0a854330dc3a3864705a218c431c869506962f8c61f8ca30c2d0466687800b007e1d34a4994bf18be03e408c87010dfa1c8c15081ff29750a8615086e08e8f343c6be864705a2520ca4f887d1656185c3a3889518712f8e2d98647238e34a45f14ca3831252fa3a3c6770016524ca5f8c5f087a328ca7293f30e8d31b66198c8d16e612c2612cc4b184a06146034c65801613dc7fe4c5f98ce138c6324b8f801613dc5c78c5f18da334a61bc3e302f52e063a68c3701ae2e025f5c439087e2faa802c00b06d216c42d0817107e53086a5294af18413fdea628b8090fb1d3462280df186d0446088887d14a53406680800a9987002c01f86e1248248cc6228c132a5e2e0261acc3303ea30d262dcc3d0282330a5f1c00b198610f45f14c39a002002c01f92410c2d2cae7fb8b2b03fa316a40acc39102a311a5e1c05100962f0a687c00b07360e746875001a95652c27fecc33187a2e044e18c529ff735f44b8c97127b2222a61cc143028230e27fbcb2b19052fee027804d17f531ee63d81f518c93fa67e8849e9fb3125c05a4fc1a2de1c5417386732d053efe290890a9273076449c854312753eee03d8079232d3ece33a821508d245ba753c3ff1d4d149e2fe85269f2f0a447f54f95826a04fc75e4dd388fe374a6d6c69f22c132266d68c88920324040c781891b8d3e4e26c8f5909b53e1e07782949f0303c48ad4f3f85ce51540f84ea1a18642e433c90569b273cfc7508d931d5d2f065e08f5e8c0b17f4302852a9ee3427c84d84dd21253a860c681891d413cfe7c38ee1030a3cfa7b2c1471e513d8635f83509a030e4c1ce8d009e9f1734b264ce387460e846714f4d8cea0bb27a1d3bd09a90e268b283889e5304b4017810928693c6e01d803f1d0d2dbe8268b6f04853a7674e8d9f1abd3be64ed827f1475) (ReplayFast.packedGroup 6 0x3142417d5a302f52056a9095cc8f87173c59047b386aa0b541ac47478e8e3aca3c8c63505d11ab685d90a7087a3a0200dc15905320c8c356801b100a166cb5047858baa5ae23a6cadb06b11d1e96f8f5c801300246d6474580123eca293c0090a4d181600486048e830024a8047238012327a1b8c00906e1085600482148df70024a81468180121a0225cc009097118de00486368ca300245e9464b801221ca323c009106d15ae004856a8a37002428d436380120d8a322c00912f918fe0048a248a57002429546398012457a318c0092b01185e00494e68b770024a7b45b380124f422d8c0092a9d16a6004944888df002423745a180124dca2a3c00910e90f6600483d88a6300249fd450380124f3a081c00902051406004917689fb00248b644fb801216ea27cc0090c9513de0fb948a89a700249759502898f1ecc904447b86620ccc50d446585460bb205cc0b91cad111600480e51edd10b69928fb887c729641968aec87af0e1449b43cf879e1e1479581951ba90f3e3c28f98878718d41e743bf865624021dec3a317d10e261918c0e813b014c04e437982a6271218ac91723dd0c462638fb6854319244b34289815e367a124c63b1e6d07962f781e48487012c18a42018a660f5a0e8c03b08c904661d6884482231b3472e40999026393200cc5c90131002e0ff8bb280130744004814f0032228408c4009822200240e8800b06d233f2088c2010222006400481d1029e002c1b48311094104460e8800900160da43c881730221074e06b853083a30064005836909ee13e427e81d300f2015c02c8fbb03a243846298951039e3e9a0e8c1d300323eec03b807900f6002c1b484f70b4213e427e82491272074426f8eef094200647dd805900ae002c27b84f918ce31f4280895083a3074c00c81d10486112c4bc42498032074c7dd805500a630340c58bcc848700647dd80591a120154124805700920024005803f180e31fc6818d2b026607ec1ad852118321b620e9c0090032002c1b481d3127a0ed4a51800900160da45a5946f03a624f41da82a1003218e42d886450b4213e427e84fb0512125c99c8a55094214fc7778149130a365ca4f82430712513423d9533179d0a2600c800b26720a2421f8bf085430024625874d03a600640058369092e4c7c99c844b05420244188c3b512790a860058009051234ac1cf803f025e05340a48bed194a301c07b820716fd0a2600c831083a7006452a84cd00160da400487911a3610f45f694671696140c61241d1a36a00647dd805900ae015400484f91a5631fc68185471f7d046600483be822300240058d1b087a2fb2076c07500f61072004d4bd01da18e408880190b52002408c8d3480131c8c00441198c260462088c00902ea044400480ed003218e432284f7166e31dc0e883bd22ce2c4c23895a3276907460888b3700322a8442a411182f200260e9800903a204441a7828883a703b427b81d10222222c5c482a1171d04460e8801902222a8459b41d182ee00260e880ed0012074c8d283bc851346943a341d38df62cda0e8c3e301da05c400c8a55016e344c469842d092d046699386d28013002c01f84f7023207445c0888b0c7e2e245c78651096200241cf837903a614042f98b8517b60a2409c8741088a522a004c651001631bc5f88ba5273207f4004813906da2f920e8c88b023216a42d0817103a2527c32382d10032002c1b494b50486324c6698c6f0b6608bc41841d187c6186208cc11100322a8459b801902222a84076801914aa21f4a0e8d12822334d4076c0ed022204640ba8177069e469437d8746823303b44b081110232191c6f9801918ee2c4c31c8645099e516c0e8411981da044437d8b131a12225400c8b59234a0464309834b293e090c6298ceb0b663afc0c78bcc823303b48d281110df60f8c3a3411181da00642d486470b4204440ba91a505a2527c1a78349023218541218d388233191c00c863909ee13e42bf882f05d10446005836901da260c58584d3022240140bd4111a34a2d641e1834b003205c408c8ab10c8a191c08845b399a6314c6558c6f17e230ac3a685b303fe370208cd1a5293e002c1b484f70c2e04646318c3f0606328c6468a6289a7006432384f709f23264a56857f17ee51dc2f9882f075a258444a8df31a52134a30bc01914a9134e61e874d09a50f0e00c85a90b4218c208cd4bf182503b608c817501d9074e00c84f709f212c48ca89f313e103b608c801900160da40768c77161503b608c81791702260c00c800b007e13dc27e84fb01da1c8c5898d01102a0d6430b85f30786074c0e79167056a046c0f98745006a1b84049923301662e645d2864317150f0e005803f06d213dc5c48b2b171e1944258925700a22cea076c01909ee13e42bf89630b4205e427e84f7205e006427c857f0a7e05bc26285a90c8e186c40a8df3165622d402783510d9e0cac07683c311360b1442787c3129d22d66878b81001600fc3708cc32466318c7fb8dcd184118fe005836909ee31b208cc1190c7e05dc0a7801911422cda445c64709ee13f416881d28c7f22d42d085a90c7e18641ac83e3111605ea45ac0190c2e0d62450c3b5094118fe08c801907724ce48cb41198c7e260c08c8177033e131400c864709ee13e427e82d103a6527c52a88a117122e3c59b840b09d2))) (q (q (ReplayFast.packedGroup 6 0x3ad43668910882f07ec029805900aa216c2258417081e32cc41390d4882f07ec2648427089619acb5887ad0f32105c4b4837d0cc2144c227441780b2014c3e68fdc83f7105c0fd8908882f21cc3e68589127d07ee335893b1046014c02c805510b60f042518057084e0df43308e1b202243540698191288e1ebc3d687b10fa21e6440787f5089e0e940fd929d0f12105c784957684c7098c3ff8515113e252c225807700b2014c03d88b08a2b1ffc131807700f616744a58913099221cc23e84a10aaa0c44b63896506d214522cec7ff04c61be402c890909922a94486859d053a4c3432e890a8df301dc02b805500f621cc37c84a0913f285c26280468fff098c03b805900a601ec3ff84cd136e133c2ce889f120e22c624c8fdc913f015c02a86f98cce1be43248f4c83bb077425047ff92361b7e26780468cab173cb26426391d62414131807700a6015403d86550932238c42c847f2649195603b805900f621cc250829d03ba23d43ff88e684c7241447c85d50e0a133444f8805157a238c88786550d6e1be419582628bcb24343f289268b3b016402a807700f6128423980532aa6165659f847f1221144e23f890c89f7016402b85e72b2113de97986aa895b175cb39447982fe58dc0c1434589f6203a18ec0130a2613e214fc5e3053d0c6e725817c862f20cc27c424f817e179499e84f7049d00de18e8a09063609d418b8a69006e2aa42ea8331003226a201bc037134d0c764d4831d1512076418d8275062e29a4537897d15510c6e18e8a892d322aa418b8a69063622c41988345141217ac4d4875d02a6254a1a2c31714d25a645548a6f13510c7618e8aa9006e0d144d38a08868b0c5c534831d155200dc196833d2d3229dc67682750b8212b218ec31714d2048e2658122862f00dc18e8a0908f20c5c554431d91620d1418e8a88868b00dc9059193155100de4d4803704ea260c54486cf03b22aa42e4924b14ed00de2f986d30b2a29a418d88b10b3a17c401b83448b3b28244c18a890dbe167453b46df930646722cac6df13062a242ca8aa9130a260c54481d90992243c40291b32296129a4c1c98303b126163678274930722c418e8a69130609d4369897d899e0fec4be8a8093071b3c5548331099e13344c18f5902a6200c4d44983955222c45408859033e3f624bec52914ed259e7d18e1303163c02340c2e30d02568a4b1c0d5019e35e4a4a8dfe927b04fc06d8bbe90d333dc6d38868911719d466e86448e1f3bec0c88e0c8bdf3e6c7238f52870b222c52341eb8cea47940f791050bde07ac111838512f625bc095937c8e1314445da87228e0705bc71842899bea01546da893d12c60a243818d9c851301546da828902e605b44b38dd68513350c01c893d00b23874013870f051225f41cc83931c6e38549e295131bb613fc384497d92c6015c02a8de103f236d409a82cb0dc51c3e4b1893d00aa36d409a81671b8e03f4093870f0eae458c4be497f82e60d624b1c97f12c636724bfc2b5253d25f60c982430692383a4b3c1851b8d258e15f8e02927b016470e80551b6a1134715807b00ee112c24c470980ae37840fa80551b6a04d43848d9d253e0ad4a68871f0e171d4417a470985821c0e38491d88de707e45bf45658b0605ea121c9631efa1c0c76b82431e7234fc0c980e320664114943856502ea258449e86f10e161bca4b0d2bb067e55c426c493d84863ce44b18f7d0aca05cc6b9809712cd1bce1218f3912c63df43818d3f01c63b5c0c99033204a04d482280fd024e112ca8445659cd2258c7be870304863b5c79c902501fa40b415f81a727ea258c7be8703048634fc76b8f39032640cc81280e300a607cc6448c17040e02441339047299215946c54243a08a258c7be81691ae640b43818ed702ce39a41218ebf1bda025406690250de62ec2121c9631efa069c4be903f12c2059c71f83b1035205a46b987031dae39a4098893d207240ec1ca95651bda090c0f98d15191125f64b18f7d02ce39a44b0843b208524f649e896192c62ef249ed04312c63df40b38e69087640fc22d89631efa02ac71f4889829a568c07f945b22e2116410a4703927a39a4812902d12fa3ce444487030eae25824bec1691ae624f473495651bda40b4aa186f10ea640944b0c13b057e0d4c4b082f4927b409464a80ff028e0d4ca21917102e61a0416f8d73207e400c644804f067606a449e80c71bd924f60a180cd12f240ec4be893d208925f60a1803914e21b8a4bcc0cd0072496caa14971876e27a222bc20708ad259e75280b292c7067c1ac496185be32224a7c3af0a3524f61ce8397206e40e41ae93c292731a648c081d890b7216c6d8493789c6419248bc19f19e6138cb38490182523ada469c5ef22e922d61918325131122867018f91030e3d2244dcf751bba062c762489594a21a4a445ce510df51cd64cf8327064626c211cc5c923921cd411c487d802625549b7487586aa0d64195926490e7015494148558782132c57b484fab461a0a422c8a70e2915ee3688013245a4e0472788810af623a45ec42698cba09a241bc33110630c8c3df8309100a44da253c4c9094d1e7632b9385273a4a2a27dc7b10dba1e74a3f84e7030a47fa24ac6d10926125473b43dd80261b443338e010d2612542be43d187ba0f4427d42719d5209c223acc0b08ea) (ReplayFast.packedGroup 6 0x94029891b084e008c02480791276176c278865f00aa361c03a40538092014c01089090842009401180791276176c278865f115e01d60de88c525c6225a02cc5bf0e7d014e01080250d5e200403a802300f6012420e86d100a6136c07640538092008c03c8021004a102c03a805300aa01ec485865d083a1b442678289099a4c0474584e88093012401286af0042136a024c02114aa165403b802329ea014c02a842d21fe3c4c714834d032e42ea013c4cd2dd1008602c8055004211cc03b807b03ba009c01280230092485c0f0893a8093009cb5b891a804f008c03a807b083a009401387b90f6e470488792170092179c3974049924623d4264913a804f008c02c8055004211cc23e840b1e121392010c0250d5e1364010847d0092067c0128023081650140a981630db6009c27587b90f6e44cc8879332804f23ac19885e10032210a010c05900aa217c0108027048a009435784d8848b1a7c214888a834713ac89091388093008c03a807b083a09c401286af09b2058c2598049099a054c01288c506621d744214049804617cc012807500a601546d787d30656281436882450622205c40e91ed0dba4c4452a805300aa36bc3e995d900ae0d2c64580230816012427484e50342068c2ff83a50df2098c33c88292741098e02a82631db509c601286af280a1362076c05900aa03b487f4247a2921ac20f0c07500f613ec20e407980ea016403d8246804b00940f086d100f1091e14e841c848b016402b860d0a7107860f089870046102c4a584cd167e13943dc91ed221a21720f0c0250d9e01e20dec669048903b622890e4804b03b401240f5867a5612076c02300ea01ecb4c841c80f303b40114047826a1bca012c02300ea01ec20e890500a60a2405f8883067606f2011c0f503c201e41238023008e18ac46b893f13023c942678926804701640118021004a009c02988e10901091e03c80f500a6015402382471eba257c67c424781ea01e4123804700a60a2402b805502d605d40bb8da31caa0d246448627048639bc13880530512034c02b88eb10ce10441208d5b1ad509c605f840f10d9091e023805300aa091c0b5833b1b45091e02980551eba34cc67c83370bc904465e2881a80f3078407a827111f2014c144866b11ea015c02a807900f6269c088833d10ce161c47e8549048d09c607a82f100b2014c144833d04e10bc619589ea83c303d40f082f106820df4337925086fb241419981bd10cd0d0617881e10be603d402c805300aa0a2477e90b7215e0e541be83411d050df61be82b503c203d485b8059215e0e54029828901a6015477e82f10be62134380877908290df60f080f5216e016485780530512034c02b900f00aa3bf42f98049004a01e41be8e83007604c475381f5039a3fb21bec1e101ea42dc02c90af072a014c14480551dfa0bc42f9834181a610543c392330322550c7a9816d1b010bc60f080f500b2014c02a828904e2065cb6a8f0a84e342dc1ff90ae848b015c02a846483c3078407a833d120a014c1448057017e091444183490bd609c2122c05300b24bb4144805519e6062c1ff8f0a83c30bc407a832b06fa44a440d8817093e105c28991ed247e03d4195807900f616740f084fb0b0907868f685e100a60a2402c80571a1614e43e3895109de49dc2e28b4303c2436480b84010fbe091443b83410df10786029828900b2015c024805501a60ffc1fe8f0b20261f7c09a824503c116763e880f500a60a2402c805700f201ec28f85850b96167436590d907fa307c02c8057004a01e47d081cf09625804116891e8d970ffc29090168b3b16749cf45cb8a861fac2cec3ff21ed144e2e68512882f014c1448059082d144e17880f50a26141443f449f893e144e07a8053017e0a2224fc32b0b96178407a8505105a006419a8862882f418c1ff905e86fb0cac47e93851036206440b923f0f2a47b41be88ef286223d441d85db0656006419a88b686fb195c02c805726220df429f85430a7223d21bec5c52c950bc635786df1e121abc36f8059053a0cac18882f1102d0c4690b912911e90bc68f691df221a20fa0fdc4dd084903d607a81fb0b3a0bc420b86bf0d9a0764188892b0b1223f2188c66b12da0164029805509a223f4488840f06fa42a478281971c2d0bc613a86cd062107ee07a859d0cee1b4c35d86bf00ee015c02a807b093e135425081fb05e1127e03b867700f61b4c268849f099e1afca1b807500f23394335805700a61b2c136834f14aa014c02a851d02a234b437c85490a26109237cce5b10a11b2e33b86d30d7e01e433b86d30cd601546cd41bd80ae014c0de45e5804600848f5459d81ea1b3c188451589b2501c26d444f88021f7220bc0f506231b7c26c426380b2015c02980551136062c2908dee83f719d43248cdc81eb098c07a81fb0622584c45b431180aa014c188833d1ac10c4619695ed10cd07ee1a689ea81eb098c07a81fb0cd6016402983111c36388c20786cf0bca0df44b4431180a6016402a885b0316065c41a834d216907ee335805900a6246c49d87e512120df470d80bf2bda21b207ac26300b2014c0fd84172aa603d420787a881eb1f3403b807b09423c1cb368555062216f407a8958882f098c20b81fb00b2015423e8473089e24343658594889f016402a847d08e61324131866b1216)) (q (ReplayFast.packedGroup 6 0x94c18bc4f9042a0be6419945b18ba2f8416084c7038d094e17282dd16ee18cc129811904cb32e41d6852e84a70b945bb8253197a03743288c3a84a708341db8943187603540678b8d17760964a4a4119813633041cb805100d2325c09784f509de045465a8bd50e2a3174a2d803d17c21b841608d4e822b026c660839700a204bc27984f1007e531c03887550efa0e04241843d05f229c45f04069841a325c17282df05ba026c6608b7700d20c5c0ff82030c66317464281af17aa096c65a8265023232e43fd81cf028a142c08a80890ae60a54129856a84cb11a4665411589e613bc0de8df100aa32f45dd80ef07fe30ec2718bdc8137171404d811518ea325c34181ff29da317208ac09b03f2325a04dc5f7013613d4278811518ea077c3758729009e17145f0803b09e653ac60d80f90dae025c5c694eb18762f8401d8149025e05f41f48cb504ca32f406e839b0db109961da8498813717dc27a84f1022a31d40ef8729009e17145f0803b02922ddc2798b93183603e436b80930136025c5dd8b8d01c6030c0bb95cd198a0abc21f8cb50762127413293ae822b0b741728c970df230ec08a8b770b8e18cc32845c7825e2ddc27884ef092e2f2433b853107220bec668878b0ea9045637c8c3b192e0b742e28be1007604bc27a84f309e2112c2318cb900a2171c65a839307021ddc3bd8757087e33140b5817705ea306c5c68115012e1b5a2e3c45902922ddc1d885c719a214c4ac5472f841601da2e3c03b0292171c397877b01961d5c02a920904123172397c4631972014409785c7073254d237cc14905be32c42fb818926f6306a2fbc45f19950c5e5bb81f9040e07fc63a8cd118ba0b7417283168b8f13cc278844b08c632e41cc83808b8b2ddc444412f825e30ec09f8c96825f04bc6608143192d04be0978bfd026a325a2aac173171912960b38c1a825f04bc07f8be10276325a222c1df18e904be0978b77288645c422c8215192e516c09d8be087c33a0472181931c790dae098803b009a0e5c3d2429ba5760f8422241578d9a16120aac0a70985045e6a88d430316357a059c4cb08464c542aa8a79120623fc0ab81550b8a2724193934b03822c942fb880d101620141b6836b0e661d2c8d984a50b36171c9428b530166081437886e5002e045c14d46f385320c8c3a4401b8996006a029c0531c3e13846e846df85ce1b6e97582e88d5f089c0af91dc8afb19941624571ad3e16cc0be45438a86152456e449589d20d5c0098a13099a1abc24a44e989d2287224ad69914310d5e50984cd06ae284c2748a1d13fa15c45078495101e1b74b4c8a190f562832274c6db143215f427482c48afb284c2be92168db7284c2b887c9141d13a62b88a0f06ae13a43f088188d5f17041ab8571141e120c32d9577256e202c2a787730f2a1f0c50a457186ae15c450c8a13099a1224b638a0c8ae3284c357857114211abe357942f143915c62b888052366596c5064571899215c2357c4e90afb205c8f684cd0ae344344c544e986ae1f145064495a262262a1abca1b06ae28642e086af143a17545099403099a2034402880f0fb2443c36e86b70656283420784ad26d613a21abca1b0d5e284c36d832b2b2628542e28357033e1abc50e88592806283c4028495221e55bc2b8435786561b441ab923b100e224c26d845f025215f434c46db941a1abc50e8a132252205c8f6959315e62852357ca0d0d5e284a365c4cb0d491abe3578a112cb61ec440796990e0a2862357c33d141a284c9388a192cee14a450745378e0a133429b466b884213c433087ee8c8b18b4aac4103820616cc0bd448b89161b9231bc20905cd01260248f828c4f19d410a43c7811e4f641e3457f95720b9c33a95a280330cc400c41c987660eb41f69105016e15fc0e484008c1b0c9410d82388bff1a0c38a85e90a8e179408e94d7114e1b22269d37f044b004c350936f1afe0cd429c8881044a134c7e045e58cde2ae22e5c657128916766b88f7b01ae35722cac3a1074a435a2c3c46d09b516162c28d871492051c3f1833503524dfc1a989a31a9916165248d87066a0aac18c8b93092a114434c457d8526105a2bdc149085915d60a48636863b125c415402180420c720f5c02103d515b601088948a73008443e4513804215ea24ac02109290f7601083dc89f700847cb44eb80423f6224fc0210ad912360108e32890300842ba431580420c5205ac021016911ce0108fea85430084150420180420802232c02123590ace01082b288c300845ec445180422942216c0211145109e01094e8883b008442b401d8042007220bc0210af910560108644882300842464401804225d21fec0210ff90fae01095c286fb00844b74341804225aa19bc02112a90c46010881085e300844a9428980420faa138c02108c1098e0108940848b0084a8c41e1804224a20eec021124906f6010891c81db00849024091804223ea03dc02111ed01e601088f280ef00844764075804223a202bc02111c900d6010803480ab0084048405389be13746e74049926e4182012c40f0d81008e2ea8ec08043014c01080250046241a012c02500ae3c9402a4023804a01540298049004601e42058923242e207436e914280af014c024802500ea197c02b930d117d015e02480570fc501d601080570fc622e202ac0211212) (q (ReplayFast.packedGroup 6 0xcc1b28215039900566c882350456090401c8203027e036c1cb809d06420a1c37b917b090a0054b3f8403089d0b267c8818f05be41fa12bc2570fd22cd401787152ba109f602b963c801b044c936905505723bc4026803b1f2204fc00b818d162a41fc16a8ebf0486424c06d820323b2112c74f900b04fa08fc5b590a50dd20ee410882fb0e5a33c43a8800d277235ea13ec0a3229e030a132d05503f2081c8058bd5214903f6a65908a808f04d402681ff007a06ec0b381731e9235ec07e8253008e1b8480592330e5e38ea129ccdb01b2033484981e58a36380a0e3cdf1162904be0b58f48822b142c81740e981ba0e54aeb93b707fe380a073d2330fa9027602883971279026e07f935480ef0844288872080df083c03b4069876a2f2200bc017177601bc65a809b075e2ddc28d401780d22ff404e80e717c203dc0748b8d009a13cc27a8095002e020a074c09b00de0f7c65a40e78136039c252806f196a026c1d7806917fa2ddc0c8851b1775027604d803b00722f845c6817301cd026e66b806917fa027461d8ccb01d2026c66284b3031a54cc658409b822a03a404e8c3b00d22ff40c68cb105aa321404d8cc100de32d466587cb038e2e3465e812f09c207945f081012ba22a3c009809b1982053465e809d187603745bb87170e3648cc3bc8cb7077a317466882c90e4613f476e41e5813a2d720e3d3b7022b027461d806906fe2ff2074c09d187601a41328bfc813b32f40348bfd009a13d4279809d183603f40748b8d0072036404b86d50dda542a074c0e902e62f82074c03b00de32d404d8cc102ee33141d8842703e603a404e814f197a01a45fe804d025e13c42778ccb179212840e28f5908b619dc9d481e5093e515c9fe8ef319a2321413e95d2813b01bc65a809b1982059c5f0803b029e0ec465e806917fa013409784f109de05a42508b8d0cee335c06c8f07062e325a04dc06917fa027461d809b01ee03f42528be08137027461d8253197a0e840348bfd009a13d4279809b05f2306c2098bbb075a04543cf86d5012a071a1d6c4dd0759104e04e8c3b05f2559460d43ad82d6331217cc06917fa064c658834d19ad094e01d80390aaa2f820e3c16917190456097854c813b32f41d084e3013a2f8401d8115013604bc3d3854c813b32f40348bfd030a306c0b68b8d013a026e0378cb500d2026c5fe409d80d22ff40c68cb1030a306c0c58bbb05aa321427180dd0742013409786210b26166401c8115177e1e3c3be87a708260ef404e8491081219f43ca8780813b13cc278844d0701026e225844d013501be27984ef013a01bc660839d06dd039e0738c3a80df027427984ef06de0be465e83b5075a30ec0a780f100aa07cc0378be1073e0e4c1298cd119721ca43fb871f192e071c62e43ad85f2039c65e431799a2081cae942f989e613bc04e839b06dd09960c28c1a80df027427984ef00de33441cf836e838b232424c406f813a13cc277836f029a13d4277806f07360e4c65e8cb9037a32140738c3b04a603c439487f70e3e31740e282310aa9039e0348bfd030a062c60d8ebf1775027601f806917fa1dc43b68727013a30ec132839100de0e741cd839f198232f4668831717c20be4073837f83162eea18bc06917fa013427a84f301ee1b540c580932a3e2eea17cc4f509e205344f4844484cb027461d8769007e04560348bfd009a04bc0c2818b031a306c5dd8cb105aa321406d826500e102763b6803f022a330421e809d17c104563b8872704a61da401f806917fa01340978115019603bc0388c8504cb080c64b4115822a32f40a787710e4e094c3b68775007e13cc278826519723d8c1bf8ccb08960ffc26d8bbb271e455c24b42658ed21dc40348bfd009a04bc27883ab055207cc03880df190a35341078c75165e317208ac14f0ee21c9c129876d0eea1d9c27884ef01e20ed402a84a1179207cc33b844b0ab63d8c6688cb913d20452129c4f1073a0e6c1cf8393198232f46688cb9029e03c44b881158fee31d46f38c5c813b01a45fe804d09ea13cc0b98167171a306c04b80fd0da9026ea658cb880d3026c660811517c201a421e8cb480d3325c0348c7503f213d427881df0e521c7c08a8be1038e3174341809b19821cc43da809d13da33420e3c4f509de0b040e341158136330464b84f509e201a463a81f903be1cc43da809d19a22ddc08a8cb50232516a076c21301d904661d987150e12084428886692a2d045627a84f100d231d40ef86eb009e026c660812f007e0e7436c8439198a05d40bc8c3b01aa2e3204ec4f109de19e410383a50ab501a664b809b198204bc27884ef00d2334433c8207074a156c3da875905f501a664b82e505ba2ddc27a84ef00d20c5c17282dd16ee18cc08c8265013a3214034820d192e026c660812f00a20e5c1298cbd01be045465a8361278a1c5462e945b007a2f84160852484a7026c660839700a204bc1db89431876036c08a8cb506c24f141ef8c5d222e2e3208cc09d190a01a41068c970136330409784f309e2112c2358cb900a20e5c1c0877b0eea1d5c8b182b528b62f8401d8bab2a8230ec65e83b712850276129812b025206f465e82f908d610ac65c811901a603645dd809d17190be61298069192e0b9416e8b7709ea13bc31382f909f1094e0348c9705ca0b745bb84f509de) (ReplayFast.packedGroup 6 0x3dc494780471c06005c7788191025d01be006909b002a39fcb40843b07b6427a023c00d2136336c099801d001a011c947800d2136005c77880151cfe541c9db80931af65a04115803b253a54a2023c00d002a336c11a401d803a422c006909b002a39fcb4080171de22cfc115836a803b007400b8ef1002a39fc006909b008e5a0421d909f07b6424c1d083e91af604c42a6816b0f4255247a44047802a0034b40909b1cfe10ec84f83e9074e0d7400b8cdb14aa133c0bd94cb222653cc58a90a30206136405184671266368200ec00d2136005c778844d2116112c00a8240801b007400b8ef1008e3e4458a8185031a3d24851907f00e2453c22d908b001a005c7788f91030a3d249698b14801b02147c89093002e3bc400a8e7f026200ec03788210e021c34006884c80e3005c7788f91162a061495f8f48808f053c00e9093002a39fc023909f087e421c1d890a300e2036406f80d31af640b47018079292901c600a8e7f008e427c21f908707622f24225801d2126005c77880f7026200eca96908b072a08ac5bf4047803a424c00b8ef1002a39fc098803b009a05ac0bb8f491af6064c06c90a320fe54b41a4908b048641541ca82030dce0204386844b23b100761da801d1e92005c7788cdb02fd007600e81691af6011c1da80f1029e01540f980171de2005473f81310076559470190a3019a550c22d86f121161bfc9eb884d011a4292023c069003b3afc06d4015802a038c00a801d212603c400b8ef102a606440c990a31c0641fc0ba928712c1007600e840b008e00540ba8173173a0fb200ec01502ea03f484d83a11af6036484f840b1ee2071c7a4950b0de21e8c00b8ef1213604dc2a68439003a421a037c25d04ce04241214047808e01c400a81750281011e0389087008e0eac845835b077242941da909309260e4400a81671e92112c00b8ef102e635ec04b950d0de206443b5876f1c060e041b79195271e0a3c7e84047802a059c7a48071210e00fc22580171de201340b98d7b214603a41299055008e542c09a8fe70de21b940378203048501c666d801500e20ec40ba909f02ce052c7e981c5214605cc22a81d100620d7cae884c100261c8c349841d00e701cc9fe41d182e60ec40ba95df172a19342bc953f0c9609c41e5802080e301c485141c782ce0052071c1671e9101c600b8ef1002a336c0b38f4900e2038c1d7817f83220792071c01502ea3dc2038c01502ce3d2407e8d7b002e3bc484d844b0322064c701907f002a05fc0718175250e00e400b8ef1026e01342a683490f4e2584752822b00e105fe66d813387220e8428d9092820305a47a440fd82e60052074c39d0726426c22d908a81b7005c58a4015802e3bc47c8801503a1007684d80171de2112c22680fc802b005484d80171de23e44026816f213e137c0b68d7b0072063458a907f1d7e0b548498243074224f482a4015802e3bc47c8826520aa3e4400e9093002a29540a680171de204cc02680db038a1a1c04483b107564294843908b040e00fc0748b15257e05fa06dc01d2126005452a814d002e3bc47c88133009a036c24c8b9d07560ee4843908b214a1a4c01f8207002603a423c40db9f22007484980dd002a29540a690a3002e3bc4099804d08b6124c0c2908b1e920e540b68d7b08f200e40098bbf0d26071c816401d802a295407d814d2146005c7788f910266336c1da8499038a115482a8101029a0ad40098723003a090c60b80db139900560a68f910592427c2709093076a071425083171af605fc23c8ebf0026007400a4317802e3bc47c8816d03a10406ae8810103a10b267c880171de209960b781d1830a3d220a0d09f213610e4843409d813a3e4200bc017214504260fb900a81570ec4aef8baf09410236108926c802f005c22f94df005e042445284da810307440559086802f0504040814729ae336c00b808d1af6033406c80d71c06424c816928904be0a6c1a484c11e861362046c08102ee05cc73f808d2135005e84d8081002e35ec0b9808102ee427c21d8e7e802f005c845846d04c90906a659680802f05047a480970072415484d8017111a54a2045c08b2b45005e82a801704565a020a0c08129e2059c84d8e7f02d6023621d909e81033e440a082412136137c84f808d059212cc04082f9867a135a164c08d2b463e447a481872b3a380a120d4f104823184ace4241a9e222820a0c141211602341208265a996568cb4042418282422c046814929fe00c409641419f22336c0288141029253c47a482411cfe00ec82a81870312537ca6b8e0320fe00bc014810905c613e44438243127a2d841cc926d0e4a4292120c08d2b45050604695a321360e5c7c88051013a39fc01d8f9121360504b409241045741540ff8264811b3e4422f846d2136422c0288397011a39fc01d9055045635ec120893d087640b4164909e84cb09947f342c999b65a041ed83e707aa424c02e8e030c2e48ea120d09b1f224a3c26f909f07b65a0211ac94f2d0108ae046845f1cfe426c21d909f07d25a0204ec0d5019e5b446bd408d88d2336c045c62728b5005e0a280ff19b607e410381ff201642947f388330c8d005670182cb1f2241541218cdb002e02bc0c7907f030e2c548518f49020e537c84d82c92016364403982e3002a422caa6846d011602740468386813b))))) (q (q (q (ReplayFast.packedGroup 6 0x860a68291085a068c02b849700ea0ee400a8e1901ea125c52a8f6d029a117422a84d924fe1a7cab88161004257c20d1c14d02f201d41dc83b1052210b400a85cd07f2185436785cd02de0fcc5cf83c909b2222446e40738762059c0ba8bc91eb205341d881751fa6071400a8d8d08c215e443d869300ee01ca0ccc0df01ae36120bfc6d3002d014e0298312828304ec143413d84360e2209bc32502b21d8425387b1101e2022099c159024f1aa43b088052366129a081d2d31c6902ae36880aa81a3568c9bd817a815722640558585092a144c0688323002d03462c284952b2604644c48a0b14060c9458440ab8da21614ac986690a2631cc02b81190cee0d640cf84510ada187434c81030fe2102c23e80ab16da068c69440ab86b2187411f80ab02ee05ac1ed9415271e13644da82d7160d02ae7e8846103e60d645e496430c3a06a411f80d1018e3f4423083592c861874055816902e6049c16b82ed29de2c1a093cf931e8e3f9473e800b20a102ae0d381a9015621eca6740ab8302321c05594cc81a3112c26084bb02ce512c0b494ef2a5a3694093813301a235b2099cde501ae34f2093cd99024e39ac76c9053209604c47d741279b32394c17d917b0e9e1d440d587072466476409393c11a9104be217836680af015c08cc33d24e1042607b8a4a820718d461341018656024a07cc1190d05036e1d993d281b30e5c2ca40ad867a1792049c09306a50286330824a813b013c68b40998d3e080202fc1470b61015e36882910526026402b8101091a18d434c84171202017c34d4057815a0264368866905220a4c06c80570f3618d4176809d10de095c1549550813b005414786d10b0a19a4149809d01b202b402b879b0c6a0bb414880a101b611e42678d21190e07c4a7f955081b702b433480570f3618d417686d10fe2036414782910b0a05c426d8a211bee3484a7f829d03e10286056828f002a05eca4a86d119f1015e06c801505260a3c3688669013202b4ac9858518e6105c308868d029a015c2b884db14422ed427640578cd231cc06d82ed055a028402b8526814308a4050860502f5015e15682af00ad036e2b38c7305b228bc2988033005e06d421984b50a4d036600a8293051e0a4436880ad016a1a64b618c4f2ade105c94094c902de034e26d88dc815b026416f86d105260274a2d9593255e16141478015015a1d3426d89d71a523e3c52f8fe5201241444b181f50e6d02b63688293013a516cac992af29d6136c069409dab2619a43688c7300260f741c240998da2024e00a835480470a3c07c4015869e008c34e81a70cde53e404e80990df6535c313834f00465a642a980ef002a05cc0ba8864802b03bc0d38023069e154c2d694f90132535c34e83490cde0274280954d0b6216bc081816b04be05dc056837d06ce03b42dd864701265a648c98813002a0dcc95780db01b2041601b83271b6d040e011834f134e5a647c3834f00465a642a9859f013a024c52a81f3041e084c28b83c702d213346dc409980460d241a78b65013102761a783490046269cb4c93370101008e081802316ca0d2407482e7069e0054082816b013a096469484cd1ead03f62648734813b0d3c011834916ca03bc0d38055020602740828169072203a41738015289653b407e8b6c820b0b9c0778da304b2031a04ec103034e0d240118b6505ce2b5c322834f02ce047c082809d283d040e1a4802305ce0d3c341916f0e2a059c339809d166903a6996937f1e7d008e0a380ef0692008c43c87150d06510c107857f00aa03a414a80f98ad22cd2074c14701de008c38a820f00aa0d24341857f17fe0d2401186830afe0a3c38a9167028e03bc107805510f205d40de85770391008e011834f002a03a41a48b6d01b61b14198828b051e231c07c802f01fe4934069810b02564c6426b40f9828e03bc13c91711d9e583408f80d329be553488282c5242e206c3e887d901f214fc2a48699006e0c9c4dd40f98fda17e40eb85bd1d7202041f540dba8b63d4c82c8e8301b603e415f93f529da07e48074101891a5b0a04bc0e30bda29aa011c14702ce1a0c0b4956525d62e4c0a9834f002a03a4090834916da008c17482ad012e493408086c501fa3a0c046900f1fda3604adf81ad0de904061a780151a52067c03c8103021204044658db682133b941c1853c82070c9c465803680470d3c00a80e901de051c0b386831a522db40b4956502a604841a4819f04f23534a76839101fa0a3c0f781032b7e231c19885c3058a1974011840f064e3272081cd2916da040404688c706621704162865d0046103c4d64101934a266490b8331033103f66a382cb0d8a3a0c82c808d1fda56fc707813b03fe262405e86e281d3051c0778349265a35fc9bf82ab17264bac174820b1a9a4cdc2b481f081c70cc4199835681b73a0c82c8fed00163d4a06cc43501b239cc7ef8f3d027a0b0c19440d981b23da433c8f5e81b30c0c1628543123e002c74d40d39ece3a64837800b1ff1027612c8da28127198c04988f0812f0f0c31a863d01271074349408d98f21ae2040c62d0f2101c623d83e280df3bb47a3819320f5011e19e8580803b096491d4017803a027400ac01d002e3bc400a8e03019a06440808d7a802b55949db801d002a336c6bd818101b2035c849829b20590076006801d00de) (ReplayFast.packedGroup 6 0x56249d6426b867205ac4e5423ba80626ca09cc7b31486275c259823b1b123ef487682cb1c56245c0c790bf13de04e486f846d05f104e67de813901ba0e5413582df203509ae01d81f9060d08ee52181711f7a2f040c393b71c5508e671584e31c4908960fc8736843328045308a9514de2682105cd29002d06feb6f80c483730a8c334884f05d9039e07381b91df21704b3689c68373039c4ca88af1376207c01b836300b2213c2f489fb0f920762073c26b037209fc2f980e7037e00dc193817e837f134c38a8aed022306ec30640e781ce01640888a6f2b5a00dc2698ab481cf0ccc53781bf006e0c9c07341bf86c614e43c28acc81cf08642ec827f0b8644c4ad4880d25f608e4399873d0fb219740df823b049a2b9407385fa837309ac52c8225100a082c13581b914b10c4689e8714844b44c401b82252d561252135c5c30be60cf40ec826b062200dc1939135100a46cc8a58033092a086c1c48153094e28ec19c8a290a520162188c66f0bfd0c0e422804684d719bc19e869d060609ac8b7821515721c543418b35028a535c9f4426b864e00da073d54301ce09aa181c30304fe07642e185f3226a20343ec84ad00662ad2181c27f043208e40dd8715103e00da178c0fb0929082e88791b3145213a48a386231afe22bc0a99127147506e62ea801880b3274402c8b3304162b0400c80591666178457a405993a206e436782750b8201640a9820b1582086c1c4969d006d06e610582f11581016602c8b1d03b22744264820b15820c9496688052366596c57a405983b20164519820b15820c0c0dc82750d9e0bc607d89d08373082c560832d043a274419286c703721ce202cc20b158217c419f8af506220bc44e882750b4e16f42e78325081e175c59481b90fce01648f28b2c8417134c1058b33062f19bc5268032841700dc9bf89d12b5a28ca0f8c275004b170401241b9a3da4eb2019d37f0065036667181b901b243aa019c34305561a740ab936f1afe4664023932d0b72089c0ad803500662f1c4d18dbb0aba16c4a6b954d041614340f840339afe0d0c019816b06a10c4e11383370822194a019c15726de089c6bf815b06864cb401a85b92332011c155866f0d3a36ec2ae8351028e06a402f94d72a9a0d9c6018535145a4f640194087a792022404383770d1207c2181ca33017e2bd217dc5a70b4a168c17785272b950ba61b1854709b50b6626c825885af14fc34b42c980ae388213dc6d124c508f61a680168257134c567871503761a0c4ee85c92d561834192821b101a202c399877316a608f413d8b3d099a3324341811302560ad44968931099a0eec8279083163e080c313841f1e1a0e745bc427bad56202c3b98279064a1724089892d126213140ba8351167a0cac19d8f7f254628f4a85862904f61bc47868447073a122a095c2c909a62b3c38a81bb0d06044c0958b4f0b820da415a892d12621a9483c880d10162d1439987730a22112422389dd083e5a8c192821b0c4e2d4c66a864319350b262668b3c82570da4341811301562d4459e8b3f099a11243b9880b221a2772014c031005204ac6e1414b829605cc0ba8ea309310b0e264813680cf019c7f4422184424c3a0d5cb9d035505360a6842c83e7372c70284e31c0d064e6d58d3b0bea07cc1618dc503263592161c197032a3aaa0f9cd3b1b5617d438781f28563133c05a41b987460e941f841559a5a12cc7424131825610a426181b9026103263eb80c908520552156d17f02f509661a882ad079e4edc3e7920f04b200a40bd81450afe047a156c3cf24760d42066c095019a1bbc05842a98fae4b4c3e741c7838e398214fc4c90cb612141a29576846308c414f8d6f045e358a14fc23704663f3a118cfe1204e08c46bb429d8cb227da144c0b3153909960a994148293052413240ed856203b418f4287838248fc3999365008214fc177849483f721a428e81fb1b5d06ce1d981b284e341a4835843b1ce5099633486fa82230ccc088829e84bf0a8c339833b2b79095e32482ad021a0d02129c03500f62532078c3b701e20152125c6750c7d0906af7831a806700cc01882358802194a115c879051106c610783d3113a16a430583df0361082622c8626840312c405989dc83eb0d8c42741f39ea23d2c2fa8f34808b09b40228971108d073e0d78209166a27040e741c58b565892098c1ed098503ee192801680e704c403940ef82ce06aa076c227006901de1048df280e7013401d8b7080cf105c30e4065877e17ba031c03b007a00e4033806300ca3c6c6a58e6300e613fc2888e9b07be0fa47468e9701f6132c2af89150bea21040f0860d118101ce49a8073007200ec0328d4b1e360fa474b850709962b8c0f0891480e700ec0328f1b007a398c52a80771c15019601c81c503e6004c15a8d75007e360c039811d01f6295403280ed01de357a0e2c1f300260ad403980eb007e05cc08e8a550cee03b482d8fa500cb018c0328067139903b607686990d260ec40e2407380e607ce4488017064e2102039c97f002600e401f8d8306b201ccb618a5483cb202c40c911883a317cc1f241c9855a4bf20e3cae91fb60b0c82741ab82de02d20d1cf1d1f861f4c0c682d5218903d62e683f28043068c0a6807505220a3c02b80210696182424b856901ea16d44448e9481eb0ec40a6842d07dd)) (q (ReplayFast.packedGroup 6 0x5e408e8a5509f6290a003c01506963af419d94951d62000406480af0696005c00a8e591ce203dc525820703f23f247bc856116690006057834b002e00540038f73057a026c1668e59007a01ac03680011abe0e440ff833500164fd407b8ebd029234a204dc015000e0d2c057803d00d601b40008d5f0e2a05b41c5945b19f100067b981ff002e0af4000870a807b1c5405780150696001c7b981ff002e0af401e833d06760cd45b6809b046e357c1c582cb1bae02c437180bd116a13a2058c13b1f2a516c72c409b866a005c19d8f7303fe0af41958989133208740588f7901364e6c092853f0e3e19748eb875110320bd417b8795028619ea058c5e303ae21d439e8a3e81373f247b981ff002e0af47bc80ed2736049438f85210ea23eac17a82f71f2a026c9684007815e04c40ff834b002e0af409f833d002a0cec19a871505ea2db43a886fd016201ac06e80d5019e001c07f8cf9022e36d40b6884d173503fe16a92bb19bd001e09f81ff057a0bd43a786eb065609e416f8007045a03fc0d6888503be09348c19216816302bc09f81ff0696005c15e82f50ea21c7c3a786eb0eaa0cec01e832b002a1cdc00080b105be046416586e7072205040a48f33035a53440ef84ff0a3e15144bb8213255a015c9d54149866a041c04f817102ca0f240a494f129d6116425d4149867a0d2c00a80b5148604a403a93e08283350c6c78d6b030e06b4a688d5303be53c42a2939f072e362208cc2db01ca0b541c58be70aca05ec6c78ba9028a16c2058c0af0696005c05882d507160462058c13f05ea1d4437e801519f2045c0b681711736068c5d884e111660f7c67940018e3e48cc15e8237000202c2098c34b02820d2c00b8715002a04c405782df1cf23f2c02781931bb60b541c5814902f5064e0c38ff91e5e53c47fa814f28b6398a0a7c13f029700ec15f86e3090e1cda0a4c145055904c606781310716376a0a0cec3031606146ed82d51e5d04c67b980d51acd04666a881851aa5001e09f803d057a0bd43a8871f03864e6c00386e3019e035407fcde1071635aa076cf731ef239643dd84c72735002e72c8f2d00163dca057c34b015e35d400a8f85023241bc1c58df5030e3cf4a78834b015e35d40b8816d04e102be1a58caf002a3e1419e80af01da046483780ff13de41a426f906b053637d40c3895f1e7903fea78817b05b632bc0a280ff20de160c2d840ed8696005407681199dbe3e14186818505aa3cf2076c34b002e32bc19a82e301da34a49a78a5481db1a043418d288193083c44e40a78472375a030c13f02863ee2028d2d304b10016776907b031a3e3a001c05b00060074002938f05be0d42002c003000a099ca83801d06a10016001826700b60b940028029014e57b40f782dd00a202ec01680a301da04c408c8331120625cc49883c10bba056420483050efd001600181ef03c6016c1728267000a018402895a3019200b4051838f1d1241749fa8141056a3b3a064c05b014e000c0f78051018a541c0448085071a4dec7aa81891f51029e00181ef04ce014485680a7071a0e3c04495c4814f000c0f7805104ce42b48ba8ce900b60b7423780a708fa016c2c186ac814f000c02d80a705be0b74064945b0292118c6f495bb0fad05260288e8920ba0144001800500c24fd416094ed1fdd032602d80a728b6000c83280a7000a018474793f5058253b47f940a78026000c02d805105be0b7417280c9014e1f5c0f786911bd2347c10a40c98026341c86d850104125732053c4631a3e11ba001c003271e013c7bb800300a2404402d92d325761f5c9878f3101924054231901909c646bc48c8159118502962f986d2800701440279011276e0cec0019507005a029405380151da209bc9f788d327c60fca001c04f1eee0cec8068149009e4edc6b4823f000601849608fff286608cc804414983123cc20a0cf5520ba3a240058fee8233013c02882c51526237a06fc805101e452c36e9303061d01fe4de8a6b15c2565c24a4067ac820b12032cd3329e20192006c14f093206640a7801503520ed424b83ab07620ee41c88119001a052c049868b00ce01fc11f8149276e316426d8e5f032636ac69d83e106f2037c7ea81411e7507162668a7c829305240df81c480ff125c00680930d0a0ed41d583b10772023c03f82af2c5901fe7b2807e80cf003424b819f08fa00540a5811907720ed41d8814f0352019c0e984cf0301074e04784d506ea0acc15381d5125e26d4100831f1a5106660b4816b1d450466006849700d31b34049400d869a0ce424b800d17920ee43f8931909a9003624b800d0232198c1a6814f0d86126468283b1055d00360a5849706720d34006817710922f2412283b10fe212f426b856e801b0d3400680150486125c33b8339029601a45e4839107720ec478d819920c641c479e8d75040a17d40e94199848606641018343057e04ec17e87510eaa1bf4373800515350d0e1218e451c92074c6a54341935e0c8c4ce433982d605a47518bc880cf1b4403343299462293c3358a2686431364880431fa7fa1cd42738b870f72231c8f6957686070cdc88f42f9864a3bda157cdbf07f102b619e869d015a1d141814223a7ee56ecae581ef055e088c4bd4079835e158c2bb850b23a6015403c81a906a10bb64dd8831006d07760ee931884ff) (q (ReplayFast.packedGroup 6 0x2014887914b00ca2d7c0368b2315f23d62036d2a7160101960348a5480c7058c18a405da6ce155a02bc6d300ca201a024d60f08ed00ee9c782a8804719b436485f104b24b4c010cf8f1bfe063c83d4009851e0a4c0638023001200840b78001002a0d1a011c0210002568ca2d81450e2a15fc011807480430024267803b0002005416c803d0d060024267805714aa183c300861300760a3c1488001002a05c43958cff00ba10dc0368063265a098c0af80e90042493407a803509b2351c73a837306ba3a14024871d0ca6036415f809d0b42349c172901880db041c0878ad705ce1914a0f40638b9a059429584d90085017600484cf00ae00f452a86010c26173400084970cea00a401081650a56010ca788ad68043000433a8029051e015c996936f066e0c4ca3480808013015c01e8a550c2600ec2e6828f0526000400a84eb2c62030c00488d9105600840be867500520594996936f046a0cda004c03b09b2173401e86132c6200ec02b801509d618041478001280a07840048251045206dc040824a807b0004049403b80021b3c049403984560a9a00eca5527ba0c9400f40118cae197c02c400b9e4e566c15f80b8800f07840b1862b07f9000612e800705be02bc1a58017002a0b2c005803900220cd416d868105a2001c000820f0af602bc1a58017249a007401794df11c2327415f8e98802302bc00a834b0022001c16f80170596002c01c8fc7000e02bc00a82df06963de40fc8017007a3cb401d82bf2d5100f600382e305b60cd4057801500020b7c1a58f7903f23ef4165833d007a12cc0b880631d3a05bc7e492d11cb20e945c1403d9f7a3f0c05a843b08d2022c72c403b807a3962008c0150696005c057800700020b7c165800b00720cf409f80cf030e017401d8113057e00440a5864303f23ccc80e901f066a0b6c1718063096e1d042878e7080c7348426b872508d213e2008c34b019e3d7c0578001000e0b7c1a5901b03f243fc00b82bf022600ec09f820f067a005434193f50dc61cdc17a8011072204e43a78587081603cc37590df00aa077c0ed81290bbe0dec2918a83038a091a02ec00b015e00541a58017000e0b7c165803900ba018c749803d21fd01ae234808a80bb00541a580af000e0b7c005820703f23ccc732901d203e568c0a2846d037a05b40b79013202e35ac521805c80c7002c0c380cf06960b2c0318e451d3202bc09f8001067a0d2c341806b034a137c4af8e9680d71c6438d8753298e4d6474389ed1d35018e0058187015e04fc00a834b002e001c16f82cb007205140318f6702da05bc6c78f8b12f224e40de90f480c7001c01ec14529ae022a01cc6a10d3e315c640813f019e061c0fc8c311a6e041c0b294f1013e34945d4814b00722fd4ad1816f08da34bc68684df119d002e19d8015069600046eb8bd100d602bc00382df1bc207e409f82cb041e005c00586810af600746ce8e251c3a00ec15f8f8c801700546eb8bd100d607e409f82cb041e38ac0a78d9d028a00f46a1803900c603ccac7829500aa002c71b85f307223874290806c80c738ac6eb82cb1c4a029c1d09240807b00546eb8bd100d60b2c10780eb007a05e402a80530722018c920406b9d3a00f4677401d88c64d54427802f2499002e5e895a308d6022a003c33b247602bc1a5800b003a3b2c0fc804f002a3af40038d5101aa00e47ca8db500d60c1a036c679119901ae005833b00020d2c0368f112b1e3c8c03583a51e2d01ae0368f11041e05340358683180101b660883a307363c8c78180f913d901ae608820f01e6563c14a8f230c060f441cf8f02803b00048b3834b06762cd45cb94ed056a0cd400a868305c2002c75e80071aa2035401c80af1f2a01ac10382f50eaa115c785801d05963d74321878d1e2d01ae8b38f23010615845bd400b86760004057834b002a002c035820700da2cd48b382e1066a061404182d516f615847b44083a9da004c0d78c4d1eba33e477f811504b6098425c406d815e01ac0fc834b002a3c3c1a580af00d607e419d8207203e3204000820f01ca0a5406085fd0c6101ae1a580af000201b495782b51ce2002c19d820f0316020c03582948107005406580e501e61cdc67c808319e501b6005804d0676001c00a834b015e3e54000820f002e01ac5e389a3052a2ee406580f30212062c08b8cf919e62e6c01c806d034a020e270870280db3e5438c871b188254ec62685111c2901ae005804d0676001c00a834b015e3e5400b810900d63a7403687370316045c5cd803900421b8c71580a7074a563c626406d85260cec000820f06960cf400a82b529da4be47a684db0e8d01ae14980c680170cec0038015069602bc7ca923b002a0d2c6af803918ae00040578e9d001601ac10381f91f923de40d794ed22ce0b8407c86830a0609f2035c0150696357c01c8e9d00163ed46eb8095009a00040358fc900da0e541cd8fab1f4a0d749e2406d80725492035c01506963ed46af8dd71d3a00e40578c410105002e0268001041e02bc1a58017002a03ccac782951f92081c0848e5900423ef496883a522f5001e19d94950002032400380af0696005c005806b02e205b4036958f007a0f7c31792fe80db00546779431166a068c5cd8cf31e1e138415f822480d7005467c403dab1e06c2005c057069600549578e710042) (ReplayFast.packedGroup 6 0x83409894cf06ba4ce4238409182ce05a40c9892f0ff61b6c31b4087838e069c45784d31afe05a4155801526fe0cac18b8d870fc619a4043937b29da0244199864d125e08020e3c8af038d07365a68350822f4dec08b8350838f0c5c26c41c5866a0c0a0e1c1fd01990626266802480db01b40b582a0813705e40c481c301360cf40bc8aef0906295426a84cd27d2255c57d409b8136070e0e18a54813705e40e28b3f14aa13344ab8afb099a1c1419e809b015a29b204dc805229620343ec85c106460a6440f8a1f03d626fc2cb809a838b05e40c4cb3f152e29520bcc1d9006605e45668589156905e60e18afd099a05e419289da82f3103c2eb85c10d5605e4756880d100a067c399914b13b6039c10d833f062200dca1181890711070e0ac81bd8b8215620d9ceeb1e8a06446fe41b1ad0a3c5c7af938f032238aa0d7c4251845055e342815709f106ae0d58d60835b113402c406180c23b547c141a189b606840d5c8530c0d068626d8d60830f503419d818681fb03f4694413f867a008209dc5d30a9236a209acb471c220682030c13f026a018409d8c511d761a0472b41a5a18238b40cb8f18834741ec77681971bfd06866e48eae83331afc00b419382d20734497418785462d22057c4a309920c82019c5f30065015e2f980ae801317cc02b40078012001a0bfc2fb000d05e62f981f080eb01d40034163839e001a022c045000d057e2f9817e815702ac00341578be63b1a0a7c7e1000d05368fa8006829717cc7c041499e9e001a0a2c5f32bed05062f98d1082732b2400341378592001a099c481000d04c64a38006825f0dc40034125a436001a08fc473000d04762f98d04823317cc57341178be62f1a08ac451000d040e2a8800681ff15a400340f9ad4a001a07bc871000d03d6b28800681e7579c00340ed8a0a001a075d699000d03a6b24800681cb18e400340d98be6456a06ac561000d033e3688006819717ac00340c98bce001a061c5cd000d030620d8006817b106400340b58c36001a053c619000d021e4578087016a001c0ab8ef31afe054c0b58167017a071c15587fb0fc5021e45783510b0a02d400381570d5e4cb435082ab063244749268bc71346054c0ad85af0b723bcc08f80bd038e029c3f18d8728d23534096808704a502f65058f6b13fd02d63688092816313245d640af8a1206ca053c15b02e200d413185cf06e62f1c92683f3037a1462050d0211d9a065c6f1409d881e1012045c00d0d29020e0b381aa80bb087c02e40298cea00a203ac00904f501b612b82a080c70f3409740038006348a02ec02b243100ee1eb812c800f018c266803b000e017403680751662108423f8683022627e42e483251e1901d602e803b000e01d40ac936d169d01d6036805d0076018c00384cd054627e41928137100605fc5a7832b03ea5112036c05d0076018c2668007154e3f3452b801b169e0a64191806d065627e410d8809101620148a5830f02a64c64a028249166207bcb208b0c80db017401d8063099a001c14c82cf13f1017600380631e4a0cc417f806d101620143b987bf064a0172036c06305fe1334a0193ad1012162c35b88190ee6017602e8063099a1a0c08983bb13b20d8c4e7400780c600ec266807509a601b455389f9269620148d980071afe59845a7406d8076018c266806d0666020c5869217102e47b4886937f1325020e036833300c609dc4c985c9000e35fc3af8a3880db00ec0418805221e44e490b912900da5002041c063099a500c886858b2d7235fc0b189d880eb00ec46a88d115d601d40418f9f13722bac03184cd221a2034402923f221e485ca00957504be2df4177408380c62bac26689b9221a20148879129156501d603184cd04ea1b4c59f8657004e232c0f281a10f2a19ec4fb83a3040e024c195800126e2090c2e4948a807700ec032827480771a7459f8033007601d419e808b01061d14031809d14ea2a1c02e827e813b018c266801b06460a6435488052296276410d809b81be508a041c08b007601d419e866d00c6133499180ad0136020c9c780508137589c00d8a06811759dc01d40839f9a0cb48188a7480eb00ecb3b803315962accb3685c9137100ee33b849700662cfc337833d00ea4c8c9f490bb01061254559803b2ccd020e0318b3f099a0cb45188a27149e0ca421082970602028435440758cee018c24b8b3f099a01d4041808b02662c6c267909481170c8cb4e8a7e810719bc0198063099a020c3c991ed07761aa4089868300b901d6019866f0cee018c24b84cd157e01d4041c65b167e1e5c3dc91db09ca139c090818b0816067c0c6845303e642e417580a30966257203ac063099a47b488689b880db09dc513401b82b2006c19182990b22163c1878763095500f601e835880c7018c52a8065867a01a2031cb5f00c62904032806d15a9018e0318a9114aa0a8c12f833b288a2d5c32e81f5261a2ce2031c06515aa018c19186a9100a452c58289e280cb29540ab84d326fe2d7c54889e32b5a2902031c06500c60cac2658b39098a01d401986bf15aa56540a9858d13c501d65af81e106762b54520806d94de278a032c4c509962ce4031832b00da0cec032406d87f6501c1b18b5f15aa20c4548406594822c0405f833d282a136c081406389962ce41e484c500c62b544f183252d56)))) (q (q (ReplayFast.packedGroup 6 0x21401696db190e5b64087810d000a19b40244005801a00c426a8004805b0034018803b2d1241d47c480d1031a3b9a015c00d0062096401584d1276e20bc6c9402b801a0964018869d276e13546c9806b02f5008e659800d006200ac19e80228057011c366931f19660034018845f0d7e364c95f8134801b00c40178199006201a401781a9034e00cc02386bd0d7600ac0168cb309aa00ec0288641029601ec1d783c9099e018cab0800d003e016c77090731cda06b202dca55002a0cb471780990152370a028cdf920ea377c0ca937b1e8100ae015802d80d200bc2688179033e00cc52a809b2422014a015d507005600b40d4802f008e1aec0d381bf09aa077432482ea808f00c400b402f806208f401893e900d200540d3869d00b619bcaf6804700a21beca218f29010200bc04789910a5a39ea028d3e904d6014202dc03103465594037403180625a74056803080a7133455584892d8d01460348179167e00cc0bc809b14aa0b142668956806300cc694803100660144b3b873480a300cc2548db3193900c6019804300c20194082848500a2014ca218031005e042c14f81dd0e69014e019804300c20194082848500a2048432d95a300a61cd4b7091ff00b61e5c0a9810723825a7c262947e80a7568c65984cf007605f40c1833d26f64edc0e880530a3a063c7d64061806634a2028c0331a5200cc02880650209014619e8033008632cc0289297217e065c0c68e2b1f7a269c9c7405180a200cc021819f0a6d014665981af08a60244af6805080b700cc659869d067a096435e82410cee016c00e84532b4605eca4a83d904aa0d4202dc01d0881010e1a08327064a2972006d0771dd2065c6fd400b9966031426b800d01a6021c0008061001632a46678c9118a2302c23a820303162f2c9db92d31d7e2e8c11f804304660a12005c00d01da021c0628cb301a6018400080a3014a0034acd8cf50406237433b86850d161a3c2d98c490016016c04f803502c9016e7938cf511ba016c2ce8bef030608cc04193e512cd002eacd8cf504063c9c46e817102de16745f7800b017208cca3c40a3814602943478d591839028e051803502ca043c08681570149021e069800d0f9e021c0d540d381da003465994eb01a615d405240d39e3e30a419d87d6818b0034659869f092e031407f803d0aea034a07fc0c5229e125c0068cb3102a03fc34784db1ab21f3c0008c1c81ff453c40a80ff001a031475940ff9966136a062d14f02c20314a75914f092e0034659803d0d1e136c0d081191892000467a8ec90bea20e2076c00d0079036e1d1808a814f338461640598b825b2cad28058814305642648126811b19a40fa81868117081c532407b932203c202fc007014d015e90b82c5066228dc9c28b0e80ab030c076403bacee01ec02b84b7095e022c01d808d048100ee205807b00ae12bc21786330c7603ac659808b14aa1a5c02a803302e600ec20393511a5100ee205807b00ae12bc21786330c7603ac659808b14aa1a5c02a81730c9210c434f805f096e00cc9e2957b05a61afc6948181276e06cc01d843b1a39023652a80eb19661afcabd408b80ae10c403d84af096e18ec32486330d3e022c35f82410d7e017c175408b81d6103c02b843100f612bc25b863b0c9218cc659840b0d3e290c02f91550116374c0d8405780f603ac20583c9099e4c64046816927be0fd41f6801501b6103ca65956502ce2e4c65985530d761afc366853300ae595c7eb8dd301fe17d405090291da6042473340ffa132419c78a81091d21036e075808d2632059c659803314aa1b346a2820a811b00f498c816102ba133c205807b01d632cc019869f0d761afc046821526f601a408081c90802051452a840f02aa0544539854f0209024635f8086811b01ec35f9319099e03ac659840b00d229540fd8087a5820d4203dca21081618ecaca84cf00f6295418e816927be1b241a686c280f703ac65984cf2b2a10bc31d86490c6600cc34b805502d25b740b6882b027e0b44694405587920fd406d83ec8077390471c81911b2900d66bf815b115e00ec6c3833500120c5c02a8167034e05ac01a800d09ae47c202ac31700760cd49b788af09b208840d5403b820e00ec0438147172600d60b38169002a0cd445786af03524dbc0b5932d006a01ec2dc8335265a0aac98384d300124fb41d4805509421b7c0f394ed145e08c404693fd1d4200da043c03b020e0cd4155937f265a4dbc08086750626073201dc4d30fc653b40558585066a0aac00483170d424c1c996936f2332089ca2d808d007600540b4823113421cec4d540098d420cac9bf808705564cb46bf936f2332089c00485851b0e1f8c01dc669020e04040e6812900f600ec34440098656021c18b8091001214540d54009a6de089c2dc8d7f06564cb4155808726fe041c08086750012094c0e6400986564cb49b782271afe041c01a835d26de02440e3832b265a089c6bf8107006a021c9bf831706c204c431680ff001211c408b41319afe021c9bf832b038a040608b80ff800e0d42048cd7f26fe4b4a043c1c71afe05ac0d388af09a64dfca2582ab06564cb400a8091010e4ff40d24087865604041558d7f034e1b7c18b8087014a071c996936f044e056c01a816b035205a400a92eb26f601ec098805501fe28b2098c5b9011e) (ReplayFast.packedGroup 6 0x29e2034c005154501960028a6a80c300144d5405f800a27ea02ec005132d016e00289c880b300144e94055800a27d2029c00515c1014634f86330c7610a437d4045800e030c065833b05461a0c440857f00ba0d4403b8173023605d408f84648083032c003833b0e22015407c80c1017a01144b8851b0b6e0532018c031000e033c06580f9022a00f2018c00b006200d402089ad06621cea020c7050e760cac19880408093133400540318baa17040058035003200c4382873b099a1f24406832b157a1f6432e82c504be07ac021404786760d42018c5d5003200d40178031058a197430f40318062205c8f691c88063175400c85c1006a5b2c25f832b239220343ec825f03d62972017c031064e00d40238837226220148879217058a014402488ab2d960cac2ea9131101a1f642e4802e80a300d48988805221e485c162880d0fb248fc19385c9067601442ea81eb00b1014615a82ef01d214fc9b28adf0f8a2aba017c02f03d655d455d4049806a20dc90b82c5018601d2023c005006a00c40058047156e0b0c14c82f904ca2bfa023c005006244c4402914b064e002c02382c30532086c17c8dbd2846054ca0a84cd01be00940558b3f16a1011e00584cd000a002c0189131101e1b7401a83270b92011c01286c109ce102c02a80cf0091011e0028035001600c4898880d0b92203c36e880b0f2a48fc193804709ee5b1c20580cb0156030c02f8aed0a7e04e49b2865915c203a41624047800a002c01a80312262203440786dd247e0c9c23e84e3008e44945708b3f22862bb456180ab0cce19342eb82d71b51011e89888052366202c3ca880d247e17241b48047000a0da401a913110161d2c1938b3f087a2bb416380ab037607042eb8da9054a2b82023c00508fa00d431492a9159e5054267804709b603bc5c84047800a133c34f803506760a5c33a842911b22184162804715c22ebc024cb3f15d9011e00282b7176e02ac576403186760014005803500520ad4018832316da010402385bd0b821a8c7d080ab01d226ec02b865710324c043ca8b3f0271011e191823a8083178401a8040806300140058035005200c44de85e1275a010640688050fb2443c3e292a7242e26ec4d782c5015617040f54031906e0a6402085910b823e8401880cb026e20141974041800a0a640058837006a00a415a940b101a201402087d9006202ec01682170a6609b4139812529da27d4790840f0a8204ec29f84b11dc627ea020c0050016203440287832366452c01884a7042e165c2cd89dd013a04ba018c005001646cc8a584a7061e09944ee402d84f212b40034029800a26b441b89c880474db4185400b800a002c011802d006a2b649778aac8017002c01180351589008e00280290996008c0168a55015613fc0ac8f6b0512008452283c5100a2da2014c005004600b452a800b09fe2cf45428021146a29bc4ea4023800a002c00d88371679008638a833b2c11002e0118a550052002c0028029056219a4018934f01260cec0104031800a19dc01685bf005200c417f834d014e34a489a880d1016201491f87330e96443c8a580410532011c10d9285224a0704582936116a60a041b682c712922e0a023c005006220dc4f34041800a2a54b658a7c805329541b180ab0042133c0144021800a00c417f8d29043201040109423225a263a010c03122560a0c010402986c600c417f8d29005a295405585bf0cce10a419d8029039207b42608153008e0cc44554047800a279c09e8a948083001417f80e31f390086002802d152a279c0e08021284500ce00284da806300b427f80350062298438a836314aa459c0dc403194aa00d401680ab136600be1939131101a48fc1438bb7058900b601a8a5501561704016802f056a34a43538805221e00c401989b3008255d4162865d23a9010605585c10d4e20343ec8733006a125401dcae5008214fc0dd96288067295405585c1005e00b415a80351a521a9c402914b0d6600cc582898e8067295401880ab005e00b42ea9575006609a44f0403394aa00bc05585c1005a0ad401a8d290d4e20148a58b048063295405585c1005e00b415a80351a521a9c402914b15a22c14258402f94aa02ac01685d5006a00bc5308019134100be52a802f00570d8c0fa802b148d00be0178a55015600b42ea803513aa0064562402f94aa02ac01685c1006a1b2c2658423101620143b9910f005e2b4453086830226110c90b847d0af900be091802d800a295405585c1006a2d5456c864d005a2cf40178a950d061c5444089e7022606ec0e584cb08460c94786860d08fa256cb1f833b00f215fa017c005005a2cf401a801b15b100b6002803515b200bc54a8a55015600b440f8a44805f001452a80ab005a256c4f3803515b2044438a402d800a29545aa9575005a023454a402d800a29540558b552aea2d6c01a8ad913ce086c2e082992aaa0e2440581532c825014593402b8cd202ac341811b1102002c0968665030d008e0558a548043452c3794005800a03aa006c0c3016900160188017067a1b3452a80210d7a00143668023001a00c4015943d026a00b4267831a805b05540e8937a80570034018803302f2026c89a84cd100a46cc0298b3f240e054c2204021800a00340188020800b00ac00280e1257d0016015802300664b4c95f8ebf0112)) (q (ReplayFast.packedGroup 6 0x2e200cc8af0016133404c840d09ca1ee48f6910d0151005e32c854b0cf500560008003019e004c0058091081a133424384e50f7247b4886805e802700144578001002a004c00180cf106e00bc24a95ad1375005600086570016123c0098837005e1d0c24a80090d62172c40c87950cf614fc2a582c501ee26b2009c0490002000c067800506c600dc32b800b091e004c1d1867b0f2a0792009c0010006033c0028363006e195c58c800a800b002c00280130cae012400a83310d6a207436e8017091e13941d1879c802f00640028013002a005c024801b0cae0cc435a88190ee6209440e86dd0f2a206c3e8801d0043002c244928b13ee022c273401d90d6223c5b1825f1241006e00280490026195c00a83310d6a20643b988250036013c02587f28037004c2f18019000a195c005801506621ad440c879500924a2c4fb808b281100660098837002b005c02480050026195c01a81e50f2a006400a89b0803300d445e88bb0cae002c46580272516036c4fb401780264c140024015809200140098657006a0c9cad6849b092a176c16280010676032c00382228027002c26680350026020c06880751f9a00bc03740138002001401a80070016132400980770102477c24492110f721fe4272840b002a014c07a82c509e2196414e928b0cfe081c1d1884b10aa09fc15d8a64802b108c00584c916d202cc40586830ee65812009c00b014200d405c800b02b213240028683022612242ac858f15ed001600080350006033c0058005001a023404782c300bd003600080350006033c005800d159a133419880130002000c067825f00fa22a44ed400d806a002c792930d001a1974004825f0589001600080350006033c01b8017000a20dc0828014802f00040028003019e20dc56640158002002c2648003019e00d47d88ab4800b000400180cf0016023404780050141003600591df102e02c2001c00300790016193805e800700040208001000a06a40d380070486000c00b80f9001a04cc0b481671b164a82006c001000e090c0028017045e000c0d380c301f2031405a808701e208447fc4003806a001417885d10b5a002c0018035000a067c00680bf002a00644658ab4802b00d407d8098801b06a406380051c6a021c0068d4302d205dc056400d8002001c1218233002d001600080350352000c00680cb0192031c0028015010e00cc214801b003a02fc6a18021002e0ba405c40218002001c12181a9018e00d40cf805700122074389819b002e35046fa401d80520ba44cd401b833e002c4ca88cb00b900560008007048638d46c780cd038607dc7fc816320390016000800d0352032c063800b0b5a05a40bb80ad000a021c4c69201137d003600081a9034e000c003800b001a030c08f80f9020604cc258801500aa193c02f4015806a000c005883d00ad0036000800c80272b344ed8a6f1475000e05580018016000c0168001006a006a000c02d0e0a20148a580030026000417f80b90029006e01280a880071a0c08980350026000c00584c9000200b421181bd23be1c140ac87e7101602a424a8ae50ee614fcb238442802700b40058035003a008400d801300c1008601580028037000401680b9226a203439e80250042006c0424025805a02e489a880d0fb21ccc0008003017a125401d807e804300b405c9135100a452c00085c11b7a13340128030803b00d4000802d00de0344041881f00e9004e000802d00ba207c0544001801600b40008035017244d440687d900261704017801d008d004e01a802d000202e40cf800b005e06240354001807e000401c8003007e00049ea801300060a34145848d2dc600040108715110201e201fc33b00064f54341800306a2069c0d48039002605cc0ba803f18065b8c0f1848c807f000c00983ed023a05041db96e28073029c001403180d6026492f809a805b002c001873b006200261998008803b00b4035400980120cc424a401b8b82497c196806126ee01aa00ac01b22220212007c04d00960672001c05b003a021c0578035014a05041d790d1007e005412181d100f6440c10281a901b2000c08e90ff072241bc0a180391b1e003c7b3816725d100e60e8807b132202940bb8173016e4404069803901f9003e06b800e803b02bc26788af00b6029408e80d300c6236400e90fe80c7133c02d80c502820f240b483af07ee173c32981a901b2018c0b0869f006612dc20a405b8016025420780af006a038c26780c502d2034c32a83ed01c229cc1b4853b01320c9402d40e3815e00d404a808701a6029400a8af1034e002c20780e12b162cfc87f40e1938e0c9455a4095814a0384062803d099e02940d381a9002a55940b4824301a6389432a83ed1b0a02545118233202e12c460190f7040a153cb34823f01cd038604390f4815f029401e4005800a02ba069c00502bd029600280a480ff001403f40d1800a04aa04bc005012d02ce00280b2818b0014a0a4071800a01c2060c00509d502f60028ef4817700143b240b9800a2db2056c0052ae102a600289bc81470014561409f800a2a0a04ec0051621026e0028a2a8133001455b4093800a2962048c005162d023e0028aec811b00145a84089800a135a043c00509b102160028a0a810700145674081800a237a03bc00511b501d60028a8a80df001451e406b800a) (q (ReplayFast.packedGroup 5 0x125c006800f000e1a0c06095a302de1ef45334007801613340008003019e003401a8005000e1aa402180b901821f042678734800f000400180cf001e00d40028007001620344058805101e48fc3ca910f0dba1394205801300221ad490b832b00120cc416280f505de05fc29f813915bd004e000800f0016203c36e84e709ca0374402914b10161e543cc8773006a02e40098015077657543ed91072c9e053c1cd8207031a061403992d50572019a00ac001006a02e400180cf006e023c6de805e802700d405c80050146027c6de8058801f00040028003019e002c05d8011006a007c19886b51fe24f72006c001000a000c0678013002a02ec0078b3f001900560008015000a004c0448003069a033c24b8007212e419481e8f131976080c08481671d1d005600080050026022400181a7019e125c003884f26f6516c0078f5b212e419481e81e91d1d004e00280330025003e0008035000a000c067800b001e349a009c003069a069c0368a2100a2556a007c001000a000c06780bb106e007a002c015002e00d400780050002025c00584cd0912004c19880b900c24eb410d880b101e037c06187950dba189409c401394b6019460a8998800b0004007832b002e00d400284290006033c005802f0012133424480130132125405f9319099e28849698e2726722ac46d781a702d2047c0a44013801613340178009065a0a6419193ad01be086c02e400f80260014005800f05320c8c9d688052296008a007c0010016005c24484cd002600bc0078015006a00142148003019e026424a80bf2632133c51092d31c12389c1a68ab101725762009c00f002a00d400284290016019498c81531efe0182007c0170026001421493850cae206440e87730f2a1b74389931902a6003c00c800b099a20940104019802e4e1440e8713000a10a498c8153001e00d4009802f106e1254000800b270a205c8f6913110321e543b9881b0e7a195c2668027104a122446582f3115a093c33f4017800200d400a8003019e00dc0178071002e125441b8092802f000400a8003019e00dc00c9139002e205a00cc0010006033c005808f099a3f3200bc001002a000c067803723da0c2489882ed011d00561b18004802700141b18013002a002c2478019002e1fe48f68005115e02e40008003019e0cba00cc0010016004c0028019013a103445782c5002a123c00180cf099a13943dc836323da01a4191832e803300040028429263205740b080c901ca006406a8411036a03ca00cc001000a19c4009800b002a123c21480190192039410b931902c2054c4578003019e194c7d0863f052e06dc3ad8229008a) (ReplayFast.packedGroup 0 0x40028003019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34391 : (runProg 6 (evenMask 217) (s34391,get4 s34391 0) p34391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h47 h62 h64 h78 h86 h91 h92 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,Z7576,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z5201 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,(R Z6196 u94 94),Z1990,Z1990⟩,⟨Z2894,(R Z6999 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z166 68),Z4250,(R Z7743 u94 94),(R u68 Z166 68)⟩,⟨Z1195,Z5387,Z1195,Z1195⟩,⟨(R u42 Z2244 42),(R Z6448 u64 64),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7142 u47 47),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4550 u103 103),(R (R Z7850 u47 47) u64 64),(R u65 Z418 65)⟩,⟨Z1448,(R (R Z5734 u103 103) u112 112),Z1448,Z1448⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3417,(R Z7269 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4720,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1789,Z5970,Z1789,Z1789⟩,⟨Z2714,(R Z6855 u64 64),Z2714,Z2714⟩,⟨Z3683,(R Z7439 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3907,(R Z7634 u92 92),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R (R Z5261 u103 103) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6270,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2920 57),Z7023,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4295,(R (R Z7766 u47 47) u94 94),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),Z5409,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6510 u92 92),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7178 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,Z4631,Z493,Z493⟩,⟨Z1505,(R Z5797 u112 112),Z1505,Z1505⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,⟨Z3491,(R (R Z7291 u47 47) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5081 u86 86) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),(R Z6018 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6902,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,Z7464,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4161 u86 86) u112 112),(R Z7682 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5294 u112 112),Z1135,Z1135⟩,⟨(R (R u42 Z2157 42) u58 58),Z6318,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2940 121),(R Z7058 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z304,(R Z4393 u112 112),(R Z7791 u47 47),Z304⟩,⟨Z1302,Z5556,Z1302,Z1302⟩,⟨Z2346,(R Z6549 u94 94),Z2346,Z2346⟩,⟨Z3257,(R Z7212 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u4 Z564 4),(R Z4661 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1590 91),Z5824,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2667,(R Z6728 u47 47),Z2667,Z2667⟩,⟨Z3546,(R Z7356 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z882,(R (R (R Z5141 u86 86) u103 103) u112 112),Z882,Z882⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6927,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3763,Z7484,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4198,(R (R Z7720 u47 47) u92 92),(R u4 Z146 4)⟩,⟨Z1166,(R Z5333 u112 112),Z1166,Z1166⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨(R u57 Z3013 57),Z7091,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4420,(R Z7827 u47 47),(R u68 Z361 68)⟩,⟨(R u91 Z1385 91),Z5576,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2469,Z6581,Z2469,Z2469⟩,⟨Z3351,(R Z7248 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z634 78),Z4690,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),(R Z5851 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,Z6794,Z2693,Z2693⟩,⟨Z3595,(R Z7392 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5173 u86 86) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u102 Z1964 102),(R Z6129 u94 94),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2820 53),(R Z6970 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R Z7522 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R (R Z7594 u47 47) u94 94),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z5205,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),(R Z6222 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2900,Z7005,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z170 68),(R Z4272 u103 103),(R (R Z7751 u47 47) u94 94),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z5394,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2254 42),Z6462,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3089,(R Z7155 u47 47),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z427 65),(R Z4596 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u61 61),(R Z5740 u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2598,Z6646,Z2598,Z2598⟩,⟨Z3424,(R Z7275 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z708 15),(R Z5057 u86 86),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1814 u103 103),Z5982,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2718,(R Z6877 u64 64),Z2718,Z2718⟩,⟨Z3691,(R Z7447 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3962,(R Z7647 u94 94),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z5265 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2121 121),(R Z6284 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z7028 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4299,Z7776,(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),Z5416,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z6524 u47 47) u92 92),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z7185 u47 47),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4638,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5804,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2639,(R Z6692 u47 47),Z2639,Z2639⟩,⟨Z3500,Z7302,Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5085 u86 86),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1851 68),(R Z6028 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6910,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R Z7471 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4168 u86 86),(R (R Z7688 u92 92) u94 94),Z88⟩,⟨Z1151,Z5299,Z1151,Z1151⟩,⟨(R (R u42 Z2162 42) u58 58),Z6332,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2944 121),(R Z7071 u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4400,(R Z7796 u64 64),(R (R Z333 u79 79) u103 103)⟩,⟨Z1322,Z5561,Z1322,Z1322⟩,⟨(R u62 Z2351 62),(R Z6556 u94 94),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3263,(R Z7224 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z581 68),(R Z4671 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),Z5829,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2671,(R Z6738 u94 94),Z2671,Z2671⟩,⟨Z3563,(R (R Z7361 u64 64) u94 94),Z3563,Z3563⟩⟩,⟨⟨Z899,(R (R Z5147 u86 86) u103 103),Z899,Z899⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6086,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6936 u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3780,(R Z7488 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4222,(R (R Z7726 u64 64) u92 92),(R u4 Z153 4)⟩,⟨Z1174,Z5337,Z1174,Z1174⟩,⟨Z2228,Z6386,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7117 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4526 u103 103) u112 112),(R Z7834 u47 47),(R u68 Z371 68)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5581,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6592 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3357,(R Z7252 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z680 78),Z4696,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,Z5857,Z1712,Z1712⟩,⟨Z2698,(R Z6815 u47 47),Z2698,Z2698⟩,⟨Z3613,(R Z7397 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z954 91),(R Z5178 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u102 Z1968 102),Z6146,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2834 117),Z6978,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3829,Z7535,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R Z7615 u47 47),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),Z5227,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2047,(R Z6232 u64 64),Z2047,Z2047⟩,⟨Z2904,Z7010,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z174 68),(R Z4285 u112 112),(R (R Z7756 u47 47) u94 94),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),(R Z5399 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,(R Z6484 u47 47),Z2267,Z2267⟩,⟨Z3099,Z7165,Z3099,Z3099⟩⟩,⟨⟨Z436,Z4612,Z436,Z436⟩,⟨(R Z1473 u61 61),(R Z5746 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2602,Z6658,Z2602,Z2602⟩,⟨Z3460,(R Z7282 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z716 15),(R Z5067 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6883 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,(R (R Z7452 u64 64) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4127 u86 86),(R Z7657 u47 47),(R u65 Z32 65)⟩,⟨Z1088,Z5281,Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z6292 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7033 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4304,Z7782,(R Z249 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5537 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z6533 u94 94),Z2323,Z2323⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7193,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4647,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1569 15),Z5813,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2658,(R Z6702 u47 47),Z2658,Z2658⟩,⟨Z3506,(R Z7329 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R Z5107 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z6042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z6914 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z7476 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4172 u86 86),(R (R (R Z7694 u47 47) u92 92) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,Z5304,Z1156,Z1156⟩,⟨(R Z2212 u47 47),(R Z6340 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),Z7076,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4405,(R (R Z7816 u47 47) u64 64),(R u4 Z340 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5566 u112 112),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2439,(R Z6561 u94 94),Z2439,Z2439⟩,⟨(R u96 Z3308 96),Z7229,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R Z595 u92 92),Z4676,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5836,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2678,(R Z6763 u64 64),Z2678,Z2678⟩,⟨Z3582,Z7368,Z3582,Z3582⟩⟩,⟨⟨Z914,(R Z5162 u86 86),Z914,Z914⟩,⟨(R u102 Z1951 102),(R Z6100 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩,⟨Z3789,(R Z7509 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4231,(R (R Z7732 u64 64) u92 92),(R u4 Z158 4)⟩,⟨Z1178,(R Z5367 u103 103),Z1178,Z1178⟩,⟨Z2236,(R Z6398 u64 64),Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R Z7124 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4533 u103 103),Z7838,(R u68 Z378 68)⟩,⟨(R u91 Z1393 91),(R (R Z5718 u103 103) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6606,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R (R Z7256 u64 64) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z687 78),Z4706,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u102 Z1739 102),Z5865,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2703,(R Z6826 u47 47),Z2703,Z2703⟩,⟨Z3639,(R Z7408 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z966,(R Z5183 u86 86),Z966,Z966⟩,⟨(R u102 Z1972 102),Z6162,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2847 117),(R Z6988 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3837,(R Z7551 u64 64),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7624 u47 47),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5231,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z2068 102),(R Z6250 u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2908,Z7018,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z182 1),Z4290,(R Z7761 u94 94),(R u1 Z182 1)⟩,⟨(R u57 Z1242 57),Z5404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6494 u92 92) u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3103 u92 92),(R (R Z7171 u47 47) u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4623 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1496 u94 94),(R Z5789 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2609,(R Z6670 u64 64),Z2609,Z2609⟩,⟨Z3471,(R Z7287 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5074 u86 86),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z6898 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,(R Z7458 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4146 u86 86) u103 103),(R Z7672 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,Z5288,Z1098,Z1098⟩,⟨(R u42 Z2147 42),(R Z6306 u92 92),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2936 121),(R Z7043 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4388,Z7787,(R u102 (R u78 Z269 78) 102)⟩,⟨Z1291,(R Z5552 u112 112),Z1291,Z1291⟩,⟨Z2336,(R Z6541 u94 94),Z2336,Z2336⟩,⟨(R (R Z3237 u47 47) u61 61),Z7198,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4652 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),(R Z5819 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2662,(R Z6710 u64 64),Z2662,Z2662⟩,⟨Z3538,(R Z7342 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z859,(R Z5111 u86 86),Z859,Z859⟩,⟨(R u68 Z1864 68),(R Z6058 u92 92),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6920,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3759,(R Z7480 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4178 u86 86),(R (R Z7704 u64 64) u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,Z5311,Z1161,Z1161⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z7081 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4412,(R Z7822 u64 64),(R u4 Z347 4)⟩,⟨(R u91 Z1378 91),(R Z5571 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z6566 u64 64) u94 94),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3321,(R (R Z7238 u92 92) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z615 15),Z4680,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5844 u112 112),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2684,Z6787,Z2684,Z2684⟩,⟨Z3587,(R Z7387 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z930,(R Z5168 u86 86),Z930,Z930⟩,⟨(R u102 Z1959 102),Z6112,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2810 53),Z6957,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,(R Z7513 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4238,(R Z7737 u94 94),(R u68 Z162 68)⟩,⟨Z1182,(R Z5372 u103 103),Z1182,Z1182⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,⟨Z3072,(R Z7132 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z392 1),(R Z4540 u103 103),(R Z7843 u47 47),(R u1 Z392 1)⟩,⟨(R Z1418 u27 27),(R Z5726 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6620 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7262 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),Z4712,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨Z2707,(R (R Z6845 u47 47) u94 94),Z2707,Z2707⟩,⟨Z3645,(R Z7422 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u4 Z978 4),(R Z5189 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1976 102),Z6174,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2881 u64 64),(R Z6995 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3859,(R (R Z7565 u47 47) u64 64),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z5202,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1996,Z6202,Z1996,Z1996⟩,⟨Z2895,(R (R Z7000 u64 64) u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z167 68),Z4252,(R Z7744 u94 94),(R u68 Z167 68)⟩,⟨Z1198,Z5389,Z1198,Z1198⟩,⟨(R u42 Z2245 42),(R Z6450 u92 92),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3083,(R Z7144 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z421 65),(R Z4551 u103 103),(R (R Z7852 u47 47) u64 64),(R u65 Z421 65)⟩,⟨Z1450,(R (R Z5735 u103 103) u112 112),Z1450,Z1450⟩,⟨(R Z2581 u58 58),Z6638,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3418,(R Z7271 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4726,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1799,Z5972,Z1799,Z1799⟩,⟨Z2715,(R Z6862 u64 64),Z2715,Z2715⟩,⟨Z3684,(R (R Z7441 u47 47) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3946 u112 112),(R Z7641 u92 92),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z5262 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6274,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2921 57),(R Z7024 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4296,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5411,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2295,(R Z6514 u92 92),Z2295,Z2295⟩,⟨(R u62 Z3178 62),Z7179,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u15 Z500 15),Z4632,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u62 Z1507 62),(R Z5798 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2633,(R Z6686 u64 64),Z2633,Z2633⟩,⟨Z3493,(R Z7292 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R Z5082 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1837 4),(R Z6020 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z6905,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3727,(R Z7465 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4164 u86 86) u112 112),(R Z7684 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R Z5295 u112 112),Z1137,Z1137⟩,⟨(R (R u42 Z2159 42) u58 58),Z6322,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z2941 121),(R Z7065 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4395 u112 112),Z7792,(R Z328 u79 79)⟩,⟨Z1305,Z5558,Z1305,Z1305⟩,⟨Z2347,(R Z6550 u94 94),Z2347,Z2347⟩,⟨Z3258,(R Z7214 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z566 4),(R Z4662 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),Z5825,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2668,(R Z6730 u64 64),Z2668,Z2668⟩,⟨Z3547,(R Z7357 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z885,(R (R Z5142 u86 86) u103 103),Z885,Z885⟩,⟨(R u53 Z1887 53),Z6074,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2757 53),(R Z6929 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R Z7485 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4200,(R (R Z7722 u64 64) u92 92),(R u4 Z148 4)⟩,⟨Z1167,Z5334,Z1167,Z1167⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R Z7094 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4520 u103 103),(R Z7829 u64 64),(R u68 Z365 68)⟩,⟨(R u91 Z1386 91),Z5577,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2472,Z6582,Z2472,Z2472⟩,⟨Z3352,(R Z7249 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),Z4691,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),Z5853,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z6797,Z2694,Z2694⟩,⟨Z3596,(R Z7394 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z5174 u86 86) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u102 Z1965 102),(R Z6130 u94 94),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2821 53),(R Z6971 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3823,(R Z7527 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R (R Z7596 u64 64) u94 94),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z5207,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z6224 u47 47),Z2030,Z2030⟩,⟨Z2901,(R Z7006 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z171 68),Z4278,(R (R Z7753 u64 64) u94 94),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),Z5396,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2255 42),Z6470,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3090,(R Z7160 u47 47),Z3090,Z3090⟩⟩,⟨⟨(R u65 Z428 65),Z4604,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u61 61),(R Z5742 u103 103),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2599,(R Z6650 u64 64),Z2599,Z2599⟩,⟨Z3425,(R Z7277 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z710 15),(R Z5059 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R Z5986 u92 92),Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R Z6878 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,(R Z7448 u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u86 86),(R (R Z7649 u47 47) u94 94),(R u65 Z29 65)⟩,⟨Z1079,(R Z5267 u103 103),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7030 u64 64),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z219 65),Z4300,Z7778,(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5534 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2320 u61 61),(R Z6526 u92 92),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7186,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4640,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨Z2645,Z6694,Z2645,Z2645⟩,⟨Z3501,(R Z7304 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z5087 u86 86),Z811,Z811⟩,⟨(R u68 Z1853 68),Z6030,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6911,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,(R Z7473 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4169 u86 86),(R (R Z7690 u92 92) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,Z5300,Z1152,Z1152⟩,⟨Z2189,Z6334,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7072 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z334,Z4401,(R Z7809 u47 47),Z334⟩,⟨Z1334,Z5562,Z1334,Z1334⟩,⟨(R u62 (R u42 Z2354 42) 62),(R (R Z6557 u47 47) u94 94),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3295,(R Z7226 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u68 Z583 68),(R Z4672 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1641 96),Z5831,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2674,(R Z6747 u64 64),Z2674,Z2674⟩,⟨Z3566,Z7364,Z3566,Z3566⟩⟩,⟨⟨Z905,(R (R Z5158 u86 86) u112 112),Z905,Z905⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6092 u47 47),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2780 117),Z6937,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3784,(R Z7500 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4223,(R (R Z7729 u64 64) u92 92),(R u4 Z154 4)⟩,⟨Z1175,Z5339,Z1175,Z1175⟩,⟨Z2230,(R Z6390 u47 47),Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R (R Z7118 u92 92) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4528 u103 103) u112 112),Z7835,(R u68 Z372 68)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5583,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6594,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3359,(R Z7253 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z682 78),Z4698,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u42 Z1720 42),Z5859,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2699,(R Z6817 u64 64),Z2699,Z2699⟩,⟨Z3620,(R Z7400 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z956,(R Z5179 u86 86),Z956,Z956⟩,⟨(R u102 Z1969 102),Z6150,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2836 117),(R Z6979 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3830,(R Z7536 u47 47),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7617 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5228 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2052 u38 38),Z6234,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2905,(R Z7013 u47 47),Z2905,Z2905⟩⟩,⟨⟨Z175,(R Z4286 u112 112),(R (R Z7758 u64 64) u94 94),Z175⟩,⟨(R u96 Z1228 96),(R Z5400 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R Z3100 u92 92),(R Z7166 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z440,Z4620,Z440,Z440⟩,⟨Z1485,(R Z5747 u103 103),Z1485,Z1485⟩,⟨Z2606,(R Z6662 u47 47),Z2606,Z2606⟩,⟨Z3465,(R Z7284 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z717 15),(R Z5069 u86 86),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),Z5998,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6886,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3708,Z7455,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4128 u86 86),(R Z7659 u64 64),(R u65 Z33 65)⟩,⟨Z1090,Z5282,Z1090,Z1090⟩,⟨(R Z2131 u106 106),Z6294,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z7034 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4310,Z7783,(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),(R Z5538 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z6534 u94 94),Z2325,Z2325⟩,⟨(R (R Z3233 u61 61) u64 64),Z7195,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4648,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),Z5815,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2659,(R Z6704 u47 47),Z2659,Z2659⟩,⟨Z3531,(R Z7331 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5108 u86 86) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),Z6046,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6915,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,Z7477,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4174 u86 86),(R (R Z7695 u92 92) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1157,Z5306,Z1157,Z1157⟩,⟨(R Z2215 u47 47),Z6342,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z2998 u106 106) u126 126),Z7077,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z341 4),Z4406,Z7818,(R u4 Z341 4)⟩,⟨(R Z1338 u92 92),(R Z5567 u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6562 u94 94),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R (R Z3311 u112 112) u126 126),Z7233,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z599,Z4677,Z599,Z599⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5840 u112 112),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2679,(R Z6778 u64 64),Z2679,Z2679⟩,⟨Z3583,(R Z7369 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R Z915 u86 86),(R Z5164 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u102 Z1954 102),Z6102,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2807 53),Z6942,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3793,Z7510,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4233,(R Z7734 u94 94),(R u68 Z159 68)⟩,⟨Z1179,(R Z5368 u103 103),Z1179,Z1179⟩,⟨Z2237,(R Z6400 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7127 u64 64) u92 92),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4534 u103 103),(R Z7839 u64 64),(R u68 Z379 68)⟩,⟨Z1410,(R Z5719 u103 103),Z1410,Z1410⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6610,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z689 78),Z4707,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1744 102),Z5867,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2704,(R Z6828 u64 64),Z2704,Z2704⟩,⟨Z3641,(R Z7410 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z970,(R Z5184 u86 86),Z970,Z970⟩,⟨(R u102 Z1973 102),(R Z6166 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2859,(R (R Z6989 u47 47) u92 92),Z2859,Z2859⟩,⟨Z3840,(R Z7558 u47 47),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R Z7626 u64 64),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5232,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z2072 102),(R Z6253 u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2909,(R Z7019 u47 47),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z186 1),Z4291,(R (R Z7762 u64 64) u94 94),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),Z5405,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6496 u92 92) u94 94),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3104 u92 92),(R Z7172 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4624 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1497 u94 94),Z5792,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2610,Z6674,Z2610,Z2610⟩,⟨Z3472,Z7288,Z3472,Z3472⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5077 u86 86) u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1831 4),Z6012,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6899,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R Z7460 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4148 u86 86) u103 103),(R Z7677 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,Z5289,Z1100,Z1100⟩,⟨(R u42 Z2149 42),(R Z6309 u94 94),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2937 121),Z7047,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,Z4389,(R Z7788 u47 47),Z281⟩,⟨Z1294,Z5553,Z1294,Z1294⟩,⟨Z2342,(R Z6542 u94 94),Z2342,Z2342⟩,⟨Z3243,(R Z7199 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z560 4),(R Z4656 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5820 u112 112),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2663,Z6716,Z2663,Z2663⟩,⟨Z3539,(R (R Z7350 u47 47) u92 92),Z3539,Z3539⟩⟩,⟨⟨Z864,(R Z5112 u86 86),Z864,Z864⟩,⟨Z1865,(R Z6061 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z6923,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3760,Z7481,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4186 u86 86),(R (R Z7711 u64 64) u92 92),(R u4 Z143 4)⟩,⟨Z1162,(R Z5329 u103 103),Z1162,Z1162⟩,⟨Z2220,(R Z6358 u92 92),Z2220,Z2220⟩,⟨(R u57 Z3002 57),Z7083,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4417,(R Z7824 u47 47),(R u4 Z351 4)⟩,⟨(R u91 Z1379 91),Z5572,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z6568 u64 64) u94 94),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3331,(R Z7244 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z631 78),Z4682,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),(R Z5846 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z6788,Z2690,Z2690⟩,⟨Z3589,(R Z7389 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R Z938 u27 27),(R Z5169 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u102 Z1961 102),Z6114,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2817 53),(R Z6958 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3800,(R Z7518 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4242,(R (R Z7738 u47 47) u94 94),(R u68 Z163 68)⟩,⟨Z1183,Z5382,Z1183,Z1183⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7133 u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4542 u103 103),Z7844,(R u1 Z395 1)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5727 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z7263,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4717,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1773,Z5958,Z1773,Z1773⟩,⟨Z2709,(R (R Z6847 u64 64) u94 94),Z2709,Z2709⟩,⟨Z3649,(R Z7431 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z980 4),(R Z5191 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1978,Z6182,Z1978,Z1978⟩,⟨(R Z2883 u64 64),(R Z6996 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3860,(R Z7566 u64 64),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z7586 u92 92),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z5203,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),Z6206,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2898,Z7003,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z168 68),Z4258,(R (R Z7745 u47 47) u94 94),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),(R Z5390 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2248,(R Z6453 u94 94),Z2248,Z2248⟩,⟨Z3084,(R Z7149 u47 47),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z422 65),(R Z4552 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1453,(R (R Z5737 u103 103) u112 112),Z1453,Z1453⟩,⟨(R Z2582 u58 58),(R Z6642 u47 47),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3420,Z7272,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z706 15),Z4727,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1805,Z5974,Z1805,Z1805⟩,⟨Z2716,(R Z6873 u64 64),Z2716,Z2716⟩,⟨Z3686,(R (R Z7443 u64 64) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3954,(R (R Z7642 u64 64) u92 92),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5263 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6278,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2922 57),(R Z7026 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4297,(R (R Z7768 u64 64) u94 94),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),Z5412,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6518 u92 92),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7182,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4634,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u62 Z1509 62),(R Z5799 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2634,(R Z6688 u64 64),Z2634,Z2634⟩,⟨Z3495,(R Z7297 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5083 u86 86),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1838 4),Z6022,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z6907 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,(R Z7467 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4166 u86 86),(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,(R Z5297 u112 112),Z1141,Z1141⟩,⟨(R (R u42 Z2160 42) u58 58),Z6326,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2942 121),(R Z7067 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4396 u112 112),(R Z7793 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1310 u58 58),(R Z5559 u112 112),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2348,(R Z6553 u94 94),Z2348,Z2348⟩,⟨Z3259,(R Z7216 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z574 68),(R Z4664 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,Z5827,Z1594,Z1594⟩,⟨Z2669,Z6733,Z2669,Z2669⟩,⟨Z3548,(R Z7358 u94 94),Z3548,Z3548⟩⟩,⟨⟨Z887,(R (R Z5143 u86 86) u103 103),Z887,Z887⟩,⟨(R u53 Z1888 53),Z6078,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6930,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3776,(R Z7486 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4210 u103 103),(R (R Z7724 u47 47) u92 92),(R u4 Z149 4)⟩,⟨Z1169,Z5335,Z1169,Z1169⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z7106 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4522 u103 103),(R (R Z7831 u47 47) u64 64),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),Z5578,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6586,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3353,(R Z7250 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u79 79),Z4692,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z5854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,(R Z6803 u47 47),Z2695,Z2695⟩,⟨Z3601,(R Z7395 u47 47),Z3601,Z3601⟩⟩,⟨⟨Z950,(R (R Z5175 u86 86) u112 112),Z950,Z950⟩,⟨(R u102 Z1966 102),Z6138,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2822 53),(R Z6972 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3826,(R (R Z7528 u47 47) u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R Z7602 u47 47),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z5224 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2035,Z6226,Z2035,Z2035⟩,⟨Z2902,Z7007,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z172 68),Z4282,(R Z7754 u94 94),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R Z5397 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u42 Z2258 42),Z6474,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3092,(R Z7162 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z430 65),Z4608,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u61 61),(R Z5743 u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2600,(R Z6652 u64 64),Z2600,Z2600⟩,⟨Z3427,Z7279,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z711 15),(R Z5065 u86 86),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1816 u103 103),(R Z5989 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),(R Z6880 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3694,(R Z7449 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u86 86),(R (R Z7651 u64 64) u94 94),(R u65 Z30 65)⟩,⟨Z1081,(R Z5278 u112 112),Z1081,Z1081⟩,⟨(R u121 Z2125 121),(R Z6289 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7031 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,Z4302,(R Z7779 u47 47),Z225⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5535 u103 103) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6530 u64 64) u92 92),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z7187 u64 64),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R Z541 u79 79),Z4645,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1567 15),Z5808,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2646,(R Z6698 u64 64),Z2646,Z2646⟩,⟨Z3503,(R Z7306 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5104 u86 86) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6912,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,Z7474,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4170 u86 86),(R (R Z7692 u92 92) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,Z5302,Z1153,Z1153⟩,⟨Z2198,Z6336,Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z7074,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4403,Z7810,(R u4 Z335 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5563,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R (R Z6558 u47 47) u94 94),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R u96 Z3297 96),(R Z7227 u92 92),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1642 96),Z5832,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2675,(R Z6754 u94 94),Z2675,Z2675⟩,⟨Z3568,Z7365,Z3568,Z3568⟩⟩,⟨⟨(R Z911 u86 86),(R Z5159 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1914 117),Z6094,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6939,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3786,(R Z7501 u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4228 u112 112),(R (R Z7730 u47 47) u92 92),(R u4 Z156 4)⟩,⟨Z1176,(R Z5365 u103 103),Z1176,Z1176⟩,⟨Z2233,(R Z6392 u47 47),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z7119 u92 92),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4530 u103 103),(R Z7836 u64 64),(R u68 Z373 68)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5585,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R Z2480 u64 64),(R Z6597 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3372,(R (R Z7254 u47 47) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z683 78),Z4700,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u42 Z1726 42),Z5861,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2700,(R Z6819 u94 94),Z2700,Z2700⟩,⟨Z3632,(R Z7401 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u91 Z958 91),(R Z5180 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u102 Z1970 102),Z6154,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2843 117),(R Z6981 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3833,(R Z7538 u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7620 u47 47),(R u1 Z17 1)⟩,⟨(R Z1018 u92 92),Z5229,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2053 u38 38),Z6238,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2906,(R Z7015 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z176 1),(R Z4287 u112 112),(R Z7759 u94 94),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R Z5402 u112 112),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2278,(R Z6492 u64 64),Z2278,Z2278⟩,⟨(R Z3101 u92 92),(R Z7167 u47 47),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4621 u112 112),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1487,(R Z5749 u103 103),Z1487,Z1487⟩,⟨Z2607,(R Z6664 u47 47),Z2607,Z2607⟩,⟨Z3467,Z7285,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z719 15),(R Z5070 u86 86),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1825 4),Z6002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z6891 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,Z7456,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u86 86),(R Z7664 u47 47),(R u65 Z34 65)⟩,⟨Z1092,(R Z5285 u112 112),Z1092,Z1092⟩,⟨(R u42 Z2138 42),Z6298,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2934 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4311,(R Z7784 u47 47),(R (R Z254 u14 14) u38 38)⟩,⟨Z1288,(R Z5539 u103 103),Z1288,Z1288⟩,⟨Z2326,(R Z6537 u94 94),Z2326,Z2326⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7196,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4649 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5817 u112 112),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2660,(R (R Z6706 u47 47) u64 64),Z2660,Z2660⟩,⟨Z3534,Z7334,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R Z5109 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),Z6050,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6916 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3756,(R Z7478 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4175 u86 86),(R (R (R Z7696 u64 64) u92 92) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,Z5307,Z1158,Z1158⟩,⟨Z2216,(R Z6346 u64 64),Z2216,Z2216⟩,⟨Z2999,Z7078,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),Z4407,(R Z7820 u47 47),(R u4 Z345 4)⟩,⟨(R Z1339 u94 94),(R Z5568 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6564 u94 94),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3317,(R Z7235 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z612 15),Z4678,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5842 u112 112),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2680,Z6779,Z2680,Z2680⟩,⟨Z3585,(R Z7380 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5165 u86 86) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u102 Z1955 102),Z6106,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2808 53),(R Z6943 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3794,(R Z7511 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4234,(R Z7735 u94 94),(R u68 Z160 68)⟩,⟨Z1180,(R Z5369 u103 103),Z1180,Z1180⟩,⟨Z2238,(R Z6409 u94 94),Z2238,Z2238⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7128 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z387,(R Z4536 u103 103),(R (R Z7841 u47 47) u64 64),Z387⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5722 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6614,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,Z7260,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z691 78),Z4708,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u102 Z1750 102),Z5870,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2705,(R (R Z6838 u64 64) u92 92),Z2705,Z2705⟩,⟨Z3642,(R Z7412 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z973 4),(R Z5186 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1974 102),(R Z6168 u64 64),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2878,(R (R Z6991 u64 64) u92 92),Z2878,Z2878⟩,⟨Z3854,(R Z7560 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R (R Z7631 u47 47) u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5234,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6254 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2910,(R Z7021 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z202 65),Z4293,(R (R Z7763 u47 47) u94 94),(R u65 Z202 65)⟩,⟨(R u57 Z1245 57),Z5407,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2292 u106 106),(R Z6502 u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7173,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4626,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1498 u94 94),Z5793,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,(R Z6678 u47 47),Z2611,Z2611⟩,⟨Z3488,(R Z7289 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5079 u86 86),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1833 4),Z6014,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6900 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3722,Z7462,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4158 u86 86),(R Z7679 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,Z5291,Z1101,Z1101⟩,⟨(R u42 Z2151 42),(R Z6310 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2938 121),(R Z7050 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z289 15),Z4391,Z7789,(R u15 Z289 15)⟩,⟨Z1299,Z5554,Z1299,Z1299⟩,⟨Z2344,(R Z6545 u94 94),Z2344,Z2344⟩,⟨Z3245,(R Z7201 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z561 4),(R Z4658 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5822 u112 112),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2665,(R Z6721 u94 94),Z2665,Z2665⟩,⟨Z3540,(R (R Z7352 u64 64) u92 92),Z3540,Z3540⟩⟩,⟨⟨Z869,(R Z5114 u86 86),Z869,Z869⟩,⟨Z1871,(R Z6062 u94 94),Z1871,Z1871⟩,⟨Z2753,Z6925,Z2753,Z2753⟩,⟨Z3761,(R Z7482 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4188 u86 86),(R (R Z7715 u47 47) u92 92),(R u4 Z144 4)⟩,⟨Z1163,Z5331,Z1163,Z1163⟩,⟨Z2221,(R Z6361 u94 94),Z2221,Z2221⟩,⟨(R u57 Z3010 57),(R Z7085 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4418,Z7825,(R u4 Z352 4)⟩,⟨(R u91 Z1381 91),Z5573,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2465,Z6570,Z2465,Z2465⟩,⟨Z3337,(R (R Z7245 u47 47) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z632 78),Z4683,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),(R Z5847 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,(R Z6790 u47 47),Z2691,Z2691⟩,⟨Z3591,Z7390,Z3591,Z3591⟩⟩,⟨⟨Z940,(R Z5171 u86 86),Z940,Z940⟩,⟨(R u102 Z1962 102),Z6122,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2818 53),(R Z6960 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,(R Z7520 u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4243,(R Z7739 u94 94),(R u68 Z164 68)⟩,⟨Z1185,(R Z5383 u112 112),Z1185,Z1185⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7134 u47 47) u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4544 u103 103),(R Z7845 u64 64),(R u1 Z398 1)⟩,⟨(R Z1420 u32 32),(R Z5729 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7264 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4718,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨Z2710,Z6852,Z2710,Z2710⟩,⟨Z3651,(R Z7433 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z982 4),Z5194,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1981,(R Z6193 u94 94),Z1981,Z1981⟩,⟨Z2892,(R Z6997 u94 94),Z2892,Z2892⟩,⟨Z3861,(R Z7567 u92 92),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R (R Z7587 u64 64) u92 92),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z5204,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2002 u47 47),Z6218,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2899,Z7004,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z169 68),(R Z4270 u103 103),(R (R Z7747 u64 64) u94 94),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),Z5393,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2253 42),(R Z6454 u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3086,(R Z7151 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z424 65),Z4592,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z5738 u103 103),Z1459,Z1459⟩,⟨(R Z2585 u58 58),(R Z6644 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z707 15),Z4728,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1813 u103 103),Z5978,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2717,(R Z6875 u47 47),Z2717,Z2717⟩,⟨Z3690,(R Z7444 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3959,(R Z7643 u94 94),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z5264 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R Z6282 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z7027,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4298,(R Z7773 u47 47),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),Z5414,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z6522 u47 47) u92 92),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7183,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4636,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u62 Z1518 62),(R Z5801 u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2635,(R Z6690 u47 47),Z2635,Z2635⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5084 u86 86),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1848 68),(R Z6026 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6908,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,Z7470,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4167 u86 86),(R Z7687 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z5298,Z1146,Z1146⟩,⟨(R (R u42 Z2161 42) u58 58),Z6330,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2943 121),Z7068,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4398,(R (R Z7795 u47 47) u64 64),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1313 u58 58),Z5560,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u42 Z2349 42),(R Z6554 u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3260,(R Z7217 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z577 68),(R Z4670 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1597 91),Z5828,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2670,Z6734,Z2670,Z2670⟩,⟨Z3550,(R (R Z7359 u47 47) u94 94),Z3550,Z3550⟩⟩,⟨⟨Z888,(R (R Z5145 u86 86) u103 103),Z888,Z888⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6082,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2760 53),(R Z6931 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3778,(R (R Z7487 u47 47) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4212 u103 103),(R Z7725 u92 92),(R u4 Z150 4)⟩,⟨Z1172,Z5336,Z1172,Z1172⟩,⟨Z2226,Z6382,Z2226,Z2226⟩,⟨(R u121 Z3028 121),Z7113,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4524 u103 103),(R Z7832 u64 64),(R u68 Z367 68)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5580,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6590 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3355,(R Z7251 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z679 78),Z4694,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨Z2697,(R Z6805 u64 64),Z2697,Z2697⟩,⟨Z3603,(R (R Z7396 u47 47) u64 64),Z3603,Z3603⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z5177 u86 86) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u102 Z1967 102),Z6142,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2833 117),Z6973,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3827,(R (R Z7530 u64 64) u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z6230 u64 64),Z2038,Z2038⟩,⟨Z2903,(R Z7008 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z173 68),Z4283,(R Z7755 u94 94),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R Z5398 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2259,Z6478,Z2259,Z2259⟩,⟨Z3095,(R Z7164 u47 47),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z431 65),Z4610,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),(R Z5744 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2601,Z6654,Z2601,Z2601⟩,⟨Z3428,(R Z7280 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5066 u86 86) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1817 u103 103),(R Z5990 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R (R Z7450 u47 47) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u86 86),Z7656,(R u65 Z31 65)⟩,⟨Z1087,Z5279,Z1087,Z1087⟩,⟨(R u121 Z2126 121),(R Z6290 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7032,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z228,Z4303,(R Z7781 u64 64),Z228⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5536 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2322,(R (R Z6532 u64 64) u92 92),Z2322,Z2322⟩,⟨Z3211,(R Z7192 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z546,Z4646,Z546,Z546⟩,⟨Z1568,Z5811,Z1568,Z1568⟩,⟨Z2649,(R Z6700 u64 64),Z2649,Z2649⟩,⟨Z3505,(R Z7319 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z5106 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6038,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6913,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z7475,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4171 u86 86),(R (R Z7693 u92 92) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,Z5303,Z1155,Z1155⟩,⟨(R Z2210 u47 47),(R Z6338 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2976 121),Z7075,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4404,(R Z7812 u47 47),(R u4 Z339 4)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5565,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6560 u47 47) u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u96 Z3299 96),(R Z7228 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z590 68),Z4675,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2677,(R Z6761 u47 47),Z2677,Z2677⟩,⟨Z3581,(R Z7367 u47 47),Z3581,Z3581⟩⟩,⟨⟨(R Z913 u86 86),(R Z5161 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),(R Z6098 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6940,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3787,Z7503,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4230,(R (R (R Z7731 u47 47) u64 64) u92 92),(R u4 Z157 4)⟩,⟨Z1177,(R (R Z5366 u103 103) u112 112),Z1177,Z1177⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7123 u92 92),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4532 u103 103),(R Z7837 u47 47),(R u68 Z377 68)⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5717 u103 103),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7255 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z685 78),Z4705,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1735 u38 38),Z5863,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2701,Z6820,Z2701,Z2701⟩,⟨Z3635,Z7407,Z3635,Z3635⟩⟩,⟨⟨(R u91 Z961 91),(R Z5182 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u102 Z1971 102),(R Z6160 u47 47),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2845 117),(R Z6985 u92 92),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3835,(R Z7549 u47 47),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7622 u64 64),(R u1 Z18 1)⟩,⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R Z2056 u38 38),Z6246,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2907,Z7016,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z180 1),(R Z4288 u112 112),(R (R Z7760 u47 47) u94 94),(R u1 Z180 1)⟩,⟨Z1235,Z5403,Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6493 u92 92) u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3102 u92 92),(R Z7169 u64 64),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4622 u112 112),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1495 u94 94),(R Z5751 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2608,Z6666,Z2608,Z2608⟩,⟨Z3470,(R Z7286 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z722 15),(R Z5072 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),Z6006,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6895,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3718,Z7457,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R Z4136 u86 86),(R Z7666 u64 64),Z35⟩,⟨Z1093,Z5286,Z1093,Z1093⟩,⟨(R u42 Z2145 42),Z6302,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2935 121),(R Z7036 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4380 u103 103),(R Z7786 u64 64),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1290,(R Z5541 u103 103),Z1290,Z1290⟩,⟨Z2334,(R Z6538 u94 94),Z2334,Z2334⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7197,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4650 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),(R Z5818 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,(R (R Z6708 u47 47) u64 64),Z2661,Z2661⟩,⟨Z3536,(R Z7340 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z854 65),(R Z5110 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),Z6054,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6917,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3758,Z7479,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4176 u86 86),(R Z7701 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,Z5309,Z1160,Z1160⟩,⟨Z2217,(R Z6348 u64 64),Z2217,Z2217⟩,⟨(R u57 Z3000 57),(R Z7079 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4408,Z7821,(R u4 Z346 4)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5569 u112 112),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6565 u64 64) u94 94),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3319,(R Z7237 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z614 15),Z4679,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R Z5843 u112 112),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2681,Z6785,Z2681,Z2681⟩,⟨Z3586,(R Z7385 u47 47),Z3586,Z3586⟩⟩,⟨⟨Z917,(R Z5166 u86 86),Z917,Z917⟩,⟨(R u102 Z1957 102),Z6110,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2809 53),(R Z6945 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3797,(R (R Z7512 u92 92) u94 94),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4236,(R Z7736 u94 94),(R u68 Z161 68)⟩,⟨Z1181,(R Z5370 u103 103),Z1181,Z1181⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨Z3052,(R Z7129 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z389 1),(R Z4538 u103 103),(R Z7842 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5725 u103 103) u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z693 78),Z4710,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1762 u106 106),(R Z5914 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,(R Z6839 u94 94),Z2706,Z2706⟩,⟨Z3644,(R Z7420 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z976 4),(R Z5187 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1975 102),Z6170,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u64 64),(R Z6992 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3858,(R Z7563 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7632 u64 64),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z5260 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨Z2911,Z7022,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z206 65),Z4294,(R (R Z7765 u64 64) u94 94),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),Z5408,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2293 u112 112),(R Z6506 u92 92),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7176,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4629,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1499,Z5795,Z1499,Z1499⟩,⟨Z2613,(R Z6680 u47 47),Z2613,Z2613⟩,⟨Z3489,(R Z7290 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z5080 u86 86),Z758,Z758⟩,⟨(R u4 Z1834 4),Z6016,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6901,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,Z7463,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4160 u86 86),(R Z7681 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z5293 u112 112),Z1129,Z1129⟩,⟨(R u42 Z2154 42),Z6314,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2939 121),(R Z7052 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4392,(R Z7790 u64 64),(R u15 Z301 15)⟩,⟨Z1300,Z5555,Z1300,Z1300⟩,⟨Z2345,(R Z6546 u94 94),Z2345,Z2345⟩,⟨Z3247,(R Z7205 u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z563 4),(R Z4660 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1588 96),Z5823,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2666,Z6725,Z2666,Z2666⟩,⟨Z3542,(R Z7353 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z875,(R (R Z5140 u86 86) u103 103),Z875,Z875⟩,⟨(R u53 Z1883 53),Z6066,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2754 53),Z6926,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3762,(R Z7483 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4190,(R (R Z7717 u64 64) u92 92),(R u4 Z145 4)⟩,⟨Z1165,Z5332,Z1165,Z1165⟩,⟨Z2222,(R Z6362 u94 94),Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z7086,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4419,(R Z7826 u64 64),(R u4 Z353 4)⟩,⟨(R u91 Z1384 91),Z5574,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2467,Z6578,Z2467,Z2467⟩,⟨Z3341,(R (R Z7247 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z633 78),Z4689,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),(R Z5849 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2692,(R Z6792 u64 64),Z2692,Z2692⟩,⟨Z3594,(R Z7391 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5172 u86 86) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u102 Z1963 102),(R Z6126 u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2819 53),Z6967,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,(R (R Z7521 u64 64) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4244,(R (R Z7740 u64 64) u94 94),(R u68 Z165 68)⟩,⟨Z1186,Z5386,Z1186,Z1186⟩,⟨(R u42 Z2243 42),Z6434,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7136 u64 64) u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4549 u103 103),(R (R Z7847 u47 47) u64 64),(R u65 Z415 65)⟩,⟨Z1447,(R Z5731 u103 103),Z1447,Z1447⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3415,Z7266,Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4719,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨Z2713,(R Z6853 u47 47),Z2713,Z2713⟩,⟨Z3682,(R (R Z7434 u92 92) u94 94),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z984 4),Z5200,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z6194 u94 94),Z1984,Z1984⟩,⟨Z2893,(R (R Z6998 u47 47) u94 94),Z2893,Z2893⟩,⟨Z3863,(R Z7575 u47 47),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34391 ok34391)
