import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38600 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 17047716088) (lf 155659) (lf 155659)) (node (lf 3020251171) (lf 927843786745823290) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 1135002771931398190) (lf 56630687948871) (lf 56630687948871)) (node (lf 69825364418639) (lf 6493992581253686394892) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 125353251864672) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 1026922977138868282) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 8560136008302017871892) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 810731505810817156) (lf 3408231) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 12482936890) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1035953265466703956) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 846777895753318456) (lf 16040911023) (lf 16040911023))) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 138553766936676) (lf 8389107757) (lf 8389107757)) (node (lf 103972048137830297449857048) (lf 124807724400708) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2040055) (lf 7969840213335401267248) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1144026463994478597) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028807) (lf 1026919677798547508) (lf 7047028807) (lf 7047028807)) (node (lf 12986944728738600517712) (lf 828750301896310798) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401540) (lf 3293511) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 1135033558995271782) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1117004865827668044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 936836693490270230) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 3359091) (lf 5972893719) (lf 5972893719)) (node (lf 12819161239) (lf 126457528238156) (lf 12819161239) (lf 12819161239)) (node (lf 51133264076821) (lf 119854284406874) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 990896382364319806) (lf 974931) (lf 974931))) (node (node (lf 88255274414891845003001860) (lf 16912539772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 9371756731943835041836) (lf 516143) (lf 516143)) (node (lf 122610379350219) (lf 1044959919126413348) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130745) (lf 8560262124484747264048) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1237127) (lf 3522847) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 1144027563506122759) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 9150611980239078457396) (lf 15638143177) (lf 15638143177)) (node (lf 57731139018789) (lf 7969849201842958352398) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 3490133) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 136350985551916) (lf 3557187619) (lf 3557187619)) (node (lf 131406606508239) (lf 9150621000632472748108) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 855771900465889306) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6107127819) (lf 3375485) (lf 6107127819) (lf 6107127819)) (node (lf 1116994424494424216) (lf 14630469716) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103367511432038389123694614) (lf 138546787516512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 990910676015480920) (lf 1859795) (lf 1859795))) (node (node (lf 10846892702916925472774) (lf 1135001673023848492) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1441185969646010416) (lf 9371909854331165917228) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332555817037) (lf 1022431476971077688) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056379) (lf 8560172059089269456956) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3506477) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 117656670568534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 963872580610719802) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563297027211302) (lf 999887088139354132) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 139649654702126) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412365) (lf 1144027563506270286) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484269) (lf 828752502127525924) (lf 16980484269) (lf 16980484269))) (node (node (lf 6375563279) (lf 11543830572) (lf 6375563279) (lf 6375563279)) (node (lf 105015911276699) (lf 14630518874) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 1022418280415428628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 7969840206738331500580) (lf 16712114405) (lf 16712114405))) (node (node (lf 7046766629) (lf 1135002772535476270) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 7600977388355065577518) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 1044959922079203408) (lf 53332690034775) (lf 53332690034775)) (node (lf 9335178535360133824700) (lf 8191291225207982391364) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1026922978548154426) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 837768493180338228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 8117360102938608271372) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 136348368306272) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1135009369001164858) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020816129425576) (lf 8560226080294565445652) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 98966248267908) (lf 3342697) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 125356808634426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586579) (lf 1144040757645852756) (lf 6107586579) (lf 6107586579)) (node (lf 1144045712428351662) (lf 990893083829436472) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11208532131) (lf 1089632) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (node (lf 119311374549144) (lf 124809066578008) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577781975) (lf 7674701315354766327856) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 113258758045774) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 1144013269855010868) (lf 5973352521) (lf 5973352521)) (node (lf 1585320401323098192) (lf 891800696679612430) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 113809185431691) (lf 3440973) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703081) (lf 95669054717996) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784583) (lf 8412679180088710447180) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 1044923084547358742) (lf 1941731) (lf 1941731))) (node (node (lf 10268893333) (lf 3539315) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270038) (lf 139651667968076) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762974726248130400632852) (lf 9298185953719744233562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 936856485370658884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 125906229436579) (lf 783720902088310828) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 9150422824656682041388) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 846773493613166640) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238745) (lf 8560136028093227171896) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 335889) (lf 3195173) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 119855693643860) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 7600977394952135344186) (lf 6107553867) (lf 6107553867)) (node (lf 128108474179749) (lf 8191327224318187470862) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940559) (lf 3424599) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 102266258800686) (lf 12148170899) (lf 12148170899)) (node (lf 113813078204559) (lf 981897974504915022) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194637) (lf 972865490777735194) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073868947) (lf 3473789) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 917588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 1144052852273938544) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 1044956070567280732) (lf 2007157) (lf 2007157))) (node (node (lf 11745435815) (lf 927837189676056622) (lf 11745435815) (lf 11745435815)) (node (lf 175925887434800) (lf 94565516967980) (lf 175925887434800) (lf 175925887434800)) (node (lf 68725718605901) (lf 1022424880169648188) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347516) (lf 8560226102284798001212) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646761) (lf 3375413) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 1144031961552699399) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 963872581281824826) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 6789194534027151147028) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 12080283700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 1035945568885194836) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 999889287967916068) (lf 7584211047) (lf 7584211047))) (node (node (lf 6375858199) (lf 12080701492) (lf 6375858199) (lf 6375858199)) (node (lf 9224227824150619963546) (lf 136354072559706) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1044959918052671508) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8560280132286187012132) (lf 16443547829) (lf 16443547829))) (node (node (lf 11342766245) (lf 927840488345157684) (lf 11342766245) (lf 11342766245)) (node (lf 97926681079912863791333380) (lf 927837188266770478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690001999) (lf 1044959923018727518) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902398014) (lf 8117540284307098763344) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 112159112200268) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 8412634130898297126964) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610177982670) (lf 8191291194421656813580) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 1035953267547095140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 8043708269816829296716) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020815994978472) (lf 6936669408524805292054) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10256777027746147745798) (lf 3285391) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 138550948364346) (lf 12416606359) (lf 12416606359)) (node (lf 14698569923) (lf 981902374027870294) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 882808891795603516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013854883) (lf 15301927012) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198964) (lf 17046683760) (lf 138551150198964) (lf 138551150198964)) (node (lf 1794139) (lf 138003608764510) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 7674728336952530599984) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 981897977524863054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 8412697181293080428596) (lf 14027399367) (lf 14027399367)) (node (lf 811075) (lf 999887087736700942) (lf 811075) (lf 811075))) (node (node (lf 7600842263877932630150) (lf 3440975) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 113261241024556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465414) (lf 981896876469731404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 7674692293861860409366) (lf 1958115) (lf 1958115))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 13825212494) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 9298276025712291807322) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 1044942876427747396) (lf 2007251) (lf 2007251))) (node (node (lf 125906229502117) (lf 927836090164428844) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 927836086876094508) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1022425978875985968) (lf 120410684874907) (lf 120410684874907)) (node (lf 9187586568371679461560) (lf 8117504242315940200504) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1253511) (lf 3211559) (lf 1253511) (lf 1253511)) (node (lf 130304812884133) (lf 126452763508820) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980291) (lf 9371864826031473524794) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 738678309751390228) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879587985) (lf 3211609) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 117659421818926) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491791) (lf 963883577471844430) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 6936768489915630878746) (lf 7315693613) (lf 7315693613))) (node (node (lf 119859250946194) (lf 3383707) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124557991190806554) (lf 119861129461846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 7231916400593078714404) (lf 8121131061) (lf 8121131061))) (node (node (lf 8486285992611741450374) (lf 981880385338818606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97322144410151951708749891) (lf 1035922479812231212) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 68725718556749) (lf 1022425980218163268) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980549869) (lf 8191246185913173721150) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1812045835) (lf 3506485) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1026940570734198874) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 981886979791339578) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 7674674278363839266836) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 125356405981236) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 1035947767908483156) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735143) (lf 846773497706807344) (lf 8523735143) (lf 8523735143))) (node (node (lf 1288081174635397134) (lf 13691314252) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4094124085) (lf 15435874400) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769431) (lf 1044959918186889238) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 8560118003799113007142) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879653541) (lf 1026919680013271092) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 1144009971320127534) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338127) (lf 7231790286609372577804) (lf 6510338127) (lf 6510338127)) (lf 17114783967)))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1035940073407561804) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489704943750) (lf 927840486801653812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690051161) (lf 7969669057857863204878) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 774698310208405636) (lf 3342661) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 1135032459349426276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 112156629172300) (lf 130306960629901) (lf 130306960629901)) (node (lf 909411) (lf 846764700942696470) (lf 909411) (lf 909411))) (node (node (lf 963853893275631750) (lf 3457393) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405079) (lf 117661435084876) (lf 16577405079) (lf 16577405079)) (node (lf 51132995625029) (lf 1144031961552781398) (lf 51132995625029) (lf 51132995625029)) (node (lf 958563) (lf 999902482107449404) (lf 958563) (lf 958563))) (node (node (lf 55528894308389) (lf 1106032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 783720898799976492) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1022420480512458788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543862660726840) (lf 8117504237917893689392) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3326231) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 113258758275150) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 1035926877187604532) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779))) (node (node (lf 1140973581) (lf 3375445) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 11543511084) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 8191246163922941165590) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 3506553) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 136353267253326) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151174) (lf 126451354222688) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 972891879459455056) (lf 2023603) (lf 2023603))) (node (node (lf 8412526040113556504708) (lf 1026915281966759980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228358201) (lf 1116987273641623596) (lf 4228358201) (lf 4228358201)) (node (lf 9224362949183415074970) (lf 1022439173015715888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 7969849227131725791292) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3375405) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 138547525812308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 927843785336537146) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 855771900063236116) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 126455514972206) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 9150566958536455831630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 7969849208440028119066) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127759) (lf 3506559) (lf 1812127759) (lf 1812127759)) (node (lf 103916399648939) (lf 14362214486) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804653068439) (lf 1044959917650018318) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 7674674287159932289060) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825541159) (lf 95665028186117) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 810743596881182766) (lf 13624729795) (lf 13624729795)) (node (lf 16913244378) (lf 1044959921408114758) (lf 16913244378) (lf 16913244378)) (node (lf 16980484285) (lf 8191327250706466537534) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11476770955) (lf 3391803) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 1117012563281772634) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939107644646129676) (lf 1035930175722487866) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243913) (lf 7231970434992514236436) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912791199888) (lf 126450683084884) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523735087) (lf 972874287273410608) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319056) (lf 13825531982) (lf 1319056) (lf 1319056)) (node (lf 68723570860085) (lf 17046683744) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526963769369) (lf 124806382223408) (lf 66526963769369) (lf 66526963769369)) (node (lf 13798732086666477748310) (lf 8117396151526836600880) (lf 13798732086666477748310) (lf 13798732086666477748310))) (node (node (lf 15637815465) (lf 1116991672560844852) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878448541828) (lf 981880383795314734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6376087639) (lf 936836692819181580) (lf 6376087639) (lf 6376087639)) (lf 17114587327))))) (node (node (node (node (node (lf 286739) (lf 2081020) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 102263507550266) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 1144009971320356910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376054863) (lf 7231916387398939181068) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 125353386082400) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849541) (lf 9150611983537613340730) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835916005) (lf 8117423157731438084116) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83572884127876) (lf 3424615) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 117660227125306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 1144039658134208596) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 855785095008075832) (lf 17114718415) (lf 17114718415))) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762043081) (lf 124807858618438) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 8117414165925346115632) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1144026463994478599) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 98963563380788) (lf 5436416069) (lf 5436416069)) (node (lf 1585320401457348696) (lf 846764700405825550) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 1144040757645852679) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 1135019264605585484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 972865490509299734) (lf 614443) (lf 614443))) (node (node (lf 3825410069) (lf 3391859) (lf 3825410069) (lf 3825410069)) (node (lf 16577454231) (lf 13691125836) (lf 16577454231) (lf 16577454231)) (node (lf 48933972254741) (lf 1135026961187078234) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 999903581619077182) (lf 974899) (lf 974899))) (node (node (lf 88255274414894044227608580) (lf 17046741118) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 837764094328520748) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350171) (lf 1022413883576811558) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712114409) (lf 7674692312553558081592) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1144027564110495822) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 8117423154432903200782) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436219409) (lf 3539285) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 138550008840236) (lf 1482931) (lf 1482931)) (node (lf 122609573945487) (lf 9371981929517390020684) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 882793498230161434) (lf 1941613) (lf 1941613))) (node (node (lf 6107389979) (lf 3391869) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 786516) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 139646433362016) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 999917875270238296) (lf 1859763) (lf 1859763))) (node (node (lf 88859811084653856798556166) (lf 810743599364210734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926021685304) (lf 981879284283686956) (lf 175926021685304) (lf 175926021685304)) (node (lf 68725987057755) (lf 1022435875017654328) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 7969885255928744820796) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3522861) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 1117010364258517078) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 102262098264122) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 1044923084413141012) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 1144027563506401358) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 846766900637040676) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375858203) (lf 11678031918) (lf 6375858203) (lf 6375858203)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1022420479438716948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 8117414159328276348964) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825606697) (lf 1144009971319816199) (lf 3825606697) (lf 3825606697)) (node (lf 55531042021443) (lf 918829987938271278) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034767) (lf 1022438076188426328) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089087) (lf 8560226106682844512324) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 102263507779642) (lf 11745468587) (lf 11745468587)) (node (lf 127007486189767) (lf 9371783757939645825076) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699612375) (lf 8560081960708442816524) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9887652990688889487364) (lf 3473729) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458746023) (lf 138547391594592) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 1144016568390123578) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 8560262109091584475156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 126456320278586) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 138546787516500) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 999900283084193848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476967587) (lf 786439) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 139653412798566) (lf 139100905971885) (lf 139100905971885)) (node (lf 136354006220952) (lf 118757994225752) (lf 136354006220952) (lf 136354006220952)) (node (lf 2023655) (lf 7969849220534656024624) (lf 2023655) (lf 2023655)))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 963883578881130574) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 963869282746941492) (lf 7047094345) (lf 7047094345)) (node (lf 1859683) (lf 936836692953399310) (lf 1859683) (lf 1859683))) (node (node (lf 113811198697611) (lf 3457357) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703057) (lf 98967589650476) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 8486466156383682871372) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 6936768487716607623190) (lf 2056429) (lf 2056429))) (node (node (lf 10805780631) (lf 3252619) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675349635222) (lf 13825114190) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 102762974708232082422267924) (lf 9298194960918998990938) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 972885282389688388) (lf 2023669) (lf 2023669))) (node (node (lf 99517413531813) (lf 810742499852582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 9371783753541599313964) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 1022420481317765168) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712016089) (lf 8117423177522647384120) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 598033) (lf 3227941) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 119855827861588) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521091) (lf 8043699252721969889338) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229124) (lf 8560280120191559106574) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715085) (lf 3473751) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 112161863598126) (lf 1532083) (lf 1532083)) (node (lf 122609439694991) (lf 113256140800078) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194605) (lf 990879889287249946) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868939) (lf 3506557) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 16643981396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653084887) (lf 124805308317708) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 1044957170078908510) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745419427) (lf 95666437783598) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 1135001672419639340) (lf 1597507) (lf 1597507)) (node (lf 53332555767885) (lf 1044959920737026108) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020088513050675216444) (lf 8117540273311982485564) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7379454317793767374980) (lf 3391797) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1144031962157006934) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 963872582355566650) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 6936768486617095995412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013723795) (lf 3473761) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 117659824472116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553310987325458780586000) (lf 117655261069396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 990883188224786470) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375858191) (lf 12483338298) (lf 6375858191) (lf 6375858191)) (node (lf 9224218816401005428890) (lf 138553095848026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287348821) (lf 124805308399638) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 11879653543) (lf 98964972666932) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115941660810297348) (lf 963865983540953134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701911) (lf 720654015100207116) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544365527102) (lf 8191327260602071187536) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 963882479369502796) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 8486421107193269551156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139652943790294) (lf 8191345237617185357836) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 9887797121270329483268) (lf 3490115) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 1035953267681312868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 927853679867445324) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 7969687076654419230742) (lf 909421) (lf 909421))) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308695) (lf 139650460008506) (lf 12819308695) (lf 12819308695)) (node (lf 14698569875) (lf 9371927891819419615318) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488242360368) (lf 936852087324147772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198956) (lf 138555109113976) (lf 138551150198956) (lf 138551150198956)) (node (lf 52233044189211) (lf 127558583844968) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466164312) (lf 7969876242132420296752) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1351813) (lf 3293461) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1026933973664432206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 981883682330198068) (lf 14564270279) (lf 14564270279)) (node (lf 811043) (lf 1044923084010487822) (lf 811043) (lf 811043))) (node (node (lf 927837190414786694) (lf 3457359) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318457409704) (lf 11543412780) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644900102929465358) (lf 9298140910026889052236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 7969840199041750106134) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 3424633) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 125358150811726) (lf 3825639465) (lf 3825639465)) (node (lf 52232775720983) (lf 1035953265466703968) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 990900780410830918) (lf 2007219) (lf 2007219))) (node (node (lf 6641602578041397330052) (lf 94563637493767) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 927836087681400876) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029675210) (lf 1022431476434206768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1024123) (lf 8117540271112959230008) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3227943) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 126450682986503) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 927843783457488954) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 792721505279934484) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 3277145) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 119858445107246) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297862) (lf 9371909873022863589454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 7010609509406131847194) (lf 8389501005) (lf 8389501005))) (node (node (lf 119859250946186) (lf 3408255) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559987) (lf 14362083414) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976631447) (lf 1022438071088152588) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 7674638258362913259556) (lf 8389566565) (lf 8389566565))) (node (node (lf 1384489) (lf 95666437881902) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 9371981911925203976236) (lf 13356277955) (lf 13356277955)) (node (lf 139103053766861) (lf 1022435875822960708) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980549853) (lf 7969930293024530235454) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2885787659) (lf 3522869) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 1026940570868416602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 981886980865081402) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454243941) (lf 7969822183543728963604) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199944) (lf 119854284357716) (lf 114912791199944) (lf 114912791199944)) (node (lf 7449927759) (lf 855780696961564720) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805772432) (lf 13825064965) (lf 10805772432) (lf 10805772432)) (node (lf 4094124077) (lf 917600) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348761) (lf 124805308432410) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 8117423167627042734118) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416524453) (lf 98964972896308) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 963865984212058158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523620447) (lf 792721504743063564) (lf 8523620447) (lf 8523620447)) (lf 17114783935)))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 112159112429644) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 9298086853637220974644) (lf 1646665) (lf 1646665)) (node (lf 53332690051153) (lf 720660612304289806) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 918813498284261508) (lf 3162439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 126452763590758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1026932871938080844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 855771900197453846) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 119860458373196) (lf 12819259559) (lf 12819259559)) (node (lf 51132995624981) (lf 8486529212276024311894) (lf 51132995624981) (lf 51132995624981)) (node (lf 958547) (lf 1044938478381236284) (lf 958547) (lf 958547))) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 783720899605282860) (lf 4228341807) (lf 4228341807)) (node (lf 104576584816600607743361050) (lf 1022425978070679588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496542763149099064) (lf 8191291214212866113584) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3359007) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1117005966212005966) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 98963563479092) (lf 15638012101) (lf 15638012101)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3391829) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 125355869110316) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945543) (lf 1144026463994642508) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 792721505682587674) (lf 2056395) (lf 2056395))) (node (node (lf 14564139161) (lf 3539321) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 138552290541646) (lf 16711622837) (lf 16711622837)) (node (lf 103366625961301253300994070) (lf 1117019159478976608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056419) (lf 990906277968969808) (lf 2056419) (lf 2056419))) (node (node (lf 8412526040113757855876) (lf 1035922481221517356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228358193) (lf 1144008871808499756) (lf 4228358193) (lf 4228358193)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072827) (lf 8191210156016643063868) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3391789) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 981902375437156438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 9150512904345811009594) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 936836693356052500) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 11677859886) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125265038) (lf 1026933971449806926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 8560262112390119358490) (lf 15906676941) (lf 15906676941))) (node (node (lf 4228079639) (lf 3539327) (lf 4228079639) (lf 4228079639)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116066455) (lf 124805308383252) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 8117396144929766834212) (lf 7852564533) (lf 7852564533))) (node (node (lf 7046766631) (lf 95666438012974) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 837765194645454894) (lf 14161600707) (lf 14161600707)) (node (lf 138553297944780) (lf 1022435876628267088) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980353213) (lf 8560262132181328658494) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13624254603) (lf 3440955) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 1135026961791287386) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 102262098362426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642341) (lf 7674692292762348781588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836929063844724740) (lf 3506533) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 139650057355316) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912791167120) (lf 7516979284) (lf 114912791167120) (lf 114912791167120)) (node (lf 7449731119) (lf 990888685782925360) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805772432) (lf 1089620) (lf 10805772432) (lf 10805772432)) (node (lf 68723570860077) (lf 126459138850916) (lf 68723570860077) (lf 68723570860077)) (node (lf 103971162662587912732344344) (lf 124806919094328) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 8560118009296671146032) (lf 17114800375) (lf 17114800375))) (node (node (lf 15637881001) (lf 1116991672695062580) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649892996) (lf 95665028595758) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 69825364451407) (lf 972865489838211084) (lf 69825364451407) (lf 69825364451407)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2081016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 102263641767994) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 837768492375031860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523604055) (lf 7674638245168773726220) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624369291) (lf 3375425) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904807) (lf 8926396512) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 9371972912422530613306) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 8191210134026410508308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 810731505810817156) (lf 3457383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 119859250413626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1117019159478976596) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 936849888300892216) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422855203) (lf 14630838362) (lf 3422855203) (lf 3422855203)) (node (lf 103916399665325) (lf 15435956326) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043033) (lf 124808529707088) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 8191201142220318539824) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 113258623828046) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 1116991671688134708) (lf 5973286981) (lf 5973286981)) (node (lf 1585320401457348688) (lf 855771899660582926) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5301985295) (lf 3375437) (lf 5301985295) (lf 5301985295)) (node (lf 3288702993) (lf 138547391594608) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1144026463994544204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 990879889018814486) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893717) (lf 3424627) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 136353133035596) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 51132995510293) (lf 1144034160576036954) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 1044939577892864062) (lf 811059) (lf 811059))) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (node (lf 1040447) (lf 7896044227642150830124) (lf 1040447) (lf 1040447)) (node (lf 121510733439179) (lf 1044959919260631078) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114393) (lf 7969840217733447778360) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1630343) (lf 3424547) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 117656670355540) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 9298194940028278063156) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280612) (lf 8191246159524894654478) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9731956877) (lf 3359063) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 139649520484396) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 1135019264605814860) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 891800697484918810) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 15301640276) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311441748167) (lf 9298194966416557129828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 1044953871544025176) (lf 1728691) (lf 1728691))) (node (node (lf 10847144904496058220550) (lf 837765197128482862) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926021685296) (lf 9150566939844758159404) (lf 175926021685296) (lf 175926021685296)) (node (lf 51133398294605) (lf 1022438074040942648) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 8191246184813662093372) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1384601) (lf 3359023) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 1135024762768031830) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921925) (lf 1144016568389894202) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 6493992585651732906004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 112162266251316) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 117654187327572) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413527748780) (lf 936838893184614436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 4228046863) (lf 11678048302) (lf 4228046863) (lf 4228046863)) (node (lf 9224227824150620029098) (lf 126458467762266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061472918) (lf 1022435872601735188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 8560136017098110894116) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046832169) (lf 837768495663366196) (lf 7046832169) (lf 7046832169)) (node (lf 55531042086981) (lf 918829989012013102) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701915) (lf 1044959922616074328) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 8560262135479863541828) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 1116994971095728186) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 7600977391653600460852) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699612367) (lf 8560136003903971360780) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9887797105876965343236) (lf 3506497) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 139646433230855) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 9372062984415078187066) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 8560280123490093989908) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5838675991) (lf 3391851) (lf 5838675991) (lf 5838675991)) (node (lf 12819308723) (lf 12483166266) (lf 12819308723) (lf 12819308723)) (node (lf 14430134467) (lf 139646433362004) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 1044936279357980728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013838499) (lf 1106016) (lf 12013838499) (lf 12013838499)) (node (lf 103916332548268) (lf 16643981424) (lf 103916332548268) (lf 103916332548268)) (node (lf 1117012018962432152) (lf 124809335013468) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023639) (lf 8117423173124600873008) (lf 2023639) (lf 2023639)))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 963883579015348302) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 9150548929844295155764) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 972865489972428814) (lf 827491) (lf 827491))) (node (node (lf 783705509597364358) (lf 3490125) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 102266124582956) (lf 97318524526761) (lf 97318524526761)) (node (lf 61029271347279) (lf 963882477960216652) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941707) (lf 7010609507207108591638) (lf 1941707) (lf 1941707))) (node (node (lf 12416393367) (lf 3309943) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 117661569302606) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 102762974726246480931749908) (lf 1135026961187209306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 990899680899203140) (lf 2056437) (lf 2056437))) (node (node (lf 125905692598437) (lf 837764097616855084) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 918828888426643500) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 855780692867924016) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712016057) (lf 7969876246530466807864) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 8926265428) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107521035) (lf 918836585008037946) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 720658413683654676) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3490135) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 113261375242286) (lf 1466531) (lf 1466531)) (node (lf 122609439662223) (lf 1144027563506171982) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 999887088542007322) (lf 8389501029) (lf 8389501029))) (node (node (lf 102264984453258) (lf 3539325) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 16912449620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881943) (lf 1022413881831981068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 6789194542823244169252) (lf 8121131109) (lf 8121131109))) (node (node (lf 15503515811) (lf 963865986695086126) (lf 15503515811) (lf 15503515811)) (node (lf 4765294659) (lf 1144008871808598060) (lf 4765294659) (lf 4765294659)) (node (lf 68725987057749) (lf 999903577525436478) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050138345532) (lf 8191327249606954909756) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1138699) (lf 3424565) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 119855693693018) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132727140365) (lf 9298122885732774887482) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 7674638249566820237332) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 119858847760436) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 1135024762163740756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 999890387479543846) (lf 7584211023) (lf 7584211023))) (node (node (lf 1288081174635429910) (lf 12482723847) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 9224227823600260169882) (lf 139652607492186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882133) (lf 1022413882503069718) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 8117360117232259432486) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416524455) (lf 98961684070407) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943860034904068) (lf 95665028497454) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338135) (lf 720657313635139596) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 8560262142076933308496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 112159112298572) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 918833287546896436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139652943790286) (lf 720657313769357326) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 112711552835723) (lf 3195205) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 125353251962980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 8412643151291691417676) (lf 130306960629957) (lf 130306960629957)) (node (lf 893003) (lf 792721505414152214) (lf 893003) (lf 893003))) (node (node (lf 14429659287) (lf 3408241) (lf 14429659287) (lf 14429659287)) (node (lf 16577454265) (lf 113263388508236) (lf 16577454265) (lf 16577454265)) (node (lf 981902380672499858) (lf 117655261151318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312604388730732592) (lf 972880884343177276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 139654620758136) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357961290) (lf 1022413883442593828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164280) (lf 8117450194722365145136) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1613957) (lf 3326229) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 1035941172919189582) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 9298140896832749518900) (lf 15638012103) (lf 15638012103)) (node (lf 1876195) (lf 8117315068041846112270) (lf 1876195) (lf 1876195))) (node (node (lf 927837190347636870) (lf 3244369) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 117659287601196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300615) (lf 1026932871938179148) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 8191201127926667378710) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 126457662455886) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 125351842578528) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 999907979665588294) (lf 2023651) (lf 2023651))) (node (node (lf 8412490009117514285188) (lf 963864887183458348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 9371873825534146887724) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 1022435874480783408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040507) (lf 8560280143281303289912) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3309863) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 8926396500) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 8043708259921224646714) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 828750302298963988) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3293529) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 11677728814) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 981897974907617358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 7674692296060883664922) (lf 8389500973) (lf 8389500973))) (node (node (lf 981886983751221386) (lf 3441023) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559979) (lf 125358687682646) (lf 105016045559979) (lf 105016045559979)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 8117360116132747804708) (lf 8389566549) (lf 8389566549))) (node (node (lf 2751782949) (lf 1026916381478387758) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 1144008871808729132) (lf 13624713411) (lf 13624713411)) (node (lf 138553297944780) (lf 1022438074846249028) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980549821) (lf 8191291221909447508030) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9597722763) (lf 3277113) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 1035947769988956250) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827885064449117683724) (lf 9298140900131284402234) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755045) (lf 8117396136133673811988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 12080513076) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 1135026961187029076) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927727) (lf 882802294725836848) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805772432) (lf 13825515598) (lf 10805772432) (lf 10805772432)) (node (lf 8389107771) (lf 16643981408) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769429) (lf 124805576917028) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 6936804530807277813808) (lf 8523800663) (lf 8523800663))) (node (node (lf 15637749925) (lf 98963563118599) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 963865985285799982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 52232909938767) (lf 846764700271607820) (lf 52232909938767) (lf 52232909938767)) (lf 17114718431)))) (node (node (node (node (lf 1335443) (lf 3260681) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1117004866700378188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528773) (lf 963869282075836468) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 7969687072256372719630) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117019160351539302) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 1035940071327039564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 882793497961725974) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3506545) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 13690994764) (lf 12819259543) (lf 12819259543)) (node (lf 46734814781461) (lf 9150621006130030886998) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 936853186835775550) (lf 958515) (lf 958515))) (node (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516155) (lf 7896017206044386557996) (lf 516155) (lf 516155)) (node (lf 104576584825607806998102042) (lf 1022435873675477028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130793) (lf 8117540266714912718896) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 581639) (lf 3408159) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1135020364855738446) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 1144013269855109172) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 3424597) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 126455380754476) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 8486529206778466173004) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 828750302701617178) (lf 2056363) (lf 2056363))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 139651802185806) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 1135033558256894048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 999913477223727184) (lf 2056403) (lf 2056403))) (node (node (lf 1368103) (lf 94566926385196) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 8043744281021662281772) (lf 4228325425) (lf 4228325425)) (node (lf 1810525) (lf 1022420481854636088) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 7969876248729490063420) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3440941) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 1026938371710943318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 9298086856935755857978) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 972865490375082004) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3473755) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 136351119769646) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 113257214640206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 8560280126788628873242) (lf 15906676909) (lf 15906676909))) (node (node (lf 6375563287) (lf 95666437472263) (lf 6375563287) (lf 6375563287)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571270) (lf 1022407285298987028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 8560118002699601379364) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288670245) (lf 95665028186119) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 837765195719196718) (lf 14161633475) (lf 14161633475)) (node (lf 16913244364) (lf 1022438075651555408) (lf 16913244364) (lf 16913244364)) (node (lf 139104664395965) (lf 8560280146579838173246) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10403045515) (lf 3473723) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 1135026961925505114) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 1135009369001033786) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 7969840197942238478356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981044251920580612) (lf 3539301) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702591025301) (lf 112162668904506) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912656949392) (lf 138546787385428) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114718439) (lf 999895885037682736) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805772432) (lf 1106004) (lf 10805772432) (lf 10805772432)) (node (lf 4094074925) (lf 15301738596) (lf 4094074925) (lf 4094074925)) (node (lf 103972048106303450790821912) (lf 124807187529788) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 7010609521500759752752) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400875) (lf 1135006071070359604) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1144009971320225838) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 990879888347725836) (lf 6376087631) (lf 6376087631)) (lf 17114833145))))) (node (node (node (node (node (lf 1138821) (lf 2064632) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 963872583764852794) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 7896044232040197341236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523604047) (lf 7969786150348663422988) (lf 8523604047) (lf 8523604047))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 9060614240) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 1116994970223247418) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129425608) (lf 8191291198819703324692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 98966046916740) (lf 3309929) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 12483035194) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586627) (lf 1135033558256894036) (lf 6107586627) (lf 6107586627)) (node (lf 16040714415) (lf 972878685319921720) (lf 16040714415) (lf 16040714415))) (node (node (lf 87650737709102135901454371) (lf 786437) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021045) (lf 136354877866086) (lf 139100906021045) (lf 139100906021045)) (node (lf 136354006221000) (lf 118757994029144) (lf 136354006221000) (lf 136354006221000)) (node (lf 2089207) (lf 8560136023695180660784) (lf 2089207) (lf 2089207)))) (node (node (node (lf 106501) (lf 3244301) (lf 106501) (lf 106501)) (node (lf 33538124898317) (lf 113255335444487) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047028805) (lf 1135006070466052148) (lf 7047028805) (lf 7047028805)) (node (lf 1585320401457315920) (lf 882793497424855054) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81605370723237347941498886) (lf 3391821) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1135043454465704056) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 963882476886474828) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 999887088273571862) (lf 1958125) (lf 1958125))) (node (node (lf 5973155865) (lf 3506547) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270054) (lf 138552156323916) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974726248130400632900) (lf 8486529214475047567450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 891820489096872004) (lf 679987) (lf 679987))) (node (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 837764095133827116) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1022418282294476848) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114361) (lf 8117414170323392626744) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 204817) (lf 3178789) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 117653516222471) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 1116991671688364084) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076771388835266596) (lf 8117504219226196017166) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456911) (lf 3408215) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 98967723868206) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 1144026463994773580) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389533805) (lf 936836693758705690) (lf 8389533805) (lf 8389533805))) (node (node (lf 50031738707979) (lf 3441021) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576115739) (lf 15435874388) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748119) (lf 9371981942711529554020) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 999920074293493852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10847144907794660253702) (lf 918829990421299246) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 175926021652528) (lf 9371927868729675431980) (lf 175926021652528) (lf 175926021652528)) (node (lf 68725718605909) (lf 1044959920468590648) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675347548) (lf 8117504244514963456060) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646745) (lf 3457327) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 1144031962022789206) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 8043744288718243676218) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 7674584206371291693076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 113261777895476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 1026938369496236116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 990882088713158692) (lf 1957999) (lf 1957999))) (node (node (lf 6375530511) (lf 12080685108) (lf 6375530511) (lf 6375530511)) (node (lf 9224227824150620029082) (lf 14630649946) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 1022438071625023508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8117423166527531106340) (lf 16980549813) (lf 16980549813))) (node (node (lf 7046897705) (lf 918833288956182580) (lf 7046897705) (lf 7046897705)) (node (lf 97926090784102505085681668) (lf 927837187193028654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338139) (lf 1044959922884509788) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902529086) (lf 8191345268403510935620) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1135009369605242938) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 918833286473154612) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699579599) (lf 8191237151226128269324) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 139647037456480) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960662733) (lf 7896134317226884448332) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129196200) (lf 720660612841160726) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5838659603) (lf 3457387) (lf 5838659603) (lf 5838659603)) (node (lf 12416606375) (lf 136351925076026) (lf 12416606375) (lf 12416606375)) (node (lf 14430134419) (lf 981902372954128470) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 855787294031331388) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 16912449648) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136354006106264) (lf 124809469231198) (lf 136354006106264) (lf 136354006106264)) (node (lf 2039929) (lf 8191210149419573297200) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 3195157) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 981897977390645326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 9298122882434240004148) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 990879888481943566) (lf 843875) (lf 843875))) (node (node (lf 927820697673220230) (lf 3359055) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 112161729380396) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104534087) (lf 9371909871923351961676) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941675) (lf 7305757412386998288406) (lf 1941675) (lf 1941675))) (node (node (lf 14563877015) (lf 3375481) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 119860592590926) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1761367) (lf 1144034160576168026) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 999906880153960516) (lf 2007267) (lf 2007267))) (node (node (lf 125906229469349) (lf 918828890909671468) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 9371864818334892130348) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 1022424879364341808) (lf 122610245001371) (lf 122610245001371)) (node (lf 16711884985) (lf 8117450199120411656248) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1187975) (lf 3162407) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 125353251864660) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 918836586081779770) (lf 13893214411) (lf 13893214411)) (node (lf 8707908163813707907236) (lf 720660612706942996) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14026940557) (lf 3178841) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 11677630510) (lf 1466515) (lf 1466515)) (node (lf 131405532684431) (lf 963883576398102606) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 1044923084815794202) (lf 7315693645) (lf 7315693645))) (node (node (lf 119857170497674) (lf 3359103) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 17046683732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 6936768495413189017636) (lf 8121131093) (lf 8121131093))) (node (node (lf 15503581351) (lf 981880385204600878) (lf 15503581351) (lf 15503581351)) (node (lf 5570601027) (lf 9371972904725949218860) (lf 5570601027) (lf 5570601027)) (node (lf 68725987057741) (lf 1044959920871243838) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852565098911132447113276) (lf 8560280145480326545468) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006739467) (lf 3473717) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 119855827910746) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 9371909862027747311674) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 7231952420594004721684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 12080382004) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 1026940568519524436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 828759099197292592) (lf 7584210991) (lf 7584210991))) (node (node (lf 1288081174635429902) (lf 12483354682) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1548349) (lf 15301640288) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 1022425977131155478) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 15637749927) (lf 98964972765236) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 1116988373153251374) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701903) (lf 6051198665889813790732) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114783983) (lf 8191345275000580702288) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1026932874152804428) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 927840485727911988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139652943757518) (lf 720658413281001486) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 112711552868493) (lf 3293509) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 1117018060839911524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 9371873843126332932172) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 828750302433181718) (lf 892971) (lf 892971))) (node (node (lf 14429642899) (lf 3441009) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 13690896460) (lf 12416508055) (lf 12416508055)) (node (lf 48933972369429) (lf 1135024762163822678) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 990895282852692028) (lf 974965) (lf 974965))) (node (node (lf 55528894275619) (lf 1089648) (lf 55528894275619) (lf 55528894275619)) (node (lf 138551150149804) (lf 139654889193596) (lf 138551150149804) (lf 138551150149804)) (node (lf 104576584825608357357961242) (lf 1022418281489170468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466033208) (lf 7969930285327948841008) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3162391) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 113258624057422) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 1026919677798645812) (lf 14027399365) (lf 14027399365)) (node (lf 1892579) (lf 8191102044336818536462) (lf 1892579) (lf 1892579))) (node (node (lf 1187857) (lf 3260753) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609573945547) (lf 112157703012428) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 7969849206241004863510) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 3473785) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 13825343566) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 1144039658134208608) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 1044943975939375174) (lf 2023635) (lf 2023635))) (node (node (lf 8412526037914533249156) (lf 94566926254124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044462) (lf 963864884029325356) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224371956933029609626) (lf 1022438073504071728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 7674701321951836094524) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3326247) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 136348368306260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198019) (lf 927843784262795322) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127207) (lf 846764700808478740) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286643) (lf 125356003328046) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781587041621250719886) (lf 981897975981359182) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 8191201130125690634266) (lf 7315497005) (lf 7315497005))) (node (node (lf 981886983751221386) (lf 3473791) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 126458199326806) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 124805308334094) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8560081973902582349860) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288670247) (lf 1035923580733145134) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 810743596075876398) (lf 14161584323) (lf 14161584323)) (node (lf 14832845004) (lf 1022431477910601798) (lf 14832845004) (lf 14832845004)) (node (lf 16980484317) (lf 8117540274411494113342) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10403029131) (lf 3359035) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 119855693824090) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 1026922976333529146) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 8560117993903508357140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801122323) (lf 3424613) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 125351037239380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735119) (lf 936845490254381104) (lf 8523735119) (lf 8523735119))) (node (node (lf 1319064) (lf 13825064967) (lf 1319064) (lf 1319064)) (node (lf 33539064504365) (lf 16912449632) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526963769417) (lf 124805711134758) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 7674674293757002055728) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416589993) (lf 98965107114036) (lf 12416589993) (lf 12416589993)) (node (lf 1026930679425286276) (lf 8486484154289517969454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825364451415) (lf 882793497290637324) (lf 69825364451415) (lf 69825364451415)) (lf 17114718399)))) (node (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1135019265209892940) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 98962489638964) (lf 5436416071) (lf 5436416071)) (node (lf 53332555800657) (lf 792721504877281294) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 918828891447050372) (lf 3227975) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 1135033558861054054) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 112157702914124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811083) (lf 891800697216483350) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 3539313) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 125358016593996) (lf 12013854871) (lf 12013854871)) (node (lf 51133264076869) (lf 1035947767908532314) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 972881983854805054) (lf 974947) (lf 974947))) (node (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 810742497369554988) (lf 8523341883) (lf 8523341883)) (node (lf 122610379350227) (lf 1022438072698765348) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130777) (lf 8191327243009885143088) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1171591) (lf 3490079) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 1144027563976278094) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1026919678603984948) (lf 15638077641) (lf 15638077641)) (node (lf 59930430971941) (lf 7674692289463813898254) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3288473613) (lf 3473749) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 11543642156) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 9150611993433217990732) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 846764701211131930) (lf 1663147) (lf 1663147))) (node (node (lf 6107127827) (lf 3219847) (lf 6107127827) (lf 6107127827)) (node (lf 16711622809) (lf 14362001492) (lf 16711622809) (lf 16711622809)) (node (lf 103367511405016791359471638) (lf 1144040757645852768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 1044949473497514064) (lf 2056371) (lf 2056371))) (node (node (lf 56628003266595) (lf 1116987274514333740) (lf 56628003266595) (lf 56628003266595)) (node (lf 4094107697) (lf 963864884700430380) (lf 4094107697) (lf 4094107697)) (node (lf 53332555817045) (lf 1022424879901212728) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056411) (lf 8117450201319434911804) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3457325) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 1035945570965700694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 9371873833230728282170) (lf 14698504331) (lf 14698504331)) (node (lf 108202919607636519910162470) (lf 990879888884596756) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 5570256915) (lf 3490139) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286629) (lf 138550143057966) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 1135020364117311566) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 792723705108496420) (lf 16980484301) (lf 16980484301))) (node (node (lf 4228079631) (lf 11543814188) (lf 4228079631) (lf 4228079631)) (node (lf 105015911276715) (lf 139652339056726) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 1022413882368851988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 7674692301558441803812) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825541157) (lf 1116988374025961518) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 9371783754641110941742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 1022439175163199568) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8560289153779092930622) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 1144034161180262490) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301387) (lf 1144016568389992506) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751456828358694338600) (lf 8117414150532183326740) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980840614172431630340) (lf 3359079) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 139646433230932) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1044931881311469616) (lf 16040911055) (lf 16040911055))) (node (node (lf 1335331) (lf 14362386518) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 136354743648356) (lf 8389107765) (lf 8389107765)) (node (lf 103972048137830297584074776) (lf 124807321747518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 7674692308155511570480) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154485291) (lf 918836587491065914) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 1026916380069101614) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 999887087602483212) (lf 8523604059) (lf 8523604059)) (lf 17047716088))))))
set_option maxRecDepth 524288 in
private def p38600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232649a88c88d4b1a9438690cf121545d606a806aa2e722444404905923624124a7c94f10ee1f9e3da87e70e460d228b8c8e70c4545be8258940a2db1c3c14e8292a2c71cdc3fd50578f720e740a1916306961a8c82b516b8a0a17842ca51698f72050c2f38598a2cf035427e916580d20aea8b1c39d2009205646b881511ca18928b0c7430d81457e86f86c0a2bb1b2c862515b928a239a875c7c107661c1436085af08be1174875836ca2b32504457c951115d19863178660a2af1dcc37887e4a2ab073c14a5153818e02ba875c2d121d5454635b87410b71453e200865aa1c3162c870514d8ce61c3a8a5c689229307dc1a051478aae0cba8a2c38122870a7c1e25141889e126a89fc43b00d53ff63e08ff906d63ff416882d321f5207640e804c9ff31f0435f821904363fe229ec5050a7944f640a8858a2771bac3f2490f921e1a9287bc7c10e8a0b4416990f70b7544e62888022a26f1f042da874506d9203e4078942a26b138c3885133842a1b02898d0f50d8144be3e0821507661c141b287390ff544b644283c4a257254446b50e18f6e16642cb869b21c141163e0814b08be411489447eb8f6a1faa894c7c10436052c1b5512780c6019c0ba5125882205e2891c6f70fd544863d986d507020a7c3e6911f878a23b64a18945110d162e3d9894f12a62054407894111b2162a408c81111d9407e3e0901e8b1716642cb86950e361f1a2c3c58700ce162a15bc78d0acd0ace15b8061056544763e083b11fe5446e3e083b10ff544663699110a22f0a74388511592261c422b2c78d065d157e2b287370abd444e22d8457004544463da87c7221f42e4885510d88221e2433784dd09a60a2406480aca2171ed43b986f10fcd44260fc868ca20f18dc37f84110f1219ba882c44f2199440e0f781e90c99440631b863b03a143fe40a890b0d49237e40888dea1fb251446c50fb88be43da87cc085029243de22e8022a1eb1154228802289f313e446c50f3803e053a878c74721df02141ee80f1004543b61c486e104b143ae1698022a1d309e415c50e7854e1c3a872c6730cb9438e85a8954a1c31c843f250df8c7218ec01150dd8eea18043f250db929222ae48d88aaa1b3137c26c50d78e1e43564a189451229434e7ff8912a1a31b2c859870f10ca433e4a88912a19b1b8c83e50cb8a0617142ca50c98dd6431e3da87e6a18b0a9c38850c38db61b02860c6350eca1b6432650bf842a0a5a85ec4df0146135a85dc6350dba41f285cd0a1129d42de19487450acd42d649a8902a16707fc150826e921b2434352466188021982465c9051236232a858c0cd057142be35288dd1236243a856c5010a7142a635886a7215142ae28585b28fcb1ed43f250a98eca1932853c8d712a22292852c207054609ba851c8d7214325444a048679236219a84fc8671236255a84ec0e102092076488881ca1370b3c3a380ed065142661e98414861700cc0f48189036d0c0618087330615425e068817c813300bc1248098a12b142c2da509381ce03943a35091858a0d92847c78d023142361618328a11700c43b1810882f31e2c0bc5089886212f427b50878a86152c3a35085a10a3bbc0f38efea10b078c0f28f0ca10700c4099806a8ccf18dc33386c09e6f06240da4f27808a0f642278412898f18d431c83f48843420c79884231e7d0a161428f37083a3cc2142c421084e3c9a10ec4c707b2104a0c7c28506c6063c10e50838856109c7945081885e10c424d507f83ca078477782451dc141f63e0820f0d8141ee37f9079889e1b02838c20b20e104060718100a0ef038c0998100a0eb082c37184530d8141ce21884bb09f541c63808294a0df011421a806aa0db092415d506b8ff23bf2834c6370f7a1e0c3a35067a0be026c3718258a0cb0d5c0a65063819605ca830c43f0f5a1a3a82fc02f0131212649f8848a0bb04dc0bd489b927a226a82dc7b310ee21fc40a88111282237c2cb85990e361a543e75059874e02940b750578e4e166a82ac43f00d5414e0708106a0a3017c2c4504f8a0215ac29c504d8e0e1372825c95110ed41268178620a08f254447244f9901e254a279c4f300c613e2822c7450b753fde7fb85baa087138431250418f6a0ea437c82070fd6408c1a6501d8c5a1d6c368901ca07f0b14184503d8ad61882325c6350c9540ee3c68746a0731efc22985b8a06f1ed437b84490fca1c842ca500f8f7e403a81ac7bb0dbe114c3f087310b71223e4ad83c51027204c447503382860d42818c2cb0e8d40be7ff88e4a05b1efc285860908b216ca815c7bf0a16182422c85baa0531d5c36a83830f91409e3e082cb06c940963ed8802a0330d2c38e9018a047254c43cc94510f1408615f8348a03f0b2c10a8364a03b066c323501b8f1e201280cc34d0d2e1f2280bc43b0d1d40563da88d711b22054407894112a61f1c34987e4a02719c43ca50118286081c2cb872706a1403e22c850b0b7524364a2890ca01b15c43b8900b8ea20cdc3cb50098f6e140c2e38594a00f0f4c217876107ed40163db81430699400e14f86f907460f043f39001910a3ffe4a8894e9ffb16e43a2836a9ff7172c2934ff98b723fde2888513004505e631b8701039e19ba0bbc17700be05e27fac3d908313fce3c387fa9fe317a4222840109611a2602f806505751a1e34380690d11) (ReplayFast.packedGroup 6 0x18bc32f434d8f720d32321c62d0c8503ee01480fa8cb718bc32d419f8056067a0d0c02b03410676015819c87d300b41f443e7805a0f9a1f5c02d07d5023e013808e8123009c048408b804e022a046c0270119024e0138092822300e408840ff805203fa053c037014d070e01d81c2838b00ec0e241c1807607021f6c02d07d9068e01581a2838f00ec0e340fd805203f2202c03d0809101e01e8406880700f42014409807a10223f4c7b50fd11976317865c90b7251442d48a7928a229a45dc945117523be4a288f490432544410481f92a2207a462c95111fd22de4a888c49077254441d400592220012414c9111051227e48888b6901724ac40548539256214a448c92b113d21ce448887290c722444314841912221021e8c8ef07a1233647788cc918323bc46048ad91de22b241fc8ef107d241e48d890e91ef246c48c4187926a061a471c935126521b649a886c917b24d445e4899926a23da441c8831131228e4418908912b220c451477991c61de2449c8e3120d21564718854909b238c426484f927e2252404c93d1011211649e884e8ef324b43bc472992521ca2421c9270e512086490872887a3224c1e84187908a061a40fc843030d0136410804c9033207c026481790320132406c8170099001640680049017202c00251fd87ca1b3c3ac84790112097c0ca864691032204448895b0fd94396374862f21c923662ff83ab02860d2c39387b5069a1a8c391869d0fda254c4a288d90b39448e3da912286931ee41a443518f720d421a5c7b906950d3e3dc834e8f8f1ecc3e347cf8f661f3a3e6c7b30f991fb63da87ec8b331edc2cc459d8f6e16722cac7b70b29165e3db85968b371edc2cd46458c5a1912323c62d0c8d479e02291e6a3cb00fc8f25153807e454a855c7bf215545f6306917ca11f01048474099819a0262881c63522054276018909ca133011484c50ed841e43b286ec6f721b942563df9094a1231f04848421d808a087279bc1e91e6d063e041818ea0ef00c483b410180620402830c1fb20c1074602181d0882f011420b4419808a106220ac0450829104e02284129feb01147fa47fb8f7a1fea7f9c7bd1fe506d601981b48b6f1efc2db45b58f7e16d21b6c7c106d916ee3df85ba8b671efc2d945b98f7e16e281ac5d32069027e017809e813700bc04d41938c76064a1efc63907bd041e0188106820700c408140b1807e02c205ac03f016919be31b866ea0a700c4829411980820462059c03f016502b601f80ac815f00fc057409d805e0272050c02f014104160188104821300c4084464d8c6a1932328c6350ca119b631b866c8cd718dc33546698c6e19a20d9c033036506ee01981ba836f00cc0db41b9806606e21fac03507e90fce01a83f287f300d41fc43f7806a0fda1fdc03507f50d963e0836486cf1f041b343698f820da21b5c7c106d540a63d990288c9f18d432746538c6a194a3f0c7bb0fc147a601f91e8a2a31efc8a8510180864402263c035098d401e01a90069013202400251fb815a01fc8fcc0810d8147de20b863907b61d1a8fac74701e647ba8f9c6b9043608643a391f18a1a143c01151ef8d721adc04390dea3db12dc27a51eb8de219728f4c0c9097247928f3c3d90829479604080aea3c708541d78296a3c300fc0218294a3bf1b440cd822ea3bb18ec35c81b704b5476e22284e10965157e08a855ea3b33cb43208ee6a32f006c22d9196a3af04e40be51d5889e13622afc5850abd474e8ca801d01d2074419751d19dd239841718f0a9c4f389c74e81591d85473e7658ea502b238ba8e6c00f0022053a8e5cfff11e5456e1d491ca9287456c4a151cb8df2253e3d9894ea27b27fc2e88a0290ef44f443b51c98ea61b343e4c7b30f91471e437885f9236217a8e2d00107851f2e3d987caa043081c81050a184721b022fbc5050bee165a4a7c7c92142253a459c91b1165470e1d1839f1389443e1d2910ea38317dc3f251bf929a46f640983c0a21f1ecc88787c8a37715143a351b9837a0a4a8dbc2bf05cd46d617388f991f2246c43751b391ee24d442e51ad8ec646b28d8c86710f946be1c8825ea35b00c401982c3235921964a88864a35b0cec1834cb9997201328d5c04d1972024a8d4c05700b60ac28d3d04b110946962e5903c91af235c4a888e50c41468e85384709207240c49a88b0a3430b2c193519f923623e28cec7bd0f8209fc1db519b8de2196a40dc92b103601328ccc30b0655348e3a986cd0c5a0c1c182819506de19143e48cfd91ee24d44a34cf584f2074241bc8cf127a20da491c94512461ca2417c93f105d32e641288189967170c2e485c71931328e6598ca31972171467e4ca38b7e17046514cb39a4632cc2e58cf4a32f105c26e51958082010c19751938eb6249649a89250e5121ae4a2886a904b24fc41251918082010c195518f87c2149a539ca7314e201aa541ca81150601aa8c6c5c716c5212e495884aa31703240355189a0020f028c3c13b00d5054e3df87c102a3054c00b8150a30b080c1bd834ca30740243aa86950f8d46061a690470b3945fe197832701d204b408c50ab88b242aa8bec7bf0e0611643fd87370b65458e3df85b70b6a1acc8b1517ba2a216e436085130a2208448bcc20d004545de069817b00ce13ea867c2d305a243d2823c88111222382485d04711ad)) (q (ReplayFast.packedGroup 6 0x4c6e06280a0a623200c96ed31b25ba4c4298fc1591c494c46988931aa63b216c44352dd8b464b7298dc5d90b3e168c3f887f9100e1f0416592d706da1ae410787470ec60e5a98cc4e119594be61658328a5bb1f6c96bc2cb07620d9a960c56b0c45321e36792d68a130afc1b8834a82df1644284816f0bad142628492c10b7a165c2818b4882df142496092dd0b2205440bb85bd225623940b78c870c2505be46f89590a124b042c885bd25f21f8c30a844f02de2dca97cd12b11ca4b740bb85910a12054496085bd1722321e3fe87f91d820e7463d8c6325f2321a989c05f05712a1e1d78837842a0db22bec44708f1142698985910c2a184c96e88050fb61f4c3c7877f0a5e1eec2c885bd0bae113c5438b91074a0b2c98d85990b2e1a6c28185090fd633ec4ac883f102205b431286230242044421488370af92a1e3dd88df12b20b2c5439319263704f41b58999132e47ca543c2cb150a2a1c6a1930f074a1fac1d786f917f54c660b78b90a62f1db43f4416f874a1fa4390816ea62b03c428a801b029d4c4e96e859126230ec43c382cb0f761f6c3e9836506ce1ae410d874701e2053a987d1f306c94c363ba87e8a617073c197530986524c1e0748118a04340840e88019029d4c16390869b0b2944861d09120a56f0e840ff92b6a42b0cec90a530392b2252c980c7eb0fd21a4c38b87c6a5ff050c1ce8950a5fb31642708c4e92a30dd44a852fb840e40121a8c8e111be45cc4ac8350a5f315d43114c3f80be040a611c75d187e308a97bc6ff0f12104433452f383361d6c3224c3f8eb230fa1a8c3ab0fd61fa434e872306a10eb61d692f2a5eb0de449352f38df21faa90ac2c324294bc63aa87caa5df1dbc49252ed859a0742975c2c306760c0a974c20b04b94b9e1058296a5cb1da43a352e384161b02970c143069d4b7e0cd82e6a5bb16442ec52db8a06165a96cc70507661fea96bc3e50c8d30660d88308982b30542708c18a5ab0b148f99090a5a70d6c3a352198ed24862968d1f306d54b3e3c48746a4c71bfc93152cd8db64b2e3b4864aa59301d401152c78efa19ba962c1b10c994b0e1628366a583050c58652bf8b161fa295ec6710cd5125624a86c0a577050c1a886a322d14ae60d88652a56f029437d8270a56b20844a052b380d201942c751db814a1bec8ed52b18e964812957c6bf04b933ae282850319d54ab682d834aa557113c30852a980c24a9e0328174a54b19c4326515f829605241b1915ea1e31fdc3f990f120f94a8e09c858f2543018c0bd529f82ee3d0a94ec6a30b394a6e4088938a533017c27e5297858a0c1294ac35702a14a4e12886c0a52317cc821528f905e205a946c1b125171b7432952898db60fda943c755240a428c4845285870e1f82941c37304060d32940c7070d8149fe3ba856b24fb1fa48178622a4f7083c1b25279858a1d1a93bc7550ad649d63e592739286188a938c3a50fd149be36687530f8d05be1d2859711c2237c895884112b223940b791570fd618940518b850dce137c20884d6a4db4834907526b80fe02d2934c20f2121499e03c905ea4cb069412c50158a064052931c41109a51ea637f87310e56104433487a90ab949861eb83f2a4ab1b541c087c8a02b1d542e39003202a16544a99254a4bf15c4311525d857a41a2448c8911169496e47388e5101e3ffc3e392598d261f9292bcfff0b2a495634d87e4a4a719c41fe8668a4a3237c2cb524fa1721f22926c18d0365492e1e98412a3db173c90284e123da252a924d16f0695491e45588bea48b1bf43c18433088219a2921c6fd0f0619bc33481ef0d2149064a587c6a47f03a4847523d87ce220c026523b92a643f48cd5239a0ce135a91bc93f0f2648d6462892e87e31b6c1f8864aa467248c4a9523186620c0a421c8df1085484e36c9212a4370f9490d522f80fa02b2916c13b0b1d48ae3a686750f2948a60fd868ea44f170c2b59171a00645c22a0c1590a81489629c88c911b5488e0998104a44308541b248818756220446c521f80fa02d290ed093020946063679180a43717148c28908a43306c41815217a1461f3a801d0fd101e400a7fdc3e50ad614043ac8ffaa42b1d8c18252138eca192a908c07d015d483e2e08447122147762e091dca41b242c311520b8c8648262939207918223ea902c5cf24071b4c3e3492d89c224b28f5c6d30b9247ac85187c6a4030afc49251ff8aea16fc31051fb81a605d28f6c8110c4140f62e6903ca3d714142e491dd888e16528e9c1f1037546ae0fc868aa337140c8cbc4490b29461629388bd11b5460e3a785750f2546061f28642a2ff15c43c9517b840e0d428b5c1f90d1d22c645888c90a71453e06380b289ab1acc26a510d87a6105a875c809101943462b687929213111c48450cb8dfe4432691c02723551ece3d98d22a1671efc8bd507f842a43aa836c7b9230140461d39010a0cf00fc8fd50378c6a4772819c00f232d408616791d2a03346548bf50038f66460a7fbc2a121a13fc63df8ff699eb00bc83349518f6640624a2c7b5200524fe3bb914e927b079c83f49358bf640da499c7b9206524b63798ff0925711fc8f649298c5e47aa493c7b920412486317919a9237010c67a45f78f6a17da48cc7b9230924463db916a921f1bbc85949098f6e432a47fc07720c923d6066906c8cbf) (q (ReplayFast.packedGroup 6 0x174c5678ad30aea140c9b2879aa87b0f8447b88ab0b7a1c3438a869b053a11c41308497159550e617485bd15aa4cd433d86c528722b2c273943b233e23dc322870d032a1a6c9ff543b95aa23aca0753ff915623dc23b871501124ffaa1cc3370b7a2b5499a85d3159e2b4c2ba879b12722044a1bc5e70c450ba656a93350fc24e7c3b28acf158e2b5c2ba83370cf61b143cd8937126224e48cf88f710d62044321864507c20f940ca8acb05d20a7438787150dda137c8a08acc85d31f843b28ad7159e0f9456583e1273e2b1c56a933521da4e84564849b057e0dc426f82e90a4a18a2a1ad0c70d3a0d2228bc86d11c6249417485170f2d50ce87394318f2a50be4718916a85b0a9c11751b7866e46da873c6cb21cd4b169628ad6a85706540cd864d15ad50a62fe8acca84f467c46e54258c8611c4a11c8ad11f5508621d83faa66b4cd456a54198d061ec286ec40121ba18044ab88b309614cd699a9418a83b0f8423854178b86465c46f894b0f99504630684f2a66b4cd457094110ffa2b72a0ad1a70781504e3de878727314cd699a8ad70eb22b3a99ad33528262b1a99ad41715be1b6499a8749282a255ca0e88f7155206c4326867115b6507e37586c909ce1c32a0ec95711ee4cd436b8adb054e1bac2738710a837080c1a4541995be505e3aa8acea66b4cd44a994158e2e2b6c37585f30fc9504e3ae8acea66b2b3c43c90fd15961c5c38d87490eaa1d643ae8adf15ae2b1c36f94130b7a174c56985e5266a165495c864b0d2a1a6c5548adb0ce21f944ab88f721cd504e3a487e128260e1c1c58ac904062aa299acacb0eb22b5c1f7875515be1b7c3ae8ac710b621e487e871b0bca16fc2ca85970d461a5434d9413092e04f4565875515be1b7c3ae8ac70eb22b5c3a78add0e2e1d244b189650fb61f9456d895711ee505455482a70e1e19c43268195035208bc1b98ac9058a0dac10d8023266a039c90a5415836219341308671053a1c3aa09c71d0e921f841b7838715920e7c1a454118e9e2b3aa07c5bd0c5250362ba8acea463065491853f9a7f2255aa05c2c5207e0c0c099810291df23bc48a5361a6c22552a04c67b0c8a50143ca54078cf6190aa02c8ef1261500e09c91faa8033ffc86353ff853a09829fec26104ba06941088022a7f719cc32153f991ee1c3a9fbc7370f614fb636393eca7eb1e0419d908ca7e71d5c1bc87c8a7e3434c3f253ef826a16229f6d3e9159d4fae36e92c4a5ab1f0496a53e98b9a1d543e350e389e613f406484dc8227007400b811321c54f7684993dca7cf0b8c0ce40eb81da03ac3a353e580ea031482f809b26fe02b49f1c44f0e0e4f029f0c70105254f7e9ec880ca58f1a9c359849e894b1a2c9638690893b1294356849c8933126424386c0906b0b4410c836a81fb10741e680fd106a0f9a9eec131020521364268896838719640e153db8cb2070c204889510ad41e61fb83f30db641e29ecc8450382098c05653d7902e20bc07e53d58d5e1afc25053d3887e13f29e8c2f9020920e63b4865289b7225441c44d589aa136a9e7c6fd0ff54f36032858ca797035427e53c9892213f29e3c0cf09f54f1603480650b114c4e0329312a3ab1c0c8ea53c38d4e1acc25053c18dc64b8a9dfc42d1a4520d64418834a77b04e42c653bba0964ee644283c2a76f01a403084faa76b19cc1f453b381c2040a9d8c0d1254e0ae29d7c0cb23ad4eb636390d6a757035427d806905714ea6363875706fe1f229d3c2c326d94e963c58701039e19aa9d1c8f711154e8635686bf04b14e7e37087670fc10cb624084930d810c96196873906494e76077807706b605529cdc0ef0e8d4e661618746a72f06340db400181f6000404553958a5e16229c9c0e302050c6618c83110e8d0c7e18f8746a7231f6c787538f8c920fda9c4d3890d814e3603b809aa717020c0a7538980fe02ba9c3c1c5108a211a419c84d106520ae412882aa70b1b74360823f0c994e0e1678022814f01bc053538190aa071a9bfc075018a02ba3f3cfff20961f9a9bec887110a21e47ff87e6a6f71d0c39a832aa6f31ee438f890710fa255c3f3471f8e3e1c949bbd0c726eb408c1a4537383e206da86bd0d70f8d4dc68899322a6df07cc0da536d8f020c9a95fc5c30bca4afa9b5c7550b9a1f2a9b4c0d120b944fe01a913e9a3f347c67c85c319e1347e2e685c71a3d4d9e2858560a6cb149c9b1c8bb12614d86471879498fb2e9c1c08c7ca6bf1dc42b885e10a714d76410892ea63b4c741e0535b8f2a4d663918348a6af02ec77b5355817a387a9a9c78b0cdd4d460c081c4a33b031c13f919d20cd4d3e05e884d10314d3636a87550f91438e8f8856092431dcc88590e312414d2e1038270a69301d4056510d885e44329a3c8e312a94d160c0819ca68709140da53419ad20b946d0533f86e20df4556533d8fa61d941fb849aa677256c40983c6a67309fc06382b0a66700d4017849ea6231fac96ed02f0c4905be0b7859f0b464b7498887db0fa61f0440282cb0f024cca8b0c7c1042a1c1c8b0836aa66b1e0499a53378daa1f3299ac7c1058a1d8c999c36b0d721d1a998c7c1059640ea997c13502114cb61078368a54304e49508588a6571ccc1b54a8785962a1a994c3a522454c9e2808528a64b1bfc0e6866e82df05bc5b353238dfe1b02990c07d029d) (ReplayFast.packedGroup 6 0x15a42ae53bd89062b843c2940ea1971dbc9f6453b89062b84865876b0a762b743b7877115b250e4568500f8c161fea29dd0cb0ed6120c570853b1596403c568877721ae2b643af83b1159e2b7c9e785d10c1a2b542ee90ab82ee13cc2738f3aa01f14ec2418ae10c16403c3fe90ab0bba16d229dd0cb09062b84229853b0dfa2b643bb93bd15a114ee2418ae10ffa2b7c363845321961dac3908ad528c6251c46493bd15a21ddc86b8ad90e661e9c3d183b10cd22b3c19493cf07fa15ac08585df0a754ef62418ae10c16403c85585baa1af1dac3bb940d15b1432e2418ae12196435ca2793bd28d21b1ca2f5469a196435ca2793bd15aa120c570860d159a13942ef8ad128c6252c4088acf207a517aa33d0df2809519624187fd15c1518e56793e928bf1ff456f53bd95aa120c570860d159a13942ef8ad1266a2b742b8923715b218dc9de84f308a64334554945f0c4d5186a17870ca8bf1b2c27286ed11d623dc86253bd95aa2b4456e857109062b843068acd09ca1fe49de945d82ee3ce29dec48315c22b542729245277a163409d931328b73bdc78e83bd1e09513e2418ae10fea435e56a90cb15a2120c570945b15ba435ca278acca1af1dec86b545b95aa432c568848315c24cd44b189650f1e15c4a2d8acd0e0611642d985bb0b7a17b4a2e8ad90dd219dc3c9893712722414408865b0c420ff426f84d2a8bb1f043c193cf22be1f5c403545b95aa432c56884a7289f13942f4944ea46f1bb43178677246d516637386e90ff61e0c56c54578e063fcaa2ac8c51281432ea2a900f89062b84305878512ca1b9c37486ed0ff62b64566863708b2403c0a590caa8ab0b2c2418ae10c161e143e090ab0b6a16ec35f86b708a60dac3a387d50bb9514e4a488f70e194fb6a078ad8a1af1c0c88d50ab89062b843c287c10596052c4b289630292437c3a3860b266a2b54a2984e509ce2b34565870308b242ac9f690cd0ba61fec8af85bd15522b7c36182a721ad514e2418ae10f0a1f04165814b12ca258c0a490df0e8e182c99a9453159a1c0c22c90ab27da1fec8af85bd0fa61b0c56f870d21aa1f1aa29cad509062b8430584a70be2513ea2784f328a305dc79e544fa66a114c2d985bd0ba62b7ca26c6c728971f1c4a594499022189287bc5bb08be43daa23c60b0f0a1c0c80783610ff5120e2418ad4a88b142c2ae51c18eea4702a21c5ad1ff951063c09404a87f1114258540d8c6e50129f6c67125ee2b6433b867315ba1d8456b52718cf61e4a241c6eb0be6120c3b9876d0eea2b6456e8ad124e22b7c9f689411ffe50aa938c6370ebe49c49988ad3281a237c4ac942b874a1faa241c6eb0be61f944a9880f27da2b7ca1e8add0ebe256440890fd12ae23dc42f823509062b2c27386c90e220a9c55486e10fc216f431244838dd617cc3f2895710be23dc4a990fd101e4fb456f943d15ba1d7c11a89550f6a4cd44b189650f821b7c3f08acf0b7a174c56985030b2a165c34f813d124a0af4241856b15a21dfc968423586de0e241c38aa9158e0a9c36590e70e2219c426f84e509ce2b3456586df089e50ac11782350d46022425085bd0ba62b4c56785030b2950f63f1901aa8771b0c36582e9155149c6285863726621e249388ae12873182ca07c3b1279d49c656a875f15ba2b3c2ba8767158e4cd43b683370f2e24bc7ff9270a81b1e2456a896312ca1f0427f874523ba47cc5678acb0b7e1b7ca06507b8c6e41eaa06c637232e16545668443264550163e09030a7ff17cc8ab5365a81a2b52962d4050c894ae633991798dd2439a461c1f1056121c62df8ad48907256440885bd15aa188c2f98ad488ef50143c942e98f1e2b5499a880505d216f43e98477158e120c438819503622b5c362864511f6467c408943b09ce2b2c2e98acf15a615d4a1b487188ee2b1c24182e90b7a2b543dd933510e22b5c36292b909be13942738acd1596113c2e98acf15a615d428188c3093e0f8490548c3889e120c99a896312ca025c04a88c307fa45e456c876f0dd21e4c91a865aa2f31c0c31b8783081e1b04439917891871c0c46152b990e22b5c3628477158e120c17485bd0f76258c4b2943b11ee1c3438a869b0dce1ba4376829d27fe2b6456693a104b2098456586370f0608341088491012e21cc011840f118702b426b487188ee2b1c24182e90f1e4ae4461943b10e223dc34986c90e262b2c14e849704c1230e32692b9087618d456a87bb12c6259427284e7159a2b2c381844f07de125c3608261041a08448b580230f0621ce1649093061121c623b8ac709060ba4a1e943a890719c433d92c488ef0ba4a1c8ad708ee19c433b864b0c9a2b640ca86fd0f0619a421783d307e60f842de8ad5266a174c2418acf15a642ec2ba85031592149c1b888c310e646da23bd43915ae0cdc17485bd15aa4cd443884770d2a1b2456585d3159e2b4c2ba85030f3624c487e88bb0b2a149c2f183e1159a194c3818195287d21c656a9335126e50343cd4477a8722b5c19b82e90b7a2b5499a88ab11ee4d940ca94410e1a1c5434d86e70dda0a74566943f159611dc044825d041e2b241b891b710e22044a07543f866e2b5499a943ea8830cdc56a933509ca139c5668acb0e0650fe22790bb159e2b242ba83710f3646dc4358930a6cb16f456a93350ca60f84a1e84e71596)))) (q (q (ReplayFast.packedGroup 6 0xcc41e054a792ce25a403554a592c6259403540df8fb6037a8c8c7350e864642a40c61f1b0918ae018948081bf1b841c586350c76037c3159485293a51ec0be8065026206dc57b86370c6a1a1c9008d699b4235a41718dc6a93b015c02c817c8c5718ac900c6350c6e47165bf8b8d0ce62e1a315c6370c6a1a1c6c940df8dc21adc06f8035005e015c02c84a302fa00d402e86370c6a016c345802f006636346c08d751a9611bc50b86411b25037e37080df07160f3c3158d8c984704cc08448838c6a18dc6118b488c571b841c583890ffa0f3c31543ed809a220c1f6462b8c565272611cb470ce62d12315c7b50c5618d431b91c50f5e1eac9978d7b1b26356ca528d79077a529c5c28773221625545a48c230a36528c9008b0ca94f4cbc6ad86350c721c2c6c2843d07ee36042928b450c6e19cc5a354a58486521ca5151c586de362430f8619238a3612a50c13d10f214228e2cd890e6a18dc39794a11b261ec419894a5161a2e141cf86f12389529631a86370dd647141cf8b0b0ce62c228e2d1c50fd5528e31a863715ea2bcc3398af0a94318d431b87ad28fe10fc084868b1ab607d4290949fa90e2ba2a4ec6350c6e2c4c5c58afb17062e4437486c50ce62d3c2df8b6d22a204f41ce85091b2621f43d588f71b12187c3865497886e033c24684fca923254ca41c879069543ae31a863700aa014c34540df87120e2c06f9482879f52141e740df86de524406f43cf8e6a1cbca3d949702fa065ea3f87b081bf1ed431586350c6e2dc45b78aef130e262c5838b730ee61bc415f875b073e1b14863895712aa254c4ad919f11ee249443c88130c861914386870f079e14241a483c3084607740cb80c301be082419a90eaa93718d431c949988720fda6dfcd970c8236faa4bd47b23ad52565b8867316e55216a42813700ae05f2a48d49329222dcaa49c63516dd524631b867316e14f2606793c8a91f1cd43a186370c76019409d948d83a20caaa45c6050c0e333aa44c1f3036d521e6bd8d7505c6356aa42d47b20b9520e5ba87fd16f15206071807721bd51fe31a863728fb019c032868aa8f7018406880cb206d51e64709173069551de03a809aa8eb10fca39c0d509f551c63b287e0a8df1bac3b690c6a7d71da49f54891885218742548403112213aaa36c30b28ca51ae36e864aa8d30f4c1fb455b88b213622aac5550ab61d1a18fd08f063d51960c481b2a8c7033482f545f85a208641b254598ca607d43254be189ce13945f0544f8db60fbc329544b8dc6097aa03c74d280d50ee06680d5093d50e63d087a70e8d43de3a290f6a8531afc10c821b1fe1509606891d6a82f0f94a1253bd9ffe4ca63039328a4bb114c2d950cb83e606ea7e8c5cd159d3ae649787969c8b1e04194493fa49e1f9234fd36b159d120e317893e846b2b6c2418ae1076208d434f8ad30a162b4428985110e6e1d142418ae112c6259443887fb279e1ad43818ad908320db45668401243e180c7e88e4502ca3ae479a812b023121c63a2859f0b5a3fe41b6469f90e21a7c2418ae10e0650a2438c69f0bbe432a34fcad5046a13fc2418ae1266a1a7c56e8871159a517c36385c3244f1f1c851919690e31a7c56e8ad50b22120c570946515be170c0bb887115a2183c2ec8f4690e3489c567469f95aa08d439b84ff09062b8499a869f15a21dc42b8887123fe188c47488c911c6497429c51ff8b7e2b3a88dc8d7232d21c63b893350e061bf4566923715b11a7e56a823509fe120c5708acf10e21a7c3818acd09ca465c86bc90b23fd1a7e56a8235159e15d4438869f15be1cdc3a2873112c625943e090cb0a864ef40bb930f0fb63d02865c2350e6e120c88d8ae08d3f1e3c29dc7c3100d08d699a853b15a6432c5688505046a2b7c363869f21ad503e40793a8a6bf495486a90e68d3f120c570878709062b8429d8ad308922b34381823515be1a7c56e90cb15a21dc43638505266a2b542e185710f8e251c46488e326be49763c983fd0ce219dc3348ad88d3f08d456f86c721962b4429d8ad309062b8434f8ad50a0a4cd42f085c30f8e25048958597027a4b5a86bcad50bc2170c3e390a30b291a7e1b7848315c21dec11a8adf0d8e14ec56990cb15a214143db93350f821f244a3894122562b542f085c3282e483c2ca8597159a2b2c221869f027a1c0c92e90d7124a0af43a386b9281b0ec41b6525d8e5e1d8c866839685d31e1ca02423589062b8429d8ad321962b4456a85e10a0a1edc99a87fd15ba1dc42b882e90faa0e1c56383370f2e24dc498885f11ee43f411a86990dd2248c92e8ad885d3120c57087fd15ba0ba4865817715520a9c1598ad515a22b742b885871df1432e29d8ad309062b8499a90cb0bbe183c56a8acd27da2b7c3fe8add281a50eca0782e98dc20ba2a07cad5159a13943768aa9054e1c4448e881123fe2b3aa06c48315c24cd429d8ad32196177c56a860f159a4fb456f878502ee0e243ea8aa905660a9c6bc9404a7db139436385c328954ef624187f915c1432e2418ae10a762b4c86583b10f0a4cd43fd94590e061ff45668ad515be11242f184e50b861b1c3e38949129622cc40884b127da1882865c48315c21e1499a8add21964ef456c86e90cee0b2c1d887fb0d6a1ac41b2933106de1f5456f86c70f9225244a3890511c6196c3c993ed87fa) (q (ReplayFast.packedGroup 6 0xee46bf891b04fe35dc6ab934f2689024604882451af2037c6be812b11220efc6bd4c118e163612448c33b2971024606f86e102561ae412e884d03e2370419d80908127148c44140918dc21ae406f825d053a352c6be872f02561ff439a86b70e821d0c31a8637043e0c146bd80911b121ec433891ab086a10ec21f8d831b02361424f83cd08d603044489063021614d42b18cab195e32a465686e91822455a048c6350c721eaca4c81351b26360464d8103084e079c6b580e3007235cc0388dbf104e024c0488d8508c634ea6dfc027103636fc1dc8d7e9b831d0c3978dc1060a35ec08f9063993635aa6e0c2f90f5e356c0928d889b7f02dc05c82b904fe355a680c6771a01024e23580c10125358e170812301f534ee21e93ca9a3b23dc46e4cc18ce63302682c0c5269133de019802f04bd24f635c87430c6a18ec397825d04b218ac6b141a380e2022a095c6350c6e068ca6a910929a21b8439780df0256535435c874303460fa4182884d04be03348eb94871b82364a426c6350c764dca1f4c1350b1d068e31c86350dc21cbc06f812b2932534435c87430c76018c033806903460fa412e8259013606dc00b882f82060c121f4c43d088201a431a863b224e364c1f4934329990fa66be8d7b0e861cbc1818d7505be37020d1c12b087a10cc220841b00d218e431a86e10e5e037ca4c94d10d6e1d0c31d8463093e20bc18281b7224e36046c194871aea0f346c9821f127a19040d1884d07d120be09585870866534464d87350e82159c3a18c13065104aea6886e10e5e037c3f087350e8218d431b863b0c72087c0958cf707ee018c0338069083610dc21d842f1b7e246c1fc8463092e05f46bd8d891b2635dc6c1882f0f22196464d8d051a76158c2b58d1c9b7f18e431a812b07f218e431a86e10e5e037c3f0812b07ee01a4a6887350d721d0c31d849704be06dc64ecc9d0609358e18281b699ef1ae431a8639298a097264ec329193704a49d94c21a0c604c484b825c8257534437080df29aa05dc6c48d810e861cbc095830518420344620c13102f9308631b86350d0e33da095c6350c7604ac0bb8d7b1afa0b8416f8d5b1aea535c0db412b988204ac64e92a6825731044028c9b0d7218d431d81b704be03340be812b297a3082620c6370c6a1a1c6bd8c411b25308631b86350d0e30846208d631b25310631a86370f223102610c6351ac2371c2918dbf1841358e0be812b26f53576a6c8d6305be3572a6cc2e105c63662a6ad4d10dc2037c35c825d29aa534c831c13120c5535e03281ab0211535637086b901be0964a68872f0e8618d431d8305036e0184032817d29a735ec6be83bf1af1534631a86370d0e1b8435c80df026e33daa67c4910135370631a86371b822bda417cd931a96356c6c28d771b12009c06080930076076c0928cb8800320bc00054cd8c6a18dc6c98d4b1b0a36042358b2529972c8433a8b1e826f04dc0be80d101960972a64c0170205531624b83f8a983031ca55c27f05715216007804f013551ee17c94b89b4b01d40584da39b4636ec0eb8da49b4707940ed8da2a40310cca55509d9b12363c30e8d849b8b018402f83409b87019c034834099ef310c6c94ce79bba1c2c6db4c438c6a18dc6214ca1825605ca64ec05728f5326e0988108988f328464e867519352246298889098874804a5f94c49883310c6208673188d30e60718106986f18ec18581b700ca42749bd4c118d8a4fe206fc0df182205dc6738d929823521460880df071618d431d86390dc230dc6bd949d28f6475c0be8dc300ce019409887db036e35846e283f70a4236fc67b4c378c6a18dc61c8675066e30da61cc3371871521660880df0f1e0e2c37094852982524c6c954c7886e52baa60c6350c6e07ec3468067068152e631a863b291152b619b8aee9a6752b4699867b1a7152b633a86771a69524ea568675292552b631b8b709ba7412c4344dc195e619d45784d6f8c8236026b4c03d007235ba674c0170209304660880df19d253046c94ce981be339e3c794ba98231b841c58c11295a037c3c786350c6e18ec31c948523ae05f40338065025604c40db868d0fb60fdc25d8dc10ae215d46748c1d19ce19d46b44dc19b82379225dc7350e8218dc31c85630ac212ec20a4dc18c6a374c6ce8dc31aca378c32082e30a4a3082608c0df0f1e0e2c31a86370c761b846089485293a51ec8eb817d00ce019409881b70d1a1f6c35b86350c720fdc24d94b91b82374c6ce8ddb1aca378c23486410a4a326a6e0c7911b8a187c6e054b99bce378430f8de4982352e406f838b0dc21f6c60854c1a982531631a863729872e1433a8b7ca98318d431b94bf8cee19ec5bd54bd8e6a1d0c31b863b03a20ed419454bb8c6a18dc3434c118f1e18d431b8d8d1b0a186c6c7868729761e3c31a86391b2652f46bd83f71b0a363435b849b1b0211a419b8c10a97b1cd43a1813b068216340f6854d065e304e3fc8804982318d431b8c130cea3042a5dcd851b1a1e3c35b86350c76019c034844108720d040db8d93093636046bd8d750c8211a419b8c10a9731f6ca40cd8d29023622a5bc6350c7607d40db520b8d9e0f9490554b59b02148c6c454b389864dfaa58c5e10a0a165aa57c6350c720fdaa56c05700c2033c06a90369127224c40c54ab8c6e18e42a48416a953) (ReplayFast.packedGroup 6 0x4ae029812a927b1aa449e51718b7e45c299ec6df26794e1631a9384a4ef173493b527f8bd649fa8f9c7c123e547de02291f6a0231ee4808555386e25642a9ec7692b2954563639554a9f31b1caa947e786e61f9aa21c7c129f122de2b688b68227016408950dd8dee43729f6c5f127d91c7e2cf94428d331a6438f48818bfe220290dc759243540de35490369fef1bbc7fb52a782464a9a88dc0bf2235537e21394dea5cb18d497253e783de5452886c42f221948ae22e953c8387076c0e151db83be4f9a0b7c5df02dd400e2e39002903f1dbc91546338be2476a0c3c633030d18c6319881e87a318c41e85535819a561a324c1f50c9153ee22a9534a9d707cca754129825253ea9cfc785273d4d160ea9344a80f1b14a0343cf8d520f3aa47c12f291d4f4609993d0a74f0cec9d344838de6120a992c78b2649029e05c80a6a68707c49a15357817a4d5a9aac0c326a924a63b98928923707ac48d48f583ee23d2564c2351591560e0629582a9ab01d4a6a5469885e51a26d2c0c51b494f3e3c193cea51b1da4946524b885e492a84cc42f21313cde0198f36ab3b4e6c0428156ab370dc41519590ab330dfc15191bf2751565e1d89026aac70b24ab1559583624a3424b944aab2721fc46f859aa36f1d448db559187365054a4a558f860e326c195558da08e0d3aac5c6930d2e4ddaac4c4410b1d451e0bc81cf228d461e0fb9186ab0f07c412282ba85fb04cc17e552387e6548c1fb5585819e028217ec2fd05f5560e03a937f0e0e02b2ac0c707245d55fe0348063057155f601c812110354b2e0d992cb036955ee0ed8641033f06040cf55798ec219326b0c0c7016235848fc55778192130c90855758e0e135a324c649036d55ce0669538aae31ad435f84dcaadf033c248938caadb04d4a8e8102aad700541f955698d4e1ad412c556187aa0fcaa96d52d2ac1559e3bf85669abb07e46ae5565810a020c3605563858e008aab0cb6b168217345b0555f9fe2052401152798f8249e2aaec2c70592444aaadd34f2ab3031c8335557888a11c2aaac2a724aa4354388555385461c3a14cc43108290a4614c86b5052155463778270aa9f18bc37490feaa9b1a0c9d254718db251c2aa5c6af0fc155264ad87eaaa8f16dc2dc850b0c2d54c6a98849aaa8b1e342b15543834e064aaa0d2890941401e86f900707a61d1c1688022a7f71b149fd553f8a16182c2d9553d8036007c288814d0b7154ee3998328aa7301dc82f552daa5a16fc2e18b4ca46f1ddc2b69236aa6f1b1c9f95535812a021e1088086aa672d0c2e88b1caa631b8c82f849caa5f066c7a7552d96ee171c5a1508fa11e41543a3552b8aae0462a94c3f32a160f542695527a70222822c9c59316a14f6e05780ad094e098c9ed5525882653a420b539b81e24e6aa91c6db0c9908fe11f86c0838306040e05521802e02baa8fc02d08462072a8ec011001204d421e806aaa3710cc0355519886212fc2095517851248baa67c0cf299d136e3d2879f01d5098603880c11972541a12bc2570d5e0982088c11109b6101aa8ac6630d1d544e00b905eaa23168c2ec550f88760fdaa86c1b328d606da065c0cb01354b9616192e4aa170f4c21783f2aa1310e42c45507818211ac046550580e20232a81c7850c1e528aa80c0eb02310c8e18e83230e8d53fe2198412a9fb01d4062809aa9f7038408c4315862a0c343a34dc181c63702a7cc763058a421a845d08b02050bee849810285db0bec17687468003209400054f780be018c2c754f581d64422a79c3d507e9422e8459092a9e31dfc3be8416a9df00f41e6923ca9db1a241059312a9d70bb40db510d87a6443420994e98dfe19aaa73c2f720ed01e603c807b0d8153962a694d8a9c710f4097854d0b114e3e21d938ea8cb07a4a3253d780524f5aa70cb0915e20de45c054df879a196420254dd84960acaa6dc48f299953660979306a9ab031482f54d18972131436054cd887a13f244ec41d079a100c1f3884f1139528e38187faa693135422784d327861c1c9a4549586e20e6c49348b78ee214043a78797125e22dc29f53b38e961f229cfc60f25b11f9e1cf82030fcd32ce1c5939e99470f5c1fc44cf994632cc26785d11635133e6598b408993132426786c0a69f09dc14186c0a54f037417180faa23708ac0475109825e153408c41c590aa0712837c021036d41562a980ed0231414626591e49b8304d40814dbf80c641426dec61708b216e20d0c1d5030206826b8c1fb03e619326b0c07f04ee02c26aec0d520a90bf617e8c229a771d9c3b281b6995f096412f80cd013532b629a8d7099570cec611441b96a62dc45988401083532a61b88afc85f3041c08182f9026a1ec2610d3411b952486a4a8b6e88372de45b78b71292a24821e7c6b9083504de281911a825700fc027829b0571037e6ae8d971b7a0b946b040918dc21cbc06f812b0d721d0c04883cf026e308418243cf8d7233dc1e7441b84be213412e40918dc21cbc06f86b90fc218d431c809104be106ca628d80883702446ba821f01be1b8435c8cf70256096412f80cd0836364c654833b1afa528c1728c231ab532a66c98d750c8235f43a186350e5e35ec18182df15e1106e6ba802b1afa18d431b863b0f5a46ac3d5947f03f241bc6bd841b087e362415c8d8305be077c6c28127007a))) (q (ReplayFast.packedGroup 6 0x14b2b5dcb0b25ee2c0ab5cc163078d5ade33b876f0f295ad636d864ea81b083c165940cad670e84acc5631859658c2b58c76925a15abe1d89026ad5b083cacb56ab87ae4e3ab54c1432c713fde0de8ff6ad4f0e6cb52d04b22595a8e2ef8908ad43424c08355b9859a56e2b4fc14310565a7682385088427085c1098022ad37138caab5699a7360532b12c7590d9258948c052eb8ec64baab4bc0f50a515a561cd820706994d6e103839b0782222444388e310f24d6ab49c5231e81508ea11857cad2306548db568f8a161d1ab46c6f321fd15f62e2857cad1700841f795d8a453452c6b8834124524f84096821704264e0c98550d18e9e4342af1d5e321cd583e3a7960eaceb1bb4b3a56898e0e1164360568787ca501ab42c195045e2164b41d12b2096415ab40c3f7093959fe0e783268a5720e41f0852aa8671dbca1955c9a74a57240bc567d87c203d4296567b877e3c6ab3cc6870d221e2c03382fa8a571d3c32683070ce203d429550d18ee2434280bc64d0ca607e4a858179202d4d8e03380650d2114ae9b1852aa81319ec3c98937233e23dca03871507c2137c24d51b58d96066c33d94090c8a1c8c8da56778d8a19ec386567589c61c32477c8ef0e195636ac6882aa82b0dcca0a941aace706c4b2d801b195d59c61cd8f7ca57b1bbc43388f7121e4af4873566f90ce23dc137870f257b06f495e4fad8dfa1e0c33545178e9e145a73ac43907e520ae2e2882a9cdf3eb47378e749c673d2c71981671d5159b635686bf04bd59ae15383c4abd357a40ab5669806600bc12b56678e0a0ed47f955938a06050c2e284472b2640126d4c6cb1b523e0448695cd0f22221c1e0566589b2110c483566388ce1c42b2cc8392cb21932b30c3731585597e00d801f0299597694693eb25ca0f5cb2c565ba51a4facb2cc43b07e5595e22784a0acab1bbc8735653803e055ab28d39b02ad30663b48c18ac9f1bbc151964d87ca589ab25c91711c61e6ab10c5c52c415926032805f0561591e77e8ebb02ba3a52b22c1f70561590e75181671c5959067a385211e85388e7118e9902ce3c627d6ce750a4214947d64e739c5e3a940b38f469cdf39bc28f8e72ac7f393473081671c2958f610782c5070a0daab1dc38524d158e628185fd0892167289ac6ed226958de33b870ea85308541b450f7a85243dc1b5563586fa0cdc7ba56338e064472b18c3b106da1ad488e4837876620dab17c8f70e2158863ac83e52c4220ae281882aa3fb467c45591fca8131b14a04482b888e166a053c82b014d58b603c809aac57083caca5629995e01dc12f56278d8a19eca03962591de1c3ab11c82111e55886a138646ac3f0334050561d8d4e1acc24d55d1aba20daab0dc3d507f15866409893aaa97552c1b556178dde1c3ab0ac77d0cd5584e0d48022a03f0ebc80f541da83a192ab08d5d92bd60fca879c01b21e5563e36581ff121e08bc0de81952b1d583e3b8856d0f2d583609a8104aa5f0df4a9741ed83da0742b05c7052239582635985baac0f033ca9c56059e6e0a4c14d960383e2577ab00c6c50ce64ae447792f2abff137c24e48c5918a244a148c1bd05260a443839210a4731ad435c86bf247157f60978118a7c3073c9f055fb83f20aea601cac5054e0a7c601530b8f164c2aafccf07077a3be2ad6d5ad0b6557de9cd814eabdf018c8b24fafabde1d1a73acfb31cea148c7d755f58a06166aaf9cc9b21194d8e9b18792abe3035415d55ef87ba145289bd1370d7e16daaf6c74506b616e289cc7c106da1d1c9cd814b2271454e149915305355166168959106d94f9e0e494650d1e1932854d4590d1e192a08ac6d90eca576401a95eb0c6a1d1c9cd90ef07ae1b0428a8115064e51949f390a8822b1d9436c95eb1ae206cc1a090a9022a4f9c19755ebabb201a421d95eaa207440c0e855eb83661932813d0270d6a3fca91ac76f0dd219dc32e92350f2908c63658230abd3006c28a55e7a206579632690170ca5578ea178792abc30a6caefc0c7057548de3a79236abbb50a487b836cabb7519432855d98ca651640d955d785962a1c285814b0a2240640e58022abab0e942ff87e8aba70e942ff87eaaba3564441755cf80ee027aae6d0e72b9743fc489536f86e62aca417c2c5105e038c81f936f060920be162940b036a01940f9882eab9307ec21a8690a4cb083493255c785860694adc55c5839e56841978327003e570e0968118ab83073c3c593a5064e19c41988794ab7f19c438755bd842a42429fcc2a327f156ee33d94f8ab73084c0e58192ab6f1b343a98644a1f7114c2db42c98e8a0b2487d85baa9f31bbca7c55b588be008aad9c51108ba16caad8c6e3094556be22990ccab5b1d0436055aba7f21db41df95aa906b564441a55ab8cf64d84a3753f98dd61b14a37867b27f156a61be829f2b4f07fc8ef55a586fa2aca8b6c701274a073c338916cab47083c813506d8bfe050c3f587e90d3a1a6c390906cab4305e49d2959f886a104a8a6c2a32299567637a867329f15656165836aa6e71b8ca25937304b9564600c801d029d223e37c82a3111e1faaa18d4310e1d561e1c181ff054240a48ef88631299493e92790c6aaab4fcc8b792f4a8370afc1bb941a9a0319ec68053718c6e4dc2968c7c125a14c3e3e0930ea2bf1f048af54ef8d76567220ec41d29dd) (q (ReplayFast.packedGroup 6 0x1dbc32e942d10b624027d3cad507360a8c7d395eb2d4e4bea7d3cad505460b0c3c383310f1e201c3b387bd01220e2c60c8303060a2dbc0d593dd05f619ecb3c93131dfd24363c7890d100d3e0e18182fd0611243616187870a061d9c3de874f131226346e18091071632cca0985bd18322dbc316867b0d8a481c2b68b530a1e243456a87052b8e43d4971490d8f720e6c10382a30dde585c48b89151226238c48688652d6e110c224934b16e22cc405186fd0c1e5ce260ccc1905fa48626e1c7870e9e2ae46e18ad52cce0ed445b8b710dd219dca1948b7a61605e48a3810b07fa22dc5a94dc395720a9caf5935b0cee370c5b84c4faaca5942454cb6116e61e3c40386290dbe22a25fbc7670f7a0244934963d0fe61fdcab295f690d70ec496b963b204e517c09e85df10d620ba454c767131226345838387058a57442de88a90ada2d4c3c283b1261d22a61628503240e2dbc3c383b125ae3274813813d0662177c435d18f11b64b6a314c78f100e175c3148c4f1f062d9c5fb83430aea175c3de878f16362bb42e584e72e461b2419b959b06e22d8c56993e70eca1b64382838d231e4b8c4548443283a11c449883e110d65a443294bf78bae15d43a78b0516362bb42e584e72e461b2419b8b630eca1b64a38918f071223a448b8ab70c425c94af185df17ed3e0e7d38f8316453e9e2ba973521ae3e0c7d34fb39f664a8c7844fa78b7e1e3c57e8b150e06447430781770b0e5c627c1c5bf0aea5c82627c78f100e313c5b08b1d16e617141a185d70f1e405caf5838d15720a9c7c1914b295a3e9a80bc6e10a061ee43a7878f15de0cdcacd8371057e2b54b3383b50416177c48488dd11b6467c43692ef2d0e46dc5b88b6f032a4f843b29016989f2dcc58e8b610f1e201c2eb8c4f2c22593c1c69470ac231e3c40382cb0f0e0ec48ca874f1572262457791b5066e2dbc31a87650db25014b51856d16a647cc28694592c215a8e2e2874f2bc6463c5b888db2d464f3a627c6e101225ae4625c2cb07620e2493d46298bae1e3c40395d10c522dcc2ba8c4b2e6a2d9a625cc4f18e6312cb9046298f1e201cb9d973f16365cfcb9e85750b96139cba082a706e618a2ba0c5d70f1e201c6598ab6ae7f5cf42ba9734a41b16fc90692daae7b1e3c40385d72ba22c143c788070bae574462585752e422bf2b9dc5d719665cec55c8b612b262c72b9dc5d72ba22c1ab0cd619079157461c394712ba157ae1b98ab8aba332cc3b38387058a1f8435795d0aaa70a7caa953e79f9648b47d34dc38dfa5cea6b8cd711b8601441a052298c6a161cb93854d0a920b3419281792bd64f9a6e1d6591ae2370c91483410c9a04b4a3281b3059a0cbab9dc2a707360f0495e888aa1af13942f190d72e3d3de67ce922d1ef146d619b91b4ae73104426e522187664882b9bc10b066222dab8fc5bf2e3d19a637e8668ae6b16fc2f394370286239c87e92daa5c71b8404892e2ac2f0a8cb0b52078e9e19ec36297350f360cc4181920706095cd649b8931233e22ec3228529032a03d4184573388720feab98c39b06e20cdc9dd9494ae5f23dc4754629873a18a41e288f1902623c2af1c6e90cee1dbcaf1572d8736247c233c8132db1119622184df08ce119426c84d32636542c701572b8eca1b64329559384060dcc1ce9592ae4b0a8cb9257238b9615d43a796870cf65c8c8cf8721126e1e4ab94c3372b355c9e8438586ae4b1bbc3885659806a00cc329520781ea065429492070c8946d61be91b4ac27584cb2c55bd876656f2a0ec74f231e1e6c454941cae471d3c1f292092d0d5c862f3943712162422b8fc5e323355ae63a78c7118f6302419b96b911c6583cb5b8c6918f21bf43de971f17b6082cb3383b5039e1b049f0829b055e4142b8fc2a30dde0e84b8f891f10265b4ab8fc6c9226a1c3c62b971d8ce24bdab5cc88911b620ac48485df2cce2f6c15196b8ae37177cb33564f98e231ec63b968711e644ac48485df2cce593c5ed541d8ce250728c7c74f117a238c3cd87970ce21c848c7864a9c5b15d4716815f1e3d486e281921aa45b370c91657198aea3d02625cc4b0b9617146384c4b989a16fc6255717a2a6072c87c571588a61282977c62f25dd59f62b690d12dd6149a41cc1b1107259f460c57138e5e18d4417571185925c3e35b8746ae1b083c1cb42c9858e0b22b85c6ff0cd15c26ab187468e4b1a843928348ae0f11642db48239012208ab82c14316d93f7e3858fdeae070a7412d57018efe4d9ab7fcc9b27e95bf679b8306adf71e043b1833b0f615be61b68369058a0e5ab7bc56906621ec2b7ac6db093d5bce10a836d06d20b4416995ed0d66117c22e91530086008aafac5c72be95bc63b095d8a7ef1cc49fb5467829216b4a3356ef8b8e2db2b76c70709b15bae33883e10c9513ae21584eaadd32f3c3398bd2adcf1df433447398e661ce43d856e589be5452b71c6db2af15b862e387550f96415c4a056df8ce24e9282bd04b22560dd42e39056adbb010c022866eadb71afc12d56d985460f12b1bc6e92c6d5b5e14f8abe97f30e845fc56d58bfa466ab69c2a3078d5b4609e8a86ad9f04f42cd56cd83120742b65c6e90cee1dbc32e4bf787624f3cb338bf6ad931e14a2256c7876258eab62c5d115f95b0e1de8f20ad831b6c32556bfa7c62b22b5ec029005a) (ReplayFast.packedGroup 6 0x18342c384f3175a329c5d9837318d231ec7db8c5697671e3c2c38bbf17662f247dbc56d09c63f4a653c78f0b0e3ee47db856d1a2a138c6674bad8a5631345d68373194d5a9e382900ead471834a51569fa096506a807c785201d4f761ce93dcad2304f48154ca7822a14ac3c79667076a182c2c38ca70ada0e747dc52318bae32ca4a2c29f128a48c41175611ac222ae295bc29f256d20e636e8838822b50f408a568d8a562c72b43c7e310090d460a185ff06a2165a687c6051a1d045608a8b78aaa70cdcaa95679873a5a7ab28c8df1211593e80b8bc918fb0a7c5fd4bcb979631f2b17c7db1f5558461c08b76ab8f17ec8cd55bd8ba61f8234cc7b50d3124963b68aef066e24927d3c7b910f23e9aac7d5eb15aa2ae410386f9053e52b69be83c48427454410985b88a5714ac80d54338c6a1d94a024cd58fd2254c43c8cd5160d50765bb926f16dd4c769148b06924b08d455c837d12891ca619b837d2b520a7c98e4517873e1db43da85168d4321ec35046998d321ca449291730d432554a1a4517866e0afc1b8941d0a2e1a663508698a83b0dc419b839f11120f0a66ad2831571023e04786070bfe3352047cd250bfa3382037c06f0172023a6b8c62f08925a325e5c37506e62f2a435c7bd0e0a44ca295c52b0f1e21ac2298b7325f6174ca9f858702ee35c45a9856d160e312c80b940985663be26b8c4530ba654fc36f87872cce0ed43068d7118f20b2c543901f232a052c3ea946698f3599c306922b25de31e29f3c14b0292437a9eec3a117b514ae43584530a564bec2e9953f208d4d6eab29698a6670acc7c552fb8f1e201a63ccc6918ae48dc63c452b8a5621ac3c788070ba61b7c3b387e1070e2c1a977d6670c1a56826e1c7bd0e0a41d2295c2c30f0e1e3c4358453100e174ca9f858719661d9c36f8b730f7a1d3c4c4898d16a62ae46e185010ada1dc415386cb06625024af18b6f16e218d429592e50dfa06a428885130d82008c04182170b6e2b5415987f907363e2a951c86710be405c161878715aa370c55c839b0662563a914c37115dd4886b86836ca08f1d3c5778b53066e14043b8960f208e24c28dbc35d0d81411e43c87b906e20afc1ce8fa78e4a248a7d2c39d06913de63c382cb223a0ec48ca88709c9302943018e488427144428982130d8135c602e805709f64cca5fbd04725b523c6227849e9153050c415486b8c5221ac08a85750f1e201c36f87bd0e9e48844788aed16ce2adc19b837d236a578c5b18b650eca5a2c3c188a92cce0ed49778d71064e48a4165838d1f4922a65b38ab72bc62d9437e878f100e2bb48da8b630eca18d415387bd15a60accb948b0505960ec488e9727115123c691085750f1e16fc4788af5066e2fdc9348fa7100d2fde57a8abf06fa0cdc3c7880715b60acc14f9553161a3de49f387d317ed23c691085750f1e201c36f91b711e25cd486b85750f1e599c951933f15fe0e3430781770b0e3c52951c3370b7e15d43c78fa7a03e1f6c7d348f18aea5cd419b85bf0aea23c27bcc7db1ef146de86b85750f7a1d3c5738aab2bc62bcc83d92a3042a46da951caab054e0acc56381770bce0e848358ef2a4431e3c40387bd0e9e02449108aed16ce0cdc9518ad30e0a4f8c10592e308aa0ed48a992ef837a073c91a8b64a5475ca46258b04a4431e3c40392210aea312c934d735161948863c78807012215d43de90d724424f8c4bc8975121a5cd457f490d8f7a1c1497183891219488686b85bf0f1e201c048857524420cdcb9a88f195920a8ca1b83a111e20f1a910cae70e06113c86691b7ae6a2b8a08acb6116e621ac314878f100e04548db8aef15720cdc153839d282946de04887bd15de0cdcacd82bf15aa1c149f1820b25c62cc422a91b711b65aa28dbc3b50e0a140c3db874f25de2dc445bc1cf22a50456435878f100e1d3c45b856d0229405e15382a3173504563de878f131226345778b0716a61e1416583b11f662ae48da8b6f0eca47cc1b6945902293ece1c495a2916f1e3c45b88069f4f3ecc6e2922d20ba3d025fbc7bd05960ec4acb90270d7205dcb938f14921b433c91048b78f7a1d3c3c78aef160e0cdc6258ab9054e46d4af18b6f16e218d43b286fd0f060b2c1d8911d116e5c9c56a82b311530e847c5486b8c5222a44358b6710d61e3c4038bf7121938b647584e50dda58ba5fbc5750e9e1e1c1618bf7156e578c5b28e2d15a6599c1da81cf02f2451c985832707fa5cdc5a84e2dabc62d9437e8373054e1e1c1cd92bd1833222c1e24bf785861e1c3b387bd01220e2c6599413183216f427f920716c5243643585750f1e201c36f874f0f1e201c3b387bd160a0e1c162922117ee08d455b82b30546578c5b286370dfa44740bb97271df121ae2ba9735121a1e3c40386df0b7e15d43c7880710d62c32486c5752e6a435c2df85030aea1e3c40387670dbe1ef43a78787058624344358aff155a3e9caf18ac902ee2c2cb3383b50bce18dc0bc9727099a38b4906486b85861e1c3b38387076221ac1988c9c9f4f1e1c57f8aad0e06578c585943707424af4475486b8ece0e1c435490d8ece1ef4048838b17ee30649038b0892030e1cade48a98c5222a45b08b73121a0cc43c788070ece1e1c1618fa7076a3274846832706de0e2c64d81bd039e2ae41838b710d96080c0ca86e90cee))))) (q (q (q (ReplayFast.packedGroup 6 0x5cde2e988c8ae4f19ecb8c572187ca5c8227ac05f09e95c862709556a85f19ec938942f2e315186374867728c15c6637684e50e195c4e374870cae1b0f843389212a8c351848c1535d8c5a4d749385677840e0d2289ac6c9226957ae37684e52ced49261ba92490f951e263c495eaae170dc457456eb86e22be2b64c3d307e95ae62728710ad63139c3648710ad531efc31b870120e950fe270943e88eb1c34b758474ad1b1acc25152718e9a49c264ac4e509ce3252b3ec5cb164530362738c0cab1f1eecac7564d88b61362947c5710c4141b646c902320d903fe94780feac2717948ee560f86860e32af5c4110acd180637b86010fd956f6b2f8414848f08dc12386c0a08f1d3c82355b58bba16ca5fec5d72ba11da63b48bfcab17562c927558f8e0e4b8a967c637259d554e0d8928d092e095aa1ac2c52d6150ce1a4916f0f9d502e353940aa82b1b1c3e3540ba786128c21b84faa7bb0b1418480e328154ad631692b524dd0f7e20683dea70700d401784a2a59f142c967537788a6174c813934d8e6216ca999c01d0299494e222870d24a612c2998c50b0b76425422985dca5cb4dfcabb84a0a547182cb6444778cf611dca0351c18cee196a2fbc76d227513e62fb84f9238148d63b3838725a9481eab28154a32b3cdc195515b8d8a0a8497991b323bd423e3c5970aa08f1404b3e50278dbe56f26e9c2bf0406066c1a78dd305d5405e1d5941a9fa70ea437c820726ed3ede28593309f3f55940a64f9d837a48d27c9d00f0d6654fa37dc6fb088a43fa7bcc1430b8e401443f917311be25343e786952be9392635a825c9c0f56ccada85b29b933ffc82594349b53407c9f1839699ab072c8a94c0f86f6080c36a915a9193114ca9f456d8ee215b428088c911c614e492990d0928b0dec9a6452ba0964b8208ac78f022a2012232c945181d0456232811518964bea08acb07022a14ac8234115822a2c1a667c5d12405329e3059666822b045480d4c93859a4e0a63cc7db1f45045608a860b2cce14ac5778b732e522b52295c78f100a0b0c23281150f7e14ac3c3965d19264bec3b38cb3071631e42de84ff16de2d4c5b9856d240d324e23281150a164bec63cc091194d30ee064922e982f1afc22e845f19ee008a232cab90f1e119440249459876138c60b44658f0e11944a28397071a31e408a874f13122d4c5778b730ada46d4af18b6f16e250cc37e8f7898f304542328945072e31e41c64c7d813e573c03d85b898f31e3428582cb0fb61f54998915106ae052c0a491951312437a63bc7850e8d2f263df87850c1654fc84a86b708be5a624a2c94508ca0e1c97d4bad8fce21624a2c46507261f6c4a24ba7974e2c724a2c945074a2f245838bad027a2ae4941917312b62d4c3029316975b2c1c55c83a508ca0dbc2958203163a1b5c5d683a508ca0e4c3ec81150f7e26244c68b312b1e11643838212979325141d2876d08ca0e4c08a850b17921adc8a885b3027a177c66a494588ca0e4c08a8945073231dc9ee96a70fb60e7463c8c7a928b25145bc846507261f6c55c846507261d9c08a8bb32cbe04f45838b530ada4a0c43e846506de04543a78b732546578c9778b7097672f2435b953e928b11941c98115128a0e6416187bf18ee4f743c387052cce46543ed87d922a2329c2d58989042525165bc8ab908ca0e4c3ed811508ca0e4c91581150f1e31f42c3846506de14ac5a9856d128a583c49d8b9b90260f0a4a2c7bf06622ecc1da87f92e0e1f643fc87f7128a0acc5cd8f9c97671efc3c39151173e144c3b382c322c642345d991950b561fd484787d900b2084a63ecbc90d6e1ca248cd16f123131de1ce83a518fd2ff6b2c961297b70bc43a34bd9886e134a5cdc945056636d42798b9b1f2e11b42348e071f2601e404e806307e52ece4a2933297372f8c649829f0c0639248a78f9e928b0a9c63e47298a16182c2dd446588ca2f643948ab90f1e04541be8aef131226343b38805124b0b2c89492d707621e1ca3390268e532ae42328bb316f20e9423282cb17b22ecc3948b790eda407cb4686d7124a1d9c56a8b530c0a07fc4a287e91ffe2162394c46517662de41d2811508ca2f645cd850b0f1a50cc5d9901f124a1ca25cdc2cb179218ec35c971306d51ca608a852b17fa2e6c69b872918792ece80f83b117b62eca5ecd61108ca1e3c5ec8800981317748164bd9a03e0ec45ec8bdb87422b525ecc1771e1d1196a1e846497931efc285878d173d2efe019803106112eb637b844526f12e9e1f28b6e973f1d9c9cc446588ca0e745834465a5f611945bc4b9b8f7e142c3c68cbb0ece0b0c97287471a6e18e41f283f91b91119623295eb160d11962958bad163a1e3c5d98465174e2f6c14f8b9b0b0e31a42b682b31f012e6e5d38bdb053e04543df850b056631ec6d586ef194e59346048c77066e1d9418a8f7488cb04543c784651736161c5df856d05663edc5e44b9b9736142c1598bc92e52405c5cf8dab194d11963dc8bb30a561e3c36b820317b2161c7e9829f05663e042b687f70ff23454377972d1b5244d43888465199d3f4e3c7858717e615b41598bfb1f6f405c7c04bd9822a142c1598bd9053e36ac653955315dd2f661598bfb202e36ac6538bd9066e5052653c76728252eceb2782b31ef92eb608a852b0f1e1c14b3383b5201e) (ReplayFast.packedGroup 6 0x4545ba4d09a1464daa681cc291a122eec68696011a0548869108366afd726e454b8a91149e1d3caf14a4d822a2932bf4c29f054e276a75cc76d0bca16fc3a7979524ae3ae23cbd7950f2d4e469c88f20a0770dd43e64903992640ea241c92d1206120a92ec50b24b90ade28582b6afcf1e1428597d6af7f1164bdf57e58e06113c26e57e3a2ae2c2abe0d0fd101e477438d97c0afc301540288588a1bb111486e575f8dee5d7abefcf3309563ceabeec433087a134abedcf4b0cb23cd21ecc701039e0f6497157d9854645bcb9257d58ebe5102be7d7cf2fa95f5e02080450acd446652a8755223128e651c8a370045446650d911915355f565c885f316e55f4e3d48fb6afa304a490a4fb18f1a0b343a34c7998f23ec2be7cb0d07625f3ca8197d10be22cdabe8d7cf2f8e540cb53921f19ba2fec052817707423892be7d7cf0be2180c68a57cfafa25f3c2f68cd0afa3177ca2b8cdcaf9f177ca2b57cda69e419a25ac431211213dc25a86c0aa370114a8d53838d7e1abc9c157cb819a03549ea57c98dc21f82b90c5cb2e415f1e39486b3201d5f163b1838b06094c2e6e2905c9cff0b2c0e78a872616451c193812d260d21de7df8e7f0a463f2a139d49510ee56a2136c2730d3a09b2be1c6f9129d4cae3708389041e4cac3f057c18b92480abdfc70309b95ef638b90c6af7710c420b47ed8eea18143f646618eee1982b84c7630f7e1adc22f9708ae1f1efcb8785baae231d8c3df850b0c161e14b888728af7314043ba8698af6f1dcc3f657b582524652bd9c1cd26a51da628885130d5a1da2ae6c6cb2b9911ee06793d288e711ec34a8472af635254ba296168d1b18dc31a868c99fb333c67e8c86a6eb1f0c400494f929e5ec438e9374af63431c38b894e9f4b080c1b98fa4af5f1b1c3e4559f8d9e1d4c2e487ce8cdf237c4ac88e122e64d621ecc66f0cd60f64acf540183ea06d28a2c2d104320db204cc079013123b637c914511da221438b94008cc31bcc33052a58fb24a9438757ad80ee008a8afc38522bd5a3e3df968eaf571d8c0198031060d3e0e3b18f828ed3117c2298768aeff3cdc337977f0cd5457e3b182c5177e457a9d1c3872d5d4e1e2298514a2df4e8c1e24fbda2de59da73ece7d0a4a3ef28bdc181270e4d1282cc14325c21c9c2cb483d874e17c40a1844920b220f487e88790b3a1c9c8bd515fa2be58f2476d25511da4512bd4cf212f4f1fe47a3517f8ee245fabd2c4350829196e37a865aaf471a9c26957a1a302467c49b85750b96460c390920aaf3f1b34913579baf3646028afd15f2c755e7635f849aab5718944a1926e91274e9458547958d9a1db4375867b0f2a49bc8e48893077656aa3cac6eb0eda25244a3894111ee238c7ff870f0f2a0ef4a37579b99fa333abccd3a5168d5e5e11980bf045d495e8959256964f172c59357958aea0452206c40d09a55e4e3f1975697db1bac37c8becaf231db42fb934724e15e3e2f99359873e4d62bc6c5f307594c9e36693e8a64b15ac99342258d460892981c4110f12498c9928117222540262e3900911be4c0a9acc7eb0fd21a749ac578b8762540ab41d68312811a062808680af13140c1f285c50a591a062b5852688f3111c2e285030d9e0f943da862d2ef2242490d88dd11b6467c4558907117a460423c84710de214b40f0842b0182049434050db8d8a17441f290db199d468e36285bf07ca111c48484e723455e1e4898fff2ba55e1637587eaa44f140c2e39226a07b13949f489432079435686a9202a1b7436cb4d57838ce65c4a808d12b20964042bc0c4590b755dfe21a81f50d215df636393e8acff114c2dd527586ea49d2b14c49f0bb9457e1b1915f2c52069487c49458e661cacb3f4919923225123b3c5e722e11d8e3b18767100d5deeb9694f8a4fb17cc93e56278a9a161a449c6c50cf6224a9b0c76d26c217da449c70f2c4e245c28f88e324e1089611284788d03224c340527d874a49f2bbcc909284e321abbbd71f22562394bbac5bf286d5dce38184d2aee31bacae9576f8866105a960c5ed2581410e2f89042aedb0a8c89a576b8bda49dabb4c4590c1a16ca95fc77f0f6149064079204a1c3034415d50d5a1aa5c922c5c58b21c24afc3f588df0e2e1a4c9205767854e44d28d2c4e10bd24692bb2c5eb2ec71dd489d488f8746223abb0c7810f611f1e27286c70c42250c3e351eb8bea47aabafc76d0fc95d762e1926ea02b179480a575b88a61ca2bacc77b0ff55d5e1d28b12aeab0924ab95753818e0ae2ba8c439006a00fc063918681ff049406e80feae9f033415d5423a3020f94a11574d89be189a421c7b7241e14144215281842a4a02ba5c5050bea465aba4d4c928c55d1eadb8cfd24dd5d1647b887c81b7036c9eb5743888e241aba0d0c128ca19aa836c3ab20d935c63db8d70973f1eec5cf52ef994e4bba83ac7bf20e95a2e36d968aa8b30864a2c566186ea5982b44c7bf2d114fe61d193f88227014408946018eea1802967c7bf259d321e3ac8c86999f1d5466752e38f764b8a8c0c75923014bce36892f2a9d70634a7553df80764f7a878c7c121e1401e0229006a7b7076c9ed57218d9e5c82334c7830cd15cfe2e58b18ae7b2d742e88b18ae7719c4b8c5247a48e11e229fc03d007214fa823c8bd11c6411a8f3d53f205a479ab9cc6d92cb1)) (q (ReplayFast.packedGroup 6 0x13bea4d8d890c3e13bc231846d29fa352a2c0c0fb1b0a00fc01a863b0c7216040608d4b00ea008c0708bcf01f600fc31c863b006a36142c080c11a9601d401180e11ad6526c6c480011aea601c6bb8181018e364c21581f7210610bc6c1853527b51606000980701f635dc01d8d931b0a10ac6ba81e10056160440c88551aee364c0f0863528d252d49a84581a9363624090906281f7364c6c2842b1ab603ec6a580c1105a160409181251af65d446c44581800235d4c038d77030200ec6c981e1005618d431c8817104a348c6b985812a09348ec038d77018e01f49ef482d81f6000435c86a91822351c12d8abe8b03118c1fc40fb9ab603ec0928d2281f700fc31c863b006a01d401180d91ab636146c980011aea18d42c080c31af2601c6bb81811a0a098cbfc80fb105a21140e19814aff3356c6ba82e5290e23d46be4d01b00e1cd43a1832e8b0353f46c980011aea07840158d8508565fe440e88d3103622d42318497293636346ad842b0c6a18dc6c4861f0a4213bc6808580aff318d401e98149a47526c6c442f59af6364c39a872f0ad21e443d882f48003364c0008d7b03ce531c6c2842b0e6a18d431d86390e5e526c6c487b1024e1e4417a93431ade352c10f83f928d203042318d83007a348a17acc11171900066c994c71b0a18d431d81f3297251ec0da82d505ea356ca4d8d89024a5ff4000849729f90006014821f08561ae43548d4b04ba030400097f9300a35dabfecd891ab6364c6c685211105524e17f94b6a133524c5ba4de19b023784c098637094e42646c184ab303537866f097fcb02b51a46c157fd9b02531c31a86391b02543c05186b10d6e18d431b981509ae607c6ec4de18146360435886b70c6a18dc1fe98192ffa531c26b8de1303f2cd45998673166d036e08e80dab03b18d431b91aab037531c6c2581987fa028c35886b709be135cc098d8129360ff431a86393036543cc0c581b9b120ff439a87411ad6158c29a8b2cb03318dc59a863516661cd43978d93296a19d459c83170f61449e89394aeb02f140429658158c6a51a2c09c6351b0218e489383f69a7b1eac3434d2b8e6a1d0468fc041008a158a683cd1f1a7a341c2df8d2aa59300fc964581184b60e5ac07c4910bb9603607090dea99718d431b94cab017417c24f580985aa414aa64c4912b0947eea64905e826304c48fd55fb807e57eabddc6370c725eea2bdc57b2f2a15fabd6c63b0c7200bcbd6580783d6601613d9100b00708b4555580184fe48babffc0910bb95fee3ed8392aff300ec0ed8816afeb1d0c3978dd5060a21326c0c1771b015fce12482b29b8f371c6d082df1b952f4637586f117a15ba66b581591aad57ee018863b0c7201f40718022a55b050c2f385c3255936de6db95faa3d71d4c8f554b59b0635dc32c8d92a6372d3c5cb85cd16f146fe0fb95f0a2f352d46ad513f85ee308a6cec6411b39375e4488d92839307246da4dd1888236be0fc868c9adf18d431d8dce9aa335e41148d7c9a8f352c6bc822b1ae934fe0da82f504b934de0f781d099ff11043464cc383be078c6ca4c3da37e47225e7c7350e8618dc31d832912364dea448cd6f1ae919763bb865c9077375c6e8846b1aa10cf61d7838c82e305c4402833b100602445c886350c6e0cf469b8d3f187a58045e6433d867a05c440287ad0f5e22444018091172205dc6c98d891aea5ba41538d79019a03546a58d85045a187c6be87db1b190cf60b888050f5a0cf4401809117220aec82e883b054e5ba46c9483baff236ea0e4cd5f0a4636ba0b8c72f2fea18d431d8803012250043a181710fb60c0c6db97f328fe2e440e4883b02fa35e241dcc03054e407c5d5837117410726bfa8db728fe05ec6be41718c6e18d4bfa86870f5636dcbf9947f23222e4435b86a9100602448bc8d8d02e24dec0f78b790d1644fc661843f09360a9cbfd85cb175d05c6bfa97f30c6e18d434388030d5245e404887ab1b6e51fc338919117221adc08581710d1644fc21f849b179e330c41d8c03039235fa5e7c6350c6e2f3469b8d3f19fe32ec15386e92c4920ee66183bd1af5072635486b70936363404886b10d720c8414a8b792636330c6a582a71b0211bc5d74171afea5fcc31b86350d0e200c8bc8091179e244c41d87ab0e6a1d0c0f7832707325ffc0e480a316f2351c84e85df02e15ffebfa97f31006024431b86350d0e1eaca3f8c0319862de28bccdb728fe05f26dbc6350c6e018c030868a9a8f5fccbfa947f0e6a1d0c31a8637087e1a2c03081ef03920c9c19580a302f60e640858d8d02e218646c44cc39b6a36dc30f8d7923f636ca5e7c6350ce22e4431c8bcf2a1e330a5e7c6350c6e2f3c8bc8d4699871adc35486370d8a5ffc661849b09be1c3438a86e9054e2f4abffc6c52ffe34fc5e984e7054e1c52bffc6c50dd24ae438684e71799330e66192b9175d5ff631a86392a1d5fce31b86352fea07e48d580632fe60aeabfdc2a717755fd65c897f52ff318d431b8b830ce62e2abfbc7db0b655ba631a86372dd15fd60bb8d92afe7024440157f18e6a1d0c13f827b064d375631a863b0486373e0f881b499cf339c6f34c119b2630446bc4d9f9b3e19046ea4d599ab2373c1348dba83931ac435c81c905295fbea7b97ed887a13ea8adc1ff22b54b563b18bbf25a9462e21e918aa147) (q (ReplayFast.packedGroup 6 0x2efe2ff85f914cd2a3e3b2973894ff0eac15f83792b15290e3b182c3177d28b610586e119ed0ade2ef9667007e011451682b71486413422c8a7f0bce2a3a15bc5df2cce28b415b4a6f808601043a28737065d29ae021803f0d7e1acc14d4a2d94d629bc3028607145929be02280410bbe1e342b3850b146317fc3038a3094d7011401f85df209a11642ff85f314dd0ade02280410bbe17f43018a7f056e29aa201c3cd009a22549ca8402914303244504aa1885e5b22549c27b0571228621884bf09ed20ce8ed8833254d211e030806519d2417a3d4c3a5073a2f7a3c9c0bd2a3d1cb6997876305f517ee3dd87c107210b768518b42838b2c1c16e8b13038a2c3c3c98b030bf62bfc3b18ae30e5a2c443e98b01205a2c1428183371d711cb616e9375038b1e4c58185fb15fe071458587a90bbe211a0e2c7490ec62b8c16e8b130bf62bfc580876116121d7c5888b0d038a1bac5839327129224148cf85cd0d9a1cbc3968773222219cc87292f3275a2ab413296be908f1d7c5888b0705ba2c4c3b08b0916024c9c4a08fff0f262c0c2fd8aff108e2c2c89283ad15911e4e58387930ad62c023c9c2dd16261dd458385eb0bf62bfc3a48b0d2eca25544a988e3101e2a4c58797910f262c2433b8b0b0dfe2282549cb070ebe1d845888b01264e2c22450cb0705ba2c4c3ba85eb0e561d945888b010ada251c4aa925927d117ee58382dd162617bc3a485fb11422c3c3af8b111602072458648a18bf62c1c16e8b130bde1d8c571876d2ebe2554471900a908f0b745898b070ebe1d845888b011612455c85c93268bf72c1c16e8b130bde164c587875f0ec22c445808b09264e25047ff97932245164ebca8b0085bb2c3458387490e5e164c587875f0ec22c445808b090d8e4c9c4a488f70bf62bfc27286ed05ba436cb929515160a2bf45648dc3155917ee2c98b0f16022c1c3b08b090ebe2c449938947117a17343b18ae306fe0e4439887030f4e1e8c3d285fb0bb2183422c85bb1872211cba38fa911230b8c7404847960e2c043af8b110b9a1d8458487630e921cac3398b0b0f5219ac581830b0ad61a043208f608bf73f2c7e7856b0ce65aea2c9c78f0b262bfc58085fb2f2a1d8c5718337160e1d24397872d0d8a19ec8da97a10f362ab457e893727c623dcb0b8ac88b272c043b18ae3066e1e3c58387492f2a164c2fdcb090eca201a2c9c6c50cf6592cb9342dd960e178c3a4875f0ec22c44bcf8b08839317343e341c58f6a2bf4b6283e519fa5e6c90186710ce6251c58588bd25ee2c0c3ba8501302e0b7495a40fd8bf65e7a06cc6cf282d011e2ee967f0bb1000e00181771ad5000e0bb80030e821d0c31a863b008e071400181c9008e35cc06c8741002e1adca6785b90f8603f46bc80bb1aae360400b94cf1b1a52cc6c187350e82363c2b385370b2503f63a086b7002e533c2dc8d8d00020f8431a863b268634fc6eb8c1e81b3000c4238d72808f000c00083e10c6a18dc31d88911b0a011cbd68111008601146ab80bb1af24d0c69f8dd7296a2a4a023c8911b0a000c31a863b01c6011c6ab80bb1af24d0c45040478002000c4488d852ade36340718d5b0a4a036405b938d08c6011c6c080fd1b052286000956f1b1a356c29283e10c6a34fc6eb8b44912302dc45041c9816e07244488d85114302f40618d571af260046804891800602dc0e4953901220004ab78d8d1122038c6ad85251699224631b97ad0222015402180451542355ca5a80bb303a35e20e4c0031ae60724423c1112dd107260e48003016e00041f087410e86005c079905f299e02446c688911142211c69e8dd6914300046c484bb0a3e5eec67685351b05224600b94cf1b1a02dc82f80910002535ca8e8d890a3e2d32423c6351701072600187410e8618d431d81c59b0a02f40618d571af201d408894d5268603cc10f81c51aea601c6bb8181009202dc16a8847268907166118bce822300bc31d86392591000e6ec80bf112236cc25d97bb000636c46b680bf1b6a14d46bc80b7188202fc00083e103922cfa001cbcf1bb202e405b8003300e41746ab4003979e36cc69f889109765eec023804b009202dc0008de120ba36246bb94b51b060f3429a84070222228400181c49bc32f3c05b905d1ad512ee39a87410976158a6d9cdd9017e030405b8d851b6641745e748919bb222440608d85017e50946d94891816e475c4484d1b89864eda448c43d1bb202fc05c80b71aae35e444884c309f522466c08d3f300e52d46c98d83007e35ac21e80b700020f8439a87410c6a18dc6c785670a6e346c52f8891230e07c4bfa8135231512ee21884ba9bb305dc6a54847a7b2211a6c0c4bf053318dc31c82989a7f10fcc0e4d2383a607940f381e11a46369a69ec6350c6e34f2691c6b90c6a1aa431d8d951a7e52e2656c6350c6e1a2a60fcb45231a2e02425cb3f168e1004595482d8082603240ccc6320da33ca2c0c115183d13be39a87430c6e18ec0e8828906510c5e6f28cad1bb10bd63a18735065103ee3ed8806800336048938de11b0218d431c8d572a1e531c6c980011aea0784015803f006a361421580fb293636242c08d7918220bd406184ef109655f46b580e121be01d46a383171aee60249a244ef818657ec6b98827116a20642778d8c903318d431c94c507f2352c23180712235) (ReplayFast.packedGroup 6 0x265c362867323021c3438784df053a127479f89ae93e708540ba86f10ee619444bd805900ae00bc01a805b00ba0adc1d7915712ae467c48288f705222a94362867321ca1c3c3869181037a0a7426f8a1f258e0a4a148c17500b6016402b805d056e455c4ab8905075e2a1c10a83430ee624a43288cf71dca0aec14890e492533f2c1be8651033624a44cb493f842a0ebc9f04929843e25ec0ba87e300ae00c4019803500b60a9c15d8f511e9e399429290251ea919464bd8ee102ea00cc01a892913e22a3c3b0865114f627f44f9867113561d54375935e925324a44c7897b0eba3b840ba805900ae00cc01a805b00ba2a3c3b086510ca61a0c53d86c3137627045e8877306fe24fa494cee102ea00cc01a8929142e244c7ff898f151e1d843288683153e1dcc5054a1792520df410f817500b2015c02d805d1d122a6481e87bb1fda285c7a28a731502179452e8a091fb6416446f895922ae2a4483d93291465416602c805d00b6015c7a28a7312f62a042df81750bca140c01780352e3e4b6c2ca8a33027a110c8b087db094529760ba85e512f6140c3ae839f057e19bcbdc86992e3e29743b98a33224a2a427f6c9291d121b5c7f6503d8d861b7c50b8fed82ea2a5437582a70e22139c5404e899dc205d40198035151e1d843288aa50ce23f92494cee1006600d48148949120a23dc74487610ca61b6c4944e89a05225047ff894911ee05d402c805700b6017454a8fe50ce23a22494c7c3043e25ec7708175006600d437289290ec219442e886711fca286a494c6af0d4e1f0c10f8ee102ea015c019803500b60aec37287610ca21a0c3388fe522322a6c1cc91b912513f9637590e6927f0adc49f4a7b806600d453d4fe38eb211e2737c6710ce639ba530c02f00661c3438784e7053a299450f4a0b80b6016402b805d056e05d43f286eb1549036e02d805900ae017415b81751292250447b8fff22ae036c50586eb2ec65e144da8399041645b2505c00d2b42016c02c805700ba0adc0ba8a610eea1fa41cc839f1d36282a06dc17514be5d8c54d40398072036a7edcee1001600d435782152de228225dfc7532409296e3f18bbf0c0a296a7a2c6df005e00d47a24fcb80b2015c02d805d294d3d86547898e9e8b114c2e984a293cf290c4f34f3f84161b8412d4ee5941633dc4de4a2d8fb628b2770d68702e93b6e81487c906f6279275cc9f10cf627ca74dca87059644940e7878b20313a2e390913a9d130adc8ab93a5152139be9d28a9e947f28fc2514de58c5a464a6f0c815241d376636387cc9b6b45a435190589b6705840ac8ea69b6338c40ae8e169b030e74b308f0e9adb3b841728f0099d30dd4b754aa79d822a763fc8ecc83933b0498f8e9a82eb07240ba89a294333b9479f86411e512626a3c859693072054b8f417582ea25ea4bfc6c7143105d64bf8175131216fc02c805702fa179c3fe899f0bb245c42b48031006a2a724bfc98302eb1dec02c805d02ea16243fe8aa682eb1dec3fe898900b2015c0ba8aa7133e25fc3aa85cd0ad617b493a92771e863d043fc896b06de168ca144aa78012001c305933125b2053254ecf2d2d26397a53dc76125152996371825a94c747647a44a3f889e13ea0e4c1c9134528d619b8e6e839333a40e48009000e053229dc78526cd07264bd81c90a7528662f4903c8a772e3402c8057006200d402d805d2cce14ec5538a8f0d222a5c2c78a89274a2a743398a1909f628ec2728fe31fda148c7444a199512016402b860f02f6298c2b58f44868f0e4c52141c999d225ec3a7805900ae00bc01a805b00ba07245059667076a0adc3c3858f149a5e541a38a8f154a286450d8a3f0db605e4b2c90730e66127c8a3821c94330024003800b001a4a1c8f68a770c1a28e21a3c7b90e9e00c401a805b00ba1a4454a93a50c5a2a6c3b7867523063a2c7f28edb1fb624c428e8347124507264bd811519d225ec02c8057005e003401a805b00ba072446d89472efa28643478691151e599c15b817925de41cc53d8503121216fc2ca8a1f08865bd250ccce912f607244a3977d122e23a402c805d0b1e15d40188035143219ec7458fe50a4a016402b805b00ba0adc3114a198f7a015c0178033006a01749d28a190d861b24365864f142e26e454c8091145a4f8c3ed84fb093928662ba802f006628645478a912fd619dc374820b0dc25c0c3874a1980b6017454f8a990ede518451f84e7143d072602c805d0b1e25ec47181c9128b1dbc33b9182839315d43a781c9128a19c433d93a515222a3c54f4945876a599c02d805d22fe1e6c19889450d1e2c2c1ce8fda928b016c02e93a502f2073c3488325151e155c53241c980b6016402b805d056e0ed4b3385750e9e1b1c2e693e90392252c408862109ce28648bf879b066228d49d28179039e251434883252cb2155c36d8a12946b28d43078a5e9433016c02e86710cf64e945488a3f14313406198833713d60b0cbd54ce999d2268a67ec6710ca2293a67bc389145933a63c382cb150e0ecc02c805b19d20ca41a08901100d33a602c8009000e4c1cb53814e988318b487f885923bd299e3ac920a947f00cc01a86db2cb2193c3b0868e945728ac303860314cd28ae51f860514552f7e3c6876305865a3a15bc2b717be01aa60fc3e520392f7e5ef85f313112f7e2ef96671345)))) (q (q (ReplayFast.packedGroup 6 0x3c223a4d721214e5c7a34cc7632825194e33d8675153519463688c408c871124857971e804b190c4cb82a301b6015c02d82b9004a081c1d186f90ca259a41b794ac8ca3190c0128207132e0a8c1d186510df246b432989ab06e252b2345c6c50c82585a012c651235a036c02b805b05720094019868b21da25aa345c95f0ca7015c02d805900ba194c1be94a68ca700945478967131e265c32182a3074656a442f8c188ca3265c321899b27f23d84012464f8d8a0e8c37c914d21a6442a28ec2a30c850e0e2368f9086f70afc7e94025804a267a102c05b00b20d040188035141a279451a8a0281fb0b7c448402581b6265c37586510e920dec345851d139603f44e180db135240a44a488f710be467c1c1895d00ae016c15a86c7006200bc0128033054e4d7ca8a89290ce20814100864f13aa066c80e8e011cca0f8ca8380f7104503f634580db13521d8c8d680fd13be275433d935e8a3b0dec16589970ca21d2428e8a432f560dbc19897af129a0e8c15191bc8c9f00cc01a96b48a3b194c32889970dd6147415087490c9e0eb4bc685ff14d9194e28e89970d32561c36386eb054219443a486530b7a50544a488f70e22137c327805900ae00bc01a805b00ba114c24f86db2f1a2a0a34cc9970dd6147415086510e92193cbc689ee8ca700bc01a96e50939193e363802f006a255c4a988f7101e1c44a0a84df0b7a127228ec9970ca20dec34589ab0a3a503c4a9451d8ca20dec345978d136d0dee4cb86c706f6193c28e896a8c9f0dec34c8fca8a3b0de428e437b86f619443a489970dd6036c01a89c51352193c4ea8a7b251a277c4e1876d14fd193e06d89cb0ca21d244cb864f138646b43ca89de8c9f036c4e289972a6e250482582bf06f219441bd89a90dc6015c017803300b60e941a481fd0ca50dee4cb86c70dd6036c32789c506f6080c8e1894e9253036c01980350e1e477c33896b513a9193e3288749132e1b1c3758033006a303c150869913ca3b6cac38949141223dc36d95bf0c9d1d263a487550ea603f4527468b81b6015c017803300b61b8c10786538572096a328c68b074625ec32986512145194e3288a150ca6254c4078ccf12f5194e34589970fc65e14864910b0e2e1dd43298a4514be174452d85df0d8e036c02b8007015a28ac37f855b09be4352329c6530bbe17fc303892914a2292451286372fa524a64948a75145e4bdc33886832f3629c2494c9930ca618dcbe989748d17194c4cb86c701b6271c4e58755199e17444a08fff074a4444a3797852192275c4ef85df0eea18dc4e685ff0c0e273cbe989c88ca7036c34589c71396271466789411ffe194c4e191c3057e0de44cb80db1396333c4a0904b1ffe17443aa86c728364444a3797b91352275c4ef89cd14f6275486d979b2e3a2722345c9970d8e1a2c1ba851c8d171a2c89e83a3132e280c66789411ffe252447b87550d8e44448648b0b0eea281c15194f9226a19c497b8a008d33265c36386eb01b646b4521836f0a3a280c506875523861db4927451d87521472345c9970d8e27fc1d4851d2aaa0dbc4f3465381b6265c8d691c328de277a328c9970dd619443638033006a255c4a988f7101e5df450884e7240a2efc386874919f919464cb86c70dd6036cbb2978d138e272c4e685d109ce333c4a4894b11ee2044386867101b617cc948915713924bdc4eb464381b6258a28ec2072f85146629187c6856f2a5450d876101f90a468258fff2f1d05d64e08a8f1371036e77091ad01b503f601980350db6194a06dc92901fa26ac4bd86510eb205d402c8057000e016c02e82b7057626f406d89ad073e0dc415f97852f72254c4da8879069207f414889bb0e02073c89280af05290a4602d805900ae017415b892901fa26f40ba80db135a0e7cbc28957233e26ac15f83710ca21b144bd87590c7a00c432a87730ce61a2cb0786990c86147474040db81fa016c02b82bb1252036c4e0893f052226ea07ec0db0a32194407e8a2d154926c68c487ea81fb05d402d805900ae017415b80fd12263ffc4f940fd8d8a05d4375820b145a39bc5308a8a81b714642de89290ca249bc4d889411ffe1b344bd817500b2015c02d805d056e036c8ab89fd15364e94892867101fa5e6cb548a1a93fb05d402d805900ae017415b89f3874a5e124d8c651125214642de926f12823ffc0ba805900ae016c02e82bb137a0adc8ab978513760e7c49f89ac81fb25ec3ac817514ee03f451b45198a321f0c0ba89af8fc6200a350c6eb0e1d146602c805700b60174a5385190ca225ec0ba805900ae016c02e86a1154a1bac15b93a50ce226bc4ab942a935f1b140178035233e23dc8c0870d2bfe287a350c651005e00cc3508671135e082c370825b053a05d402c805700b6017415b89b113e61bac4cb49f38fd6255c47b89970d8a1c3a4d8c3a502e926be35086710a3224a44bd86510eb2015c02d82bb137a1b144db897b02ea016402b805b00ba0adc49f89ad073e0dc415f97852f72255c4da88f7224a5c644d846a1a74a1466328863d00b60174345899300b2015c02d805d294e27cc28c837112d514664f981750ee625ec3288759006226bc5528a0f0d8a19cc1cf82bf0d321a8444c86430a3a146474649af82ea1bc4494865112f6016402b802f006600d402d805d056e455c4ab919f11ee) (q (ReplayFast.packedGroup 6 0x43f43b990150a064b6c1a8813d009e003c82f89a1265625ba4dfc98d090640b44df89c10b8616fc52c49c19496173453e49bf8906113c01f80450956128481689a7009e003c00a8055267a1f841b7905f071226fc2df8984937f292c8368a0489571a9c35684d68907269c255848312e126b60b28ea0890726b42298483009e003c00a805507ee54c2255c98d12f2120c00a805508c60fd427084ab08c601440279485137e11bc0bd8f28937f0144027817b1bf112ae01f84aa937b37f479d846b1e59120e4bc8483131a26f42e6897c937b263401f84ab09ca2662255ce4700a2013c022817b2fbd120e4c689bd090628f42f78635135a28f4028804f02f612ac5ef8616890718d44c689ad009e01140218011001e1b644dd8cb320be0534b8a95470d662f7c9a980550c2e16d493092130ce225e44b88995090626024dec9bd28e226824dcc045008226e24dec9bd12f2200c1b7898d0bde26b4028804f008a01044e0896f052226fc47289fb02f627dc27284ab0c4e185c2b489b893831b643b2804f001e004c00a80550712417caec971507e526e628589b8937f17bc37b83ab05220afc891891312a621e4493834b069204f40fe86972a8e1acc229896512e247842709117133126f64c689bd13d226fcbca8a28937f1db44df85f30022003c00980151ffe17dc51c49bf925e402a4dec98d0bde26b4028804f137a185c0bd84aa937b1e3c028804500820154285858f2a8926ee1c3947093731dfc2b149b7809e003c82f49b5808a01042859566935b18544d38051009e05ec51889790957011401f8f3d1c6212ac79a49ab8c3e3cf24d4c909284e46024d1d3e509ad267ebbe90b92ec9266e9a79752932f0c743a34833830220ca268c4d109961b02183c763060d264e09690550631263e8a784d12ab125ee003909b226125d61bf838115550f2e1e583f292d7561404d824d00f1259e19292ed0651258e00386891ab9257e2f992dd2f09253e3d087a7273524a601480271bd91cb609a872c92370cec3b182cb27ea4e9cb1d81292df921ee36287710ae250ba421c7710ae249c241ec6ed11ee22cc27192529047111437684b084d301f4819426784d2099c7b946539c7a38d41328e428a3b139c90785e122562394947422f8d9607fc150822e868f001c39f90cf22650c6e1b9941b066e4eea06dc01b2ca501763b183850605016e21283e680b31b8c108809504b5015e27384e318ad00d61ab80e9065d00ce10a829280631b84012c25704ba062c0db400b8652246c19540098eaa171c90b95f4800f036c4b18007001625aa003c007001200d4946839b131e001c16197ab06620c6c1ba91c917362532004c00b000e00241a3400b804a268c00583b1000e036c3b18031006640fc1c291a900b2015c02d805d293a5294209c3a11de5002e0038763006200cc81f838501b65fa400589bc863700244cf42b78542569a003c823132e147400341758ce23eb2017c1651d29001e017800901b627841d0800700ae02b402d82b91f960164018803302f6394c7798e1f20d63b7c0b382e31d2a0c4c777402f9f9600bc9d4894d10260dfc06d805700b60ae402c8031006605ec7298edf05c60f22017c02f1f960dfc3ab80db13b62a1415b83a102e90ade06d805700b60ae47e58059006200cc0bd8e53040b0b8c76f4175878230f44439241056d00be0048806801b1e1c1d891a0801300244118a8f0f86036c02c8057005e00cc02d805d0ffa290c34882b90682095c00689bf02ea26a44d589bd066e0a8c33d8f7a801b2a3c41187fd0012290c01980db00ae016c15c97e9001a2a5ca9789f8801b002402d88230ffa0174547869101b6015c15c8a432fd2003402c83412c6a3ae2006c02f00663d5c705822d1f0d00264118a8f00b20174004838b0ffa163c006805b00ba1a4406d91a91336258c4c7895f132e25ec33d829f0aea3e82006ca4d1511002e06d97e9054626a2004c31b129e24a41b7882300b201743ec87db0b1e0814006800923ce4a8a004c82300b601641a0800b01b607447a2805705721e1c547802f001200cc08c832506560e643fc82bd0e8a16cc2da86bf027a096c1a5887b11c6104c4ea89d30ca6277a209ca8f0826293432989f12e522a52329c74d0ca6259c8bf97a11489104e54b89f904e626fa006c7db1252016402e858f129e081402b802f006a003427d849d1079003606d805700b6208c15c87db0fb20c6c4a7802f000e0034019805d0e0602b41c6825b0d7e4e0c27e84d709b2183c20b431b929e24a44118a8f01b6016402b802f000e0034019805b00ba1bf43ec87db0faa0ae4921858f040a0c6c20980ad12ea0e3412d93831086264c4fc8a79143a59e452b49939326208a4bac82300ae01747a2860d08b213f426c431b80b201742c782051046016c54786911f5a490c37e8057005e00d420884fb093a20f4967831b201d20f6411883d12ea264e31489eb14aa3404acd497581b618a44e54967a2fe284a4aec4470b8245a2421ca8f01b627544e989df138627144e689cf138e18b43a682bf108520f606d89df141a2dd451d883d14f1253e02d805912520d0441187d501b60164005805b0f0e0b2c1d88329064e44040e8940520aa4f3a494c7fd104522463ad92de90871dc442140fd81fa3ea41728e76904700944d147958fb6) (ReplayFast.packedGroup 6 0xeac2f981430b1506d616381b49c07142c5124e0182ee3b026f6d3bb0a113796b41903a9ba72e7c1c64d63858620143c0833b25d65ed490a4349857e0dc41a44a9188ba2a426aec62512861f32680cf830ec601940f982fb060933f6161833b060d33dea9c849e8f2f1d3c3cb4cdf8c2a3bf2667d795241932b65bc8b9109ce2ca2456c6c909ce1c523f3c503088e0f9464397790fce23ec30e88ad08e11f9e1f29209190d08c63758203054e0e7c1b987e704624de44899662993b1d7415f97b899271c0410a83af039e2a1c4ff915300fa0a6a63bc067253107ee0fa81fb060d310636484e72e25300636b90c497ff0afc6f24bed873e431c811850897d30834aa14be58eda17943f249c586f227123c4c50b0c121e22542c77f15092f76a81811881971ab4359848700f2032a255c215150e0ebc53584aa975b18d43b0874694b708642f2925093bb08642f2965093b3179410c87e90fd6237c98249338dba55e234ec2c3060511e609a9508843317944ac87e90bca25643f587750bca2564bc28bad170a1bdc10c8b37224a2d6210cc5e512b22eb4bc28c41170a4c5c5c6877d0dce5b7437b86f90d3a1dd439187170c6e21fc6008bf513ba27645f487bb0ebe104497b97b30d062ffc4998bdd043250145f6850f08f2296c36f8be4988325644a585e50b864c0261fc72706952f765ee8c59224a31aa10cc21904361f045c68bf50ebe29548184bad8de25eda118c2030dd60a9c5d6823085b718b417282db2c46191a4f4c5e716e227a42ef85f90c6e599c2af8b5293d327a42fe8cdf0ffa2dd408a8cca93d3177c9e783990dfa4474b3385fd18ae2f9c1ba820713d2332a61ec20706ea1bbc15186c72cde21f44a4967718331c74bd74a8983d25b32493c2c32f891cf603c809c8d230f148d389268abf1e2c37f96dd220e104497b81cd03de1e2439e8a5508b6498c26e843f019201ac83393d30abe1b6c3484789a5ee441c0f781cd08221e2c37f96dd151215743c48117025e28d454b84dc982f1b1c3e68c0f929a204c1d34bd18f6e5d0a5dfc0d528ea0fc427d40a1a7d6028424b92cc8143027c0508017187d2e6e3cf88b0964f1e7c3964aa580ee053254fc43709ed20b6013802d0b8a111c364924710592a6e64d83069533033415a48b1a1265832416c5032d791bce17591c7046518ce95891590c6512c63bb84010de617d42248505116212c2003c00710592a5e003918a952b001cb884a91800e5c22547c0072a35240e00389029517001caee4a89800e4c0a542c00728692a0e00390f69503001c6494a7f800e381a53ec0072469084e0038212924b001c4924a7b800e5bca53cc00728cd2436003890c94ef001caeb4a75800e44e2164c007059129ce003955c94e3001cab14a6f800e557a536c007230d2986003900694bf001c6ae4871800e21c252ec00727f91c7e003871e94b7001c9b84a59800e4b4252bc007261d295600391f094a3001c8784a4f800e47ca526c007206d292e00391f49493001c8f74a45800e43ba521c007219d28f60038ff89477001c8594a39800e41fa51bc0071ff928d600391129467001c87c4a31800e43d2517c00721bd28b60038ff08047001c011406b800e01aa1c1ca2d07063e642358f94870711bc1c14a2d9c1238142348e0294570974108820f029928a61ab839088c302142304a258f7a31da50fc5110a16106250ec6f70eea17a43f2902f2349074638286fd03a1286e003843d22e9285e36990d493e31d8c4f84697858a4b521ecc78b07b1089634b8224942b1d549134a13adde2e5a4f3c6bd13cd024e049800094231cf4396482389c6208a28ec5c10a39283e3e092808f2700dc3c94a0d887e32b2505c63b1f6128260ea917a940f17345934a058eb25e22501c6cf2845275e1bb89d694031b3cb1040dd81ba358a02ec2c500b927fe1d78e9a838307540e0453b8c1614ea1efc50d07bd27f630697be93f71d8c94b49f98ec649e2181c76306050c263b18308860b1d8c18249f78c165f9a1d3c3a72db127c61618c9c905f1d8c41749ef8ede51824f5c6b3281527a63aa8f7893cf1abc91c49e58dba59ca4f0c78b2b89277ea5790788f671d8c3d949db8ec64f7223bc74d08ed275e3ad8dd293ab1ab460b49d38ea246d24e8c6cb2859273e3df95ac939b5b0c77d49cb8d6e53ba20ec02d083904ae021812a90e71d8c43949c98d925a6a4e3c2bf249127164078879057e4fcc34b834893870ed438292e681db0cbc19380ed2b8527061c3901e936f1b7c83d44ab800e052c35984592e2d120e00393e722a105ee4cc898d0906269c0bd8045007e135430984590956177c00a80551382455c4a9880f1386271424d89b71341271601f80450906269c26a89c10bbe455c4ac881112e2139c31285cb12f9270ebbe897c9383120c0bd8045007e1354309845909ae1bfc4ca49b7936e1d941fb49b78906011401f84d502f6184c22c84ab094255d4008800f204e26dc1c4814d076e29bc2dc417b890640b40bd8984937f1d7c3f0417b931a26fc241902d138247340bd49c18b8225c20bdc051009e00fc020817b239d17de2fb91cb280d26fe4df8483008a00fc22784d70dfe12acaba902d134e13542ef8999131a265424d801500aa0fdc250915712a6203c4be977d1382274453e947106de223a4e0d15712a6))) (q (ReplayFast.packedGroup 6 0x26a88ccacb09ce2b5288bcea51e42056c765426784ce194a7a8d2011ea1444e22795b0a2231fe47c35101a12206da62ecce918ba0dfc5714f059e0a3c741dc8f12a1f319a44b350f7812a025ca9850f59e9e1e6c738945aa1e31ff434c90efa8820e4286fc30721bd43b67ba872ca1cb040486fd2210721436e35486b904bd435690a9397233112c6b3683010f3639c461a84b115ca2bc45768ae723d62baa867c1f1272e0c2c9b64fa3a7360d5c9034f87a7ea3dde1298390996b08ec12686c0992b325466d8c9509c632d27bac6a90d7209727b2c7bd02321e1c0754f59aa62026a7a9cef10e163c4a7a7c6ad255d39263538e48997b19ec33b8cbc9cf71ef49ad4e7191f239bc2728b149a8b52fc8e2423d847a4a4a626c12f1899349ea5a8dd71b1a35147c38d268f371b8c25047998f321c5c3cd4e6d94e20c1a735cefd077a3c8a733c18b03713956362874d258a49c207ec0fd05c73d3c7ba82e31cd5094e1d892f8847f094c11f4e538d5a5b6a07ec70b01f91a4615186909ca30a8c1b896709adb5cbc3884c759ada394472a82df1cad30d661a8e711cf60b8c7af4c4582464f5a102ce53040a3bba61ace7105c20b7c73340fd81fa3d92617ce6d1eee0b8c7a94c1b8d8e514c63644b19836311461a84b1185d31b63ab97ae98bb2c2c6368c5d096231d2738cf591ce20b947d1484d909a07c4121924d0e8d431e0f895e10565431612182b29be300a401680271be140c6a869397206142ce8289388981b11942728c0c9ed34edcaf84f57882e5dca792cf5d1ead3b0e31b868718213a767618f2f02ba3a726f9cdf3018602fc6fc4def805200ac0138dee9b5710f451f4d479bae351c55d4d958002095c6a68dab1b76391c6ca4e4f9e4a1c2c78e41df9c9e077c0f38f6882cf059c71550af8d5e5e72856c78712cd28be0798a2ea10b599c6824f5b82b63afa754ce950e163aa27a4cefb0e163d22210c4211cc53c36385967b1e1910ae75d8e1f02c23bf2210c421210a10ac7ad50a79dee3a3e78283bf1e25385e38184d909aa115c20b41c98392385c70d81651d1d398e7318e5aa07f4d3c1594e3ba07e38ea851c7bd0fe6420e1a98746a07f030c81f4f5d83ca07740f181d71eb941fea868021031254927abc1d71ead343e68781b9206318ec3a341d783a651b40eb4f5783be079c7ab4e639ca61c2c731442b89be40c4385842a9e1b3bbc3858f0c9f6b0ed419243ed8056190421383ec9eb7108401c8ea09c9f3d6c0f08fb49c2b010c0f5806a9adb35b417082e31dc52f8e10a83b3053520c670a8e4e8f272f8c05740dd9dee3bd47778e531de2421475d8e1f024603743c988309c2b39340ac8e14a0f31eac403421d843a19a26f9cdf301823bda83bca352099418e70f80b91be526b64d68e2aa0b3385473081611c9d10ae77b8eff1d2a10ac01c41679d42059c79e49ad935a3c7271dd35726aa38ea38ac1f103ee0c1a389ce1f1d2a059c77e46938e2a1a4c3894a3f947e13f2824c6ab0d7612825f3c7012db92f8e10b91f905292f865f08be717c540fe05d8e2a989b1ef408c87f301d5035e06b806a845708ac6264deb817602fc6f5503d8f5e201a08ec125023a3a8a81bc63b0d521d0c965830689b7136c08c5033819e13f2818ce6300723aa236ec6dd20471d843255007805a48f209cc1392a113dc63de87bb10053dbe6bd8d5b0d720c146be836b05c22b8c7fc809119d1098621182609ed71ef43df861283b71fe440041d98d521adc24f41d783b2076c0f281d71ee1076e0ec8f6b03b63dea0ecc1d903ce078c7b75005825e2a3a7fec48f18ed33d606294d5041a33d2239c50314b5022604484729ff34cfc57183731555385e0e4815f02b6385a4cbc547132d36ce143926a9b633fe46d98db09ff3386c74781671d993fc6292846f162d1036381860f0819235e2f1857111ae5d2a5fbc5bf17ed3fb63dc82070dde572cb9242ef85de41da7edc505244a5d2a7e9c0cd2c893f2e0a1912b20964a748024fb1854e2e627d5c6c911ee22ac238970d0e193ea63b186370f164e627d0ca3121993e561058f918c6a1b7436043478e860d1a7c3c5c9163d2f6e3b18bda9ef31c049714a97807e2a5a7b9d66710093d9e0f8824305753d860c581b29ea31adc35884d69e8b01f4041829689ef035421f84f69ac309ec6b04bdd8272162201ad01f150e0b2c10a83b50f0e1c14193832f05260a6c01a812d018e2f749084f3f873a45a40a1969c9dcb1d8c942469187360dc43484ee188ba3b7e22f8a809db7066c8ef91b3190d3ae62b597650bd64122741cf671f560b8c74148c78802248c46390ac978f3ca42378df8977b2f1c2f285eb17792f1e5e385e117813496583814316c12fee6898bfb1a3217e46924e9b889e1bfc26b4e8d8082010c1924e898be60a44740c8e50c4539de2a3832897ef179c0a18bf725c12f665508bd907f5343e0c681b897f717fc6874be797f6138c5f34e6f89ce138459b48f996e62c742718b309123224447c901c9c8f08b4626c641157531262728ae680af015c97e8c7a80af015c62684e51891344e2f985ed0bce344a669c5f10bda334a721c5f3291538f62ca844715f938d614391e90d81382e3b182c5070e552a3e2c6950e361f142ca4e098ce25bda703c5f32f0938162d4814e8b174e9c79b8cfc858f) (q (ReplayFast.packedGroup 6 0x44435487430d721adca4d8f75079e04ac18281351436127c17ac1351b7e475c9c985dd04a345442678d8c8223161c3d787ab278a36fc3fc87bd0222533483997ed29c619a49f190ac8223161c3de8b270b0e1ff43d28dbf0fea1fc43fc87bd23ae04442ee85d90dc641d42d19067043b53d40e441119b7e161c3d287af0fea1fc43fc80f30f7a044437193d51b561e6c12e944b025610e422883f7034e25ea088cdbf0b0e475c07987fd0f4a1ebc3d593c50fea1fc43fc87bd04a24e6c0888669043a542c36e82f5048e0c0425884cf02730c0463a8a6315e104463de939b1b7e475c9e2858702221b7409c82f5048e0c041ed84b18c1a39c461a8a1915e10f6e2b484b12642135c879976e85eb095c87a860d2b2205449c590912a1909466df858723ae03cc3fe87a50f5e1eac9e287f50fe21fe417a86691f5a401412882b904f6072217acdbf23ae161c3de81110dba04e4128824706020bd4306913485eb37c42c386dd1b7e475c3de8569099e12c40ef94f5039213341304251a1ea18347a441399e9e59b490a90ce82234f1421c9733064a16247c8812f0416259a079c3db027218dc12882f50122526c35b87411b7e4f1407981351b82040cab68047002e3d62079c13901221ac439a83db0ff640f431b825105ea093c31c976f0d6e1d043a183071cbe10f49e3858909ba04bc0888a2901e5397e12480910e821cbc898952d0bb2339a1edc1390c6e094417a949b0e6a1fe46df85870f5e397c1ed95f3265d397e3fc87350e86538c19443db849e024435b874321be01dca888f5884a31eac12842f58272024439a82f5207a4f146df86370c725dbca4d86b70e861aa431d8d27093e10f42c4812f07b5349e35886b70d721aa4a6685dd2ee6273c2678e711bb90bd609c86370c725dbca4d86b70d5236fc2c393c50f5e0bd409a8589087a127c6e08091293618d431b91d7265e177464d82ff22a252f469342f58ff204e4048949b0d6e1aa417a94e329ca127c72f42f58272161c3d787f905e9397e2c387af0e86437c6ea8dfd9b7e475ca6685dd22a23d22210c6fd0cd23eb49e794ff2a2e13621edd66729190e167318eeb084214947988ef50e163ca2192c4392ac109e6ac88151070a06da12ad37f1b61094622093cd0d1d04e66df85870f561e7c3d287fd02720944127824104aa4e3413c83250d661c0cbf68dfd07ae43dc2d385d887af10e41eb9522864b1ef43fd86c108a63e8a13cc7bd27361fd473d86c12b5e0d6c7d742518b0e04e43d2879f04f20c9496c82510e0a1ef43718dc3189d094613c85870f3e0c9409c87050ff61e943de939b25b22c9c9e287ab229a1b7412883db04963e7a1edc5870ffa1ebc72985dd145205442d98745060d0c9613c87bd0b0e04e46df87a50f3e4e6c3fe87ab064a1b8c72f8703089e5594917823d0d825f94499820d008a51a40118dab07b6176434c91309cbf0c949e28dbf0b0e0ae413c81390f4a1e7c3fe97ed1cbe1fec1ab86e31cf5397e3de93c30bb2169c8999130864b4f142c387bd02722c9c3fe87a50f3e1eac19287f7229a397a736d5b301b50946128823d1eee16c46274e5f8dba28a467e8251047a3ddc2d88fa2864b36fc9e28587057209e43de87a50f3e1ebc3d59759279e1a9c35a825b1cbe10e4b998589034e440c097832484f3161c09c87af29ca1ff43fc879f1f0d04e62c387a502721c143fb86fd227a4f142c3879f0f5e259a09cc5870f4a44f46df813904821ef412a80790b0e09243fe879f0f5e09e43fc8ee723c24b6404d824104aa1b0403c824f08a21cb473683909dcf09e43fc8dbf0272475c6828db084f3161c3fe879f0f5e3e1a09cd3c50b0e1e943cf87af0f5636fc3de82790d4e1ad438287f70572096c09c8e5f8dba3ddc3a2936d149b06240e841399b7e1c1438187f7027210e42c4812f0166072213cd3c50b0e1ff46df87bd149a397c13c843d299a5fb42c486e322264f8c2278051057208f43608059041a3a7651685d884f3161c52687fd04f21b8c24e849f08a6176213cc5870f3e397c3fd87ab278a1ff43d78dbf0f7a1cb48eb8e9d0bba087c799824b04720ae496c8279235e0c1c3a285b5099e3b9a799c5dd1ca616dc7a44e9d9b7e161c8eb87bd0f3e1ff42ee8e5f0ff61eac5268243047a3a7422c8f489d3b36fc2c391d70f7a1e7c39687fd0bba1e946268e7123ca416474e8f3b1fe237e272fc587149a1ff46df8e5f0dc636ac2ec84530c1a5fb424f4dab9b56127272fc5870ffa177472f4f2d84964282792cf251eba3d340f08f7a9cbf29343de85870f561ebc3cf87a50ffa1fe46df94cd22a61cb486f87451bf90876922821c9bfb1e9487842619cbe37f47848f3b1d963cb47998123007a09828a9c5870dba4f146df8243047a3ddc2d591d71e913dde5ed90309e93133c775cf491e7529369e285870ffa1e943cf87af0f5636fc3de8479087245342c4812f1eee548c22893c105721ff467e8a4c9dcf397c7738f091d9620cc7754f778f7a08f41ea83f727d63dda8a6c4392e660fcc49983d504791fbe3de939b0fde1b028a3c967227b04bc7b251398d6228a43fd513598ea303478251338d4e1ad43588bdb04b544c640383910f3e449e89387430d625c3c1ab9758a24f1ef43a390a306b65824bac4a4d8722293486651238c721adc7ab511bac9a) (ReplayFast.packedGroup 6 0x43e210ec5870ffa03f404b87af0fe21fe46df94e5278a0aecbf6858723ae3e1c10bce71214d03f62c387fd0f4a1ebc3d58dbf2fda1fd43f887f9012e1ef410e80fd026a11e459381032a26076207ecdbf23ae4f1415d97ed0b0e1ef412b94d505ea17642d0859f016602bc00b821722125be4149839309de1b049fa86db01fa3c1217acdbf23ae4f1415d97ed27aa1274b7c84391dd654b4b8a922b2511095e6df91d72fda095c2ec85a1039204bc8848f65002e1aa4a4d980a84af1ef4308903922a21d14a7a8328843b025c6df93c50576161c3fe87a50f5e1eacbf087f50ff21ef410e825705ea2c9a12bc5dd23ae5fb43de825720a202cc05785b914f6084c00d82170e8a0e4c3728e7505260c14aed421d9b7e025c2c387fd23ae4f1415d87a50f561fc43fc87bd1bfa0872215c6e90dda2cd2210d11d07250f3e35486b709350c961de8ef086031aa435b84a2827304e418241b792ea2b0c1be8af8836b3d4c78d4167ac620e4a07ecd0f1ff203f46248aee827306d4180412b86ae0e4a088c26b1ed903ce2d185da81bb0b0c18240978b0e04440b3809701e61ef43d791d701ba4cbc593874306060914a6940dd8222059c04b91d72fc24f143fe87a50f3e1ebc3d580f30f7a0374381844f064a1fe4bee8589025e04ac09c81b7127a5eeca5597e4836f44149cd8aa482731c0c3de844f270a4f1404b91d5295606da095c7030f7a113c09586e3012a0f6c360823b041a0f3c516952d210a04e21edc7430e8228ba09cc491292e113c9c2812b09ba41fc09c43cf8e061ef42279385012a4754bb9946920fe43dc67a8e9c864b1c0c3d287ab0f7a113c9c280970ffa1e7c3d786e32eb25a8c2ec832529c6130c1e787bd047642c419694bd05350f3e3d5975920e619a4a7187a50f7a4e143d7879f090a42b2192c44f21ee526ca3489a281bb04440b393c50f4a1e7c3d780f30842037419287f7079e0f6c0dbd7e1278a1b8c3de893d273606dc9d0907d154906de371823f036e499451843cf822203749e283db064a044406e937f02ce025c8eb87a50f5e03cc1e743258f3e044406e937f0842059c04b97ed278a1ff43d287af0f561b8c04a80f30f7a5d6435a86b30d621c148589569064a1fbc21584970bb2169c0a69091206110ae87b843907ee0084ad9910101b50c969e290b1012e5fb48eb8325214e1c2c21540dd8222059c3fe87a50f3e1ebc3d580f30ff21fd404b91d7278a5f8436e8a3b2fda1b8c3de80dd2a6a08ec85895b912f5037651d87bd1432037424393c11a0928ee3a18f6e81bb0c94853870b1432125c06e4a198dc63baca96845314751b7604b94e524221b7435c94bd127a0a6c85846dd8dc61ef473d939b28be3e82242c20b21aa09620dbc1b7272e08fc010801d270e1d1a210c11102ce5f843d2879f0f5e1eac04a87bd0c6a1b7449983ef090a069c9c280230fee426a0b3c1670b0d0c96a2d8f0d1dfd059e08880f30f7a1eac6df93c5299a5f840b381352726475c19284210fee28649bf81291b61286609a8a8f0f4a1e7c26984d50d5a1adc03d845729562e6c8499265004510863fe85dd27265d648b187052162095a192c1110ffa059c2ee8dbf23ae4f1409a8a8f2fc253343d580f30f7a1fd4192860d099e095ca9a823b049a10846c684d088431e943d78f5109ae2e6c5398302864b04440b3813527261fe46df91d702524dfc0e441679b7e04449c680f302221ebc3cf87fd1b7e53340b387ab064a1fdc95093c50842446ca558dbf0fee446c3de87af29a64f92258c2e305ca0b847a6442181e604443d7879f0ffa36fca6681670f561e9419292a1278a4dfc1e783dbacce42c21e7d4d3189a36c2192d3c51b7e5d64a5186b30e0a42c4950945b04ae2f849c6932d0b76015c3a28e51060a30320b3cdbf299a1ff43d2879f0f5e1eac08880f30ff21fd40b34257899e175477541679b7e4e346df87bd02ce183426785d523ae3bac12694fd01363d4403c4167a65a1ef40b386dd2542095c9bf85dd22a2087212bc4cf0baa3bac79d95350602325402b8c0d06e23efc7e786411ec5059eb998325270904ae18283010e8608fa088cdbf02224f140959667057104ae079858702561e7c3de90ec8257161c3d793c51b7e03cc3de8167087a5334bf6858902560ae4a7693e32fea512a095c0f31b7e059ca6686e304ba08449e2858702565fb42278f75219a1ef421e8589025e01445ee81110f4a1e7cb4c94cd0dc60974106821102565fb42278f750f7a4f043fe8a2d0bb254b48338e7282cf161c08880f31b7e4f1409587a50f3e1ef40b386e304ae114c24f949b08724f043608589057208441068051145a4e6c515425782ce1b8c6df858723ae044407993c502565d643fe87a50f3e1ef42ec8dab27aa526c12e8c4d057252ac8978c4f1b61059e6df8587022203cc9e2812b2eb21ff43d2879f0f5e1eac0b38c4d200a349a0b3cdbf23ae17742c393c502565d6412b95b302ce116425885b708425dba0b3ce71214e52ac0b342579b7e475c2c393c502565d6426783cf0dba0f6c50c94e921d2095a50cc12b2eb212c421986dd1c2e52ac12bd0d504ad12c626a977329563d3a1edc5dd1ce23cea1e7c4cf0bba15a421c97332a1654a419293eb217619a47388c5d1f8d04ae38282b91c91044607987f90fea161c9e287af0ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1e3bf89971b613ac62a190390c293aae816925d09e53aa62a784dc9d4b04d4997838b23f51aae3d28135265e040c17f801f2a460c0459386ab0d76128a750d49b06013a76313902f2f0939b6a4c94690a1a159a732c49d1cca1e6a735d2612a16159a734c7ab2b1139961ea94989cc710e4a9440d7a42655ac06b4e5f81925fb2547c7bb07122a3a729c2c30719394626a91bb1c9f1adc35884d89c971f543d28806951f2a3c0aa41d783ae3c9271fc7c125a538e63718e53094538ae6dc8e17811e385c59e85e5165d385e2f185ef16d9384e1518e0c9c1f581c04887bb273601dca9c838902a9383656a91ff15a50906120905e937b26f472997a283271afc0c98a348e7f1cfc3a1872c9bfb1e6c9ea818e91df23bc322446988d23fbc709846b1fcd37a636297b09bbf3c2c1df8f189b7339ac7854cbf9bbe36e43858de8997b32f465f4df99d9a3c2c7308ee910663bb26fbd37f1a0a53f4a6a844f2b1d37c686490d30d4126f6729825b0d6a134a258cfd51fbe3e3a236c4b1137911a62368e0f08d23842236c46d08de3f825e3cf4b1dfa1c2c79e44b189622f1a157cefd01863cf2156c2af055a01aa0c8c7072ae241dc0c882949ab3013ca66817a84af356415082569bd7516c656888f2231193e1c680950046269c4c889950c9e25920d6c1ad1265035e49981ad049e035a6d5d3f10e21095e12b8aba99833b2c752815d1e8d32fe6608cbe9a4f392c7ee815f1db9343e22090a90d0d2a7e2468a9e99ef11048b54cf587260e441278306992b093c1838a2898bb38d48334c4f9f8211ac70649898a062622626cdeb20c531268d8934a896311b42348df685c712c41714c3594e20c225eed3e32936444a5cdc5ad2bd12af603b835b02992a3e048939a94c759845568381162128ee22992aa84831b8c12086c0945f113caba44b1896239a416f8e6494331cbc3a187411495272eb748d7293471b8c12e48b18d4e5a3236ece391da2056475546679d6238fc0ac8ed4820b09fc8a740e5820a0394872465389965f322eac52508d22c5a2adc2492c3d13be38292e2892b0a8caa844859e76396c6fc8ff11e510f6e75d838f9c3e056474a4267956e2ae455785c1239d085e7508e2b02b23b1a088c2670ca604447c6418fadf20e4a0b3c1b119f904e6178924c8167279c1b64097812e04d424a80b30baa1c0c04b81350f7a04240818763003e039c07290692ede134c35b872d0fe6515a07ec9f91161025e0598703012e1ef436e80fd042e10f409c81671b7e16242c38bdd207a13f4a6d86890f3e1e94bac818f2ff6534c9ad418f889e1c0c3de92d906c20d8c917907b23ee137209cc0fd0166268c1c780b30e061b7410b80fd1346161cbac843d1b7e13f4227879f012e059c81e907917ba4f1473694d90f7a1374bb79525031e199c36d839302723fe4711421781fa1b7405987030f7a059c6df8217090a161c83c80670f3e1e94bac9633036a01f491782891f5a448cb4c421781fa1b7405989a3042e0e3e03e8151029a03c4bb442178e06156c0a841b58ab6272c26c40fd8dba02cc38187bd02ce36fc07e843d09fa201cbf085892eb204bc0da848f042e0e3c05583db1c690e3ea479066842f03f421e8dbf0dba162409791d71b6106d605986dd0e06025c88e97071b7e059c40391d72a5a0e4c90a821681fb1b74b3386dd01661c0c04b816720f236fc8eb88070f3e4f1415d80fd090a019cb1985dd089e134c8ea87bd015a523c00d90672a4a1b6c79b8cfd071e06d207ec0b30e061b740b380971b7e4f1415d91d720f21ef450c84ef01f92866b838f48934702ccb1986dd8166059c81e86dd29b21fc4306897b84a605424b3cea502ca38ba3f7c7ef127b3c74750815b1d8d1fbe75486e50e16393c0ad8ece8dcb3bcc0ad8eba8dbb1fe405981770baa130ca7181c88bab02cc04b8dbf278a0aec0b390790c1a54b42ec858b82ee3baa277d4d50e0613648ea845b013d125621e8588890b1624bee8459089e175212bc6731579085e1c98ff91e2d059e3fe858681fb12749ea844f0872277c1e984d2816702cc64d80b3026a4e4c6df80b3026a13bca908102816702cca6c8dbf0166059c8eb85870ffa1ebc3d597ed012e4f1415d80fd025648448538f0d0e25059e10b80b30b0e1e7c6df97ed278a5f8407e80970ff61a9c3598167025e01ac21c8cf6843b1ff48938392842f025c6df93c505765fb42c387af0ffa02cc10e91d70256085a10ec0970b0e1ff43d287af0f5603f4bac86a702ce04bc2c484390c96162c10e409d80ee02720b3c0fd0b0e5d643d78705278a4f3c3cf89668167161c3fe87a501fa095c24280b3189a1d0402340b38b0e1ebc04b80fd0f561e7c3d287fd02ce095c3fb92a1090a36fc9e282bb2fda1ef427791e5016636cc96c84952d820e4c09c81b59ff206d2277c0fd254236c224ad49b0929121612b81670b0e1e946df97ed090a3134243d49b079d121607e92a104aa03f40b392a11b7e5fb424e8439052e0bd60578db0852f127400d84552a81095e9e285870f4a1e7c3d780fd2eb24f3c3588705228d059e04b8dbf278a0aec2c387fd0f5e5fb407e91d702ce085a10ecdbf278a0aecbf691d7072e085a07ec21d01fa161c3fe87af0f561fd43f887f9012e54446df9539242253949e282bb2fda12749ea924b052e) (ReplayFast.packedGroup 6 0x32fc0478170842f1ff47b8877f132e38aa0d6c1110b0a39a418f93af01ae1dfc2c181ad29fa38ec26e41ad863e4ebc3bf80d70ace1f642c28e6902223dc424382551b621fbc68282870991035e2a1831f275e04443bf85851cd2392c7b880d71006182c0d682672a5a339a0d6c8030c1e4dfc0d640d782223dc47258543063e4ebc3bf80d7042e099c24380912b9d099e3a3939b1579085e816937f0a9a150c81c8e71042d035e3fe81111ee2392c2c2854d0a92150c18f877f0b06185406b939d1bee3d4484340d78ffa39a49d783d729fa035c1ed82a704cd0f5e9d78f711c96121c3a382cb0c2a37dc5178ece863f0f5c18f83858a1656cc4da85b30b6a021435b87bf1c96240a18fc31f07ae182c401431f881a1d7c1eb850b0f7e04443fe817b063e16ccad986b7010a240a18fc5851cd2044420681770ebe0f5c285831f0efe160c2a68385098e39d471f922a870b37cc1c2440d8ebe0f5c28587bf022216e48a885b508be1174305817b12050fce71f815087af10341eb849307ae1614734840d0222392c18f877f0b0605dc6f983f309ba151c2a785d528810fce1eb87fd0b0a39a4206811102ee05ec3ec8f711c961dfc2a1854d09020d5c71f83f302e1120624087ef06aa3044268448194960d4c0e443d789020f5c1c9458b89aa394426c804514e50f5e2c28e69081a1204088831f0efe160c0bb838d1be6162c26e854f07ae175635b86b109a5162e3bf8c110a86374a047c5f3011d120620684810712124ebc588028903044418f84930b0a39a424044938b0a39a420681111ee2392c18f877f0b061ff404881771be6124c26e899728b632b46dc85ff0be62d8226ece6b0709124e2a6815102ee1ff42c28e690222160c1b785df01ae132cac783b71bd5035e06b91cf042e20c4b9985d51c4d10362c28e69063e04442068481899e162a206c7fd0c2a05dc240431f82220c7cb8a88c909250c7e0bb8111093a4f5482493c30b060c7c227965713be1034249c6df1005055e3bf8e4b10064e6c0ab835706b6421cbac431f892604448248583052e121c3bf8e4b2bee04442c28e6909ba200c2c18297063e00fc05a88370766290c6fe44dd893a0e4c1c8879b27d61144a4c4493822216143fe8e690c2a120670b8bc687e70e946bf419187421ea2088ce4b0efe160c08880cf278e40b40c88e0f252a06bea818802832306442c18111278e40b40bb81af04f354b46c641af83221ac42c18111278e40cc24081771bee06bc26e854f139506be2a689ca8323160c088903309264f1c24080cf0322200c3de870300f106460c8858302224f1c81984930902033c3bf87bb070e1ff41eb80790e0e12f426081ae83231614734858302224f1c97b9497206612041ef8493019e17ec03c87070982064438188028323392c2c28e692d8205dc3fe8190848301042a38902835f0edc85b41918bf64f943bf8db10a8e03aca208a0b0c9d01e603c8240822316147348583022206440d786a90c6a1d0ca4d8301060e28fc2798061205a09e481b41af8322044472585851cd21dfc2c183f3070e06bc0a8902d09e50fce0c8877f0222200c25b83f31d5625ea1f9c60b288605420d7c1530fb20e1cb2f81510a16114c5ed952309450646725877f0b060644354873b0e861d04a4d8301147e13cc02780c914321534525419182ee04442c181af09fa13cc064902d0322200ca9684b70c1e33020c8c1770efe0f5c0c88db0835f05dc0d788032eb654b41f98cc1096f151c34c43f38c1e397c0d641af82ee1614734877f0fb2095c1eb8db123d22a5c2518e6d035e43021ebc77f0a8e2e7a12bc77f0323150c5cf41119c961614734877f0b0617ec0c883d709fa13cc030804f019240b497b81512b2243cc1ab83f32a06543440190c1071212dc3588001217e08d48108257022235347f88d5e896f40b40a883572a06200c3ec95910b0a39a497b81771c961dfc9cd8a35141e408425b43d7832217ec725877f1d424e6c1eb8e5f00fa40b40a743d79d420644725877f07ae0e445148e3f06b639da1ebcea1032205dc72585851cd21f641eb902d089e4bdc0a8959121e6128c1ab8a0f2932440c25bce0d022208d21ebc7d91d42064472585851cd2137c3bf858309f64edc02784b71d560544ac88e3f071229140d983d7094512de3fe87d91c9617ec3bf8ea1273604f42b4836f0bbe150c30a90871c7e16bc15e922b029a128ca4c95650dce2fb425b8bdd16f22c1caa6904115a92fb61ce975697bb12dc5bc8aef160e2dc43b98bec896f189c74e88e729062c4a0c8c5fb02ee06444018397072212dcbc584f2896f083c75086e3063e534472f431f900658c40d6c54d0ff207220c8c5fb0fb206448f48e5f01921314a668ea120ce283c5ee838c83231ff43ec81770bf6392c3bf8585035a3564279902d096e286476381c90a8e153c07594410e8e064418f8e0d02221ea44e6962e94331adc3588ea9143112de27985fb02ee392c2a1854d096e13045258a190d820d641c6820b1d9d06b63fe87d90bf605dc72585851cd21dfc2c185691d423ac481684f125ee3b4476381c90082151c2a780eb00d651043a38191063e0e340d68e0d1a4e04444908acf15925cd45694e0d9c1a384c2094ed1889e17ec2a684c1210e1b041ac838d27c63b3e1db81c89d633ac47558e171b72)) (q (ReplayFast.packedGroup 6 0x431a203c1af28c6026400d94992c390e1686282b3126609240d743598fb6055a193d1e5269d0a66989957f0b1d0a160a88db083bf0d4c142838c835f0a64250415782ae06bc0ab8257009a200c3fb835910061e143fc8e4b064e13542a281de86b3467413f94dc864f1d8c40187f70f7a162a0efc5fb21060e420abc257009a055c28581df0496090c1248e4b1006201c83c864d0f0a182c8939331070a597c2ee85a92932127a130c283229d077e026839707260ab43bf89f882af200c81e88070f0a055c2a6911082af200c3c287bd100e1cb483c903d1c9654b42ec804d284a095c0ab855b020a1fec38290c50566453c6f781df126639ccb9985470a9e0fcc1304105820a4a5419341579006201c72585d9009a509412b835902ae5d64082832686b31c14bf993c282af201c2c188030f7a095c0269755052e055a193c7f9096e36c2156c68929ee45942c740d79312035c2728c9685331144b404257809a10f49e59473089e0ab43dd86df04ae1314796903e84af013421e94732796113c15686df064e540c19084070f760a6426090871e5a1b041ac838d04ae201214cc04d087a51cc9e5844f05320ab436f83272a060c843dd80d50aa2297c50d81f121821f6c402877f1cda128c1248099097a1cfa2a8c053008a413415c43278f760c9c13ac27505021b02190c6892b1e4c4a156c04d087a51cc0d7804d087a4f2ca39844f10061fcc30782ad05664b641c94299809a10f49e59473089e035402085470aa21534097854f14da286c70a81f106421eec36f82992a06101ca01873f043e1cb43ed902d07e6265e2ea8df88e7f0acc81f904c880f1d7c2c7429985320c9e1598389055a0eda190c321009a10f40d794728643153c2a6804d087a4f2ca39844f05320acc40182ad8f7a1fdc796429984fe4132142c2ad076d01e6399832680d70584712404d80f21cfc39787430e821ac439a949b0fb603ec401903d009a17643059331201e08742ee8dc1192a0762026c07901f616142c187db207a200c39f872f0c6e1aa4a4d8997000200b439a86b10e821ae429793c92806277c6e095110bb217743fd97d7043a118c514825b03562a5c0358c4d09e20a6420383211b46364c6ad82851b0601346bd49df80f21f6c401873f0d6e271e39485d8809b048c02649978f56343a4c4c4e701ad25ee838838c92bf104474d48ed96ea045464c48319c523a7c0ac8ec48fdf113c8f247a9828626223d2d3310bb104de2f181368f37054c9cd814f029a0d6cb4747938fb6177239fc73f01f601e2203c5670a161762026c03d102e01344278895079a4ed4203473f8f4a01e43ed877f0bba17643df850b0e7e5d6c305821d1c7e4e6c1c88bdb00b2053239fd02500f11aee00083e1278e0c0427946ab89821852047c50b207101e603c86b7011e1aaca9f88048d5701e4047880502ee18d435d95030d551aee03c808f100e024440281770ff24a5400083e10c6e18d434386b10d6e1aec39f97dd0b1e019409a813b206d1cfe31b86350d0e5fbc2208cbe8d771ac435b838d07661aecbee858f025e591c7098cc08d7718d4355d7ef1d8501e603c808f0d1f142c4028e4b1792428c7c945fd99b218a466444c795020ca225bc7850f7a265a220c6ab166217f45b04079898e1e14047807908825624032868f096e540c9e785430c9f05dc725880707e61f6432744b7898e01e404784412b12019434786fd025e53dc3c287bd02ee1fe472588070fb23e8c66096471b62384c14491070f2501e604782dd29ee131c3c28177096e392c40387d900f2540c3558bc70a860fcc32746ab8bce17c4597464fa9ee1ef4b1387f52166072203cc8070fb20b743de87f90fee2f1c2f385f116d22cbc5a08629089e01e4b2b45d589ba2de42ff8b6089bb179c2f98b6c898f023c40244b7811e5fbc21e858f025e53dc0bb88051c96201c3de87852a06183c38187d91f4631746d84493874a257a076c74501d911ce2df8472890f17cc66942c78b860b1a118c6c9046112061d78e7e88eb0e8c47642539ea2393a0eac78704a5032e35d80ca833f07540cf440d8e6e28421efc9f7152907a60f48a4c87af115c1ef431f8d9211d2143c757138d099e377966e84ab0d8452840ff8eca4a92014c02901fd085e3a6935c84270ebc53b41ad8bce36d2088c7bf0425039e0a58a7881c31f0453040d799c2138c65d402f9de600bc70f40c596022c1c2e68b10811f1ebc0bb808f018a3dc43bf872d0b0a39a460840c5818a13cc81685830efe023c2c29403206613f402780c901ae133c40187bd1c96363417d40d79b821eec3968a4901c2272a062c08f2806392c2c2877f0b06031406793c71d4a40b4081873f100654b40738d8d1449031604785851cd2160c355408f81ae0c7c088877f0b0a39a47258f71011e01dc06295cf035a52141c2952d273a56446738a550e8d06b603b8a8f0122142c13340c58efe121c92e95f6811f04442c28e6901ae0c7c9d79095011e3d24047880302223dc406b831f090e03149f291d4818b0c7c9d780d726fe03142a38db0818b0444243808f1006392c06b831f275e095425b90ee811f035c18f8111011e1514062831f275e023c2a380d704a9023e06b831f022206b42a7808f018b1354062934929f9023e0d687fd0b0a39a418f93af0222035c84a8e4b042e) (q (ReplayFast.packedGroup 6 0x363c21381e70a9a152430a80031ad235ac6c184a7023e100a130c7db0245055e69a83e5196d048e05586350c6e01341b7812302ae33ec6a08d391a6a101c3aa86cd221e05c20abc157024702ac35b8261000200b42c194af0d621d0c35485851006182c394900f08d60e4c3d5903d02ee37045148463043e33d41838d4b1b2635ec6ad849f048606ac2138d2302462a5c6268d57006e32e4037426181561764a9681771b1909062ff83a507a9077e8b99548835f073401140ab815601345b94193874a3c8a055c0ab03261d7c7db81930ffa01342b482991721064e055815782ae12744014157809a15a45a48b8f0ece2d9a055c0ab0ffa02ac0ab804d284a0e440c9850b0d31064e2ec81512a5a095c7654105829a0722055c157053a01341b78105009a1dfc055875f03265a3c5c8856906de1f6c1304193809a15a40c981ae8157055c14e804d06de02ac082cd0d18c60e940ef40ab86de01340ab829d015615a408240ab9a92322405581df852244b2082c5cd04824dac08282911281055e1ac815703be1ff4203c04d19f61274690836f1a821d542e387cb128244acb6a978b19b90d660ef87fd02ae013467d8c7b06de3504b7084391a41055e0ef87fd02ae077c026836f0ad212742038d0b19e6170c2f3943711ce43f44078358893b1dfc285860b1c96449a203c15703be01342b4849d096e34b42e69273080d12de8b88b8e893b5e2c1c2c5e70be2335a0abc1df0ffa01341b785690872055c6858c63070a33ca21cc1df0efe142c30589f7087211ac5488390893716fc3d44157809a0dbc2b481570b9a4dac4a58811093a126a250c3b527e912761b7936b1282013482b8b6682af01342b48156893750dc6394485857e1ea2235c50b2b6910e6229850b0f7e16ec1c883930ec62f6c02c879a880f0dbca9692f087ab400c80489530d36574a1c2c39d0bce170c956871d24e90d663e687c50f950cf63da87732466455a178c39b2ced04de2df813685a3140c8c2971e855b3424b8f42859ffe24d20efc77f009a15a472588030fb6077c5c8828516e60a660c98b48850b142cb478e3f2bda0b44169808f08be11746ac802283bf200c3bf8e4b0fb601341b7856903be5a3c5c88b4916e609868168b0d073e0b0c59b826115ea4ca4b3e89532942023a0efc04d06de15a4142881903be15a40c94285835e3432130ce891619064e5b383a50b7e064ca1b4257961a050c5b34241809a2e420efcc7b20da34820d7cd4319165cd46974193902208620abcc892e6a34b209cc019266504166318c7b26d6252c40885f30c4502ae1d58c88809b013405586370c6a00041f08105284a04e467b88070fb60f3c2ad8d9308da32f209cc04d0156041409c815701220acca1287af03265fc412941939ce236120abc00107c21adc35487db093504e60558635009a18dc2c191ab020a00041f08dd50d6e200c09c855b0bba54fc2678de71bba354c6cf846b163d04e600083e10d6e1aa40ec849b2eaa271a082c0ab009a041409c80910ffa0ab209cc04d01aa10f405587350e8251cc082860f2fae29b4a81800107c237543a186a9100e161450d81390f4a28fc12491fb02ab0c1c1cb41399452370438a4105809a10f4a3980ab01aa00041f08dd50d621adc35c87430d52200c0488321237e0acc70a87db147e3a94a6a8307067a0a6a055c10502ae013405587fd2a060ed414c40ab900a04141ac902d009a50940ab87bb04ae160c3bf85850ebe02ac2a1854d210e0fcc0bd81df02721c1c0e480c70fb2194a09cc7bb0566092c4c781c8815704e40ab875f0efe04143dd8257009a05543838e6307ae06bc01f80c704ee09ec0558f670fb2556c12084c90ace1d142878192835f1c1c72884d509b21d14022845b12050556026877f02ae1eec2c2872d0b0604141ac902d284a095c86282b3043e0e243d78155018e38540a8899682ab40b426a854f050904e61ac81ae820b055c082854b0272182c2a187fd0ff2193a09cc261020a152c0ab87bb04ae013439694250272092c124824302aa20143d5838482ab128424e8e4b100a1eac1ea84392a4504e6026825702ae1eec13081050a961a24156858305661f643d5875f210e04e486084070a8605546ac81df05e229ec72941df973e077a178ce3f1ca504e60f8813884c3055c3dd81050fbe0134a12854d02aa168c2d082f107123cb413081c908a30a041db42f1856640fc13a81c882ab1854082c04d284a0d640aa8299100a1e1438287fb1c961a3c082415582ae1ff43bf81570f761614396875f0b060d640268257035e156c7348155048624cc1fd82f10a1626d42d995b31dbe5a3a178ce711c2e3fbc7088fe11fe23a1a0aac58502ae0134a1283590efe1eec0d78e690fb21d7c2c18451070e12140f8960305e22f6cb4785470a1e4984965801902aa36c2242c15708a21dfc3dd872d19f911462c28157009a0d643bf87bb035e39a43af858308a2474c4269261242511460ab877f04ae0134a1283590f76161439681af0ab639a41c2c58321820fec7388484835f16142c1815704ae013436f8e69070a09241218933035d0e162c281571cd21b7c3bf85830f76095c0268407218207c4a9a8f6702720a5c0278385035229545d6438584ae01340ab85851cd21eec2c186df080e4304a9a93c3070a0e3410a9465075e) (ReplayFast.packedGroup 6 0x2a92627c04d012d1056840841483773d8486181ba987b0d5c1c64c2d841e499a612c4bd0e11305637c827082471ebc0914c118cca34da089c77f02252f7678a8bdd1e3130363e091b6936b3c8c30e8f1e9267015c1cf80d691eb092447a89332e9d12fe06484be8243187477c411d823a26d40908e4c897f12fc27d455f8c6e157a5ffc6832045065e6118109265e065cb504be781222f9a2a7c20d14a9035e06b854e8b0316045ba41138212041c997811297bb1874789446597ba119227dc43109f52f9e10786e11c923d3c36045359f9a14d475a4bdd981a3052012c6e300492f6e65884e119ad12de5ee84b717b52f7626f854b0fb63c6430e8f1497b73cec3ed8f128f2b1e547804bd98eda0cdc15f839f1b924ee25d0d00117412f462f084e71bc127b615386cb17a10a16272862511ce239487e8284805327b40144bd19ada18925dfd2571d01235e46b8c8f09ce334246bc4e526311a162f484e5251d19fe61c81070a2640e21d4c4e511ad077e1d481df2ced14de320867e87e31d8434283f08a6314c429b8eb291df1b1447746f58c5e1bd45e84ba58042105a0d7c78b211e53a420781ae89031e2c2404ba18746450a5cec7012dcd2e6e33d8aba957b19ec72a46018eea0e7c300861b12a50cf6317833c952f069cadc4a95ae8a5c92547d31314bd29ee103839b092929e6b0d8bd894ef1bfc3be8266872b096c1ca45339f8a3f0c2998eae94e7073c9d34a6b8ffa0b72530c39b18792316462963694a31b8c11f849e949b1bfcb0a41ed83da0cba524c45f08ba29ac0114a43857e1d741cf97b8945f32cc3be8f7917ce1694548483d8d9220f24f8c33b071627c230dc5010c3528663be87612831186e3ae861a81fb1f0407e4a1187124cb24fdc3892f9127de1cf94910fd5277e2e990fa93b70b2c72249cd989e3f224b3c96709e5131e74684c6938f3bec30c8efc936b047472e41d980020f840ec49ab90e216e24cbc0f11735263e0f981b293131d0c6b7830892cf3da46e193aa926b019c02f84fa926707e43d8487790ee15d42b58c2c90ef30742b88c24909b3b2478f815b1d451f463e8884d1d6e0564720484d82b6057c70c48198f763d3c724809125c6419a3efc72f0e6a1ec23e8ce1d1db2059474944d589a6560426a47cd8f0219323e2c275076d00ee01d80371c6d1ea62c18802877303549e9432587723c3c1928f00825b1e843d3812d2a011e960668cb50e790fe61fc88768f47390c68c860319c10fee4b38f2087f339f428f85211cf101a61fd83f900d241ba3cdc5750ad62d6a39fc73f16951d9e2ba873f8ae22cfa067c0cf2b0a499c196431b9ce20c6a176c2ed1e451ce636f97148e531caca9d468f9df61a3c77b46c388a61164279469b977e13ca347c61f1df10a663d1879d0e8d035e06b82988ca73c7c790861f1e3919363b1939885db3c7c30c8f20813b033c04e40db81b61cbc35487e11005036e06d880305da0b74a3889bf0ebe1b0c36f8b7916a62dcc5b78b43163a2ae43ba86eb054e0f9430283a50fca37c44ab86711242467c3be901d0f620cec5774383854e0e0a176d7c90ebe0b7206dc80328e21eec06d864d0b061b8436f86130872152c347880518ee194c70589db105e4e4c010801d13f614543d082ec8ca7194c327468f97f63d0a2a5c4b70a951936401864d0dbe160a326c0db146e200ca3885830dc2358c2c186e10c9a1a3c32985ad0c9e10e2347c653167e15c4bea8b4a8ca715ac3298aeb156a0df478b46538ad65cfa327d5a515d119362c186e12b9e30e4a38864d194637ec7a08e5d1fe23caa326d7d51009186e15f83711f4d162e3dc8bfe8b0b15ac90d44f98dd613e22adc4e70b963ae2203c4071e2d036e40194710f76160c35386af0dc21b7c30d86130fa2036c21c88050c9a16142c540db8c2610e440280db0c9a156c5d28371173910e621c8f1681b7184c4028d1303263d0c7a383b7096e1e042798c772a023a9c29a8f35097e10c46d893cb01b60a540e784168c37186c401464dafa217ea30dc8050f7651c42c186ad0dc21b7c3af861b242a51c409485fa8c3748ac1fc861b0b721cdcb508ff91e223c5c72b84071fe256146fa461bab9e30e47fc8f111bea3c5c7f88e568bf70b0c19d92eb0f0246522e3c37d0789162e6428c0b1756322c0cd837d054e3b8c8e98ef08b0b0dc41b98ba08b0726fc402455b86fa0dcc60345518eaa5eba2a7c0d71a85152e7a08f470c3a3cea264cddf1df912de25b84c8887310e478c44f580ce13d22a4c39f07462b222a3c20d0045151639c87812df646621dfc3192ec10ee61df83bb07723bba1dfcf03077e3bca264c9ab1e8512de30c861b1e7106960d28f82893b1e04195446b91be167221cc6191e29101e78a861f1e25100e1ba8b0687db0fb42e685cf193d0fb666285cb1a15027e00083ed083a366a03dd4d5013e561403d84d887ab2c942e08b6886b32d2c2df8b68863739bc5914299998e13846714261939a3c220b0c39d0635048e09d9148823f5e9c76581611c5d02ae2c1877f01561d0409182612fae047c4fb86090fb61aec0bd4261824602ac04885830e8618d431b8639009a047c0bb826122a2120c81687ab0f5e2e146e0838d082a0c1c79b94b4823f048c05585850b0601343d587af0ffa2dcc0bb8171000200b42f98d931af6)))) (q (q (ReplayFast.packedGroup 6 0xdc5e74127826a1d0c31a863b265e0c0c9a181f11ade286c093411b806e024c01680290f565fd406f8743060e00041f086350203375c5784093805a00dca69402d805202ac04987af005a04a45e740c3a78a0aea016c02d005202ac04987af1b7e4f14bf081011baa030a080c0910575030e3a183070722120c13c409f8c6a18ec1278154812700a40558093087a4fbc01480ab012610f40168589025e046c9e28dbf0f561ebc06186370c725dbc35d94cd08c635a4001800107c218d431d872f1b26040404890370372075c04f85251ab504063a0952d2ed2200a061c02d1b19024e049802d005202ac08080c282ab0bfc0dc4101826a3634354800107c20f3c31a863b1b7e4f140808091259647ec6a340c3812600a40168d8d0d5200041f083cf015618d431d93c50186040404892cb1a8d040640180970201030e01480ab005a4f146df80930f5e3634354800107c20f3c31d938d22a2133c04894fd2596094c061410187da040467d402d805202ac0168029265e44fc09a8103002e37043a08dbf278a54743ed8793008e076464c905e805b1f6c014802d0156137c2de836f02aa409404b8b730bda2d620aac5690c6a05540b8809716e62df45c78621128647220aac63502aa18dc8ab8b7b16e22d5c5c486210eea1d4c92d415592a6256440788110c425072080c0010c6a055a061c743060e1192016c0930c6e18e401487350e5e00dc055976f0fb616f41b787410c6a00b4061813d204a025c5b98b8516fa2e3c5ac91c9128244aca588b670b46087466e94d9035652f4a5a40c3806e40943ed87410bba011c66081d8805b024c01480ab00020f8431a9025012e00b2049c7ab005100de3d78028805b375c5be402980020f8404987df005200b40618101141a00dc65541018e8601940804037805a00a404987df0186335c01b40c3805a00a404987df00020f8435b86a901864e4c65880650c56283424f8ba68187024c3ef80c31a7e00b435c8a0d03de11ec354949304b61f6c1c9800d1005030e3ed802d005200de00083e10d6e1aa465c9628805b024c01687df0e860c14a5b8cfc805b00b401480930fbe00dca408a0d03ea33f201bc7db2a2217742ec909d09220e52016c0930fbe1d0c0168305296e037c577402d8052024c3ef8671005a0dbc3ef867100020f843a186a90c6e339c26f8a0d087e01840fd8a3f2c0e2dc45b98aef01221ba460d8b76805b1d0c31a87db2a222dbc4c685d916ee1ecc65e402981261f7c0168037141a030c00083e10d52018421f8a3f00ca47ec04987df006e28340fa81ef03a634fc0008743060e36246ad8d731af6521c6ba8d791aee109441982a50051030e8a8809104f100de016800107c232aa016c155005a00dc04987430fbe28340fa830303de414c9bd403781261f7c01b80c31b6e049e048800107c21adc35496288187024c01b802d02aa1d0c31a863b268601761819053179d00de016809329a500b604981550fb600b43a08c9b008e334c4e5402d8fb600b447a85dc805b1f6c00083e10d6e1aa4b14809302aa1f6c02e839705aa1f7ca4981dd0186108c093878f000200b4a6a8d57006e207443a83391af501760c1809302aa1f7ca4984230186077435c86a904b6017484e87db1991060e0aa872f0e6a1cec0cb405d843e024c3ed81550fbe524c1b785bd0ce2049c000802d0c6a2ddc5b7898b0d9a1d4cba388171092301416a805d033a2c1c0c28183073a50ca602c63516de2ddc3a986cd0c6e2dc4829836f0e86272c88783911a0a20dc0b8415582aa024ca6980930fbe36dc04987df0e860c14a5b80df0d720dac0488d7d19c2309c1ba8c04805336246ad8d7319c200a20aac0930fbe1ae435487db1a12283469f847b03ea096c04981550fbd34263ed800107c21adc3548d092c5111966c2948708c934263a1872f0e821cd404987db0bb25c3c660880299fb1d0c1838ce1293d33de6ba8dd71aa22aea66cd0db000218d466c4cab879e2e9ea408ba6812732ac3d680928457000431a8d4f1b3208ac6e540939b12356c0498d9299eb1ae435494b9302133ce28f85251ac9339e00083e1079e2e9a671c00107c21adc31a86a90c76330c9a18d6f093e5ffa661cd7d0d721d0c1b5800107c218d41848ff90122375ca704ba7800218d45d38b4291eb1cd439788f503b132fe00083e10d5218ec0f992ca818736140618d7883bb32fc66181dd1b2d049e0938d888847000421184251bb5338600083e122f132f665e839099bb1cd489c4c99812204a464c4cd99aea35f46a58e471b2504060fa810099af1d0c31a863b01225004a3f810186060402669c7df1a36283223dc49108f5332664d8c9990061fe464c43958d721d0c3548d3f141a43ac0fd81f5197a0e52662d80f01225322660c6b90e861fe41b68cf4824f049c6bd4cbf9986369a65ec6b70c7618e40a58a6e997332c431541558e8618d431d940102a9230e12288c2996f34cc5ba4cb1802201440814cad82a24e2c8484007800e02542ed88010c1604a2346c05500a61a32326c78d0c9a154c8464c9f8b5a4c5264cc7872119325e5ef85d68ab315642a989f8811f185404786168dcb1b9474a41599d7a38840ac8e9683db07b41944c95810a16bc0a74c8f9e1e3d6c74c47338e6651aca754c8b892213ca63dc6370f7e11649914c5d81c6) (q (ReplayFast.packedGroup 6 0xefe000886a872b000483a43658002370a19cc0012ab10cbe0008a74865b00049f1432780025a22191c0012b5d0bf600082fc862f00044fc431580025342183c001269d0c0e00094f4860300049cd42fb80020bea17fc00106290bde000908a85eb00042aa40eb800203aa174c00128090b6e000887285a300049f242a580024f0213cc0010d310966000849884ab0004196425380020952128c00120cd08b60008a388457000484942298002426a10ec0012199084e00086c083f700043a341f587de0f5a0f7c0010f8236a20f0c3751bc9077e00082e883bb1f948ab877516ad076e543823483b31c54aef401b8036008422e8a2c83af03a491f94450231074e000923f2a0106e602f811883570b0c195419d8ede19dc462865a83271dbc0b8418580021f044fc921c8307453c00080c7064d042664d8109020e30e402f80170a265e0417a41718dd247020afd6431e85055e22c96ec82ab00041df413ba79e5f1ca8195bc80d701ac09d816302d6386a09dc06b1d9a057c718406b9e4601ac760413585462d22099c4d3137a1bfc544412b80020c8a093c0011f6d048e000944082370a3c1db41158002169c71f41018dd61bdc59b40fb849a587a079d70b160103b61b88bd881cb17045e840df83c214da068c6f903bd027e4d59136813b17cc0c940938b7e0b4201cc5bf007100a639b802880071bbc00140918e6e03b2032c5d30e7101763ad82da80731d643f3402d86ea305a014c5130425001e2fa8fda80070e6c852400182ee000402880550052163c02e4001800e00041f08065079e00b421e802907d200040488d93084e00b400383e100ca0f3c21e80d10052356c2c78525027604bc6bd80031ad6079c01c40919a7a00b2032c0d100ca00a431a8637196e03942e5888280cb00b401492b31b2600a467f402d800e00a400083e10c6a1aa431b872f012632dc03283010122037c2e685bf0a3e00b43159151013a1f8404f8d9d16c5027601486350c6e34c468386751a5102460008007005218dc31a8093196e52046f188830ad6148cbca8d670052326c25d8b5a80cb00a431b8635012632dc06880e50b961704079806519de19d46784065800e024c0688065005218dc31a8cb701ca000423780912902454404e8d4a81e700a45a540e5a99600a45924065805218dc31a8cb7140e01942e78b4c81bf220c04940d1800e3632049c1551b25019601486350c6e311a003c00700a20154014858f000e017669580290d1a011402086350c6e26044ce8991132a19d418b400781f6001c032874302ae02446b7809302e20172049c00702ae02446b780fb00ca1d0c02e800702ae0244032813301a25d240ec85d6806f3dcc159400782ee00dc3ed8091000e53240aa806501263362003c0df02aa001c014909d2132364a06fc065000e00a439a87410b0e0fa42198c9b0acd034603280070d6e1d0409a403782ee034401b815500ca001c014880101261ae4354825d0c6a365411596af14c500de014806501a218d401b880101be0bfc61b40df8d62001c06886a90d72096c21040d180ca1d04003862b008d01960bb800700ca039408080d102ae02446b7898901e6037c014812681e702444c48d6f005218d431b81710246427465b8c210b01034603280d1000e03943ed810100521cd435880f302561fec4004101805200041f087350d621adc3a086371ba234fc6d7909d03b210d45ba811519f223b42ae84d3107633942008cca81cb001c03286350c764d0c07281550e860c2400083e1198a04040148123213a0b72072c065019a18d431d9343000e00a439a874304921f6c400839707260c1c96c964481a302440ab406581f60554014806502360244403406581f605540724007800e01940688ca126d22f3a032c0fb02aa001c014874300ca055c0488d6f299246fc1818c431b9636846e398031aa905c604891be80cb05c407d80070e8601940488d6f00ba03ec0328007012235bc0b8815502665d2466c406582e20194003802903b6326c3a18735065e601c4e5417181f60554003802902e2055c0488d6f131253248df80df024f310c5558dcb1b4208b46aa40d581aa049a0b8c00701f605540b880911ade33640488d6f2ae6330a0b8c00701f605540b8410181be04020b8d51119c5049e21e8a6c81e700041f086b90e860e5c0c78715024e40da003c17702e2001c0aa87db01260392003c177000d0196315806481cb1ae4354825900020f8431a8cf680cb076407940078052001c0b881db29a61d0c35c83650d5251ec12c8a631af9001e0b8815500521ae40ed913f00ca001ca88818e800f00a40ed81710d721aa4003862b04b5019600083e10e6a1d0439d86350e5e0bfc818806501c9001e01487350d721d0c354836d07220bfc12d8007065105c60ab80fb012200a431a86370d0e05c408dc7430c6a18ec08d81b882e300a435c87430d520c2412c8c431b76372c6d0934104522aaa07dc02901f5055e014880682ab00a4a5d4135a72616ea093c1f70e6a1d043a1873b0e5e0c4c99c8a4a823732fc1824093a8f6534a01bc2f719e900a60bb8028805b33cc0004029806e464404980370e8600b40aa83030052046c09a86350c764d0c3548127137e4e4c00083e10d6e1aa4251825082ab046c8298154824f00a408d8037012600b409341558126) (ReplayFast.packedGroup 6 0x2c7447c86c92cea208c86e867107fa5b9c5b844eb8dd6263428588751dc20af41b785b92bda04f44fb8b06837f18143038b53205a2cc20a0c2dd147e2d843fe8b7316f217541d2978512b6204c0a0836f20da2c1c1c4966b157105062ea8b79074a5e144a990fd12ae23dc43386eb16c2262c4c3872d08c61b7c50689bf168634940a0813f0b7a466c2818b310b2a113c35186950896458456a82a32c2e3054b92826f0ce202f427581bd149a22d45b881bf10151cb62ea8b79074a2d8458e872d168528fe5b0813d05ba1ff45b98b790baa0e94bc2895321fa28fc5068b1d10562d0a506c6df137e28345a14a3f874a5e144ab88f70dd61d7c0a887bb06de0e2494a835b15720a9c7f289b10ce21e04198896506021ec4afe832894731c0cba04253870e20d4370963b2c7a47341294a258052196a50dc7f91da5283e7de87c8941b16f496d4a0b8b4e053a4fcc70507665d6440349cb873e1f9a2afd1250abd15961da8a7285eb0bd42b2492b887e017c49589351ffa130410949bd9636050c57e47dda9ee02ac6df43f387e61f74a884665886a30443328ba4937753f415294d493570b0c0fd40b9817238c24cdc1ff0542099a4c9c76314fa2964400c399100126468e783571e2d26260a18b0a92eb0df44ba8af886230c442b0496b819a230a4b3c3a12db1259605592be92ab1b8c12a825e929f19dc3398c8292870dd460797ae87e7168c1f9877b0efe184a481c39b18920bc247ac9bb105e382a237c46f0609150e2a18096918b0ed49f048838146270a43ac77f084921ce8258143073a30fc7e5486b957232cc577455186ea154241dc6cb054e03fe42f88f701fd20e60cd8f5e90670a9c557481d8faa049a0d7d08f008a06ba400c13d08e51f9e1b9966a8fcb381c800966a8fbf140c2f28bbe8f9f13cc34746e790f2203c60c82f08d4b080c15f837717ed1a7e316867b0d49040656a8ac902022b7c1ba86e712821a7a373cac902022b7c1ba837915a60a1c570839f15aa3ffc825910b26b22b642f585ef15a21e24566410186f22b4c564828715c20e7c56a81010ec611ec56887750bd61fa44ad88130dce2b2c2e9902719660dbc554966b15b51b9e1438ae115aa0de4569810108f62b443ba8ac9073e17ac3f48955117a0b0c99a86e7071632cc56785bd0a023fec41c8ad68dcf0a1c5708ac90dce2aa2080c37915a60a1c570823515922b1c567851715ba1d7c0808aa9071a409c56586e784622b6a080c37915a61efc1438ae115922b3c28b8add0ebe4cd456a839f06e20afcbdc8ad10a161e340fd82cf0dc204042de85d315961f3c09e85a3069645cc4ad86e722161fac56c85ef0abe2b32373c7bf046a1b9c31d47cf86f22b4c1438ae115aa2b248158acd05222394821410186f22b4c3df828715c22b24567851715ba1d7c99a8ad5073e0dc415f97b915a2142c3c681fb059e282c11a89652f9240b453f80ab0202177c4fb8177076e04f432986c30b710de6564828715c20e7c56a8acf028611ca143c3790ff20a1c5698235159205443e6c1430f8b0e747004379850e2b4c56a8235159205440a181770bce3b32143c7c506f21f3456f8ad515924cd456785cd24ea0e742f68ad108f64cc41438ac68f8b0de43e68adf15aa2b2499a85df1fa249d21bccad50ad20de43e28ad086f31f3423d860b15be2b245638379057e2b5411a9335072205dc1ce84391e3216f42f892492d222b323e6c7fd15ba1f34568847b2e6e1f7c9b287ce8fbf2b74563833715920dc456d911915962b54567922d29ee172ca668c788f9f1ff456e87cd15a211ec5638337159214ec0bb839d1e0e0c4c78f47cd95b61ff456e8ad5159214bc2b880970f9a1fe40bb839d1e3d1f363e68adb0a5e025c56a87fd15ba15c494f47cd8bda2b523e2c56b159d1ece2728136850f04f414347a597b6139c2728c908f2716b4346475396f217045b646d58daa1f223a3c6ed21fd1d0e5b38b9120da2c3207fc9d1032a03fa3a0c6a70db21f64bbf83088e7b0e0492a82a7223d151e10885468917122c23e82128e775c1458947398f021d8c31b93f48e6b18dc6d840078802001a397c4ff2d9d17fe2ff872d8e5a2422295c1430eaa0afc1bc87cf00122504351852a8e5b237c4ac97848df31dfc52a83168def0a8c7d846c1ab262b1229acafd12122c02299c781032d11862d490f308c114c629985310a691566b2f801a800300042ac464d8002193235dc001192d06ee00081ba8d73000460640fd800203f235bc00114a11ac600087a48d5300043e246998002259a096c00102591a3600087cc8533000414c41a580020692343c0011969033e00080ce8ceb0004a1c465b80025f5231dc0011f3d09d6000827487e700041f94639800238fa31bc0012a0118d6000962c8c570004796462180024d6a11fc001047d08f6000823c8beb000473d458f80023e8226dc00109b516260008e348b0300047014567800235822aec0011a01032e00080ca8aab000439e453780022c9a269c00113251346000894e897700044cd44b5800225aa24cc00109a112460008a0e848f0004123431980020c62241c00114491036000840c88f700045ef446f80021cb204cc0010131119600084b488670004481442580025a3a211c0011f051086000910487db0004b5043e980022e7a1e7c0012ac9))) (q (ReplayFast.packedGroup 6 0x1e1c13c83b125ae5abc1718c9e924708ac911400f801e248a2a7c00f0a9d25c6007899292df003c5124547801e151a37cc00f0df1156600785588037003c00d40d5801e03524b4c00f151d027e007809e81b7003c06d4963801e30d22c7c00f0b1d25860078a84868f003c1a34925801e258a486c00f15211da600787688867003c2194881801e2a2a438c00f22bd20c60078a828fff003c540471f801e275237ac00f14fd1bc60078a7c8223003c0884697801e2492073c00f01cd1276007890c8053003c014432f801e0cba164c00f05910fd60078a7087b7003c5374383801e297a1a0c00f10e10b8e00786968563003c52e422d801e1c7a0d9c00f14b106ae0078a5682fb003c52a417b801e293a0b9c00f148905660078a3c8243003c1164105801e28da02ac00f1469014e0078a3280a3003c518404f801e28b2011c00f0045011661693d48087114c10940419dfa048477b403f87120daa00ac6eb1b55004e0ff86f480231db493e400f80a2013c0b98105001e269c1d8898a801f004401f800f0b7a26644c68013037e25c2009c17d1342004c4c6800f0b7a04141cc8051009e014c02a85d3130a25f465885e5043227642398503242a237c4a9813d0b2a529c43c86a3069258ac4b7401382fa26844cc800f0b7a04141cc8051009e004c029805512c20aec153898d037e25c42e989851962276490a895b294e06cc409837d29520b8a007c17d134226643af804f001e00540298055137e51c4be486df12c2417c15d897107ea13f41c1403f820a00fc4b783b1100900fe1a1898b100900460828011001e41940be89a1106205644ce8043007e0e343fe817d13421b844b7836f020a01144d383b7041605e44ca87730de222044c2832712f210044c080ab137100fe082817d13420e241d78961009e00fc020805302020ac414f83da808705644ce804300821e0419d81aa82b3010401f8db1020a05643fc89a682b305f44d08159070e25bc020803f1b62177c1b7810507321f8c98b895312b21f6c43c881111b2261423d8981131a05ec2b8974c82b31e3c028804f007e01040298055294e0d0419b8158820b01440278173093a0044007803f0082041224ec99902fa26847d9804f00a205cc01f804100a6258415d82a7005d05f64cc89b102fa269c1d2978512a6203c24e896f0aa225f224ec49d133226c40be89a7074a5e144a9880f275225a4027805102e600fc02080532c7a258415d82a707b512760be87c30ffe26644d889a7074a5e144a9880f275225a424e8763239a16b4091449d933226c40be89a7074a5e144a9880f275225a4027805102e61f0c0218011001e00fc0208f231b621ffc0a68361067612724d8c17d134e17cc4c64831808a00fc020883082fb2664028804f02fa26c408082a3009e014c028817d13620ae401f8041138e1fe438949c780a2013c0be803f008200ba4d8c043007e1c145f1898b8022003c01f8041029a07243fc8db0930f1bb4b5c49518f0615b245ac2a3020118667cc86191f351f264e38ef88c3318647cb471985461c62392c44f11691c661ba86c70f721bbc103839b0e4a1f2438c871d12060bc4051887d11ee241cb92844321b11c9610386ef0f7225244a0886711ee412caa897250e4a028c26f966492471d8c53881fa841b1b8c106821291f3139c2238fec916b1b8c109454f8dc6084c108854e90d7099c58548238d92139c54a94948e3733a438d472d8bda3d0a38dcb110c370dfc1ba8ae28c0f179c808460589ca1bb44f644eb8dd213946b8911488d7179446e89571d1616520d6c5c30286179c82d846b0359058e224816288d7237c4a592fe82c70dd40a18873073a25044a897af10fe1c6c235415d82c6057475641e383c6079c387441b8f1a347c21942d990f23e92118c7f91e3906fe2738492835f01f47114141931a050416e8231160e28940a08231160e06fc16c912914d62de416e8b730dd60e942758b530fda255c47b875f204e2c74364898d15aa5db4b0b8b310ce2196c38f8513150606bc2d39471124108c65358b7902820b745b986eb074a13ac5a987ed12ae23dc43389530eea06fc3af9027163a1b241188ab91686186c577841b15aa5db4b0b8003166219c40de93eb149a248220dca6b16f213ac5a9877502820b745b986eb074a1fb44a981bf0ebe409c58e823115722d0c30d8aef0c0a255c45988f70c0e082c517958f13ca106a275c14105ba1d7c43a847b05b22dcc57784eb0d222b52275c1bf05b2050416e8b7314d62de4167898d0ebe409c58e823115720b344ea922902ee563c47c84f31e250b661658b06837f1f543ed814105ba1ff45b98b79074a06fcbc2895312b6204c2758b530eea2d0c16c8b071396186c43542d98e5a1f6c0a082dd0ffa2dcc3ea8b79074a06fc275978512ae22cc47b8b530c0e0b6437587d906de26341c48a3d09222ae463d88228e5b1f6c0a082dd0ffa2dcc3ea8b79074a06fc275978512ae22cc47b8b530c0e0b644a988790dd61f641b7813d0e5a2c1c1c486b909222ae437f88238202439c49081ff10750b665bc8b530eea0e940df978512a621e43da86eb06de185caa385b3027a13fc5a1872d160e0e1c1c4835715de30e455c8dcd1d0a1d74153892305b226c2396c50925062bbc1c58ab88d2b1ae431d460796e61acc22c84531662) (q (ReplayFast.packedGroup 6 0x31e5828aff23362c02056c7bb07160b0c05688050a861e0419d92eb193614dc17b921928fa1512018c00b006102b63c587bb0ec60e2c161854307d2201464d853704560bec17e8423034a5bec49a832b2d56014433186b680631eec59e88050ebe1e040a084e5169e00c45af85e90ad604dc5b685d3204e32cc4fd8afb032e2c4c3ae82bf0f72031c5c583d9015a2b84151825d0fba4f14bf682b900ca093c617425daec228643388de91705031e280862f0eee231a018cb4f100a1e043af86e10f7600c40638cb3137e065c1b7804d13f62c4c6598afb057e050459e86e10f7605dc2f88bed039207d424d8b6c83eb114c915850b082a04ac2b141c9a7223c7c2908e58818f2d3c59e814109ca031a018cb4f167a20140a084e50062031e2de85d316da385c4c14031828213943af86e1196627ec4df8afb1626013401880ad86621eb4acd84da80632c4c3768965143219c45c186c52f621c3408089152d5243f45b6873b2c71002e099803116f21eec19686e115c20a8c00585d319662bec34880a91625002e3dd832d15c20e845b685d5015a0e2410782cb06d620d44db813d169e16fc667920d25b62e542b588e10f02196c5af8841102605f40b683c7012a042c198800b17cd02b61db815116261cec3e240a987121ea2035c2dd0f361cfa030c17d03ea10ca018c1330f760cb4018820f136e20141658389041e0dac09e8fb30dc21eec3af8781137e409c18085bd029e02545f3829d26260bdc2a1865b09fe0e6408081410baa5e3452d895b15da2d045b288130eba0f141e382d7067900c6099844f0f760cb4402875f0f0205dc1db819102020504bc685f307460dbcbe490270062054419f87ad0f5e02a41bd81c9015a031c2788e490962184c26984cd0a9e158a018c7810f760cb41db875f0452115c0bb844f0dc25f2481381510152072412e86b50a8e01ac24483ef07a6279c26b8061067200c2035c8f107ae0944309806a84bb113c3dd832d0dc226dc12e41c985a2125c0e4806b0606184c2a983d70835097612f825d03e22a2486782b926da50ec1f787fe81531eec19686e1012a53ec10880a904be20640f8975288af1e044f843a388ce256a099c13307460cec40243a3874604cc1c48fb30732407c1988b2915960a8c0a0933b1c0d0e8e09983310dc22ca45728afd1952566c080820b064e41b458d437b839201ac82a8318826720143c0875f0dc21eec1bd813315c90dee4028b290282115c565875f162e0dec1c4820f059627ec32d836b0b4e175a1bdc3a315fa32a41bd899d193a1dcc2f28b1916421e2458d4457900a1e043af8b2902821b843dd820b0e0e563c193845b0886115c58d87ff0bca07ec27f8b170bae16fc3d489fb0b2a0dbc3378afc85f34d34be4413399660e2c16180dd0d3a1aec346965d034a326c11582fb0bae0be438f832b093a017c63b947d2626167c33186650c6a04ca2a1d215100913ae2f385f10bf9116e108845b0425127602a958e887720f447542e38dda139447742db89ce179c312890b12b90aeeb8f8d1d130d0a6e36484e72e4a512448e42938dd61794273931082c31db498b93470f2d0266b438b1701322d3c5a18b4b02c20a1c12cc78703b32ba4b948b010546312c559864f0d96274c5a281d9130e5954b1b8b2b0ce228e45a341d9866e247c40983c882c32d2c5748751066e1eec3828161093a0cb4105836501e62c045958b4109ca178c0ec829d076a23141498f9d168d076612c81d90d25096633886772f310766439891282c31c145a58ae90ea20cdc36f8ab30d960a9c0b08b0107660efc10a834706da110c229844f027a2d0459585e3130e245c48a88e321fa5adc2ce8b470e4257020b0cb4b15d205845594099ad0e2c5c36f87bb0ec62d2c5a7825915661b2c15382db12022c049b782030f0e0b0c04c87e1204e108c2de968516810266559890116020ed43c382030e0a0a9c58b8b430fb60b8c04c839d1f1902661618ab30d961d8c36f87bb0d12026417d871503b20aecaf897cb2e2a595c14d8b411656073c2758b4685c7240458087db04f2599c2a183b505861e1c3b18b430f760b8c344909705f61c54af8839d0ca50b8e55983b52cce0a9c5a1839d1f16187c3b38f890c1e45dc77942db84b22acc15386cb0ec62d0c36f828705660b6c77287e116020dbc627839b05c63e347c5861f2fb10b8e3fc81770f910b6e12c82b30fb60b8c3ed8ab3054e2c049b781771de109663b18b4316961eec659838b0b7a174c5a08253160209641438607168a4facaa9928d0362513ca9e843b0a8e45ac3c182da8c0f1b1433d96170c0e244a12cc705065a082c59582592a7a1bb4272944b168a06543a6867b11dd275635a87f72121271e1d0826685b30e743f3873d110e1c7416c49c5a5b20ecc1a049b98b7a45f42674175832a0c2c0ba95b68e4f23645a043ab86a21c9c1d592ba8ed344a42888769045a0f6a4d8c5c1088e139c7d549a7873a0f0c4e288868dcf0dd41cd82a30dce221c1e246e786ea1b9a3f3c39d0fcd094e3b18252934319c426dd3a5020102fe77e80bf1bfd094635a86af01920942097c12f09b5267615f837101a1266610783892b292656b7f9214932711ec30b498d8362108a4c5c32d020126063b18980930b1e144c0c2c3084925f62c3854a92f31b7c31d89de85c7) (ReplayFast.packedGroup 6 0x20a4276808b095a12a487f83d104020012092c5030b8a0f9450281250a4d08ae10182bf07ca307c76d889111e60ef4b4f42218a06080c15f89d7069e21f443f919f11be4074292859a82e305c45a441f58bce05bc77e417181320e24b5680990dc20e242c180310bad02660b881f50ffa02642318bfc83eb05c43fe817116822d0c0fa8b4b04b20de20fac17116862d045598b4b0132047428e8b3f0f0a4e7c96c8b2b0bbe18120b8cb4f2d0e05c45a28b41169e07d41108b430bca193c543888f06f108865a18b4f0db21d7c0fa8b410f76088458b83f12d1608ac2de89bf06ae1e0432d83010a2a053c05583a502ee01dc1e782970d560bb2115cb41169e08ac46f83a5043108ae5a08b4f027a17943af859709fe048a110c6eb088e04744d8846a83eb2d0440281f5169e0e1ca3885bd16860b14110813d09f208ac1cc96ff0a8508ae3dd8a5b09fe2eb43bf8b3e84430e1ca3885bd058a25841b3836b03fa085437b822109f22cfa110c39915661794bc2895711ee219c10c88cd0dd61b2c8738acf04422cfcaa8826f0eee1964282854083eb2d140b8cb4303ea1ff40fa8b4102e218f45dd82a704b60acc5f886ef03fe08ac652825d070e17ec64d854284bb2eec0ff86ef054e18f43db87bb1a0630a41be95a90ca2217443184491132247c666901d22ba26dc1f084df1cce42bc3ed952e84b705c431e89c11926340a0fac80501322d040fa8bb90d8a1edc231811d09ce111c28e8bb704b60acc37b8b990dde1a7c0fe83b12b2e540c62785d702ee1f3a12dcbb9273e13ac5d886252e5e57aa0fac1f512022d2c4e98ae883eb0a9c0fa86ef03fe0264115c6c50c5a1edc22395cb2d6107d61538bef0cf6274c5eb8763070e0b1404c811d088e14744568beb122a1e1424181b321fa1cba0b8cb41168607d433981710d8a5dc44ab88f70dd61eec5598b47054e0e944c396b104422cac58b8215136d088647b86f7130e04045598b47165607fc53b41f58dd61b14bc386eb283e1c3cb8c8b170dbe1bdc1538bb103c7113c24841718dd62d2c5f2867b12ae23dca0f8b170dbe118c2f286c50c5a1bac3da876d17ca1d3433d97910bee255c4a993610ae215e42bb83e1233e241447b90fd03c6191438695eb0d42137c274861f113a05c40fa84430896127c80394d5144e291c4af8a5283eb241c2ca82210a0e26cc80341d381d21ca209bc35f02f5015e02b9666823740ac81687d30fae188202bc05708c6046c09b81d30c1618a463141d380ae046c09b85df160e074c3068c6b18e615c42e0926c83a7046c62c8b0709c2015c08d81370fe2177c3828c6b03a622cc4968b0b03ea23a42b68c6283eb015c08d8137160e15c427085df0c4d074e02b811b026e2c1c2b885df11d6189a09bcb8d0ffa322208dc11b00ae2c443fe8b0e82372c1c27384630236182c306809709e605dc2c98f388237118c314811b0bbe2c1c5d18b410b821474630860f0c0a314a08dc11b0f1e201c58384ef026e14745718cb30b422c1209bc78f100e13bc08d87f1026e182c2d5890d180d04de23181368237118c08d8b030c1604de3148b0082372c1c27385df0ee215c40854057acce015c09b8c690da6177c307860b18ae31c450a8b4280af5c6c0e9811b08c6015c27985cf1fde05b63e185dc8237118c0e980570b9e07d4305811b0c4a05b462a41f5826e2c0a0e9c5cf026e599c306860f18d6319c273862502db5f044734137961a2c1c3e1816d15fe17b42e786d30e0a1ef427380e51aba56ac5828a63026e2c220b6cb07161a25fc580413788b23e5208ec5c10b8a2d0a08dc5cf2086239cbe08b048217402c94d862681e71e3c2c340c78c1e157a047c36f2cd501360a583da80770aa440d403188c6002c018803b0282013404781770455023e0a08fb30dc2174c22982f913be16ccad985130a8e273c0bb8bed154a0bb43ee89ea809b118c005804d018e174c04740c788c6002c30a404d80763ecc0268150815b2c14b8f8afe809b1b84231800b0062174c2c1836f0b5a114c09e85df00763ecc5f686172cbe5e141d1878d009a2564080883f2d5210542b1810b02d900ee09b83b70dc2118c0058031018e174c2c18453028204dc05687bb04160e5413a80f302360a2c0bb85f30076174c33f84532a8e04e423186e1043e1eec40285b324ba1d7c2898aa52e2a128c4f58c4d04b624d43248dbf03a638cc3e4811d02be37fc0f293be81e7118c06385d300165aa437081370f76185c3c6804d0faa07d2063c39908c600c40058e172f0a254c43c8137015a031c07987271601031e231800b006202b409b80c70b7a0e6470b978512a621e40a086e10f7616fc5978aed160a180428b850916a20d6409e878d0ebe26fc0cb8177011e0134b208e60826f0e2409b875f100904de231800b006202b43dd97c9204e16f44028781026e0e6412e820f05960dac174813d0c2a0c0427f81771c2e053cac89785012a4dcc4a98be70d3643f40a08597165e139479e425d826e118c0058031015a5f242de9027018f0e640a08e172f0a254c87e8879018e097459784e50925097612e80f311b10976281919b0b2a0974573413788c6002c01880ad2f9216f481386eb2b4604dc0a08e172f0a254c87e8879018e4c442728b2b165e2b9c281859504bb1a8c1a4422b8c2a027209bd5a317d9))))) (q (q (q (ReplayFast.packedGroup 6 0x8ae1628970844f080c0f7822715fd080e1d286eb06e6080c9be966a844f07bc59a819d0ce2136ca1e819d0ce207bc11182a7043e1f8c13182b310061d7c09381770baa337a111cb3925ee2e1a110cb3b25ee2e22100d329213e4ada0f7c6cb054e1f8c994895711ee261c0f2c1411005077610f8331067625d41e0419d874a1b2c15386a112263ffc48a880f1be25e1438b92550be606660a08b76828b4e9459041258dd250c2002cb83000a2db207bc5ed073a05dc787808d8ff23c62016cb59011a0664581802d02021b9c5ae402d96ba2d7c01682d9156900b65a98b5d0e0a05141ca802d0b862d42046c19916be03dc0cc8b5f16062d4c5ac878f011a2ad409284ef2cce067459684e503470e740bb8a3b09e608c20cec7bd065a116458c8b510b820b6a0ccc07316b1051e3818420824b04045ad92fb028e2bac3b1838b030e2c0c0928b19204e2cfc035973516a1049608092fb028e2bac0c38b030736081c3dc82a30dde1b24b58812512262d5c432862f033a29ec37d88f907fa028c59689fd16a1061e1c586e104a627541918870828f4becb948c4b160500b65ae86c7028e40ec01688af1292253414388f710262d4c0c387e71569061eb3385df0e0a1ef419682a5165a110c37684e5130e12cc14e8882828b2d740a2894b10222c640c3802d050e599c2ef8b5309ce18920c3d73d167d051e4a081458aa22cfa07bc7fd16b5023604680f6824b1bf43c1810105465ca41038a6115d6099c5ae888b117e32cc2de838b0f1e0b0c13c84ff078e0cc490c80dd16aa03d459f806b0e9a14a207bc7870202081c1cd87b9043e0dcc15980f7024a2d5c95e888b2db104961b986cb05465cb4b1b40f78d960a8c37787030dfa1fdc3fa8b2d16ae36b47c78677033a12bcae6408f82ee104a046d667011a03dc873808f123e1dbc4098b5709021f9c58140f7876a599c37686e9165a2d5c30689ff16a205443e68b02811f2d4c04690e7122e238c8c18b3e811b19c433b93a516ad01ce5a980718fc60234013895711ee023c58c86c909ce5c94080807100e5023e046802712b6204c3f1808f1606272c0188ab4811f0e94046802712b6204c2f987e302ee1b7c0188ab5054e023c80f85830566174c06cc6131df902365ae86c70be60e94bc28953101e4fa459f407396be1bac2f981dd12b6204c4ac881112a621e44ab88f716ae1eec0398ab50dc2082c04685bd0b060dbc1c48b0311b200c45a88b19064e139c279861728a102362f981bf0c4a2c64272832d165901ce8ae87e72572139c2728b0316aa2c6459686d903c501c65af8701004e255c47b87bb0dd64e940bc8671086a507c58c8f27054a439c55a40278be627ca004c821125e1e5a002c803001200140188b9080132bec562837d172200244018c0305662b140388afb004e2d3cb00819b0da218f43168b13046a2de45c586ef03fe456c2df80730ce22cf4526830b2a5e1f6c7aa40738f6e190a038c00915f6009c0388b91172e4ea44a488f7162608d4add8b9480e32bec0028b9100622e445ca89d315890026039800900e22bec80f838917222e2cb008ac480e7001400486df00e2078c10a87bb0e02084c22a8701042a0ebc45b4071804e2c4a004c02716262d3c0388b970d9a2cf42248a87203e04f41b7800880e307bc002405d8f6e11243a3402b910a1f9a013cb4f004e2bec56286a516f1009e5a7800515f62e4436280310b222e5c509852a800b2d3c0028b13165217141f284470a06009c57d875b041e00ac46e88db11be467c45e894b190e14b4172959f00ba2e5a015cb290056242202ec3890dc247f2015c5910ba90016594805d1172229400280710c822bec0cc863f00560afc013821f0eb6111c5a785030b8a15f450281250a4e11c406082e5085a269440b88250346022c039958c80e301744798b29190e2d3a02ecb29225622a45a74027800a2bec3ad862d0f6e009c5a7850300ba288c5108baf18a21b440cd82bf06ee080c06c814723be5e5c11981e501ee01c404680f9104e0bac4eb885310de21a40a2919f20962084323941b07c6202c31882650445051e1bb82bf03361b443ad885d10c2226443688110c8e0bac2918525286e32ea07bc20306ee0afc0cd86d10a061d6c40d880d104e211410080f7044208cc42e88591132162c825834f028e09cc1118647030e0f8c40442238cae071a110c071011908061018377057e066c368875b13ae1bcc0a3808c81b319f4663407186ee01c4226822080bb009c5a7800515f601745e68749176a03642c88bc1177a161206cc67125ee2f4c3398bd480bb1b3c0cd803918fe0ddc115402795f62d3c5948ac50336307c50088fd027a218cad481da800b2ca45a789a90bf22bec0028b4f0a06171453397950f6e140c50185c514ce1d6c22380d90182139c214918111e644ac41588fb1182281409283e501ee01c447e886309c620b4316857f11aa233c468889b104a022c0cd8027045e080441082c100ba10241e88809148229a4551912513c501768c088f30d8a0172100d1810afe235447986c50ef20176374954f04465892013c6c5044e0174aa78778800b2d3c594850315f61d6c31687b7088e0f942e286cf140626a48c08a6701b223cc47d84290c3a44ac460882b140a049403880f7151a001446985f90af500160608027113e) (q (ReplayFast.packedGroup 6 0x1c140cc96c715de4ea44a488f7120a467c3ab96ad189e1f043638b6f12420c2cbc193fb0e1e197c32e83e1053a0ff45a991e325464e7c1688e710bb238e2044c19916e601c45bc96c715de4ea44a488f710ce467c165820f07620db4b568c4f0f0e0504a7c82a30ce2201c0448b6f12421bf4b7393cf02ea3eb40de83a12b3209b419880a527ee075459883f30aae04a40a389b91d0502269d4894911ee53e433887c1175a4fdc19896b280e305044d7406f814e01ba02ec05d08c6177402e81dd08c601c45a684f30332281c100407183ba118c27980711686173c10040718ba2080202ec089088a077436484630f8604840df807109e60664118862d10f65c8caf58915122643f459f823504662d040b885e30b8201745808599068a3f1a119c785194e2ecc11942358f0a1f0c0cc85d70d76329c119c1d9020108c63e181990d9208c45a289ef0b962dec3c186fd0be210ec82142318f86066422286ed046501c60df807102421f0c04484450dda07740cc823116fe08cea3885bd1f5623ac82142318dda1b2431e823111ee1c34b9286711a8a4e9414342318f8606644758b4b0b96410a117c065158106fe038880482431f543ed812083470194559412180e21f0c04481dd08c613cc0cc81a3100a313c09081bf13f608bc2e585c1046200b42b8945c84632f245a0422f88c642aa0dfc805189e06fc7f49795156506fe3e181990b962aca090c805189e1f0c0cc821f054e04842a592a921c21862090c7d90f860664bb3891f10260a9c10f8c4f0bbe05dc34782b3024206fc302412182421f9c02b41bf8f8606642e085cb1681068e038880500e2022462781bf0f86066423184f300e2022422281dd045e2b046598af710460a1c27781a307aa3cfc5b441a3868605dc5e481a30a9508bebb3891f10261f9a0dfc7c303320dbc58789fb070e2bdc56082a72ece2454453885b037e477c4e88b7f032a5cac1f089c90413172c5a541bf95825d9c48e8811161e07fc143870507661f647f98b0f08c604841ea904282ab4e945794071811206fc3af81550fc21ff423184f30f8606642f886ed041201cc4ab88b311ee50fcbb6941f07fa0404338822f00e228745ce884a845f1f0c0cc875f0f761dfc05592bf045e05dc30a854a845f142ca2284d30ac508260df87fd08c613cc3e1819903ba05dc79d85cb169d06fe3e18199011217c43e181990ffa16f404481dd037e1f0c0cc85bd041222ac11742098b7a1b24aab823104122e0a118c5bd088a1f0c0cc86ed1f5608be475862484130f945a741558fae1b843e1808903ba118c27981990ffa05dc10487d90f8606643fe86d90dc21d7c3dd8f3b0b9605542f78b4e82ab1b24231822f01b61dfc2858c7d08da2a842b1942102a908be2b487af0c4e3a3c71642098112385c0b685c1050a1814562416d956e01945b6408982da2cec1178b39011203763fe8b3c8113077436486eb00e6255c47b808901ba2cd2044c1dd0d921bac0b68b3b045e2ce4039895711ee1c343388711053a5c9408088ab00ca2ac4370875f2f062ccc32583e101120e2457f839f02da2cec1178b3900ca2ac40ee807312ae22ac36488f72e4a04043758711053a1c34338875f0dc25e0c599864b07c202241c48aff06de4fac573867905560aa44ad881312a621e44bb897306921a8c104831f0116209c40d83350785022637089bf25d216f4044422fa03605b459d81dd045e08c41d88fb31562300448b90b5046a04041d08232846b00d464981bd2d962cd2119c2a703ba118c15984f31f1108c60b68b3b03ba1b2457f823102025c94b94891d123e2b9c4088813074e0dcc5588cb30b7a2cc431285ed088211ec596423195fe0e740ee846309e605dc1189666845f077423186eb0dde10ac59e82872cce120457f84f302ee0e741184227acce0a1a0b6c1dd08c613cc59885cf02da08060bb8f3a833b06749d441dd88c639c20cec9411ffe01ca06ec70d2e4a2682050c7e317d90266348810080e71bac1d293291c0e1fb40398b310dd60e943f585df2216381c2af8b7080cb0e940328885045e3ffc703819880cb07bc03983a50dd61fb403283a5054e0e041e2406592ae219c42f8065074a07bc0ce8671287a0a9c10f8b9313960774588809901425d84b7d8761072e2be44ba8b81203e089a050c7c1025d026616587810656276c0de83af121e0402032c233033a19c410087c3074a07bc36582a7043e1bac0cc85f31c0e01c43f3966b078e255c3ba836f066223dc00a947101ba5ac426f85bd24fe0284580809900ca2c5a119c2010f860e940f7821f033201c4b35836f28e216f493f864e84030804111814084035a1c3dd83a5033a19c4153836f06fa080416183c706625bec3c0846e840306743388af10ce62bcc3be84db074a1bac0f78aeb0fda255c36582a703fe08044e386ff15cd089e15b810083df1f8c40287e3054e067433883a503de19cc885895b1026200c3dd87730efe1d7c0a0966b078e0dbc1be83310f6215a429b927d01ba16f4a388af084431f8c101c7c3100507be0f7819d0ce2089c97b820304420e041118b70845f1bac4438885101e3ffcbde925484470e943f2420384060674338822725ee2c2ca1e81ef04461dfc1d282a70dd61d7c0a08e0712ae256c47b88132d6259ac590836f06fa409c5798b4716ca) (ReplayFast.packedGroup 6 0x1941cf8aab02ce170414941678006002a075c073217240ea049c06115da000c57d82c700e1018601a845900062bec0308af915ea01cc03286eb12ae2aac47b958f020201c415196b1001501863e18af500e22ba457c86c7006a000c57d93e9133e25045758fff0f124ffc579403580c200d457c800315f62bd40328031155500d6101800395d22bd400187e302ce161c57b80eb15c62bac038856b012600d440390d115e205d449c8af31022064c0bb85ed25823d0c2df860d15d9059e038800315d61ff457a8af90b9a5df44a58811258103ae038800315d60d0c0758af70ffa0e4467480f681d7000c3c7858715d601c42b5807100062bac0bb85ed073a3c7c6098f42800701c40018ae701d62bb42f18af502ce2be43638a1515d1059e57a800315ce03ac57687fd15ee435c57440eb81d62be40018ae70be205dc3058af5100e13940b3811328a223247308ae9091216f43aa85191e5d03ae001973700c32b9402e8af4800701840758aed00062b9457c85c915ea1b240f08ae3273e040403885e7053503ae03080030ffa2bdc3148ae88007018457a8aed2a061ef422780eb14d61b7c0018aab044e0a9c10ec1770bce41aa001c0eb0fc62bd43fe809315ee29ac0018ae915e65e540ba40eb80c22bd4576950307321ef457c978b15c6050c075832d040f1b9c08040eb955624645744061aa060e64815902d027a16f40758ae52e6e2be4574875500c2051c555873d15e9018657487bd15c62464555832d020201848b9894d0c364bc2075d78b01d6055638187850f7a046a075c4631811018657182070c360d32001c7030f7a1b8c22d844f043a2b8c1528101041a1e0c5308af901d624dc030891310ca000c0de910715d643445744061ac2e1b14578876515d243440308aea81d71ef42278703054a040410e8ae30f06298457c8a6b07360a8c377872503fa1b8c43388f704e21a4c0aa80a309be102c207841109b24cf42a38aeb012e1fe42fa80eb0ae21f420c9c7830dfa1b6453587650f7a2b9c02e86ed09ca435c5728aed08a6409cb9b821306de2bac0fe85e921a215b449b891710761a4c55582a3072a04020bac74f0dd22514af189371556219c48288f7032631041fe8ae502aa2b9c91b90d704662baa0aac7bd0e0610841968725089e2b8c08081fd07360a8c13890bd0d25024e57b86710cee024c0aa8100812719c457d8af70cee2bcc334867b15e20a8c1188ae90e9e201c535921321825e541f0950b02ea2b9c925809304675cdc576417582ea104411b8177012e3be2118caf70cee2bcc3388afb0f061bf433d8af12e82201a01ac23315f62bdc01a8949120a08c2119cafb02020a8c1d88101100e312c159808e806b1b1457d8af70e0a407c543803506de072c9d98af90fb21f5435c817303bd08c601a81bd039e5b2c579422784ea0aca100c101116a5b5a0eecf6b0f26184a0d5c371134d054e3a28768819f054c31d40cd819a033a026c053009906963e08be681bf109c06f40fd881a03f201cc6cf0071067635e825083331cdc4e241758f7626da0b4c2cf003a03a40f6416780ba2b920aec7310e8a1cdc0d583670b4e4c5203cc72b00f1056e0ae8eb51dae056c7dd415d82ba3b4c0b48e90801f0fd400781a502f9058e262858904a20c520a0c3151b49033e06784b504760952094c0512de904864b4892507720cb4a3a40a78ff6029619d864c80e32dcc0cc812100e22504bd78755168501c60f280a50f0a029c0388b07033226045b0905716850486038840303310296052807102820e4c5b9836f03ca025c0538b0703320b74b7d867102425dec08041218f7a0ed425085650e7204a40b3947c814b050403880a517962ae45a981e5014e1d8c5838b7302ee0a9c1ce81211662180c0b187f9132a201a0b1c7bd1f0a3eec34482b304fe1fcc31b8e22824301c45838b7303ca066438181210e32089a090c071160e0e740a080a5179607943068d2502a2286a052c1e500e22c1c0cc80a50242058c0a8817508060e7450d417596a6058c5b085f900e2054405281210332100c76b4163814e1d8c0f280a500e218342ac8163163a1c0c0a081991686596ca9985dd14f22dbc1f284031f7d058e22c860d0e061ef43718725041a116c2a382dd009e1dec180412183ca1c0c3de8071028204f4692860d2f025c1c2ac85130bba151c39240a596e62d4c02e8b31163a180c5b986ed03ca01c458381990806058c5b083650202250c05282a30e3a240a053c071160e029c0808aef057e06643ab931d16e61b1c1cd8a0e814f029c55c807102824c745778b0716e606640908c6d1282412c1ce8509027a34941b28b1d00ba18342ee9706824306645778b73033a2de2053c071160e2bbc15f8199205225048258fa480e30b740538071157204845b940a780e22ae45b980a702020a840a083b1056658441d08f7d189e0e5cb7d93a70ce23fda053c07115722dcc053812180ca2de2053d01f06de01c455c8b7302820664b338035090206f45b8808916ea1d2cb6594550da9022601a81cb2cce1c143c383af150e407c10a82cb0f820e5c3b1827909420cbc180905521e6008c3448f4480e30b2c3e08141041e01c45bc878707620db404481010e0a00d440381cb014e2eb40b98f94814f2dcc0a0807116f2022408089f909022dc43748035037a))) (q (ReplayFast.packedGroup 6 0x4865b48b410a2e2c1205fc677024902f605f80bc81ff017459240fd805212ac2d940fb85863ea40bc81cf05ea0242077c6cb06de03fa076c75f0efe1eec180805501da1d141778361030a0c8419240ed8efe1d7c07e87bb0602008c03b8055032e0bec17e842306421ec49c781a511ea20bc2eb892b0251009e3fe8371057e0b545b381770686009c70b86151e320e340188272804f1e043af839d0686009c39d816d0baa0a440188133110a239448984e7283e0f0c7048626804f05dc1a18151073a0d2c75f9173071a1f6c4ad803102663b2c013875280f32d8c5b4833706e20e74b9880ed078604045b6888911c6207c5b280792ccd037e1b7947101be0df46188af70cf630ca06fcbc317362f1206ad23b2651007600e80170602013a066cf1322ce3bc2060c187100902fe3a282cd01de1bd205ec78d084902ee02b810081731d8c5e440b78e0a42fa058c1350201026e77980819dfa05ac70f4075858a2a6a02dc3232b22163a025c2b304021c4a024c05b009202f46c882d08093012c0248eed00b602dc6c880810d4e1ad40a08e3101763bf40f582b88097012c0248eed00b6364410580751c6202ec1578efc80eb0a3412a94fc80970124776805b1b22012c71880bb1dfa07ac1578a988097535402d404980ea38c405d8efd00920acc03a8e3101763bf402d8049009609ac79197f31e323644090896b1dd202dc04d8f0b05be087c126823b14121954bed846504aa1fdc612409b83ee0ae2025c04900ea38c405d8efd00b602dc461804900ea38c405d8efd00b604847a580b71dd20704428884900963cbc320957b0342087c16a82b51fa6211c8e8404b9dd2070442b889510a2212403a8e3101763bf402d848d01f602dc02d8a9f094e10dc2468ee900ea38c405d8efd0242012c6c8809b21123cd4bed83cb0809026e2aa86b1043e53cc31e819e809302c4785809b04c601d471880bb1dfa016c02480b701021c1c54f8f2f038e215c45180b92fda3d0a05cc05b02423d2c3c880df2a6a3ba2058c0751c6202ec77e805b1b22033403a8e3101763bf40fb826300b604847a580b70d4e1c1c0588f3519162a7c79780b9038605fc0c08ee9048a4b2a05cc851109e0f3406a8f4300b604847a5804b1e8e147c8df83eb048a190477440b18e0e02dc27d409b824202dcbed8081097a13ea040c0751c6202ec77e805b1b22033203ac05b1a0a020402d8075016e364404d808100b6364435f89ba8103560c02dc0b1100a02c40908dff0172030479e805b010202fc6c88fad030612e46c884c5048e3d2c40390c1046902c66ff80b901823cf402d84bf017e3644058877b030612e426294a3048e18ac13f819d12aa55fc871418389e61b8c0c140b1824237fc05c80c11e7a016c25f808101623bb4bed80bf1b222e1440186e10472160c13b84b92b1e55fc01893ca84ef13cc9d5847f060d08e63708d9104720c5401884f281631df433640819bfe02e405f80b703d62a4a02dcdff0172016c04080b701823cf425c80b104c6364435680bf0d66159c77681210096012425f84f31cbe3cd4bed846308fa11fc7a18f2f1e8e0f3428f83e72702225a02dc0bf056637fc0608f3d017202fc6c8826304f60a0c13b83071dda459c6ff80b901823cf425f8f35017e04847a58d9108c6122c24786db1e5e3d1c1e6828f087a3d0c28f805b112e21540e1817f0302373c774428f9bfe02e40608f3d097e3cd409097db017e3d2c0249473094e549ca6f4121851e048477e80bf0176535471842af84fa0332147c28f1c6202ec77e8121855e3644090428f858202fc6828d91016e0abc16080bf058e082c16b8255051e36e216bc2c1017e02dca3b42c7841601d46c882c70137095404d42c78e024182160c2af1b220b0437182c7062a060a163c2af29da0e0a160cd91055e0e0ca7684f70972131445081f9087e3e44252827b12d10abe6c88f3d018237fc16082c7055e02f4141868704920934122827700ea02dc3f78cae858f02f479e80c129aa37fa160cf3d018237fc15781f9216102f679e80bd1c610ade1808a0b062d0aae067836305430f3c702821285371e7c14bc7af08dd0a4e82388e8842f19ec3a69183042e2af449882bd032a22ecb4b8308850f19c44a78892850b0c6c0384273963601745b3427188be008a114c76d2f2a1f7a03cc7830f7a0ed40bc81cf274a57247da807926c608a4a95426f866e5864806413187763c52069c0d302624174182421b8436008a136c3a1020100ee01d882684cf00a40914155a88e0552132c61f0a422d0a12ec1cf127e25ea12dd155076d09663a2831084a7235c68a4251ad5a06944014237a08a0f6c2d395b2846b3514a618b8c846748bc90f8c3b00c63d5a118c151262a0ba20f0c0e318ba28aa0c9c68d000505d65b38065156d059e0f1810081530acc835407393b2254c43c821911be0eaa001c07100c2024c5738aed00062bec57485bf2b8e2bd446f895900e5024e038800315f6018457680930b7a2ba42ec850306a22b8c1d28473027a2664555806515e9024e038809315c62bd40308aed00062bec0548af90b86059c38b87730eea50545798aeb128244947ff978d0201059e0018afb01262b8c0548af900c22bb480a8ae881532bd40018afb00ca2aac37080a881272bd40018afb00c22bb4038809315f2) (q (ReplayFast.packedGroup 6 0x1fe0ae865a809f055403d860d0ffa161c16e8703001611643dd8177009e21dcb1985590f0e1f5c3e987db0426007478a85471ff1013e306807b0ba61c0c3b1817702aa11643dd87d70fb6084c041978105921cdc211818b009e01fc26c8c770e69020e03d85a704f101ee816800b08b21eec03d80d1245603342db85b30272144c011808300fa036cac7870702ae41344bc916708623d1412d826881b705dc1db81911e46018465982b31de6593c2f98c02819b002c066811b19660182066c45901b616e43a280d1001601ec4028177205a06440cb80df0fb2033208dc45901b616e43a280d1001601ec4028177205a018406687d901be0edc15982011de5037e22c87070221036e005807b100a40b40ee8060819b1eec06640d180f640b4005817700c220143dd8387058a033614d80da80f71834b1997690a261cdc3a28731205a1ff42c382dd08b218342db87030f7605dc0a680cf12f2152c03e86e10fb231dc4fe843905f610c47fc874104d1002e0058009171a1ff403d40bf8682196a05ec7db0b6d01ee0058009171a1d7c0bb8071172201ec05e8b592056182443a8361013902f60388b91074a17cc0048b8d0ebe1dd43f4895b1026048c4b780bd0402171c55f407b80e20e942f9800b00122e3422c87bb161a0dc415f80d10202563c3838781157e405c08d9173005a256c986404397222c345218b48801706943af81a3001602fc02180bd0cb5010e0388177008608041598efd024e17cc2f68b5e8087116410a84910e0e010c36c87d70fb2049403d8a79205a036c2368dbf2fba13f205fc00b034601c40bb82d508b202fcac7933f071a4ddc78c81250be6139c56282a7019902fe08083b70d220274589400b8c1206943af81a308b2037cac7800b017e27ea005c1010d2201c40168b131602156c00540df8c1201c40d2875f02ee068c16a80df267e00b41c69027024a139c06682a7158a156c55940df8c1201c40d2875f02ee11643dd80df02020804159808f024608b42d685130b3e1f641aa8ebb0932084c1c784c12bfa1a3a06fc609034a1d7c0bb81a305aa11643dd821509221c1c02186d90fae1f6406f80db045a1eac3d7879f278a5ccc8188c74834b20140d1c00902aa183404b87fd02ee068616e806b0e5a2d6a0cfc32906560edc1449574833b06540cbc3a5073a302a0cac009030506168a2821b06d9060e1d2839d1919059e2e785cd162d05862738184826f0dbc09b816115761f8c0df8031163d05861d282a704460f1466d93bd110904de0328abb07122c240328abb06de41b45b184592b1e01c42f9888f0201042e4ac97e282131b64084950b17fd0426341866d28ca430207bc77f0ebe1eec1db812b061a3de42b197a5257d037e0bb875f0f76065c0848c390e6e36f205fc5a3133102f64fd85a7133102b605e95fc80131e3c00482dc80f3080477e4009866e02fc004901b00f2177c305860f015a2d040b88161160102b6bca810b02025cc407b8889110e223487e8811015a312c06f410b8216058486b8ccf2da22bfa085cb2f09ca189c08588e90ede238c5b296df0f3101e616a878f2036002405f81770f0a1eec0b381830bce11045a080790e06540c31486d90eca113c1098137160a599cb98810083071e3c785922d2cce3d0c080979503b1059eb9b815509e639c402e94510be22c5206fc8e30f3219c4805872310da1d443c782d52eea01e436c87652182463c0ca85bd01be0b9a07bc3a12da502fe004901b012e0cdc05f85710ee217b4806810b126e24e449d84df09ce13948cf88111026497c0c185bd033a03dc1b794711576501c1f08ab1155e1b7c8a040f781ee406c0048097066e02fc2b885ed0ee2042c27384e5033a403449d88130306259c13788330dbe059c55840f780120cdc05f900d1276204c16a901b012e15c42f687710216139c272819d03062ab41c68ff901ed06763dd81771e861fe46258f1f073a0e8457e898b15fd02fe016901b189602fc3b7876b066e002480d8ab516ae1b2c0c18c930dfa222c08083a1133506162f385c1102a477205fc3370012406c625875105aa2ad415386cb13a6060c05f8b5511122d5c47186fd0f06404cba0418386fa0a9c1e44009a0361e3c16a8337030a4c2c9168183001216440b0819f1e8201162df8b488013068480d818505aa1e3c985878f05aa48b46c38d8b03063d046e283370ea22d246118b672cfa3974b9b851b16b21dc42f6800902163d0c15f84df0fea2c34022804283071e3c16a8337033a06843ed87d303062d9c1b8869716190686bca8b48833b1e3c16a922d066e16440b0819d033f5e540b88b00833b0cdc0b085e71e8605bc5864185866e406c3c781850b7a05dc5a487952f2a0dc40ce8b0d0bce05bc785419d8b7a05dc5b387951e0e174c1b8858729ee533459197cf02aa182c7379450830b406c19b878f02ee2d2478497952cfa16fc7838b672e6e161a0aac155205a1f4c2c041839e0248b478a416186e2050c1ce8dec80f301e458281830fc62da419b85d5074a05840b8418396da312c5b18b69156e274c5b341819692017458b417f80ca2ad20a0cb13165205045a7417982ea2db2090cb6d0242000a0b6c05d024905ae0d18b4880871eec36f804282831b045b6413596022c4c5828afd014217fa094ca97093904965948065155d) (ReplayFast.packedGroup 6 0x5dc30a8e171e4500661c58cb300161eec39b850f0a1a003c01180950bad003e0108019001d00ee6df80c2806b1df4084400b809a020c0bb803500c2002400587fd0c161fe45c6809700f5002e01d803500e205dc026800b0c2e20143af887500ae0a142798f1d06a60d8408285bd02de01742498b2880af174c22995ed204d00ee01a8177009a00ec40287fd006a002c30b877f0ebe020c3dd83ed00fa0604142800b09e600d430b875f00ae01c40bb806f2cfa396c0b685212f9202ac79c407d81061d7c01a800b0c2e1dfc3dd83ed10ea142c02b922b02ee0134229902706de02ac1c6803101ee07245a4406f806a002c30b877f0a161d7c02b922b02ee020c02687bb1e763c8436184f302560edc2dc86df204e4b9413a825d015610542b14057806a05dc026800b0f76174c2d0859f0fb61f5c3e9803b050a13cc05e86a905fe429a01dc7fd0ff201fa01ac071001600d401d85f10be6037201dc03b010600d4089877f0ebe21d42858177009a1eec7918e6100c20c7417f85611e1602ac1708f18806b020c0058057001200d202bc00b00ae174c036c0ff1719015e0bb8057007601c47a3925d04122c9202bc071001617c459c80710be2020c005800915cd00ee01d817701060184004803d8b0e068201dc1770016015c01d937701ad00ee005805702ee00ec4ef80d680770dbc0bb800b00e2015c024804d01421d7c04187bb187a0d5c10f86e12cbe1ff41db82632b421e0420c83010fb63cd447f8107029a033c7a3803d109624a46ff8e6100da01f422885cb00c200b40458e311dfa01bc07c804307fe00ea02bc7fd00ad02863fe80571e45020e23d80bf0ffa02fc050800b02ee4e8c04185870159020e13c851302ee1eec22987fd26ee277c4bc80830fee024205fc47b0016028405f838726ee13cc0bb805701a102fe0bb80a1001602fc1db847b00ae035c40289df26ee174c161847b00161eec3c0868d0676144c4bc88ff051627ac0dc832a81af13cc068c2851e7902fe0bb804d00163c8c23d80568143002c0508992817b002c2e984f3050a3c72050c7fd014102b62798071005a0a140c0856b1e7102860bb87f9009a01fe305858700f701ac78f4057890e1e8a027c3730dda1394153916f22b9013602b8bed009e01ec026859f0fb2182c02b89970b561fd4088826c80f71ff402b800b00ce09e401a406780120e745874057809e01341cc83870682015c0308009074a2e543ea81de80af0e6405f804c809f0e640278995009e013402b85ad04f2201202bc04f07324b0c0278763204e02841ce8b1315fa015c136404f8016013c81a8067006a002459283a504da0e7480f80571729019e005804f206a13cc3af804d07321eec0bb8285127a134c78240538ebe1eec299404f809a168ca3885af0b5a0e64005826d073a0e94030804f0ebe1ff44df90272f92035c35386af09e6581432d8bab190a0df441c404f80120e740058b75203e060c2778b8d1906316c5d482870eb6066c171404d809e014c005804d26ee24cc03381e502ee002c9bb84f3090e3cf2033c177009e002c026937700a624cc27983990f76142c23d878d00ce065c7828561032a1e9c18c40678732065c78287af0329014e027800b009a4ddc1cc87fd00a605dc03d96a700ce48b4a7b92b305720c92033d7c700164ddc27987fd05ba05dc03387d30f7611843c2801d154a5a9c3eb84b725463fe409d957f145501ee0bb87fd09e6161c142806b1e71019e7c9897c80a71d8c02687fd05ba013c005937709e60b0c14281810b021e6c2c3802d0bda3faa027c04d2d5e013441881490732517c02982370dea01fc402404d809e0e6400587bb00f61cc439b804d015a1acc0338ff3032102b60bb8399009e01ec026850b012202f4041c50b05ba161c289800b0f7604e42d3854b0fb21a5440293b703a1013628582dd0b0e024428887370e62002c1c3888107120454026817728ca16c42a581cd0fb2581c35c95e709e627ac458806307ed01eebfb807b0732020c0c8804f05ba002c440921f02ee052440e836f0016121c3ea85a908a6002c71881651d4e02b408c84f5096d020e7f986b32fed01eeb33807b0fb603f203dc04f00161eec0ca81971f5211ec0bb855905ba106424383a51e6a0e7462f8b0b080231ba027c39900161eec3af87fd009e06443c080672fee06441cc800b0e8a142c04889e1037a0e9403d839d18bd01ee1ce8c65161631fc63784010eee198424388cb209d019e35f86b308be117466a87ff1492144c0fd404f8732220402785b10cb5013e3af839911020d6c43a835d0ffa002c3dd865b0e6e0cbc048896f039a1c243ec8212801701ec3ed808300161eec3af85330ebe01ec0058c9b0ba6116406d80d1009e168c9c980e300ce017c63b84d501be597c0a694f1082e01f437f81b481bf01ec005804f0b4611649c983210ba6017c9c680df18ee1354a8580670b4e1d7c3dd9045058a0adca788021105e0a6490940df8dc209440f0404f8016326c027845901be563c4cc83b727e9037e19d92eb0016326c2fd800b05e601ec22c80df0206174c63b80671936036c068875f009e1eec50c81a902361e7414c91f702a6067a08dc0db2df5037e3dd85130d19036e00587bb0a6d03463049700819b2d640bf8b5e8017002c041c04f1009002e005921500c1)))) (q (q (ReplayFast.packedGroup 6 0x1c4297800b0f7605441ce81c5161e18dc2b8884c802b001caf7400f802a002c0078b6d000e05d2007c00b002a001c55b800f00e214bc5b38097054e1ff45b4857100763e2a00ac52f002a1ff42c380150ffa14bc007803f171a01c42b88007006e00543fe852f001e00fc5c68009000601c42b88007157e3e2c1008901161a0dcc7dc87db008a3f5a01fc7fd012e01ac3fe8007007e2b0415380371f1500fe03880070012000c01d8f8b04020a9c4808ab3007b5cd4556403b800e00de34490971e3d00c607280708043001c0184015802a001c0b580710b7e49fa00ac80500e21784007852f000e002c5c88ac5054e00545a785bf004200dc3098fd8806f001c01d40219f1a3e2c3ed87af1b7e475c192401580e215ac5a7400f801e01c400a821911be483c4668811004215ac003816a8063049459140218fc601c42f5877502ee002c297861320360124282853d0a7214fcbba8f430c4e0434087841f00421ebc3d58f0b1e96079c622841d1cc211e4797402182ee00f200ac00f000e002c0ba400f8016003c5b683b500e205dc2f68014801f00840038ac5001e040414f80710bc214bc1598027801605dc06c400f801e008400583af0e75008603885e10ff21ff400383b5006e05dc0134015800e1fe41598078801f003c01080710b7e178400a800b02e1009e100906a804301c400785bf169d003e28280710bc2001c2cb88e122e6003c0108ac525062c4a010c0710bc20056005817702a22a72007c00b02e2141403885e10b2e44ac47280710ad65dd40384007800e00543af800f00161e04118401582ee0084007800b0c262664007802d000e010c1cc803f00e20084005803117f6005401380491d9a3d0c730813f0e76050c2b585730ade1dd4aea896d161a256c9eb82a910260ccc1e340438042003c0058bfb142201445f68f22807f00c416a8053000d00c6001800f2c7a00b401f892701ea32cc00585d70b7a001c1c5800f00422fec03887bb05861a34018921909fe2e445a48b6716fa1dd492b875911724c9201fc33b000d005600387af001e002c37087bb1b7e4f1429b89270006015415c820b002a26fc2eb8043007e0da4140834680870084007802d009a010c1b88b0c802b001c0078dbf278a0ae414e87af0f7614dc49380030f5600840058bfb00e21b841b783890fb60924121802d2af2010c002877522761bac09b89570d8a23dc00a870f2d62137c3398e650289015600387af0f7614dc4938003001e36fc3d5802100162fec02884c906de0e240168043178e00c4a6640518042003c0058612809b00c4010c7fd000f2014003800b2462312c03880070016000c0048b6907aa2c9458784471e7d00663818724800f003c00c8009000601ac03887bb100a03040168771000e0084026805116562d245a2832d108611dc55e8101126e23dc3454051801e00b428287b70ee200240018cb30b7a0e2c0388051042e49a2028d735161101364028cb307161d8c37087bb251a4fac0d8953d2aa60fbc0fc95e504160844989878305f6258a010c00f005a1dc40048003196616f41c5807100161eec5828b4116ce1ee4280821705861e1c4c68b62800f00240018cb30b7a1d8c038800f0dc2002c0038b4116ce21ec342829316c5001e2f48771075233ac8cb80071692236c5c286fd12a100660058b6900322ce40078071169601ac3d98b8c80335a1c5ca8147161e003c038800b16d22d2c0359734801f0064165800b00a217540078003001200640268b6900422c3a026c051001e000c5f68071004e006400585d500422c4c10c88df1602013429a4021801605440bb81430f8a3b340108614804f01c400580271609014600780510ffa002c0a88003001201c40bb8b69161e179c0a18a9d0f890146165801880430edcac782cd059e015200cc0190ffa003c001800900321e14038800b0f762da45a58359004207ec28785e700a22c3c03383710909014637087bb071249ec01f89fb0fee0aaa010c00f00060024005801900e20d645b481770bce00843078b3908923cfc62581c480431f4c7a34019801e002c00c850f00a201c40018009172a2da40108b0f06e241b2028c7bb00a1013628180710b7e179410c89d911be254c2ca88790d460d240188b0c8043002c1c4927b02e2200401f4019801e1b840058019007e00842eb805700ba26fc026836f001605dc04980710e862fb409a8ec10286009a02ec00b0bae05dc0ce8ec100ba3c8202bc021003200fc02b83b680bb26f408e812080af082c00585d70dc21eec2c1804d2b1e1c1c094849d2c3656e40e5824f04860a5426581630baa11a40998b22809b05dc00586151c2e035a010c019007e05dc00587bb006200841db832d0c2a385c12b8ecc80430064018803f001e05dc00587bb009a0cb430a8e1700423b341d2873a80a31d7c3bf81fa807f083c01f404d801606440108093161a0dc43a140198dc2002c3dd813d02a256449c5814f071249ec03b8a2b0732097c0f8878d1a7607ec4fd84ff0b7a175c018800b00e22d9c52d8b90801f1b8400587bb0ec632cc1c582c3009a20143bf800f03f6175c2ae850f0a1a00640be8051056212eca7d8cad04ea4c4c17b9214809b0b0c1c58cb30ec61b8400587bb030e1e142418151001e143c286801902fa175c2ae82b129f6014425d40218016) (q (ReplayFast.packedGroup 6 0x5dc0028031004a56cc3d387a10f7e248c00d801300561c6c3d787ad08722d0c1fc9523085e599c95180050f5e0cc4096853117e6345c61596b31a29009600280310f4e1e843df801b002600ac38d87af0f5a1fe43fa860d09a605dc0388407191e5044abb93b70d320c040a68aa52dc600bc0128f45040100c60bb833f000a00ac38d80710f5e00d428585130a22169c2cf8bdd005a04640188db0806b00ac3d387a1000a1c6c3df82ff063200d42d18c8e806b001438d80470f7e0c040a685a3035d004e0028013100500c6a8c8530802700143d087bf0f4e004c0f9802b0e361ebc3d680310b4e168c33a924d0e660c3c18c8259221a14c40164031802600ac0188139131d00c6015801300621e843df87a7060200d42d8871f031a19d201ac0350272522201ac5b30e8a54fcad9854703e61efc0d38f9103a21fdc80c403183e61efc3d087a70b5a16bc3fa85f50cea1abc9268f9129d5004e002802b0e361efc3d3801300361fe42698177191d004e009801b800a200a009c00500365c1c2db90950f5a1e8435985b5002606243358ff50a264f4422f86ad0e8a43ec015871b0f5e0cc48b183130a6200c45f4806907f233b460e81ab18c100c6865902324c2018c82e80af2cce012a00dc00503e600ac3df87a10f4e200c018801b249a19d421285a5025a00d43fb81bb0bb900d6002871b02b5006e018802b0f421e9c3d787ad006a001438d880306261fdc01b801b0f7e00e4bc084590a26091c2a3803a807300140f98039298236cc01dc9a30bb900e600283130a76006c38d87bf007200742dd8247010e151c01189a31f2206242798ca31f5a287c2988b19139a1b74333870b04a500e63df85a505fd00de3df823f08b2032c9bf8e22806b001401888032eb21acc0f485bb2f8e0242018c005100607cc3df87a70f5a16842cf87f50cea063492694eb2a1a3e4410887ff07de1772015c0050f4e1a5c4014027800a1772010c07109ba00642204015800a5442009c3dd0a2609c2008c00514c5003e2a6812e801700141cb400993220fea003c807000b002c0048005000e2b043fe80108017001c0028aab000e00140058ab700e200443fe8ac1001e2acc3149795002600f2007c005001e001c55a4011800a003c0038ab500e2008400a8011000a001c560803515650086002800700162ada00ac77f0ebe00440028007001601c455b83a50432237c00a85bf13ba11ccb8f807313b22abc09e8ab1155a256c36f81e31026040455f82cb12ce0dbc0d94015800e00145594011800a001c5624005800a002c0b88b01168201c40158b48800b00843fe80110dbe003c003800b00e205dc2ea8015019a16fc018802700060df401b8b91000a0a9c3028b3d03c6040415981ff07425b643778ef101de222a01bc0210ffa01c400a800f000e03342df8031004e000c1be800b0baa05dc00886df0f7607bc06a83a5166e4e4422781e3044e08040fa8efa80632fb401881ef00e62c32018cb1300562e42013c021001e1ff400380cd0efe01c400a85bf001617540bb875f00221b7c3dd8387058a20d418b817b04561bc40d986f90a1a2e440428605054e089c59e8efd01da4852010c0110dbe003c00380272f2a00c4010802d0b0e2cb40f18101053e05dca044021900a00440108027006201c400480030026179c3a797952e6a333c5868aff2bc6183c2af89888063009cbca80712eee0082013c00f16b6008403880110dbe001c3dd8b8d0d9608bc1538b9505762ce42279503044e0872010c00b16d20024001800f16a20044038801500262c143a79795073a2d9caf1804f16ca031c59740138f0a1d8c36f800b0f760e1c16295d113aa0c5c0d9817b0a1e0a82008c00b002600840388b6916365e542e5862900222db2010c7fd00260056003800b02f1004e00987fd002a0084281807102c22e42009c0150026003c0188009172a2d6c1d8950300d900560388021074a2772009c0210a06004c0388039007627742f2961311ba237c8cf8959033a1e3c1cf9157161600540138c1f006d00e60108071007200ee00980070016050201cc7630a061eec4ee85e52c260e641cf854911be03ec085401380e21ff40108039002623ac01d40138042010c01c8655023a111c009803f22d100e628180388087008428180390a06047422389e90b2a00fe89588e500775e5408e9436807305845c640378a06584c46d88bd11ba22ac2f2811d0eb2468c1f280392d7a08944fa8fe2804300843fe803680570dcc0154037801623b45928629006a2ca2015c5e7005500d62df82288063002c5fe800280271b5c5858013017500ae439802a804f001c55d8065190100560038034801f005401d800f073201c42978007001600c40bb8613004e027456282a7172100c601d8037002a003c297800700161ff45c68b69158200c41538b250dbe0e640bb808f073a3bf40808b0f14760efa01dc5ed00e100de00480030ec601c42b88015001e14bc01b838701e60e6400587bb02ee0544afc8f4309a6213201bc78f0a5e161c038800f002a15c40bb81311df100562978015001e20141cc8bed0f02001c15987bb0596407c32d8215150e1f6480c827d039605cc1094015801e0e6429780070ffa0acc3448787002a24041658a8722964c2200ac7870a5e001c34487fd002a163484b800f0732) (ReplayFast.packedGroup 6 0xe400f97cf06860e74b4a80311e4202e41da8bf480575c1c84a8cd08047007401b803d2f9d007600d8177005600e400f808d00e200ac01c85cd02ee5e9c013803708a61d5400f87cb129620443118575171a1dec3de894d10260e641e2829d0ff21fdc01a801d00460d5c00083230015008e22980450ab2083411e8059004500ae01c80710b9a1d5400f87cb1296204431185690c4a00fc01584df02ee194c0b78010807f00fc03880390b9a1d5400f87cb129620443118575171a189401d839d07421e0400d804318d62fd4688806506ca5a8c46b404380e200e42e68755003e1f2c4a588110c4615d45c6803f073a0e8400d87bd0f021894a81804317f231cc3d28705150e019402d84d1002d010eb538100807f00e403885cd003e0ab4120859100762d640bb8b37007e2e4201dc03900e217b401d403f8c1e00dc7a34013a7ea1e1c16581d503da004ca2c403d8686004201dc01f24ed00d63b1873100a616ea010c021008900b60328006805705dc4da4021862e002a00fc00706fe0044001836f132a0ec400d4001803e01c40009631009a00dc0bb84dd1e8d000600f8037009a05dc1628763004200ac00091170ff2006a015c6130c221334261802b0ff2445a015c8370f0e1f0431b83b100be02ca010c177009a00dc162963d0f821d8c8e7800109a6184c3c388370c6e0ec4b248260803f58f41b78071005617cc0108a870202007c2e684751565008603885f3007e00840ed402b858a1f043b1802b005a00d2015c36f150e01c40bb963d020200ec2de804f0b9a00ac1ef8ab3167e0a7c2f680a8807701c4b1e9121158a2acc1ef976b156900b63c381fb0a2614441d88184803f01c400f803f00432e841d6401faf1a254c407936b266e2aca008c01b003e00b402180710bce00441ce801f005a010c0bb8020805b00ec016801f00720044305847b2cce0264001403b803e00e4038852f012e05dc2f6803d00763d0a01ec01f002205dc1ce8071007214bc04b87f91e3e00ee2b5803a804316440a18151154d007e038803d0022081c101801106ea05dc1ce801f00620ed4787401f8ec6080c01089850022080c010839d009605dc00f8365005a17b401397a88097080c010801f06ca059a010c6c700220dd4010804d01d606b45b64021804200441ba804d1bb225344098037073a05dc0a8801907863c840188c4f0fe6001c3fc8331023e1d8c2a580c927a61ec2010c037009a1ef400f801102ee0e7437397a90202082c010403d80220dd41ce81ad16ce1efc0038b490b9a4dac4a0894b20960a444088b91258200b4285860b009604f42848192803f01c400f801b0732011400887bd0fe61fe41da800706ea040410082b31f0a5a9497a82f100060af414b8ef11f02034c30e8f7e803f0114008817700a100660bb8f16802301c45868007003e00f40318b0900322c142f3975d128244ac008844f0a69004600c8b05007a170c0318b092eba2504895801f00d62c4c4a488671296204402e860f005a244435185e70a0a38f43bd87030f7a05dc0368101054a00dc00880451e2d01b647b86c705460e84ace886a80bb007c0358b1300322c142f3803d0b86054402e87030f7a5d641cc81770c4a1cf476684df09ce2ab44de84d9065a1c94051810103fa125200cc06b16261dec00f805d0f7a071401e84590c1a5a8c00e855907321cf4556854700322bf427385cf142e02ea031c06b16261dec00f805d0e061ef40e2803d00c62c1422c860d2d4600742ac83990e7a2ab42a38f9080c7007c0358b1300ba1c0c3de803d0b22170c2f39415128e250445e912b160214d401b844f0db6084c03184df215e595c1f082d10d024754307802c80c70174a26803c80bb018c01e401f807a017400f80638eaa2c0202ec03d0d8e2c3200fcaff0be200f400f8a151601007e5868b0515fe17c40358b1300ba2c3c3bd81c5007a2c042e6977d0f8e25242b488f72e76007a02ecaff00d62c4c01e805d15fa18cc05d405d807a1d2c57f805d160a4fb4586405d8be201b4037878f0b0e0174580802d0ae200f40358b130f7a07140bb92771e821fc4031859f135501be01685710f1e161c94f406d88a600f43a5806b162654fc2de8b012f2a1f1c586406b844200f2012c177004a3cea034c7a709a5019e034921f06d9007e03387b0802f007c00b8117098d01a610a926a80cf0cec0094005800a06da032c0050111018e002871a80c30014b08405d800a031202bc005031d0156002922080a700145144051800a3602027c00526350136002952c809700149984049800a5be2023c005099d01160028392808700145b5403f800a2b0a01ec005162100ee0028b4c807300145c74037800a176201ac005172d009600285da80271e9c01b803500261fe4012401380721e9c01b803500261e8401d8353084a185a01dc7a7006e009401a4039800a00dc3068802806f1efc01a8013006e0d4c33a831302ee00141ab83971b6200e42ee83230fee409201cc5b72e0e117c01480b4806f1efc01a80130f4e1e8444086390a1604b41ae835b065e0454ad994e70f5e16c41b782670122073401b801b2d4605dc004815f2c7e14841328b43135a0bb434c80b1010100de0028233100500d60028391002500c60028390805705648a2809f06da117422f82d3004500961a081228027))) (q (ReplayFast.packedGroup 4 0x58ec1b787870f82003c0138015008e004c3fd800702ee00344ed84d12642002200ac0052c76003c01382cb00061e1c3e096a31f260404b0580290956007400380e70cea4844394805f260d004e023800300321c0c38284f317c20092006c0e900d232543158260800b5ab480f8007132a00140bb82b304023bc2001c00304c60acc006940c801f0ec41658054801b0ec4001826327620acc98980070f0e00640078c4f0496092400694a30ff64f3c9d5801302d201c42a58027006e169c963814b01c2075a006c7870f821fd435c8c9509a20032007c00304c65ab4159400d83a60c02001c0190546000a000c2cb06ce000402a400384c6000c00687f902ee00bc372921f0c1a00540268efa801b05dc00182630f0e1f04b238713243e30eca51835706c2001c77896ad000a018414d80408007098c0bb800307620b2cb1980670135000e3fc87f502ee1f04131800700d2003c006802b064a008c001402b8f8201d405296fb12361a0c544402385961f0464d82d500aa002c0748c95047a081200bc78d002d007e1d980b6803b1c1431589c280332d2401c80710b9a007c00e8023003100760118071003a17c42f385df007600c40158b66806301c40bb801b003a179c01c85cd0eaa007c3e58941209600ec09e80311a220e1494a95028063) (q (ReplayFast.packedGroup 3 0x61d880010762000c3c380050012008407880070e065a8c0a78f450201001e0bb8009000e00140138019189e13cc005960b0a96487cb27809a801700143c38009004203c41a09321003e0032003c7870f8200341d98705042a004c0028007001e002c00f803326420b4418080f10ec61d84010830b14c9003e10a8705076620dc02486e3068d002e00683b3000a001c10a800f0012002c02b8689260e4fd2009c78707660d940cc80210009003e3c380050012000c3e0800b000e029c38281008013000c004800f06ca0402007c009001a58ec00781470f821c14b05805b000e18442688016801b000c0804009800a) (ReplayFast.packedGroup 0 0x8801b0762000400180090565000e1d980090059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38600 : (runProg 6 (evenMask 217) (s38600,get4 s38600 0) p38600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h64 h78 h79 h91 h96 h106 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38600 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1030 53),Z4378,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,(R Z5308 u120 120),Z1782,Z1782⟩,⟨Z2418,Z6794,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R Z4650 u112 112),Z1164,Z1164⟩,⟨Z1954,(R Z5573 u120 120),Z1954,Z1954⟩,⟨Z2691,Z7135,Z2691,Z2691⟩⟩,⟨⟨(R Z487 u78 78),Z3786,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨(R u57 Z2086 57),(R Z5774 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2845 117),(R Z7434 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4016 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1515 32),(R (R Z4892 u14 14) u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2268,(R Z6318 u16 16),Z2268,Z2268⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7647,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z4509,Z1077,Z1077⟩,⟨(R u4 Z1828 4),(R Z5376 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2475 u64 64),(R Z6935 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3649,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1186,Z4704,Z1186,Z1186⟩,⟨Z1974,(R Z5669 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2732 53),(R Z7196 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3833,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),(R (R Z4844 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2149,(R (R Z5819 u112 112) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2921 57),(R Z7457 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z888,(R (R Z4044 u14 14) u78 78),Z888,Z888⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5087,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨(R u128 Z3085 128),Z7680,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3467,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,Z4551,Z1110,Z1110⟩,⟨(R u68 Z1864 68),Z5405,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2576,Z7004,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z347 4),Z3713,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R (R Z4765 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2011,Z5699,Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R Z7298 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3873,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1446 u96 96),(R (R (R Z4860 u14 14) u78 78) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2215,(R (R Z5848 u112 112) u120 120),Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z7479 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z938 u27 27),Z4182,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5164,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2350,Z6510,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7746,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R Z4606 u120 120),Z1128,Z1128⟩,⟨Z1919,(R Z5542 u106 106),Z1919,Z1919⟩,⟨Z2639,(R Z7079 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),Z3741,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R (R Z4783 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2032,(R Z5737 u112 112),Z2032,Z2032⟩,⟨(R u117 Z2788 117),(R Z7400 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z3980 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1485,(R (R (R Z4876 u14 14) u78 78) u112 112),Z1485,Z1485⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z7526,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4246,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨Z2402,Z6666,Z2402,Z2402⟩,⟨Z3209,Z7805,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),Z4398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,(R Z5333 u112 112),Z1790,Z1790⟩,⟨Z2438,Z6825,Z2438,Z2438⟩⟩,⟨⟨Z228,Z3616,Z228,Z228⟩,⟨Z1172,(R Z4662 u112 112),Z1172,Z1172⟩,⟨Z1961,(R Z5582 u120 120),Z1961,Z1961⟩,⟨(R Z2714 u120 120),Z7161,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3800,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R (R Z4820 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u57 Z2102 57),(R Z5782 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2857 u120 120),(R Z7440 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,(R (R Z4896 u14 14) u78 78),Z1535,Z1535⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6330 u16 16),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z3039 121),Z7654,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3376,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z4516 u106 106),Z1087,Z1087⟩,⟨(R u4 Z1836 4),(R Z5381 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6939 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨Z311,Z3674,Z311,Z311⟩,⟨(R u32 Z1200 32),(R (R Z4751 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1982,Z5674,Z1982,Z1982⟩,⟨(R u117 Z2738 117),(R Z7200 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3841,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1390 91),(R (R Z4848 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2159,Z5826,Z2159,Z2159⟩,⟨(R u57 Z2929 57),(R Z7462 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z899,Z4122,Z899,Z899⟩,⟨Z1568,Z5112,Z1568,Z1568⟩,⟨Z2330,Z6453,Z2330,Z2330⟩,⟨Z3092,Z7695,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R Z4558 u106 106),Z1116,Z1116⟩,⟨(R u53 Z1885 53),Z5521,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2602,Z7028,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z367 68),Z3719,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z4770 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2016,(R Z5709 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2756 53),(R Z7302 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z644,Z3877,Z644,Z644⟩,⟨Z1469,(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),Z1469,Z1469⟩,⟨Z2220,(R Z5871 u120 120),Z2220,Z2220⟩,⟨Z2946,(R Z7484 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z948 91),Z4210,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5174 u112 112) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2356,Z6538,Z2356,Z2356⟩,⟨(R Z3180 u64 64),Z7757,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3563,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,Z4619,Z1137,Z1137⟩,⟨Z1935,(R Z5552 u112 112),Z1935,Z1935⟩,⟨Z2660,Z7107,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z424 65),Z3760,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1311,Z1311⟩,⟨Z2050,(R Z5756 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2807 53),(R Z7408 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z3988 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1497,(R (R Z4880 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z7562,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z999 68),Z4272,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1735,(R Z5264 u120 120),Z1735,Z1735⟩,⟨Z2406,Z6702,Z2406,Z2406⟩,⟨(R Z3234 u64 64),Z7833,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z4474 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,Z5357,Z1808,Z1808⟩,⟨(R (R Z2449 u79 79) u112 112),Z6871,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3620,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1176,Z4674,Z1176,Z1176⟩,⟨Z1965,Z5655,Z1965,Z1965⟩,⟨(R Z2718 u120 120),Z7178,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z517 u27 27),Z3823,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z4824 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2126 121),(R Z5792 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),(R Z7445 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4028 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z4900 u14 14) u78 78) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2295,(R Z6340 u16 16),Z2295,Z2295⟩,⟨Z3072,Z7661,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z4524,Z1100,Z1100⟩,⟨(R u68 Z1851 68),Z5391,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6943 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z330,Z3683,Z330,Z330⟩,⟨(R Z1229 u96 96),(R (R Z4757 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1998,(R Z5683 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z7251,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3859,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1394,Z1394⟩,⟨Z2194,Z5835,Z2194,Z2194⟩,⟨(R u121 Z2933 121),(R Z7466 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z908,Z4146,Z908,Z908⟩,⟨(R u91 Z1592 91),(R Z5138 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2339,Z6466,Z2339,Z2339⟩,⟨Z3102,Z7719,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1120,(R Z4570 u106 106),Z1120,Z1120⟩,⟨(R u117 Z1903 117),Z5531,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,(R Z7068 u16 16),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z4775 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2023,(R Z5721 u120 120),Z2023,Z2023⟩,⟨(R u53 Z2760 53),Z7333,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3881,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1473,(R (R Z4868 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u57 Z2950 57),Z7504,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z966,Z4224,Z966,Z966⟩,⟨Z1680,(R Z5183 u120 120),Z1680,Z1680⟩,⟨Z2365,Z6602,Z2365,Z2365⟩,⟨(R u128 Z3195 128),Z7779,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3569,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,Z4626,Z1153,Z1153⟩,⟨Z1945,(R Z5559 u112 112),Z1945,Z1945⟩,⟨Z2666,Z7122,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3764,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R (R Z4793 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2060,(R Z5763 u106 106),Z2060,Z2060⟩,⟨(R u53 Z2817 53),(R Z7424 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R (R Z4004 u14 14) u78 78),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u32 Z1501 32),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2248,Z6226,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z7586,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z1008 68),Z4290,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1750,(R Z5276 u106 106),Z1750,Z1750⟩,⟨(R u15 Z2410 15),Z6740,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z4494,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1817,(R Z5369 u120 120),Z1817,Z1817⟩,⟨Z2455,Z6912,Z2455,Z2455⟩⟩,⟨⟨(R Z275 u78 78),Z3641,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,Z4686,Z1180,Z1180⟩,⟨Z1970,(R (R Z5665 u106 106) u112 112),Z1970,Z1970⟩,⟨(R u53 Z2726 53),(R Z7192 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3829,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),(R (R Z4840 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2141,(R Z5801 u112 112),Z2141,Z2141⟩,⟨(R u57 Z2916 57),(R Z7450 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z879,(R (R (R Z4036 u14 14) u78 78) u120 120),Z879,Z879⟩,⟨Z1553,(R Z5063 u106 106),Z1553,Z1553⟩,⟨Z2319,Z6362,Z2319,Z2319⟩,⟨(R Z3077 u64 64),Z7674,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,(R Z4540 u120 120),Z1104,Z1104⟩,⟨(R u68 Z1859 68),(R Z5398 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3707,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4761 u14 14) u78 78) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2007,(R Z5691 u112 112),Z2007,Z2007⟩,⟨(R u117 Z2748 117),Z7275,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3863,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),(R (R Z4856 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2210,(R (R Z5843 u112 112) u120 120),Z2210,Z2210⟩,⟨(R u121 Z2938 121),(R Z7474 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z915,Z4166,Z915,Z915⟩,⟨(R u32 Z1607 32),(R Z5154 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2346,Z6482,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z4584 u106 106),Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z5538 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,(R Z7073 u16 16),Z2623,Z2623⟩⟩,⟨⟨Z387,Z3735,Z387,Z387⟩,⟨Z1291,(R (R Z4779 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2027,Z5729,Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z7365,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3885,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1478,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1478,Z1478⟩,⟨Z2234,Z6094,Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z7516,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4237 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),(R Z5201 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6646,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u128 Z3199 128),Z7788,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3591,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,Z4638,Z1160,Z1160⟩,⟨Z1949,(R Z5567 u112 112),Z1949,Z1949⟩,⟨Z2672,Z7129,Z2672,Z2672⟩⟩,⟨⟨Z456,Z3780,Z456,Z456⟩,⟨Z1328,(R (R Z4797 u14 14) u78 78),Z1328,Z1328⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5769 u106 106) u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u53 Z2821 53),(R Z7429 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4008 u14 14) u78 78),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1507,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1507,Z1507⟩,⟨Z2261,(R Z6302 u16 16),Z2261,Z2261⟩,⟨(R Z3024 u27 27),Z7639,(R Z3024 u27 27),(R Z3024 u27 27)⟩⟩,⟨⟨(R u68 Z1015 68),Z4302,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1763 u106 106),(R Z5288 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u15 Z2414 15),(R Z6787 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z4382 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,(R Z5309 u120 120),Z1787,Z1787⟩,⟨(R u15 Z2419 15),Z6821,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u65 Z218 65),Z3613,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R Z4652 u112 112),Z1165,Z1165⟩,⟨Z1955,Z5574,Z1955,Z1955⟩,⟨Z2694,Z7141,Z2694,Z2694⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3787,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,(R (R Z4817 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R Z5778 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2846 117),(R Z7435 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4018 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1518,(R (R Z4893 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2276,(R Z6322 u16 16),Z2276,Z2276⟩,⟨(R u121 Z3036 121),Z7648,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z4511,Z1079,Z1079⟩,⟨(R u4 Z1831 4),(R (R Z5378 u106 106) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6936 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3651,Z281,Z281⟩,⟨(R u32 Z1191 32),Z4707,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1975,(R Z5670 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2735 53),(R Z7197 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3835,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1386 91),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2151,(R Z5821 u112 112),Z2151,Z2151⟩,⟨(R u57 Z2922 57),(R Z7458 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z890,(R (R Z4046 u14 14) u78 78),Z890,Z890⟩,⟨(R u32 Z1562 32),(R Z5105 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨(R u128 Z3089 128),Z7691,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3477,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,Z4552,Z1113,Z1113⟩,⟨Z1871,Z5409,Z1871,Z1871⟩,⟨Z2581,Z7005,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z353 4),Z3715,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4766 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2012,Z5701,Z2012,Z2012⟩,⟨Z2753,(R Z7299 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z615 15),Z3874,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1447,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z1447,Z1447⟩,⟨Z2216,(R (R Z5849 u112 112) u120 120),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z7480 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z940,Z4190,Z940,Z940⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5168 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2351,Z6514,Z2351,Z2351⟩,⟨Z3158,Z7749,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,Z4610,Z1129,Z1129⟩,⟨Z1924,(R (R Z5547 u106 106) u120 120),Z1924,Z1924⟩,⟨Z2646,(R Z7080 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R (R Z4785 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2033,(R Z5749 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2789 117),(R Z7401 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z3982 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1487,(R (R Z4877 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨(R u121 Z2976 121),Z7527,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4251,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1720,(R Z5251 u112 112),Z1720,Z1720⟩,⟨Z2403,Z6674,Z2403,Z2403⟩,⟨Z3211,Z7806,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z4406 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1797,Z5339,Z1797,Z1797⟩,⟨Z2439,Z6827,Z2439,Z2439⟩⟩,⟨⟨(R Z249 u14 14),Z3617,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1173,(R Z4666 u112 112),Z1173,Z1173⟩,⟨Z1962,(R Z5583 u120 120),Z1962,Z1962⟩,⟨(R Z2715 u120 120),Z7165,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,⟨Z1340,(R (R Z4821 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2121 121),(R (R Z5784 u106 106) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z7441 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,(R (R Z4897 u14 14) u78 78),Z1544,Z1544⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6331 u16 16),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7655,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3384,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z4518,Z1088,Z1088⟩,⟨(R u4 Z1837 4),(R Z5383 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2507,(R Z6940 u16 16),Z2507,Z2507⟩⟩,⟨⟨Z323,Z3675,Z323,Z323⟩,⟨(R u32 Z1202 32),(R (R Z4752 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,Z5675,Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z7228,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3854,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2160,Z5830,Z2160,Z2160⟩,⟨(R u121 Z2930 121),(R Z7463 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z901,Z4126,Z901,Z901⟩,⟨(R u15 Z1569 15),Z5114,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2332,Z6454,Z2332,Z2332⟩,⟨(R u128 Z3095 128),Z7701,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3491,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R Z4560 u106 106),Z1117,Z1117⟩,⟨(R u53 Z1888 53),Z5524,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2607,Z7032,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z371 68),Z3721,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4772 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2018,(R (R Z5710 u106 106) u112 112),Z2018,Z2018⟩,⟨(R u53 Z2757 53),(R Z7303 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z645,Z3878,Z645,Z645⟩,⟨Z1470,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1470,Z1470⟩,⟨Z2221,(R Z5970 u16 16),Z2221,Z2221⟩,⟨(R u57 Z2947 57),(R Z7486 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4214 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1659,(R Z5176 u112 112),Z1659,Z1659⟩,⟨Z2359,Z6562,Z2359,Z2359⟩,⟨(R Z3181 u64 64),Z7759,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3564,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,Z4620,Z1146,Z1146⟩,⟨Z1937,(R Z5555 u120 120),Z1937,Z1937⟩,⟨Z2661,Z7108,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z427 65),Z3761,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R (R Z4790 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2052,(R (R Z5757 u106 106) u120 120),Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R Z7419 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z3994 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1498,(R (R Z4881 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2243,(R Z6174 u16 16),Z2243,Z2243⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4274 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1736,(R Z5268 u106 106),Z1736,Z1736⟩,⟨Z2407,(R Z6716 u16 16),Z2407,Z2407⟩,⟨(R Z3235 u64 64),Z7834,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),Z4478,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,Z5358,Z1813,Z1813⟩,⟨(R (R Z2450 u79 79) u112 112),Z6878,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3629,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1177,Z4676,Z1177,Z1177⟩,⟨Z1966,(R Z5656 u112 112),Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z7183,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z523,Z3826,Z523,Z523⟩,⟨(R u91 Z1373 91),(R (R Z4825 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2128 121),Z5795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2884 u64 64),(R Z7447 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4030 u14 14) u78 78),Z859,Z859⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4901 u14 14) u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2299,(R Z6342 u16 16),Z2299,Z2299⟩,⟨(R Z3073 u64 64),Z7662,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3418,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z4530,Z1101,Z1101⟩,⟨(R u68 Z1853 68),(R Z5393 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6944 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z332 u79 79),Z3684,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4758 u14 14) u78 78) u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2001,Z5685,Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z7252,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3860,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1405 32),(R (R Z4853 u14 14) u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2196,(R Z5838 u112 112),Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R Z7470 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z911,(R Z4151 u106 106),Z911,Z911⟩,⟨Z1594,(R Z5141 u112 112),Z1594,Z1594⟩,⟨Z2342,Z6470,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7723,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,(R Z4571 u106 106),Z1121,Z1121⟩,⟨(R u117 Z1905 117),(R Z5532 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,(R Z7070 u16 16),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z378 68),Z3729,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z4776 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2024,Z5724,Z2024,Z2024⟩,⟨(R u53 Z2761 53),Z7353,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3882,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1474,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1474,Z1474⟩,⟨Z2228,Z6014,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z7506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z970,(R Z4226 u112 112),Z970,Z970⟩,⟨(R u65 Z1689 65),Z5186,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2382,Z6610,Z2382,Z2382⟩,⟨(R u128 Z3196 128),Z7782,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3570,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1154,Z4628,Z1154,Z1154⟩,⟨Z1946,(R Z5562 u120 120),Z1946,Z1946⟩,⟨Z2667,Z7123,Z2667,Z2667⟩⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨Z1322,(R (R Z4794 u14 14) u78 78),Z1322,Z1322⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5764 u106 106) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u53 Z2818 53),(R Z7425 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4005 u14 14) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2249,(R Z6234 u16 16),Z2249,Z2249⟩,⟨(R u57 Z3010 57),Z7601,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4298 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u106 106),(R Z5278 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u15 Z2411 15),(R Z6781 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4498 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1818,Z5371,Z1818,Z1818⟩,⟨Z2456,(R Z6917 u16 16),Z2456,Z2456⟩⟩,⟨⟨(R Z276 u78 78),Z3642,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R Z4694 u120 120),Z1181,Z1181⟩,⟨Z1971,(R Z5666 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2728 53),(R Z7193 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3830,Z546,Z546⟩,⟨(R u91 Z1378 91),(R (R Z4841 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2143,Z5802,Z2143,Z2143⟩,⟨(R u57 Z2917 57),(R Z7451 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z882,(R (R Z4038 u14 14) u78 78),Z882,Z882⟩,⟨(R u32 Z1555 32),(R Z5066 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2320,Z6374,Z2320,Z2320⟩,⟨(R Z3078 u64 64),Z7675,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3460,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z4542,Z1105,Z1105⟩,⟨(R u68 Z1860 68),(R (R Z5399 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3708,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4762 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2008,(R Z5692 u112 112),Z2008,Z2008⟩,⟨(R u117 Z2749 117),(R Z7295 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3864,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2211,(R Z5844 u112 112),Z2211,Z2211⟩,⟨(R u121 Z2939 121),(R Z7475 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z916,Z4170,Z916,Z916⟩,⟨(R u32 Z1608 32),(R Z5156 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7738,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,Z4590,Z1125,Z1125⟩,⟨(R u117 Z1913 117),Z5539,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,(R Z7076 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z389 1),Z3737,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1294,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1294,Z1294⟩,⟨Z2028,(R Z5732 u112 112),Z2028,Z2028⟩,⟨(R u117 Z2785 117),Z7390,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z717 15),Z3886,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1479,(R (R Z4873 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2235,(R Z6110 u16 16),Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z7518,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4238 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),(R Z5228 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6654,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u128 Z3200 128),Z7789,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3593,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,Z4642,Z1161,Z1161⟩,⟨Z1950,(R (R Z5568 u112 112) u120 120),Z1950,Z1950⟩,⟨Z2677,Z7131,Z2677,Z2677⟩⟩,⟨⟨(R Z461 u14 14),Z3782,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1329,(R (R Z4798 u14 14) u78 78),Z1329,Z1329⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u53 Z2822 53),(R Z7430 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1509,(R (R Z4889 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2264,(R Z6306 u16 16),Z2264,Z2264⟩,⟨(R u121 Z3026 121),Z7641,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z1016 68),Z4304,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u106 106),(R (R Z5294 u112 112) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2415,(R Z6788 u16 16),Z2415,Z2415⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1033 53),(R Z4384 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1788,(R Z5330 u106 106),Z1788,Z1788⟩,⟨(R u15 Z2420 15),Z6823,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u65 Z219 65),Z3614,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1166,(R (R Z4658 u112 112) u120 120),Z1166,Z1166⟩,⟨Z1957,Z5576,Z1957,Z1957⟩,⟨Z2706,Z7142,Z2706,Z2706⟩⟩,⟨⟨(R Z490 u106 106),Z3789,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R (R Z4818 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R Z5780 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7438 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4020 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1531,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1531,Z1531⟩,⟨Z2278,(R Z6326 u16 16),Z2278,Z2278⟩,⟨(R u121 Z3037 121),Z7649,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z1082,(R Z4514 u106 106),Z1082,Z1082⟩,⟨(R u4 Z1833 4),(R Z5379 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6937 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z3671,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1196 32),(R Z4714 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1976,(R Z5671 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2736 53),(R Z7198 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3837,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R (R Z4846 u14 14) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2154,(R Z5822 u112 112),Z2154,Z2154⟩,⟨(R u57 Z2927 57),(R Z7459 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z895,(R (R Z4047 u14 14) u78 78),Z895,Z895⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5106,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2326,Z6442,Z2326,Z2326⟩,⟨(R u128 Z3090 128),Z7692,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3481,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R Z4554 u106 106),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z5410,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2582,Z7019,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z361 68),Z3716,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z4767 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,(R Z5703 u120 120),Z2013,Z2013⟩,⟨(R u53 Z2754 53),(R Z7300 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨Z1455,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1455,Z1455⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7481 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z941 u27 27),Z4198,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5169,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2353,Z6518,Z2353,Z2353⟩,⟨Z3175,Z7751,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3536,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,Z4614,Z1134,Z1134⟩,⟨Z1925,(R Z5550 u106 106),Z1925,Z1925⟩,⟨Z2649,Z7083,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),Z3758,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z4787 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2038,(R (R Z5754 u106 106) u112 112),Z2038,Z2038⟩,⟨(R Z2805 u120 120),(R Z7405 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z3984 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1495,(R (R Z4878 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7529,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4258,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1729,(R Z5254 u120 120),Z1729,Z1729⟩,⟨Z2404,Z6682,Z2404,Z2404⟩,⟨(R Z3232 u64 64),Z7810,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z4410,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5352,Z1802,Z1802⟩,⟨Z2441,Z6846,Z2441,Z2441⟩⟩,⟨⟨(R Z250 u14 14),Z3618,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1174,(R Z4671 u112 112),Z1174,Z1174⟩,⟨Z1963,Z5585,Z1963,Z1963⟩,⟨Z2716,Z7168,Z2716,Z2716⟩⟩,⟨⟨(R u15 Z500 15),Z3803,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1368 91),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2123 121),(R (R Z5785 u106 106) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R Z7442 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z4898 u14 14) u78 78) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2293 u112 112),(R Z6334 u16 16),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7656,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4520,Z1093,Z1093⟩,⟨(R u4 Z1838 4),Z5387,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6941 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3677,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R (R Z4754 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1985,(R Z5676 u120 120),Z1985,Z1985⟩,⟨(R u117 Z2740 117),Z7248,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3856,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),(R (R Z4850 u14 14) u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2161,(R Z5833 u120 120),Z2161,Z2161⟩,⟨(R u121 Z2931 121),(R Z7464 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,⟨(R u15 Z1573 15),(R Z5131 u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2334,Z6457,Z2334,Z2334⟩,⟨(R u128 Z3096 128),Z7707,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R Z4562 u106 106) u112 112),Z1118,Z1118⟩,⟨(R u53 Z1891 53),(R Z5525 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,(R Z7038 u16 16),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3722,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4773 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2021,(R Z5716 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2758 53),(R Z7304 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3879,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1471,Z1471⟩,⟨Z2222,Z5982,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7501,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4218,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u1 Z1663 1),(R Z5177 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2360,Z6589,Z2360,Z2360⟩,⟨(R Z3182 u64 64),Z7760,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3566,Z175,Z175⟩,⟨Z1150,(R Z4622 u112 112),Z1150,Z1150⟩,⟨Z1939,Z5557,Z1939,Z1939⟩,⟨Z2663,Z7112,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3762,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R (R Z4791 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2055,(R Z5759 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2809 53),(R Z7420 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z3995 u14 14) u78 78),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1499,(R (R Z4882 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2245,Z6186,Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z7574,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4275 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1738,(R (R Z5273 u106 106) u120 120),Z1738,Z1738⟩,⟨(R u15 Z2408 15),(R Z6733 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3237,Z7835,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z4486 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z5359 u120 120),Z1814,Z1814⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6886 u16 16),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨Z264,Z3633,Z264,Z264⟩,⟨Z1178,(R Z4678 u120 120),Z1178,Z1178⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨(R u53 Z2724 53),(R Z7190 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3827,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1374 91),(R (R Z4838 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2131 u106 106),(R (R Z5798 u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2885 u64 64),(R Z7448 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4032 u14 14) u78 78),Z864,Z864⟩,⟨(R Z1551 u78 78),(R (R Z4902 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2316,Z6354,Z2316,Z2316⟩,⟨(R Z3074 u64 64),Z7663,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3420,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,Z4534,Z1102,Z1102⟩,⟨(R u68 Z1854 68),Z5395,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6967,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z333 u79 79),Z3691,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1231 u120 120),(R (R Z4759 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2004,(R Z5687 u112 112),Z2004,Z2004⟩,⟨(R u117 Z2745 117),Z7254,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3861,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),(R (R Z4854 u14 14) u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2198,(R (R Z5839 u112 112) u120 120),Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z7471 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z913,Z4154,Z913,Z913⟩,⟨(R u91 Z1597 91),Z5147,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2344,Z6474,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7728,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3505,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,(R (R Z4574 u106 106) u120 120),Z1122,Z1122⟩,⟨(R u117 Z1907 117),Z5534,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,(R Z7071 u16 16),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z379 68),Z3730,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1288,Z1288⟩,⟨Z2025,(R Z5725 u112 112),Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z7356,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z650 u78 78),Z3883,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1475,(R (R Z4870 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u57 Z2952 57),Z7508,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4230,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),(R Z5189 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6614,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u128 Z3197 128),Z7784,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3585,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,Z4630,Z1157,Z1157⟩,⟨Z1947,Z5564,Z1947,Z1947⟩,⟨Z2668,Z7124,Z2668,Z2668⟩⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨Z1325,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1325,Z1325⟩,⟨(R Z2078 u112 112),(R Z5766 u106 106),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2819 53),(R Z7426 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4006 u14 14) u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u32 Z1504 32),(R (R (R Z4886 u14 14) u78 78) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2254,(R Z6294 u16 16),Z2254,Z2254⟩,⟨(R u57 Z3011 57),Z7633,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4299 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1761,(R Z5281 u120 120),Z1761,Z1761⟩,⟨Z2412,(R Z6783 u16 16),Z2412,Z2412⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z4502,Z1070,Z1070⟩,⟨(R u4 Z1822 4),(R Z5373 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,Z6927,Z2459,Z2459⟩⟩,⟨⟨Z277,Z3644,Z277,Z277⟩,⟨Z1182,Z4698,Z1182,Z1182⟩,⟨Z1972,(R Z5667 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2729 53),(R Z7194 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3831,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2145,Z5808,Z2145,Z2145⟩,⟨(R u57 Z2918 57),(R Z7455 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z885,(R (R Z4040 u14 14) u78 78),Z885,Z885⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5079,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2321,Z6382,Z2321,Z2321⟩,⟨(R u128 Z3083 128),Z7678,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3462,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,Z4548,Z1107,Z1107⟩,⟨(R u68 Z1862 68),(R Z5402 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2560,Z6978,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z341 4),Z3710,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z4763 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2009,Z5693,Z2009,Z2009⟩,⟨(R u117 Z2750 117),(R Z7296 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R u91 Z1429 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2212,(R Z5845 u112 112),Z2212,Z2212⟩,⟨(R u121 Z2940 121),(R Z7476 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z917,(R Z4174 u120 120),Z917,Z917⟩,⟨(R u32 Z1611 32),Z5157,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7743,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,Z4598,Z1126,Z1126⟩,⟨(R u117 Z1914 117),Z5540,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,(R Z7077 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z3738,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R (R Z4781 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2029,(R (R Z5734 u112 112) u120 120),Z2029,Z2029⟩,⟨(R u117 Z2786 117),Z7393,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z718 15),Z3907,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1481,(R (R Z4874 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z7520,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4239 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),(R Z5231 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6658,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3203,Z7792,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3594,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,Z4644,Z1162,Z1162⟩,⟨Z1951,(R Z5570 u112 112),Z1951,Z1951⟩,⟨Z2678,Z7132,Z2678,Z2678⟩⟩,⟨⟨(R Z462 u14 14),Z3783,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1330,(R (R Z4814 u14 14) u78 78),Z1330,Z1330⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5772 u106 106) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u117 Z2843 117),(R Z7431 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4012 u14 14) u78 78) u106 106),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1511 32),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2266,(R Z6310 u16 16),Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z7643,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z1023,Z4306,Z1023,Z1023⟩,⟨Z1765,(R Z5297 u112 112),Z1765,Z1765⟩,⟨(R u15 Z2416 15),(R Z6789 u16 16),(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z4386,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,Z5331,Z1789,Z1789⟩,⟨(R u15 Z2421 15),Z6824,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨Z225,Z3615,Z225,Z225⟩,⟨Z1169,(R (R Z4660 u112 112) u120 120),Z1169,Z1169⟩,⟨Z1959,(R Z5581 u120 120),Z1959,Z1959⟩,⟨(R Z2713 u120 120),Z7160,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3799,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1338,Z1338⟩,⟨(R u57 Z2100 57),(R Z5781 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2848 117),(R Z7439 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z833,(R (R (R Z4021 u14 14) u78 78) u112 112),Z833,Z833⟩,⟨Z1533,(R (R Z4895 u14 14) u78 78),Z1533,Z1533⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6329 u16 16),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7650,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3375,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1084,(R Z4515 u106 106),Z1084,Z1084⟩,⟨(R u4 Z1834 4),(R Z5380 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6938 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z304,Z3672,Z304,Z304⟩,⟨(R u32 Z1197 32),Z4722,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5673 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2737 117),(R Z7199 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3840,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1389 91),(R (R Z4847 u14 14) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2157,Z5823,Z2157,Z2157⟩,⟨(R u57 Z2928 57),(R Z7461 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z897,(R (R Z4048 u14 14) u78 78),Z897,Z897⟩,⟨(R u15 Z1567 15),(R Z5108 u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2328,Z6450,Z2328,Z2328⟩,⟨(R u128 Z3091 128),Z7693,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,(R Z4555 u106 106),Z1115,Z1115⟩,⟨(R u53 Z1879 53),(R Z5412 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2585,Z7023,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z366 68),Z3718,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z4768 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,(R Z5704 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2755 53),(R Z7301 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,⟨Z1459,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1459,Z1459⟩,⟨Z2219,Z5856,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z7483 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z942 u27 27),Z4206,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5171,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2354,Z6526,Z2354,Z2354⟩,⟨(R Z3179 u64 64),Z7755,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3540,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,Z4618,Z1135,Z1135⟩,⟨Z1928,Z5551,Z1928,Z1928⟩,⟨Z2658,Z7089,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3759,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R (R Z4788 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2044,(R Z5755 u106 106),Z2044,Z2044⟩,⟨Z2806,(R Z7407 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z3986 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1496,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1496,Z1496⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨(R u121 Z2979 121),Z7535,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1734,(R Z5261 u112 112),Z1734,Z1734⟩,⟨(R u15 Z2405 15),Z6694,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3233 u64 64),Z7812,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z4414,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z5356 u112 112),Z1803,Z1803⟩,⟨Z2444,Z6860,Z2444,Z2444⟩⟩,⟨⟨Z251,Z3619,Z251,Z251⟩,⟨Z1175,(R Z4672 u112 112),Z1175,Z1175⟩,⟨Z1964,Z5654,Z1964,Z1964⟩,⟨(R Z2717 u120 120),(R Z7173 u16 16),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u15 Z506 15),Z3806,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1369 91),(R (R Z4823 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2125 121),(R Z5789 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R Z7444 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4026 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6338 u16 16),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3052,Z7657,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,Z4522,Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z5388,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6942 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z3680,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R (R Z4756 u14 14) u78 78),Z1211,Z1211⟩,⟨Z1988,Z5679,Z1988,Z1988⟩,⟨(R u117 Z2741 117),Z7250,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3858,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),(R (R Z4851 u14 14) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2189,(R Z5834 u120 120),Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R Z7465 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z905,Z4142,Z905,Z905⟩,⟨(R u91 Z1590 91),Z5137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨(R u128 Z3097 128),Z7708,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,(R Z4566 u106 106),Z1119,Z1119⟩,⟨(R u117 Z1900 117),(R Z5528 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2609,(R Z7053 u16 16),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z373 68),Z3725,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2022,(R Z5718 u112 112),Z2022,Z2022⟩,⟨(R u53 Z2759 53),(R Z7305 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3880,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1472,Z1472⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u57 Z2949 57),Z7502,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z961 91),Z4222,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u1 Z1668 1),Z5182,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2362,Z6594,Z2362,Z2362⟩,⟨Z3183,Z7764,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3568,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R Z4624 u112 112),Z1151,Z1151⟩,⟨Z1942,Z5558,Z1942,Z1942⟩,⟨Z2665,Z7120,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3763,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2056,(R Z5762 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2810 53),(R Z7423 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R Z3996 u14 14) u78 78),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1500,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1500,Z1500⟩,⟨Z2247,Z6206,Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z7576,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4286 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R Z5274 u106 106),Z1744,Z1744⟩,⟨Z2409,Z6734,Z2409,Z2409⟩,⟨(R u128 Z3242 128),Z7837,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z4490,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R Z5366 u112 112),Z1815,Z1815⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6902 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨Z270,Z3639,Z270,Z270⟩,⟨Z1179,Z4682,Z1179,Z1179⟩,⟨Z1968,Z5662,Z1968,Z1968⟩,⟨(R u53 Z2725 53),(R Z7191 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3828,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2140,(R Z5800 u112 112),Z2140,Z2140⟩,⟨(R u57 Z2914 57),(R Z7449 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z873,(R (R (R Z4034 u14 14) u78 78) u120 120),Z873,Z873⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4903 u14 14) u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2318,Z6358,Z2318,Z2318⟩,⟨(R Z3075 u64 64),Z7673,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3422,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z4538 u120 120),Z1103,Z1103⟩,⟨(R u68 Z1857 68),(R Z5397 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6968,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z334,Z3692,Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4760 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2005,(R (R Z5689 u112 112) u120 120),Z2005,Z2005⟩,⟨(R u117 Z2747 117),Z7260,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3862,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2207,(R Z5842 u112 112),Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R Z7472 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z914,(R Z4162 u112 112),Z914,Z914⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5148 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2345,Z6478,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7735,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3506,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R Z4578 u106 106),Z1123,Z1123⟩,⟨(R u117 Z1909 117),(R Z5535 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2622,(R Z7072 u16 16),Z2622,Z2622⟩⟩,⟨⟨Z384,Z3733,Z384,Z384⟩,⟨Z1289,(R (R Z4778 u14 14) u78 78),Z1289,Z1289⟩,⟨Z2026,(R Z5728 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z7359,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3884,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R (R Z4871 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2233,(R Z6042 u16 16),Z2233,Z2233⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4234,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),(R Z5198 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6630,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u128 Z3198 128),Z7787,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3589,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z4634 u120 120),Z1158,Z1158⟩,⟨Z1948,(R Z5566 u112 112),Z1948,Z1948⟩,⟨Z2671,Z7126,Z2671,Z2671⟩⟩,⟨⟨Z450,Z3778,Z450,Z450⟩,⟨Z1326,(R (R Z4796 u14 14) u78 78),Z1326,Z1326⟩,⟨(R Z2079 u120 120),(R (R Z5768 u106 106) u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2820 53),(R Z7428 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4007 u14 14) u78 78),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1505,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1505,Z1505⟩,⟨Z2259,(R Z6298 u16 16),Z2259,Z2259⟩,⟨(R u57 Z3013 57),Z7637,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4300 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1762 u106 106),Z5287,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2413,(R Z6785 u16 16),Z2413,Z2413⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z4506,Z1076,Z1076⟩,⟨(R u4 Z1825 4),(R (R Z5375 u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2465,(R Z6934 u16 16),Z2465,Z2465⟩⟩,⟨⟨(R Z279 u78 78),Z3645,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),Z4702,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1973,(R (R Z5668 u106 106) u120 120),Z1973,Z1973⟩,⟨(R u53 Z2731 53),(R Z7195 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3832,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R (R Z4843 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2147,(R Z5818 u112 112),Z2147,Z2147⟩,⟨(R u57 Z2920 57),(R Z7456 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z887,(R (R Z4042 u14 14) u78 78),Z887,Z887⟩,⟨(R u32 Z1557 32),(R Z5081 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2322,Z6386,Z2322,Z2322⟩,⟨(R u128 Z3084 128),Z7679,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3465,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z4550,Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R Z5404 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2573,Z6995,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z346 4),Z3712,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z5695,Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R Z7297 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z612 15),Z3868,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u91 Z1430 91),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2213,(R Z5846 u112 112),Z2213,Z2213⟩,⟨(R u121 Z2941 121),(R Z7477 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z930,Z4178,Z930,Z930⟩,⟨(R u32 Z1617 32),(R Z5158 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2349,Z6502,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7744,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,Z4602,Z1127,Z1127⟩,⟨(R u117 Z1917 117),Z5541,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2636,(R Z7078 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z405 1),Z3739,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1299,(R (R Z4782 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2030,(R Z5736 u112 112),Z2030,Z2030⟩,⟨(R u117 Z2787 117),(R Z7399 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z3978 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1484,(R (R Z4875 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨(R u121 Z2973 121),Z7525,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4242,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,Z5234,Z1706,Z1706⟩,⟨Z2401,Z6662,Z2401,Z2401⟩,⟨Z3204,Z7794,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3595,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,Z4648,Z1163,Z1163⟩,⟨Z1952,(R Z5571 u112 112),Z1952,Z1952⟩,⟨Z2690,Z7133,Z2690,Z2690⟩⟩,⟨⟨Z464,Z3784,Z464,Z464⟩,⟨Z1331,(R (R Z4815 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2083,(R (R Z5773 u106 106) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2844 117),(R Z7432 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z811,(R (R Z4014 u14 14) u78 78),Z811,Z811⟩,⟨(R u32 Z1513 32),(R (R Z4891 u14 14) u78 78),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2267,(R Z6314 u16 16),Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z7646,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u53 Z1027 53),Z4374,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1770,(R Z5299 u120 120),Z1770,Z1770⟩,⟨(R u15 Z2417 15),(R Z6790 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38600 ok38600)
