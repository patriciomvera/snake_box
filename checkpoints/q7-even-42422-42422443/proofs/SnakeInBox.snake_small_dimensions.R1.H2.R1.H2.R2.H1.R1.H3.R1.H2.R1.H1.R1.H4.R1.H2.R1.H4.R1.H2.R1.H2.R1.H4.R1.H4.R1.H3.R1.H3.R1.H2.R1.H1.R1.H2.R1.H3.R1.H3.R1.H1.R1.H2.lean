import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22552 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691297868) (lf 90117) (lf 90117)) (node (lf 12148088997) (lf 1022431474152505358) (lf 12148088997) (lf 12148088997)) (node (lf 7047159881) (lf 104464342564896) (lf 7047159881) (lf 7047159881)) (lf 15638077617)) (node (node (lf 10403029131) (lf 1144039658738401380) (lf 10403029131) (lf 10403029131)) (node (lf 96768433094796) (lf 15235055652) (lf 96768433094796) (lf 96768433094796)) (node (lf 5839167571) (lf 122058944790596) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (node (lf 828761849185206420) (lf 140752723771472) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564368585) (lf 3211569)) (node (node (lf 10403094669) (lf 126458199326806) (lf 10403094669) (lf 10403094669)) (node (lf 34638576082975) (lf 87970862596116) (lf 34638576082975) (lf 34638576082975)) (lf 811075) (lf 3408231))) (node (node (node (lf 1335443) (lf 15301910628) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1044959918052671508) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698520779) (lf 127554355527716) (lf 14698520779) (lf 14698520779)) (lf 2056403)) (node (node (lf 13758505101) (lf 13690830878) (lf 13758505101) (lf 13758505101)) (node (lf 105015105904783) (lf 1022420481317765168) (lf 105015105904783) (lf 105015105904783)) (lf 12544308436063486623812) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 112162400469046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 7674566187574735667212) (lf 105015642841239) (lf 105015642841239)) (lf 1126021967331868826) (lf 3522875)) (node (node (lf 52229017165851) (lf 139653412798566) (lf 52229017165851) (lf 52229017165851)) (node (lf 4765294659) (lf 7010456384819777716246) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3375485))) (node (node (node (lf 581639) (lf 1008918475777507404) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 1022420479841370138) (lf 11342766245) (lf 11342766245)) (node (lf 114362968211596) (lf 122057602613296) (lf 114362968211596) (lf 114362968211596)) (lf 7986798647)) (node (node (lf 5435957263) (lf 1135026961187029022) (lf 5435957263) (lf 5435957263)) (node (lf 1450129) (lf 1022421581634715708) (lf 1450129) (lf 1450129)) (lf 52232775720983) (lf 3326221)) (node (node (lf 3825410069) (lf 116560715481146) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 7010456380421731205134) (lf 12416622745) (lf 12416622745)) (lf 123710025195735) (lf 3178833)) (node (node (lf 52231030431759) (lf 8412724223781565628506) (lf 52231030431759) (lf 52231030431759)) (node (lf 117111747322053) (lf 104463671476246) (lf 117111747322053) (lf 117111747322053)) (lf 15638257865) (lf 1089566))) (node (node (node (lf 1253509) (lf 1135024762902249558) (lf 1253509) (lf 1253509)) (node (lf 11745452195) (lf 1022431475360464928) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 122058407919676) (lf 1712209) (lf 1712209)) (lf 2089211)) (node (node (lf 14027202705) (lf 9371900848231422787630) (lf 14027202705) (lf 14027202705)) (node (lf 33538661834773) (lf 1022431477776384068) (lf 33538661834773) (lf 33538661834773)) (lf 972895731106496662) (lf 3408159)) (node (node (lf 1269787) (lf 117661435084876) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8191210130727875624974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1585320401457250336) (lf 3359067)) (node (node (lf 11476967587) (lf 1022421578413490188) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 104463939911706) (lf 15503794375) (lf 15503794375)) (lf 614443) (lf 1144013269854748677)))) (node (node (node (node (lf 548883) (lf 14228168788) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1044959917650018318) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 107762877497376) (lf 15638012103) (lf 15638012103)) (lf 15570960560)) (node (node (lf 11476885643) (lf 11677319198) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 1022418281623388198) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 118761215164496) (lf 14698586323) (lf 14698586323)) (lf 141304358756543)) (node (node (lf 83418980840614172431630340) (lf 8412670159695316156468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 15235530846) (lf 34638441930791) (lf 34638441930791)) (lf 8265118743802991411352) (lf 3424565)) (node (node (lf 12684894357) (lf 125358956118106) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672815) (lf 101165002326036) (lf 69823216672815) (lf 69823216672815)) (lf 1859747) (lf 3391851))) (node (node (node (lf 106501) (lf 15436128358) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 1022418280549646358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 7010591501604692099110) (lf 1663115) (lf 1663115)) (lf 1728691)) (node (node (lf 81604190059559036492267526) (lf 15033171998) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780697969082510) (lf 1022435874480783408) (lf 855780697969082510) (lf 855780697969082510)) (lf 12544308436063486509076) (lf 3416479)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 104463000387596) (lf 855784546461073558) (lf 855784546461073558)) (lf 1826911) (lf 3457347)) (node (node (lf 34636831121423) (lf 8486466156383682871372) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161584323) (lf 6493974572352735019030) (lf 14161584323) (lf 14161584323)) (lf 127558852821190) (lf 3473789))) (node (node (node (lf 1630343) (lf 1144026464598868044) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 15234973722) (lf 11879653541) (lf 11879653541)) (node (lf 14966988999) (lf 118759604551736) (lf 14966988999) (lf 14966988999)) (lf 17248755897)) (node (node (lf 3288604689) (lf 1035953265466703902) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1022435875286089788) (lf 3959873587) (lf 3959873587)) (lf 103367511432038939215151174) (lf 3195157)) (node (node (lf 5973155865) (lf 125356808634426) (lf 5973155865) (lf 5973155865)) (node (lf 33539064487979) (lf 7010483402019495477262) (lf 33539064487979) (lf 33539064487979)) (lf 17114603743) (lf 3375445)) (node (node (lf 1297054836638023696) (lf 9372081019704308629600) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8412634141899923931268) (lf 107762206408726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241449) (lf 119855827861534))) (node (node (node (lf 1384593) (lf 1035947769988956250) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 1022439171941974048) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 8191237178713918963774) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 68727329366077)) (node (node (lf 1812127763) (lf 8264961099116549947444) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 140752723673156) (lf 33538661720085) (lf 33538661720085)) (lf 53332287348821) (lf 3211553)) (node (node (lf 10404224882845061103626) (lf 126457528238156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548349) (lf 108861181181966) (lf 1548349) (lf 1548349)) (lf 123710025113761) (lf 3490139)) (node (node (lf 12013887651) (lf 1022435872064864268) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 122056126218266) (lf 15503909063) (lf 15503909063)) (lf 2056395) (lf 12214902838)))) (node (node (node (node (lf 1335429) (lf 14362386518) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1022418280415428628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 122056528871456) (lf 14564335817) (lf 14564335817)) (lf 958563)) (node (node (lf 1206973497100812292) (lf 12214255646) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34637770711055) (lf 1022425978204897318) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 17181638744) (lf 14430134467) (lf 14430134467)) (lf 17249067261)) (node (node (lf 14295408787) (lf 9298185932829023305780) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 2097403) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12765696389844702937114) (lf 3473719)) (node (node (lf 87971266199692) (lf 125359358771296) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866551) (lf 107762072190996) (lf 140200551866551) (lf 140200551866551)) (lf 107598678076773038304280644) (lf 3359091))) (node (node (node (lf 1155205) (lf 16912539772) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 1022431474689376278) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 8560145025396877279270) (lf 44535388872717) (lf 44535388872717)) (lf 8389566517)) (node (node (lf 96216999387275) (lf 17046683678) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369121227842846736) (lf 1022420481854636088) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 118761551708308) (lf 3227913)) (node (node (lf 963870386017198214) (lf 9371900852629469298742) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1405154423445291048) (lf 7010429358823966933006) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 69825498701911) (lf 3227975)) (node (node (lf 34636696870935) (lf 8265123246295321624660) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 7969714098252183502870) (lf 1613893) (lf 1613893)) (lf 57731273498697) (lf 3383707))) (node (node (node (lf 598033) (lf 1026937269984591879) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 1022408385615937568) (lf 15637815465) (lf 15637815465)) (node (lf 13624729743) (lf 7674701321951836094524) (lf 13624729743) (lf 13624729743)) (lf 17181638840)) (node (node (lf 10805715087) (lf 100067235512366) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 1130517868430622782) (lf 12148170899) (lf 12148170899)) (lf 122610110881991) (lf 3326229)) (node (node (lf 14563877015) (lf 7896161328929044070458) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 7010510423617259749390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17114587351) (lf 3539285)) (node (node (lf 10625756950164884619280) (lf 1022399588180606988) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 6936696432321592819738) (lf 1630279) (lf 1630279)) (lf 893027) (lf 139646903238686))) (node (node (node (lf 1646761) (lf 1026943867054456839) (lf 1646761) (lf 1646761)) (node (lf 12684976293) (lf 1022413883442593828) (lf 12684976293) (lf 12684976293)) (node (lf 1712329) (lf 1153035866567475262) (lf 1712329) (lf 1712329)) (lf 1711436586065690684)) (node (node (lf 14161191059) (lf 112162266251316) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1022439174492110918) (lf 101716973740181) (lf 101716973740181)) (lf 12691792317210304249880) (lf 3195173)) (node (node (lf 12550627467) (lf 119860995244116) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 6789077440436839301140) (lf 16980091067) (lf 16980091067)) (lf 141302345375905) (lf 3375457)) (node (node (lf 55528894308389) (lf 140752723214348) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 7674638256163890004000) (lf 5436416071) (lf 5436416071)) (lf 8389501029) (lf 12482723845)))) (node (node (node (node (lf 1597575) (lf 14630838362) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 1022425976996937748) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 8560081973902582349860) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 9731940491) (lf 981886979388424222) (lf 9731940491) (lf 9731940491)) (node (lf 97318524510351) (lf 1022439172344627238) (lf 97318524510351) (lf 97318524510351)) (lf 8043744303020015894674) (lf 2105597)) (node (node (lf 7822230218758660702340) (lf 7822257256844736544822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 6493893502061884063756) (lf 101717107957911) (lf 101717107957911)) (lf 122610245066907) (lf 3359035)) (node (node (lf 103364831641740) (lf 126459138850916) (lf 103364831641740) (lf 103364831641740)) (node (lf 1144019321196298414) (lf 122055723565076) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 127558718603460) (lf 3252619))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 1044959918186889238) (lf 7046766629) (lf 7046766629)) (node (lf 114362968260804) (lf 103365904662576) (lf 114362968260804) (lf 114362968260804)) (lf 8523800679)) (node (node (lf 1187857) (lf 1026938369496236062) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 1022431476971077688) (lf 1450159) (lf 1450159)) (lf 1761367) (lf 3195149)) (node (node (lf 2214797335) (lf 9298167919530025418806) (lf 2214797335) (lf 2214797335)) (node (lf 12416639157) (lf 7010438366023221690382) (lf 12416639157) (lf 12416639157)) (lf 52232909938719) (lf 3375437)) (node (node (lf 52231030431771) (lf 9298167937122211463254) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111478853827) (lf 1153012774138593302) (lf 117111478853827) (lf 117111478853827)) (lf 15638257893) (lf 3506559))) (node (node (node (lf 1253511) (lf 981902375571374166) (lf 1253511) (lf 1253511)) (node (lf 1433771) (lf 1022421579755667488) (lf 1433771) (lf 1433771)) (node (lf 114362766901390) (lf 107764756545596) (lf 114362766901390) (lf 114362766901390)) (lf 1040507)) (node (node (lf 11879456909) (lf 123156980039726) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1130525565012131902) (lf 12550824099) (lf 12550824099)) (lf 118211661586583) (lf 3277079)) (node (node (lf 12416458905) (lf 8412724206189379584058) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 7010609502809062080526) (lf 105015911276715) (lf 105015911276715)) (lf 53332690018337) (lf 3211609)) (node (node (lf 123156108083344) (lf 1022408384273760268) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 8191093043734633545754) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909387) (lf 11678048302))) (node (node (node (lf 1812045835) (lf 1135030260460388448) (lf 1812045835) (lf 1812045835)) (node (lf 11879620749) (lf 1022424878559035428) (lf 11879620749) (lf 11879620749)) (node (lf 14027432081) (lf 122058542137406) (lf 14027432081) (lf 14027432081)) (lf 140754468946108)) (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 15235416144) (lf 101716973625493) (lf 101716973625493)) (lf 14564384969) (lf 3227943)) (node (node (lf 981886983751221386) (lf 138552693194836) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 8191048004439824875540) (lf 1564735) (lf 1564735)) (lf 1153045214564843680) (lf 3375461)) (node (node (lf 99517145063587) (lf 1022407284896333838) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286981) (lf 103364830920736) (lf 5973286981) (lf 5973286981)) (lf 7449927727) (lf 954865384644313146))))) (node (node (node (node (node (lf 155659) (lf 13690830855) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 1022435872199081998) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 8191210140623480274976) (lf 13490512069) (lf 13490512069)) (lf 17248690353)) (node (node (lf 10403045515) (lf 1144040758250029158) (lf 10403045515) (lf 10403045515)) (node (lf 103365905563788) (lf 1022439172210409508) (lf 103365905563788) (lf 103365905563788)) (node (lf 6107603027) (lf 17181474884) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902398014)) (node (node (lf 46732801155093) (lf 8043699249423435006004) (lf 46732801155093) (lf 46732801155093)) (node (lf 846776247694688404) (lf 15235481688) (lf 846776247694688404) (lf 846776247694688404)) (lf 14564368537) (lf 3244337)) (node (node (lf 12684845205) (lf 138552827412566) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 7231862348601457147924) (lf 69823216705583) (lf 69823216705583)) (lf 1876195) (lf 3424615))) (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 140752723279892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 6789194543922755797030) (lf 13758980235) (lf 13758980235)) (lf 2056371)) (node (node (lf 13758505101) (lf 14227767326) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 1022424879364341808) (lf 105015105872015) (lf 105015105872015)) (lf 12544182333624451366932) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 116560447045686) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855785096552530086) (lf 87970325725196) (lf 855785096552530086) (lf 855785096552530086)) (lf 1126021967331803290) (lf 3350935)) (node (node (lf 18144022421519) (lf 139654889193596) (lf 18144022421519) (lf 18144022421519)) (node (lf 97322144410151951708749891) (lf 84672461881366) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 108203214782563847118798918) (lf 3391869))) (node (node (node (lf 1171591) (lf 1026932874287022156) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 1022421579353014298) (lf 11879653543) (lf 11879653543)) (node (lf 14027415751) (lf 17181311024) (lf 14027415751) (lf 14027415751)) (lf 7986667575)) (node (node (lf 2214731789) (lf 1144034160575987742) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1022424880169648188) (lf 1466419) (lf 1466419)) (lf 48934106488855) (lf 3162383)) (node (node (lf 5972893717) (lf 117660227125306) (lf 5972893717) (lf 5972893717)) (node (lf 833265998702641304) (lf 84671925010446) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101321435) (lf 3211601)) (node (node (lf 86441664369572614550798358) (lf 9298167939321234718810) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840344261) (lf 8191210135125922136086) (lf 125907840344261) (lf 125907840344261)) (lf 15638257833) (lf 1105950))) (node (node (node (lf 1384581) (lf 1144031962157006934) (lf 1384581) (lf 1384581)) (node (lf 12550791339) (lf 1022435873407041568) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632368042000) (lf 127555966140476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056411)) (node (node (lf 1204243) (lf 9298122879135705120814) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 1022435875822960708) (lf 33538930286629) (lf 33538930286629)) (lf 999917878962077846) (lf 3490079)) (node (node (lf 50031738740763) (lf 119860458373196) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 8560145012202737745934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 123710025179345) (lf 3391835)) (node (node (lf 12013838499) (lf 1022424876948422668) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 8191210137324945391642) (lf 127008023060679) (lf 127008023060679)) (lf 109412288176133264657432618) (lf 1144013269854748679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 140752723230734) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 108862389141536) (lf 14027399365) (lf 14027399365)) (lf 17181573296)) (node (node (lf 13624369291) (lf 837768490630152222) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 1022420480646676518) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916739) (lf 122059750096976) (lf 14295916739) (lf 14295916739)) (lf 140754603163870)) (node (node (lf 10182981059645284720644) (lf 9371900851529957670964) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 16846143582) (lf 31339772698647) (lf 31339772698647)) (lf 1794139) (lf 3522869)) (node (node (lf 12684894349) (lf 126458467762266) (lf 12684894349) (lf 12684894349)) (node (lf 69823216672799) (lf 7010609506107596963860) (lf 69823216672799) (lf 69823216672799)) (lf 1876069) (lf 3457387))) (node (node (node (lf 172037) (lf 15436144742) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1022420479572934678) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 8560118003799113007142) (lf 14698504387) (lf 14698504387)) (lf 137454121795762)) (node (node (lf 9961376916589078724614) (lf 15301640222) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780147877691534) (lf 15235153968) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311307530389) (lf 3514795)) (node (node (lf 819738705199775878) (lf 125356540198966) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 107761535320076) (lf 1515577) (lf 1515577)) (lf 53332690034775) (lf 3342661)) (node (node (lf 52229017165839) (lf 8486529206778466173004) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 6789122477532624715798) (lf 14161600707) (lf 14161600707)) (lf 127558852821158) (lf 3506557))) (node (node (node (lf 139271) (lf 963886877550231636) (lf 139271) (lf 139271)) (node (lf 12416524453) (lf 1022439171539320858) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 122058139484216) (lf 14027382927) (lf 14027382927)) (lf 15638143161)) (node (node (lf 5436088337) (lf 1144052852273938462) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 15235252284) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151126) (lf 3227925)) (node (node (lf 10268893333) (lf 126456320278586) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 7674566188674247294990) (lf 32439015923739) (lf 32439015923739)) (lf 14967070935) (lf 3424597)) (node (node (lf 10625756950164884619280) (lf 9298194966416557129828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670170696942895236) (lf 122055857782806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908937) (lf 125353386082334))) (node (node (node (lf 1646737) (lf 1035947770123173978) (lf 1646737) (lf 1646737)) (node (lf 11879669925) (lf 1044959918857977888) (lf 11879669925) (lf 11879669925)) (node (lf 15101206733) (lf 7969930293024530235454) (lf 15101206733) (lf 15101206733)) (lf 1711436586065756268)) (node (node (lf 10134659219) (lf 9297978767246163886132) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1022431477910601798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 103971162662587912732344344) (lf 3244321)) (node (node (lf 10404368998033136959498) (lf 138552156323916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723570860085) (lf 122055320911886) (lf 68723570860085) (lf 68723570860085)) (lf 141302345490593) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 15234859020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 17181130778) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056363) (lf 12214919222)))) (node (node (node (node (lf 1138823) (lf 14362402902) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 1022420479438716948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 17181179936) (lf 15638077641) (lf 15638077641)) (lf 958547)) (node (node (lf 9887797105876965343236) (lf 1008906378532012062) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 1022431475763118118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 127558247841886) (lf 14430134419) (lf 14430134419)) (lf 2105599)) (node (node (lf 12147957909) (lf 9371972909123995729972) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 1044959923018727518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 12765696388194831515674) (lf 3227961)) (node (node (lf 103364831690900) (lf 126458870415456) (lf 103364831690900) (lf 103364831690900)) (node (lf 140200551866543) (lf 8191237155624174780436) (lf 140200551866543) (lf 140200551866543)) (lf 107598678076773038304280612) (lf 3391859))) (node (node (node (lf 1220741) (lf 17046683653) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 1022435872735952918) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1153025969352065062) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852564565)) (node (node (lf 11745239183) (lf 963882476215304222) (lf 11745239183) (lf 11745239183)) (node (lf 167129056083984) (lf 1022421581366280248) (lf 167129056083984) (lf 167129056083984)) (lf 972894631594852500) (lf 3260681)) (node (node (lf 963870385950048390) (lf 8486466144289054965814) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1405154423445192728) (lf 5682272792713718054926) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 53332690001951) (lf 3260743)) (node (node (lf 52228882915351) (lf 9371981933915436531796) (lf 52228882915351) (lf 52228882915351)) (node (lf 55531042054213) (lf 87970996813846) (lf 55531042054213) (lf 55531042054213)) (lf 57731273498665) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 1035944471588290644) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1022413883174158368) (lf 15637881001) (lf 15637881001)) (node (lf 14966939791) (lf 7969849227131725791292) (lf 14966939791) (lf 14966939791)) (lf 15571026104)) (node (node (lf 11879456911) (lf 102266258800686) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 1130522266477199422) (lf 12550856883) (lf 12550856883)) (lf 122610110881943) (lf 3162391)) (node (node (lf 10805780629) (lf 8265096210403906191418) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 91268994875406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1144037465621479638) (lf 3408215)) (node (node (lf 1297089471455625232) (lf 1022401787203895308) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 7010483408616565243930) (lf 56630687899719) (lf 56630687899719)) (lf 893003) (lf 139647037456414))) (node (node (node (lf 7379454317793767374980) (lf 1026943869403299936) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11476967565) (lf 1022418281489170468) (lf 11476967565) (lf 11476967565)) (node (lf 1843409) (lf 118760007204926) (lf 1843409) (lf 1843409)) (lf 14020088513050675347516)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1044959921408114758) (lf 99517816152213) (lf 99517816152213)) (lf 123709622509781) (lf 3260709)) (node (node (lf 14698111115) (lf 123159530176596) (lf 14698111115) (lf 14698111115)) (node (lf 1548469) (lf 7010438369321756573716) (lf 1548469) (lf 1548469)) (lf 1153045214564909264) (lf 3408225)) (node (node (lf 10773132748219717271556) (lf 1022398488803180558) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 96767761055776) (lf 5973286983) (lf 5973286983)) (lf 7315693645) (lf 12483338298)))) (node (node (node (node (lf 1204363) (lf 15033171973) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 1022431474555158548) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 101166076067876) (lf 6107537483) (lf 6107537483)) (lf 679987)) (node (node (lf 1155211) (lf 1008908577555300382) (lf 1155211) (lf 1155211)) (node (lf 105015240155303) (lf 1044959919260631078) (lf 105015240155303) (lf 105015240155303)) (lf 1744981) (lf 17249050849)) (node (node (lf 1237015) (lf 8043618185729653817398) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7674485122781442850828) (lf 105015777091751) (lf 105015777091751)) (lf 122610245001371) (lf 3391803)) (node (node (lf 18144022454295) (lf 138553766936676) (lf 18144022454295) (lf 18144022454295)) (node (lf 139650796044470) (lf 17181081620) (lf 139650796044470) (lf 139650796044470)) (lf 127558718603428) (lf 3449251))) (node (node (node (lf 122887) (lf 954875280248963148) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 1022405086678351898) (lf 3825606697) (lf 3825606697)) (node (lf 936861435992506508) (lf 104465416306736) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800663)) (node (node (lf 1140973581) (lf 1135024762163740702) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 1022435875017654328) (lf 11879702697) (lf 11879702697)) (lf 52232775721043) (lf 3244301)) (node (node (lf 3825410071) (lf 9371954895824997842998) (lf 3825410071) (lf 3825410071)) (node (lf 12416639145) (lf 82472901722126) (lf 12416639145) (lf 12416639145)) (lf 69825364451359) (lf 3440973)) (node (node (lf 34636696838159) (lf 8486529212276024311894) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747289283) (lf 7010555464011580047382) (lf 117111747289283) (lf 117111747289283)) (lf 15638257893) (lf 3539327))) (node (node (node (lf 1384583) (lf 1008923973335646294) (lf 1384583) (lf 1384583)) (node (lf 1400995) (lf 1130507970812559392) (lf 1400995) (lf 1400995)) (node (lf 122059750981774) (lf 108864268189756) (lf 122059750981774) (lf 122059750981774)) (lf 1007707)) (node (node (lf 14026940557) (lf 126455514972206) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1044959920871243838) (lf 12550824083) (lf 12550824083)) (lf 122609976533143) (lf 3326231)) (node (node (lf 14563942553) (lf 9371954898024021098554) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 103363622961166) (lf 105015911211163) (lf 105015911211163)) (lf 53332689952801) (lf 3227993)) (node (node (lf 2617548835) (lf 1022413881831981068) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 8191183115727181119514) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 909355) (lf 12080021509))) (node (node (node (lf 2885787659) (lf 1144037459110920197) (lf 2885787659) (lf 2885787659)) (node (lf 12685025421) (lf 1022425978070679588) (lf 12685025421) (lf 12685025421)) (node (lf 15101206729) (lf 127556100358206) (lf 15101206729) (lf 15101206729)) (lf 16980590780)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 16846028880) (lf 103915996881045) (lf 103915996881045)) (lf 14564384921) (lf 3309863)) (node (node (lf 10805797013) (lf 139652204838996) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 6789122476433113088020) (lf 34638576148527) (lf 34638576148527)) (lf 1153045214162190496) (lf 3424613)) (node (node (lf 12148056227) (lf 1022413881966198798) (lf 12148056227) (lf 12148056227)) (node (lf 7047028805) (lf 8191201133424225517600) (lf 7047028805) (lf 7047028805)) (lf 8523735087) (lf 1135009369739460666))))) (node (node (node (node (node (lf 286731) (lf 13691314252) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 15234875406) (lf 15369412773) (lf 15369412773)) (node (lf 14027399367) (lf 8560145022098342395936) (lf 14027399367) (lf 14027399367)) (lf 17181769936)) (node (node (lf 11476787339) (lf 1144052852273938439) (lf 11476787339) (lf 11476787339)) (node (lf 103365502861452) (lf 1044959919126413348) (lf 103365502861452) (lf 103365502861452)) (node (lf 6107619411) (lf 122059079008326) (lf 6107619411) (lf 6107619411)) (lf 14093884496544365527102)) (node (node (lf 10182836929063844724740) (lf 8412634130898297126964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163456660) (lf 1044959922616074328) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101272265) (lf 3260721)) (node (node (lf 12684845197) (lf 139652339056726) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705567) (lf 7010510426915794632724) (lf 69823216705567) (lf 69823216705567)) (lf 1892579) (lf 3457383))) (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1022405086409916438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 96768163708966) (lf 1663171) (lf 1663171)) (lf 1859795)) (node (node (lf 1679501) (lf 14362001438) (lf 1679501) (lf 1679501)) (node (lf 855780697969082534) (lf 1022425978875985968) (lf 855780697969082534) (lf 855780697969082534)) (lf 12544308436063486623764) (lf 3260675)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096552530070) (lf 7674638245168773726220) (lf 855785096552530070) (lf 855785096552530070)) (lf 1126020317460381850) (lf 3547567)) (node (node (lf 34636831121431) (lf 8412670172889455689804) (lf 34636831121431) (lf 34636831121431)) (node (lf 13356277955) (lf 8191048005539336503318) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3416479))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 1022425977399590938) (lf 12416524455) (lf 12416524455)) (node (lf 14966989003) (lf 104465953177656) (lf 14966989003) (lf 14966989003)) (lf 17248887001)) (node (node (lf 3288473613) (lf 1135030259721961502) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1022425979681292348) (lf 3691421747) (lf 3691421747)) (lf 65427317907527) (lf 3211535)) (node (node (lf 3825475609) (lf 119859250413626) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 8191048001141289992206) (lf 1531963) (lf 1531963)) (lf 140202833862875) (lf 3244369)) (node (node (lf 86441664369572064459407374) (lf 8486529214475047567450) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 8560145016600784257046) (lf 125908377247941) (lf 125908377247941)) (lf 1908965) (lf 112159246352414))) (node (node (node (lf 1646725) (lf 1026940570734198874) (lf 1646725) (lf 1646725)) (node (lf 11745452171) (lf 15235022880) (lf 11745452171) (lf 11745452171)) (node (lf 1513254010118275088) (lf 17181409340) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2056379)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 15235317828) (lf 33538930286613) (lf 33538930286613)) (lf 999917328870719638) (lf 3522847)) (node (node (lf 50031738707987) (lf 123158993305676) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 1153025967741452302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123710025179297) (lf 3440987)) (node (node (lf 11476983971) (lf 1022425976460066828) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 1153025968546758682) (lf 14430036163) (lf 14430036163)) (lf 1859787) (lf 1144013270459334708)))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1022405086275698708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 114359947362336) (lf 14564270277) (lf 14564270277)) (lf 140753059315888)) (node (node (lf 7453250302387237781643) (lf 12080021534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1022421580158320678) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 17181573200) (lf 14295916691) (lf 14295916691)) (lf 140754603163838)) (node (node (lf 10268876947) (lf 9371909858729212428340) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 15571116136) (lf 34638307581975) (lf 34638307581975)) (lf 12765696389844703002698) (lf 3408183)) (node (node (lf 12684796045) (lf 138553095848026) (lf 12684796045) (lf 12684796045)) (node (lf 69823216607263) (lf 103364025614356) (lf 69823216607263) (lf 69823216607263)) (lf 59930430971941) (lf 3285391))) (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 855766399216762902) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 7231979452087373643814) (lf 14698504331) (lf 14698504331)) (lf 8389566565)) (node (node (lf 9961448974183116652550) (lf 15435874334) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1369121227842846736) (lf 1044959919931719728) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 119311307415701) (lf 3383707)) (node (node (lf 963853893275631750) (lf 138550679928886) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 17181016076) (lf 31339772813353) (lf 31339772813353)) (lf 69825498701915) (lf 3162439)) (node (node (lf 52231030448159) (lf 9372081008709192351820) (lf 52231030448159) (lf 52231030448159)) (node (lf 14161633475) (lf 6936696430122569564182) (lf 14161633475) (lf 14161633475)) (lf 127008761233574) (lf 3539325))) (node (node (node (lf 204817) (lf 981901276059746388) (lf 204817) (lf 204817)) (node (lf 15637749925) (lf 1044959918455324698) (lf 15637749925) (lf 15637749925)) (node (lf 14966988943) (lf 127555697705016) (lf 14966988943) (lf 14966988943)) (lf 17181769944)) (node (node (lf 5436219409) (lf 98967723868206) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1044959920737026108) (lf 12550840499) (lf 12550840499)) (lf 122610110882003) (lf 3277077)) (node (node (lf 10805780631) (lf 138550948364346) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 87970459942926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 140202699612375) (lf 3473749)) (node (node (lf 1297089471455674392) (lf 1022395190134030348) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 8412670172895966150788) (lf 17181098006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908905) (lf 126452897726494))) (node (node (node (lf 1384601) (lf 1135026961925505114) (lf 1384601) (lf 1384601)) (node (lf 12685025451) (lf 140752723378208) (lf 12685025451) (lf 12685025451)) (node (lf 1712333) (lf 114361960628286) (lf 1712333) (lf 1712333)) (lf 14020088513050675347516)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1022435875957178438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12691760790363645214744) (lf 3277089)) (node (node (lf 12550627475) (lf 139651667968076) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 17181032462) (lf 12685107381) (lf 12685107381)) (lf 123709622460577) (lf 3162463)) (node (node (lf 1351717) (lf 1022439170599796748) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1153043560733065242) (lf 1646665) (lf 1646665)) (lf 1663147) (lf 1144014369836744758)))) (node (node (node (node (lf 1204359) (lf 14630469637) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 1022421578950361108) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638143177) (lf 7010510435711887654948) (lf 15638143177) (lf 15638143177)) (lf 958515)) (node (node (lf 1207006482449645572) (lf 12482723870) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318524510375) (lf 1022435873809694758) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569923) (lf 17181687902) (lf 14698569923) (lf 14698569923)) (lf 17249067233)) (node (node (lf 14295441557) (lf 9372080995515052818484) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 140752723886174) (lf 105015777091763) (lf 105015777091763)) (lf 104576584825607806998102042) (lf 3277113)) (node (node (lf 103364831690892) (lf 138553498501216) (lf 103364831690892) (lf 103364831690892)) (node (lf 140200551833775) (lf 108861583835156) (lf 140200551833775) (lf 140200551833775)) (lf 107598678076771388835266596) (lf 3424627))) (node (node (node (lf 1351813) (lf 17046741118) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 15234940950) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 17181229094) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7852564533)) (node (node (lf 11745222795) (lf 1008922871206674462) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 1022424879901212728) (lf 11879702697) (lf 11879702697)) (lf 117112082825364) (lf 3293449)) (node (node (lf 1253401) (lf 9298122883533751631926) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 5903633721598635327502) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 69825498701855) (lf 3293511)) (node (node (lf 34636696870927) (lf 9298140915524447191126) (lf 34636696870927) (lf 34636696870927)) (node (lf 55531042086981) (lf 8191075027137100775446) (lf 55531042086981) (lf 55531042086981)) (lf 1621353597059530792) (lf 3441023))) (node (node (node (lf 1106053) (lf 1135023663390621780) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1022418281220735008) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 104466221613116) (lf 14966907023) (lf 14966907023)) (lf 140753059381432)) (node (node (lf 14026940559) (lf 112161863598126) (lf 14026940559) (lf 14026940559)) (node (lf 12282388643) (lf 16845881406) (lf 12282388643) (lf 12282388643)) (lf 119311441649815) (lf 3211543)) (node (node (lf 12416393365) (lf 9298122885732774887482) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 7010555459613533536270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1843297) (lf 3424599)) (node (node (lf 15100813465) (lf 1022405085738827788) (lf 15100813465) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 87971265249306) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 892971) (lf 837765197128482862))) (node (node (node (lf 1138699) (lf 1035951068523839584) (lf 1138699) (lf 1138699)) (node (lf 12684976269) (lf 1022420480512458788) (lf 12684976269) (lf 12684976269)) (node (lf 1712273) (lf 8191327250706466537534) (lf 1712273) (lf 1712273)) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 140752723689542) (lf 103916265447589) (lf 103916265447589)) (lf 14564384981) (lf 3309861)) (node (node (lf 14698373275) (lf 125358553464916) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 7969669061156398088212) (lf 16980091061) (lf 16980091061)) (lf 1013431976446263456) (lf 3490145)) (node (node (lf 10773348921001831055364) (lf 1022399588314824718) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 101165807632416) (lf 7047028807) (lf 7047028807)) (lf 8389501005) (lf 12483354682)))) (node (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1022435872601735188) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679563) (lf 8560118002699601379364) (lf 1679563) (lf 1679563)) (lf 111830139851395718072385586)) (node (node (lf 13758472331) (lf 1026922976333217822) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 140752723427366) (lf 97318524477583) (lf 97318524477583)) (lf 48933972254741) (lf 17249050849)) (node (node (lf 47832447049751) (lf 8264979114614571089974) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 7231790286609372577804) (lf 105015777091735) (lf 105015777091735)) (lf 120410684874907) (lf 3440955)) (node (node (lf 18144022454287) (lf 139653278580836) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044462) (lf 5903651740395191353366) (lf 139650796044462) (lf 139650796044462)) (lf 125909249589412) (lf 3187075))) (node (node (node (lf 188423) (lf 963882479503720524) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 1022407285701640218) (lf 7046832169) (lf 7046832169)) (node (lf 114362968260748) (lf 107763951239216) (lf 114362968260748) (lf 114362968260748)) (lf 8523800631)) (node (node (lf 2214731791) (lf 1144031961552699422) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 15235219512) (lf 11879702673) (lf 11879702673)) (lf 52232775721031) (lf 3260685)) (node (node (lf 5972893719) (lf 9372080996614564446262) (lf 5972893719) (lf 5972893719)) (node (lf 12416639129) (lf 8191029986742780477454) (lf 12416639129) (lf 12416639129)) (lf 69825364418591) (lf 3457357)) (node (node (lf 52228882882575) (lf 9298185951520720978006) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907840311491) (lf 7010609507207108591638) (lf 125907840311491) (lf 125907840311491)) (lf 1908967) (lf 1105925))) (node (node (node (lf 1646727) (lf 1026938371845161046) (lf 1646727) (lf 1646727)) (node (lf 1532075) (lf 1022424878290599968) (lf 1532075) (lf 1532075)) (node (lf 122059750949006) (lf 114361826410556) (lf 122059750949006) (lf 122059750949006)) (lf 1007675)) (node (node (lf 11879587985) (lf 138550143057966) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 140752723623998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 999917878962176198) (lf 3244315)) (node (node (lf 14564139161) (lf 9372080998813587701818) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 7969849201842958352398) (lf 102816351084699) (lf 102816351084699)) (lf 53332287299617) (lf 3277145)) (node (node (lf 3422855203) (lf 1022418279878557708) (lf 3422855203) (lf 3422855203)) (node (lf 118210990497987) (lf 7010609509406131847194) (lf 118210990497987) (lf 118210990497987)) (lf 811083) (lf 12080685108))) (node (node (node (lf 1812062219) (lf 1035953267547095140) (lf 1812062219) (lf 1812062219)) (node (lf 12684927117) (lf 1022431475628900388) (lf 12684927117) (lf 12684927117)) (node (lf 15101206673) (lf 17181425726) (lf 15101206673) (lf 15101206673)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571364) (lf 1022439175163199568) (lf 846777897163571364) (lf 846777897163571364)) (lf 15101272277) (lf 3457327)) (node (node (lf 10805797005) (lf 119861129461846) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148511) (lf 7010483405318030360596) (lf 34638576148511) (lf 34638576148511)) (lf 827491) (lf 3457381)) (node (node (lf 15369281699) (lf 1022420479036063758) (lf 15369281699) (lf 15369281699)) (node (lf 5973352521) (lf 7674701306558673305632) (lf 5973352521) (lf 5973352521)) (lf 17248886993) (lf 1144016568994218042))))) (node (node (node (node (node (lf 286739) (lf 14227767301) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1022439170734014478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1153025968949411872) (lf 14564270279) (lf 14564270279)) (lf 17181769904)) (node (node (lf 13624270987) (lf 1144052852877934716) (lf 13624270987) (lf 13624270987)) (node (lf 103365905514636) (lf 1022413883576811558) (lf 103365905514636) (lf 103365905514636)) (node (lf 14430150867) (lf 17181491270) (lf 14430150867) (lf 14430150867)) (lf 115457101795695841518534718)) (node (node (lf 10182981044251920580612) (lf 9371864822732938641460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 140752723837016) (lf 1499191) (lf 1499191)) (lf 15101272217) (lf 3309873)) (node (node (lf 10805747853) (lf 123159932829786) (lf 10805747853) (lf 10805747853)) (node (lf 34638307647519) (lf 96766955749396) (lf 34638307647519) (lf 34638307647519)) (lf 1859779) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 15435874309) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 1022408384944848918) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1794251) (lf 8560081975002093977638) (lf 1794251) (lf 1794251)) (lf 1859763)) (node (node (lf 1171471) (lf 14630469662) (lf 1171471) (lf 1171471)) (node (lf 792729753094504590) (lf 1022431476434206768) (lf 792729753094504590) (lf 792729753094504590)) (lf 12544308434414017740820) (lf 3326211)) (node (node (lf 118209782161559) (lf 119858981978166) (lf 118209782161559) (lf 118209782161559)) (node (lf 828762948696850582) (lf 7010609501709550452748) (lf 828762948696850582) (lf 828762948696850582)) (lf 9224371956382669815962) (lf 3359043)) (node (node (lf 52229017165847) (lf 9371900864724097204300) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624713411) (lf 1153006177068728342) (lf 13624713411) (lf 13624713411)) (lf 108203214782563297027211302) (lf 3441021))) (node (node (node (lf 1368199) (lf 1135019265344110668) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 1022431474957811738) (lf 15637749927) (lf 15637749927)) (node (lf 14027415695) (lf 107764488110136) (lf 14027415695) (lf 14027415695)) (lf 17248886969)) (node (node (lf 5435957261) (lf 1144037459110920222) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1022431477239513148) (lf 3959857203) (lf 3959857203)) (lf 52232641372183) (lf 3178773)) (node (node (lf 5972959257) (lf 123157785346106) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 6493974567954688507918) (lf 34638710399003) (lf 34638710399003)) (lf 15101321431) (lf 3260753)) (node (node (lf 1318945) (lf 9372081016405773746266) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1153025968278323222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481) (lf 117656804573214))) (node (node (node (lf 1253521) (lf 1026940570868416602) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 16845635616) (lf 12550758563) (lf 12550758563)) (node (lf 1513262256791027728) (lf 107764890763326) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2072701)) (node (node (lf 1812111379) (lf 7822239241346715402292) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1044959921273897028) (lf 31339638464533) (lf 31339638464533)) (lf 1777753) (lf 3178785)) (node (node (lf 50031738707979) (lf 125358016593996) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 107761669537806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 141302345490641) (lf 3473755)) (node (node (lf 12013854883) (lf 1022431474018287628) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 107762474844186) (lf 15503777987) (lf 15503777987)) (lf 1859755) (lf 12214255621)))) (node (node (node (node (lf 1204357) (lf 14362001413) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1022407285298987028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 118757993938976) (lf 15638012101) (lf 15638012101)) (lf 974965)) (node (node (lf 1155085) (lf 837769590141796382) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 1022424878693253158) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 122060286967896) (lf 14698602707) (lf 14698602707)) (lf 140204511576254)) (node (node (lf 12147925139) (lf 9371954894725486215220) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 2097379) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12765696389844703002650) (lf 3424567)) (node (node (lf 846764701211852940) (lf 139652607492186) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911309487) (lf 104463537258516) (lf 105015911309487) (lf 105015911309487)) (lf 57731139018789) (lf 3482023))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 1022425977131155478) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 104464745218086) (lf 1679437) (lf 1679437)) (lf 8389566549)) (node (node (lf 9961448981879765196806) (lf 16912449566) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 167129056133160) (lf 140752723509296) (lf 167129056133160) (lf 167129056133160)) (lf 118761551708356) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 139650191573046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 5534689832924518449166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332690034719) (lf 3211591)) (node (node (lf 17044242358287) (lf 8265105231896812109908) (lf 17044242358287) (lf 17044242358287)) (node (lf 8338874188302428700867) (lf 7010483406417541988374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1908841) (lf 3359103))) (node (node (node (lf 335889) (lf 1008922873824018516) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 1022407286104293408) (lf 12416589993) (lf 12416589993)) (node (lf 14966939847) (lf 7231979464182001549372) (lf 14966939847) (lf 14966939847)) (lf 17181769912)) (node (node (lf 9731956877) (lf 7527082325669036064814) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1022431477373730878) (lf 12148170915) (lf 12148170915)) (lf 119311441748119) (lf 3293461)) (node (node (lf 12416393367) (lf 139650460008506) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 8191075022739054264334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17114587355) (lf 3490133)) (node (node (lf 1297089471455674384) (lf 1022398488668962828) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412670172896167501956) (lf 1153043560464629782) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 909421) (lf 138547525812254))) (node (node (node (lf 1646745) (lf 1144034161180262490) (lf 1646745) (lf 1646745)) (node (lf 11879669901) (lf 1022408385884373028) (lf 11879669901) (lf 11879669901)) (node (lf 14027432081) (lf 8191291221909447508030) (lf 14027432081) (lf 14027432081)) (lf 1711436586065756220)) (node (node (lf 12013707411) (lf 8412553066105004310580) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 15235334214) (lf 101716973740197) (lf 101716973740197)) (lf 12691792317210438467608) (lf 3178789)) (node (node (lf 14698111123) (lf 117661971955796) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 5903633724897170210836) (lf 1548475) (lf 1548475)) (lf 141302345441441) (lf 3318163)) (node (node (lf 55528894275619) (lf 1044959917515800588) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 7010555469509138186272) (lf 4899528773) (lf 4899528773)) (lf 137454121730218) (lf 1144014369970962486)))) (node (node (node (node (lf 1335431) (lf 14630821978) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 1022424877485293588) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 6789194542823244169252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 974931)) (node (node (lf 1207006482650996740) (lf 963872580610506782) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015240155307) (lf 15235072038) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569875) (lf 17181769832) (lf 14698569875) (lf 14698569875)) (lf 17249067233)) (node (node (lf 14295670933) (lf 102266795671606) (lf 14295670933) (lf 14295670933)) (node (lf 101717107957927) (lf 5903597691702104670220) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066955) (lf 3309881)) (node (node (lf 103364428988556) (lf 139653010145376) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015844192430) (lf 118757188632596) (lf 105015844192430) (lf 105015844192430)) (lf 128108474179749) (lf 3473779))) (node (node (node (lf 1613957) (lf 17046683655) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 1022439171270885398) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 8560118009296671146032) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461)) (node (node (lf 783705509597364358) (lf 981902372551442462) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 1022425979412856888) (lf 11879702673) (lf 11879702673)) (lf 118761551593620) (lf 3178765)) (node (node (lf 1677910037) (lf 8265123229802647207990) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 6124994650483552600078) (lf 101717107974297) (lf 101717107974297)) (lf 69825364451415) (lf 3342663)) (node (node (lf 52228882915343) (lf 9371927891819419615318) (lf 52228882915343) (lf 52228882915343)) (node (lf 97926090784102505085681668) (lf 7010510428015306260502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1621353596925313064) (lf 3473791))) (node (node (node (lf 1187975) (lf 1144030862645379156) (lf 1187975) (lf 1187975)) (node (lf 3959808043) (lf 1022420480244023328) (lf 3959808043) (lf 3959808043)) (node (lf 122059750981830) (lf 8191210156016643063868) (lf 122059750981830) (lf 122059750981830)) (lf 1024123)) (node (node (lf 10805715085) (lf 119858445107246) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 1022439173955239998) (lf 12282388627) (lf 12282388627)) (lf 122609976631447) (lf 3227927)) (node (node (lf 14563877013) (lf 9298140900131284402234) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 96766553096206) (lf 105016045559963) (lf 105016045559963)) (lf 53332690018385) (lf 3178841)) (node (node (lf 15100813457) (lf 1022407284762116108) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 8191075029336124031002) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 909411) (lf 11678031918))) (node (node (node (lf 1006739467) (lf 1035951068658057312) (lf 1006739467) (lf 1006739467)) (node (lf 12685025445) (lf 1022421580024102948) (lf 12685025445) (lf 12685025445)) (node (lf 14027432137) (lf 1153040264614051902) (lf 14027432137) (lf 14027432137)) (lf 17181942010)) (node (node (lf 14161207443) (lf 119858847760436) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1022435876628267088) (lf 103916265447573) (lf 103916265447573)) (lf 15101272279) (lf 3162407)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 2072765) (lf 1153003977911222292) (lf 2072765) (lf 2072765)) (lf 1153045214564909216) (lf 3514795)) (node (node (lf 11342749859) (lf 1022405085873045518) (lf 11342749859) (lf 11342749859)) (node (lf 5436416069) (lf 7010609512704666730528) (lf 5436416069) (lf 5436416069)) (lf 8523735143) (lf 918836587625283642)))) (node (node (node (node (lf 1597579) (lf 15301640197) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 15234924564) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 103365099356196) (lf 13758980291) (lf 13758980291)) (lf 2056419)) (node (node (lf 1187981) (lf 1135009369000722462) (lf 1187981) (lf 1187981)) (node (lf 105015240155279) (lf 1022418282294476848) (lf 105015240155279) (lf 105015240155279)) (lf 64327135043605) (lf 2105569)) (node (node (lf 84022336846697872777953286) (lf 8412553067204515938358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 6493974566855176880140) (lf 101717107859607) (lf 101717107859607)) (lf 1126021967331868874) (lf 3506491)) (node (node (lf 34636831121435) (lf 138553901154406) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796011694) (lf 6936669408524805292054) (lf 139650796011694) (lf 139650796011694)) (lf 65427989127239) (lf 3219847))) (node (node (node (lf 319495) (lf 981896878013235276) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 1022408385213284378) (lf 7046897705) (lf 7046897705)) (node (lf 112713499443340) (lf 118759067680816) (lf 112713499443340) (lf 112713499443340)) (lf 7986798679)) (node (node (lf 3288473615) (lf 1026940568519524382) (lf 3288473615) (lf 3288473615)) (node (lf 1450153) (lf 1044959920468590648) (lf 1450153) (lf 1450153)) (lf 65427317923927) (lf 3293453)) (node (node (lf 2214797333) (lf 112162668904506) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 5903651735997144842254) (lf 12416622761) (lf 12416622761)) (lf 12913288357932668993566) (lf 3490125)) (node (node (lf 52231030431767) (lf 9372081014206750490710) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377182403) (lf 7969849206241004863510) (lf 125908377182403) (lf 125908377182403)) (lf 15638257865) (lf 245765))) (node (node (node (lf 1187973) (lf 1035945570965700694) (lf 1187973) (lf 1187973)) (node (lf 1400971) (lf 1022425977802244128) (lf 1400971) (lf 1400971)) (node (lf 122059348295822) (lf 118759872987196) (lf 122059348295822) (lf 122059348295822)) (lf 2072827)) (node (node (lf 14027071633) (lf 139649654702126) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1022425980218163268) (lf 1482805) (lf 1482805)) (lf 999917878962176150) (lf 3277083)) (node (node (lf 7969822190145161576596) (lf 116561923440716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 104463134605326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1585320401457315920) (lf 3342681)) (node (node (lf 11208532131) (lf 1022420478901846028) (lf 11208532131) (lf 11208532131)) (node (lf 14430052551) (lf 8191201130125690634266) (lf 14430052551) (lf 14430052551)) (lf 811051) (lf 12080701492))) (node (node (node (lf 9597722763) (lf 1135032459483644004) (lf 9597722763) (lf 9597722763)) (node (lf 103365905563812) (lf 1022435873675477028) (lf 103365905563812) (lf 103365905563812)) (node (lf 1728595) (lf 1153043563148984382) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 1044959922079203408) (lf 846777897163571348) (lf 846777897163571348)) (lf 123709622493337) (lf 3178801)) (node (node (lf 12684894363) (lf 123159664394326) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 7969714097152671875092) (lf 69823216705591) (lf 69823216705591)) (lf 843875) (lf 3506533)) (node (node (lf 125906229436579) (lf 1022425976594284558) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 7969849211738563002400) (lf 7047094345) (lf 7047094345)) (lf 17248886961) (lf 13690830853))))))
set_option maxRecDepth 524288 in
private def p22552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc1b58257058e0e0c6f047af8cda34443d74d1b85a6097468d4de78a6e19fa6f2c033006206626f1c82f06f217c431886570fae373c3f9836b04ae0b1c6f0c34d19c3338438c44f1893a13c26efc2dd0c55373e01880351b9d3776166836d0605376e0188035057209641404dd9806600d46ebc2cb06720c026eac22d153536e66dc80529ba7014c6dc80969ba311cc3024dcf84ba372a6e6c5830b8a16626e5c36f05091df63c7877c8d8700ec3ce86c3015537263308665053e0e726e3c8950716245a2d1c5f70b451ac63cc86b100a5371623387458e8a014a6e1c88907062252378c0530de207ca6e0c77b0f361e9a6dfc29b044536f66cd8d990ca136ee3ab86d38f3a1b4a6d1c50700e536660ac8d988f271e943c9861c8d671acc029479f8396368c36b44f189e2041c3ac86c98f3e1b22278c3f909e136e66ce86ae9b6f1bac0e94db581ca04826d9c997130e14dc4bf4db182a204aa682c7130e051ae668286b887a70f4c6864daf88fa01ca6d6cd9f134536ae31c8641127923ae16382c911d51c3e3cd870e9b5311d43054da78c6a1e563cd87950c3936963ce86c29b471e643754da187360a926cfc94d06fe24b26cec79f0d71366e0ad8d9981ba01ca6cbc0431b2b012422c4d9381be01ca6c8c09f05052196433886500e51bc637886ae8d671acc083878d0d99342e27880531a161d72234c05308d21d163a286b09b1f0ff40a3855d09e211a43adc75b0e8b1e643a24d8d858201ca6c5c0d500e536260ae80729b0f0ae41544d85994618bc2e9866a8cf7197c33d4d8386a21c8428a4d8186520c8c079814f025935fe331868e9afb357c29285ef092e125412f825b004d0d8e1b783629af7196c1648163198a143c390c7210e4a1daa6bcc6610d1935de32e837f0ee90c4e32183128cef197c33b4d7581ba07623aac79b0ea935ce244851e9ae305741278d6f81c201ca6b6c7250e4135ae3c787849a2f19741bf8d169ad30fa42d447af8f5e1c64340c6590d0218641a64d6799a61e826b2c4850a5614326b1c65d02c614bc28845618ee215826b0c6390bee19fa6afc5e50c4a1492189c11d0625349e3568d269abb0b642578d5b8776009a6acc46d08b134be2078072993b108424485249937199464d8365193a0b6416d8d2e9aaf1bb46aacd0b00a5326e33285ed04ce09a464d47138f321c4a38bc76f0e2d1e2e24284ca8bc71e2c2f14d53884e17ba696c6650c520b6416d8d2d0a4d1e8e33281750a4614842f6862906cd1aa635487a29a43196c20d85f51a41354613185ee9a8335043aa43938cca0e4c3474d4f84ba0dbc6a6c0a505051d863d887609a4f196c288850f0bb2349a342c6590d09352e1f48c988eeb18f434146ad8cae1ebc3d986ad0d521e843b18d4a8d571aac3ba471580a61c5419a4d4b8a22143c2e986130cd5352607981329a8f13a42654d45891612340134d438bf6196431e83890d0135063cd87b4885310a421280269a7f19643358d1d1a7b196431c85f70d01169e2bf85a69a7716141f485ac9a73107467d46758bea18bc33a4d37872a1a3269ac2470482166a699c5850b12088a3b4c6ab0ed1348e3328d229a631e943b14d2f885a34b621580269a57108c20f802699a319fc66887629a53022c1d680fb004d1e0e3c187b49a4f185c33f4d258b0e1624013473d8f1e1cf2691c3710cf534863d986a90ec61ebc35687a10cd6184c2864d1f8cb21a0268ecd110f5d1e0e3cd87828527095c1494d1b86de0d7a68cc0a50509345e164834c8cff196433f4d158ec21ec439c4d138ec234463d887a08dfb1e3c37e4d0f81d60462686c33300a61c5638a8d0b8f1a1aca684c0350482077c1034d078d9234163cf86e881e303c4077862a9a070b341af44cd899a18aa680c03302aa01ca67fc04704b2096c1114cfd8486090413f4cfb8cca09742f74cf9883a17ba677c04719dd33de023824500e533d628d85ee99e70964678c4210bdd33be112802507d533b6024840900e533ae0bd817f0605339e0c3818b06051bc63cf86f0800b09046734001800a00040f94ce982b20762673c04703be0892672c29b008e090c113472d8f3a1cb2671c65719ba14441a787610c2a33863568cdf8f4219ca66ec6570e321c7c35686ab0f421da428785110c26174c3394cdb8cb218f41c586868e3b104c03945df8c5e196431d84810e3a19cc3d086ad0e321e441a685df0c391c762e885d50c3a0d343ca879b0e3933662448cbb8cc6150c65d4cd780ce142266ac48109d21322669c7b10e31334635487b2999f13a42af4ccd8b061662665c66308421492664c117032532963318ca4998f10343264cc582c60d520e1c11d0385330e33885d5069933061de8026997f08040394cbd8cc6123c2a58cbb884e147a65cc663091e152c2138526996f160c1e2859c9963196465b4cad8cb232c435687a1195a1c6c35487b3196f1a0c342860f0b9e19b2656c34f0c2a32b265ac7b319671e9438d4cb18cb21c643d7834f0c321a0a657c2c7069932b61a885d50cd932ae32c87610ec61ab435487a10f6619ac2e7867e86c709741b14ca982c6095c287861b06a9329e169839e994b109c24785268f13178c3d987a50f11328e32d84830a19328632d816306a1327e3d887ae993b149431483649937149424a8497004d32662c2821f0b59) (q (ReplayFast.packedGroup 6 0xd92712c36d06c9388e12783429c43098c1af4e1f858e0d3a70ec0530e0e0ac26bdc5f31af536666cc8ca29c37081417e4e199a260d5a70bc489078a12ba70acd310d521e5a709c3b509d2120431984a09c23106c3b64e0f858e0d52706c5911c171284704c74f0efd381e2fa866a9c0b0f146664e038bea374c700cd130cd537d6213851e9ba712146dfc41b0a1936d62a4868a9b6308ec6864d9989421d2c3b24d8f81e604aa6c2c41b0a21360e0298707056536062fa8d3e9afb1504247851e9af70ed42c84d6584ae0d526aec755099134de1d283ea99c31da42864ca38836328a662c2db1ab9330e0148dd2995f198c6be4ca98cba360a60ac38119511ec632b8cc28f4b010c700479d8b0637d23cdc37d1af51e6660a8d808f2f195c6c245998b0616623c8c0cb1b1d1e3e32e8cc48b4b15fc2d2478d8cc633823c3c6611a6d1dee32e8cae8eef00f46da45a38afe168a3bac0471b7d1dbe1278d988edb196c6b247478cb21dd22c8c57d0b210416015810483eb00b40fa41f3805a07ca1dbc02f076d02560148094812300a404840938052024a04bc029012d048e01e8122824300f4090411f807a047a084c02b021102a601d80a8815b00ec05640ab807602aa057c03b015d083e01f820e842300fc108420d807e0832085c02b0215084e01f8212820f00ac08343d780820f5a1ecc04107b10f5602083d487b701041ed46838cb21a0a35ac7b10d691abe3d886ae8d4b1e3435246f38f1a1bca35ec78d0d791c163c687048e671e343a347318f1a1cca351c7990d451be63cc86f88daf1e6436b46cb8f321b2a392c7990e611c2e392870a8dcb1c94372474f8eee1d3a39fc7770e7d1b8e3bb86e28bc71e3c2f143a38f1e0e8a384c79b0e111d2e3cd874a8e571e6c3bd47238e461caa3afc7230ebd1cde39187368e531dbc3c347078ede1c1a37dc76f0df51bd63b786f48d431e7435047278f3a1db237bc79d0ded18763cb861c8d6b1e4430e43a38e520e8a357c7270745014e35a80528d4f1abc029400b8d4e002a352c6a500151a8e351800a8ec70ed42f98633086a023c14281ed0b290d4629d838502c60d3c30d865906a2178430c85db0d0e1ecc3d287630a290d3632e834c86ab19741aa434f8cba0d3a1a9c65d06a519ae32b866a8ce3195c33846878cb21a1a288c65b0a21145632d85148a1b196c286450f8cb6143a289c65b0a25164e2be85928b2b15f42ca4d87808a36c2688c46d1a210d8e33283629aff09646c34d738a9e35fa69ac5831a69343e0198d0e9a9301146a44d038cca340a110c0470441088e0238222844b011c1124229808e08a21f5c04907d51a2e330868a8d1f19843474227808e089a291c6630a451486331852086cf19941b345278cc6149a28fc6630a3d149633185248cf3198c6b941eb8b1207aa1d7c587075d16b62c285ac825b0114096412f808a04ba099c045026504c60228130816f010c05b411980660462095c0450255166e2c1859a8b5716142d545a98b0a16a2103c035040d0f2601b83c8878f00dc1e343cd806e0f321e5c03707950f3e01b83ce86bf19941af43618cca0d821b2c66506c916762c1859c8cbf197c33c4df78cae37da64ec6631939005e01a80169abf198c6af4d33808e34ca350c6a10015380605b8085010e17ba1d5c3eb0b0e0eac3154dff8c5603f46fc4dfd8bce09a4133862b1bf7124424980269bf3179c6fc44f1828600bc2784df98bca023469245a58bee16926f5c585043e37aa4e1c5c50c99231646285350a5a2302462c9c30a7623126fbc65b0cb2271a6b4c5850b7a35a26fac5890bce081c1404df38afa15fc4e54df18a0619426f7c2c11b5130b619e8c2c998f0cf409383268b33331c2cc4ded89ea19426f2c25d06de05f41414dcb8af6368e2828da29a3705440a786509a23107422d4ce1891218aa66fcc1506520c8c6c08127185b0cec0394c298b9a0cec327401780b6005c1034c15808a011c1944b8597aa2ecc0d78b4c905311b430547af8b9611c430247858cae338238dc57f0bf2190438d47818be21c66316825707061c6238dc20b0b491c662fd87118cae1eba346c4cf0ca119ce31685f10cae337a336c62d0be20d5e32b866c80ab16146f540119bb620bc32b80371b9a00cc01a80110b0a189c02a835710421f5c3f988290fba17c43168dd906060c043f4836906560dec164820b0c8219cc187870f0f4d0d5e02a882f006e373458886310cae20843eb87f30be20dac33987a10f621c6465783790706346a02ac0110bce00c401a8dca802300dc6e6803300aa004401a806316220d5c346867d185220843eb87f30fba15f42fd82570706376411087e9073237ac31e82c91052082c6168c150b1e16943c087850f4a1e3c38d87111a2e0c3c1b4832b06091a365c2868d185300cc01a8ddd0fb92e166ec87dc86af015400880631a2208846f583571b9e19f403082df00c60d0c02a8011044200cc01a83990fae1fcc3f488290706082c6148b8505ce30521abc06100be2c441ab88350d1615240ec43579a222c441ab868d906a0e5c346466f8cae19ba657c257195d0d5e58888350d1a00cc0188de506ae06426f5c5bd0b5537a613685ee9a2300dc6e68d111041378e239860a9bc316f43034d1b8d1a20d2688c82f0be218c432b8b111bc61a3441a87d71a36) (ReplayFast.packedGroup 6 0x4e40904fb7808200f45174fb58192360a7d9c62509c2112426f4fb194ca3ebe57c855d16053eb62c18589049a081a706c5f3076a3832574cae9093a2c1a7d5c52b1f5312142874fa78582182a7d2c05f00d2036c070879c9f473e8c52847298e52014a268c5850b0e13441f54fa38b42297a7d0cb07160215745364f9f857e094c3034f9580663e5255aca730b1e2ad20e8c6b103a13e762e586049f37092c1034f99827e08cc7944f978572181a7cac0ed010234927c9c17302de009a7c8cccd1a113e3e1d283ca9f1b109c22d44d989b218aa0e8c6eb03a13e2e12282249a1f052c6874e398b5a38e42d4459d877a16727c4c0d901c210ea7c3c0d708793e160688e2a9a5b18a46964f83890a14527c0c3b50b213dfe01082069efb16f43024f7b8c7612146554e919d22374a7bcce410cfd3dde0a6812c9eeb0b1432186b49a5b149c2168d2c9ee7123c26e4f7187d213726f3c63b1bcd36de3588db69edf327c6b046d784b6097c36b4ca58a8232927b6c42708ad1c0606282ad012236743804f6b9a3e176c1a6435f85a60d7a7b4c77d0ecd16462c884331ecf1cfc3bf45458a8a1a2a7b2c40f079d3d8e3b487ab0ce13d863308f5f859618aa7aec52d1ac13d6e1e28dcc9eb3077c1104f57884210ac1e441c38716070a7aac20504fd3d4e0ad8f5181be07627a7cc9f1a3d3d36168810f05fd3d2e21c843f199a036c2e485c700e53d26143828303f6097c0134f47891239ca7a2cc9f0cfd3d0e08b8eca9e8318c479fc36b06ad3cf62d08c969e77055c2844f39891e332a74fc6651d3d3cde317866a9e6b3cb40a8812d1b0e133c190c3210c553cce2e6801100e53cc60d780aa9ddf008400d81251ddd3cbe0978f2d81ee03d43154109893a03940844f2b859e0b541a146f785b2099c1b2420f8b42083a106c6f7041a0a2405b4f29818600a401e80e50d653c9e2f6843c9e4b05640688d2e8e470be408c46c18e6e1b6a1dbc3b70e461b02361c07d0d853c8e1fa86b09e430b2c1914f1f843e16aa78ec5ed04fd3c6e20e843c9e3335ac30e4f1781f218aa78ac0e5020d0cd6367871706693c4e0f182069e23041400180909e1f0c6431546f58dea1afa786c0e7020d3b863648106815701dc05546dd820a3b8409046d785a2009a055c0ab1e1a1b120b5c0e902d6048436b86dc9e1b36740494681993e334c3404f0b8c4e0c9a784cd1f1e0f32d41a64f0584ba389c1b782cd05b23c0e14182851e0309241034eff8a5a3a0a77ec0dd19d134be01b8d2e9df710747224ef98b9e347a77bcdc10b21186630c834c9deb01f40554b83805600bc0168b829de70ff457f4465805a08b42324ee988da107477484590c8e1824069829f016e01fc21e4ef195da2a542d08b0482630c7409845b780a61ca42db4eef9bf6137a3c1c6391a7a1e0c2d14eed81fa009a69bc4031a6d3bae0ed81f29dd31a4c3238eeb08da1824024841d1dd20b046168403014a10ea775c46d0c120ae41cf4d3f8c5a34fa774c037006210ea761c6651d853b661698ed89dcf12042524ee5829a04c2771c21d0b593b8636486d49dbf17ec3434b49835e2d22681c2631a053b7611c8d549d4717cc7514edb8d7a1b3276cc38f04c60d9a76bc41b08693b560b083649da717d43384ed181e604b2767c6171d9b17642864ecb86723aca764c25d06de0d7a763c7b90f563b1634286830b9e183c3354ca184ae3282761c2d30c553aee3b587691ada1ee475d4ec187d216a275fc38b0e8d3af62f083548f1f1ecc659878e9d770e1434286830bb618641aa4eb9871a3ad275bc36b0ef53ad62fd86849d670b2c17f4eb18c5e19ba757c3390ca13ab6165833905f93aae12c82829d53058c1a94ea78906143a752c4fd0c993a8e1da85949d4308141814d0386da340a742c36d1d093a7e1668dfd1a053a7608b82fe9d37106c6b14e9984160c4a74bc4290bdd3a563358d1d0d0517762ee850c9d2701fc0134e878bee3a1c3da8cda9d2317d470c4e8f829604aa746c2050b353a2e31e87650ed21e543dc85d719b53a263c1871a9d0f15fc32087949d0b0b341b04e838d5a1a0a740c5e10a2139fe0b183550bc2358a73ec6310cdd39ee35a87a09aaf355c0e44e7985920c4a619c20b1865351e08e86430902351a73bc5ed05051e2e08e86430f1539d60a88130844f09141134e73822e12c2738c487096139be68985109cdb045c0cc4e6b9a0a0aca734c2cd05fd389e1b78e269ccf05340954e65840a1672731c62f1c0e344c6514c9b82ea326a730c4211c89397e0ba8cca9cbb0ddc33d4e5b8902128272cc25d06bd1d16166862a88cb1d142324e578be218b43354e55822e12da729c1fb04fd35062418d409ca3108428f4e4f87d2115a726c3a9078d3916052843c995732ac28685d30bb219ac68e867e9a8318bc70a8cab0a1a1ecc72244cb9a82132a725c7730ee21aa464f8e498cd6173c33f4e47993e1434722c5d90cfd390e2dd85a89c8334741ab4e3f8e9e1eaa1a7c36b069d356e08b82cf1ab612d21a7c3571ace0d3a71ec3b5094210cc39e874c9c77075c2bd42a983362f1a058c26501620aa271cc247044138de3d5866a9c6b34c42864e338c5e381a718c40708121932717c7a508b116662e3859887870f0c6664e2d8f261eca6ccc3b51b3138ae04180b69c53053c0954e2784ba))) (q (ReplayFast.packedGroup 6 0x120485350cf8b5e431a866c4270a45432e35086b6a19312fc3ca50c78672194a35cc19b0d7138961668e248b5b011c02485aca18b17b414050c382ea41d2860c1df044542fe1b68c9aa11305d484446b980f2030c35c474181ce0412393c02b005e129a29fc53f0e4e1d02853c57f214d42f621385430a45377e01180251bbd42ee1328261004d42e60fd82fca16f12746074f679ece3b5a85ac3370226049c0af50b38e4e14fa858c48f0c5542be2a08f72a15b0b5c01350ab87961102854c3b108c210e2390c721210d429e31f8794a0ef0b3c83b50a581da0462851c40d078d42862a4868ea0ef096c83b509f8bda0a1284dc3a921354276050809d016d426e7328e8d081e0f1a84cc46b1e35425e0118178a12b3c5c0bc509383020a12848c1fb0509423e0799034a11b2d345d981bd1821422e0528198a113148429186290bda0d92843c483210d1d8e3be873d0ec5421e20d8512a10b1ad43bc43a7874e0f32841c40d079530f66668c3d0b3538861c78e20a1030e9c1e34e2f82ae0462624c5e70bda38ba096c1510259311e6248b89093a311a83fc4830a2534d669a82229983196c2418792987b07fc6604b87987e2e1c24e8c3c9c6b379c24285371c6a1eca729c25b1ca541f60a7812c8b2717c43168592a0f741e47c985210a46125c2168026a0f31254215851e9cdf106c7378e56a0ef07ec0f55075859a389a839ccb306a941c62a1845aa0df097413f4d198f42176c68c4cfd84ba33f2836c2590bdd32a629d81630d0a1a0c2ed85d90c2e32a2835c46b1df541a62138cfa9c83390468f4daf88f636ba833cf411ace3ada832c2d31c4d3cce2e58f32998b18a466247898cb21e22045c5e9011513b60a184ec812b08b404a40538466014a178c15505e13a2e32c8e8a9d0f19647434dfd8cca37f21d5c0490755305632e8c148b3b0dcc2ce50558802415272dc62f1cb51e7e074879ea04b08cc81246e58a7a1b92798c0bb1e61070e29e81c29ddf01847774f2982723ca26ccc6331b31364e0228d929deb030477a43d787f60f5a37ac13d0de93f661168fd8a00704fc0834f2584a63c92084c13d0211083e119820e8d5f14d475f45818b021aba1d1c5810745165e12685969fef0dd433d4fbd84963fda790c14b20051c8e0aa87228eef0ce47904131829e04c22d2c6390b491dd609b87768b4718e42d146ff84861dd2158c0bf05623ef437f50638d3a19da7acc2411eb13e3e2018f8e8f1315fc3c48d3c81173c5c0458178a0c30e441af504f85a2413a82fc2b91d5541766b687ad0cdd3466669834c8b3b081468c859d04be096c01382d1021e0c0a82dd01f0b511c8639083529e13173c2ea8f089b13093c6c450598b360f2a82bc03d027a1ac22cbc597040d415611f81490d61414e0698e2a8e0b00641e446ed8e0a1bb238ec2510e39414604580890bdd413e167802682ef05dc013504d8bea106c2194d93829a364a825c6930d1541263328744a08f389c67d904582e205b46925043883a3444820c299207f034c3d2503d8b763c7a81dc7bb0d091b960e186e50f76336a81cc7a90efa1652710c2d31c4140de2c3858307953c5609b8f14a06b053c18e812aa067367480c50318ad20762817c56d03b13c5e07d8f16a05b01dc816502585224092816c0bb012540ae13985eea02b0e8480a46c383961b0c37346b98d72024a814c40700e53fee09c8ffaa04f15ac0ec50258b42084a770c47907911d6609187318d820f621eac6d90e620f52276c4ed1dc21d62811c40f0795102620483eaa04333341035009a012041280fc3a508060f1a80ec40d0a11406e06384310125406603c8092a02f1544347501587e20f523cfc13903361e7c090501384a601ca808c4890a49403e06881d8815702ec055500d8b8a181a805cf2d0259402636486e90391401e3498d78a00b1ba40e9500381d604b2800c3150c551f4e24485208fa31f4c3e880729e470104791400f801e00540394fff83c60b727fec00d002601ca177c2ef0c553fee01e819b1aad3fe61d383c89fef0bbc10342f182320bc43154ff58b5634da786c13f1e19134e2698ff28d6700ac35943d7874216841eb4ff382a23b427f8c4470bdd3fbe2a8868a9fdb0ea41e64eeb88a217ba14cc2990bdd1bd62618120812b025437a8eea80a700fc1fa85a100a6084637d82109fd7135c07b812c9fd303cc6c34cd780d6335a38ec0e10e393f9e67e8775064a08927f2c0831a493f762f38fdc9fc70ce47cd4fe1808a011c7854dc79b8e253c497837d1161371e6e3837f070a2242508ca7514e62ac41748a109fbf02f45004fdd850a3c041414fdb941a050c5314fcd85ca05040824fc99f922b9c1fb8afe9bab3f346ea8a849fb30ba47754a1d828e04fc50e4fd7819e01fc05b4fd5806a00c41424fd380f20242780c5830b123c027e8c0cd017e28027e7c2e9121129d653a8a1305c6283a53ac2e505ce29d27e6c239046629ba7e5c02f005a29e27e4c3ff07f62b82378c1db0de13f1e7e386a693cf030c06589e69e231ac435386bb0d923c427e3c6c902153f16015802f142d3f0e17c8f9a9f833f04556822f15353f0611e8233150d134620384d09f77030c03c8fba9b7704846dd84ea9f7f23cc47d83b511e13ef66d280a89f77024435cc6b903953e6e2c185891f3529762c78a5c9f73) (q (ReplayFast.packedGroup 6 0x362e2088d8aa32b304c648855d1919464e2438ec28b7716ec2cd519189ea19328c7c5cb0b9a01ca8c6c46b08b94626213845ea28746248a1518b9ac2252a8c4cd310d52461e6df86131c0d35660248043083a35628c2c4450c09460e21386630c1240fc22c4b958b7a16a233cc4270cf112f625e8b94a3030b543154bfd8aae2ff214cc2990f492026404880d00e53a3e0758e8ea0530124814517f883a10dc1d28458a1ab03640708f26a14f05d41b14f71891e3dc25c6cc59171a127462f4f6f890a429a307c5fb0c1d3af67b787a09cf30df473c4df58c62380a3ddc4891be90d5629b84850f763af41aa87b30bb61a1a7decfbd0f6d101620283eaa1a718ec29e86869e0f198c2f2842d21a5149e33190d50a4d370631c86869a3f1e8433847858f0a0d4a388ce331b823a8a307c7110c1e1854783460f9a3e183c3884f6b8c7a3daa8bec5f30c5a0d5a8bdcb5917ee068c5de450f8ec2327c288850f0bb2185c3434f798c723de28bcc4850a6e18ec65551778102009a69fc5f11a7d42c633190b09a333c247458d1906ad31ae2ad8c6aa28f10748a3422d807e08b2754c1631d52186c2874ef78be23bdc72b5173a2e635ea1c4c3830712245a8bac3690cd938fe1da8e331c7e396a8b9cdc11c65445e2fd91169c8f1d847234f458f4217ec7a24fbd8efa35ea1f2c3e508ad3c7e2138fbc926b31e40d48b6a91c7238c78f8934a2e314d475c4ee789d23b9a771c3830d09393e89383e91c9e3b8c09484288c331a1434185db0c3145be72b87a70e961ea439e8483076a398c8268557094145b603781d8a13b11b420e8d1108ae42747c790f2a2d312048b4516b89060ed4253516989d212827b3c3b51ece3a8a8b3c3b51901177631e85dca0bb18ec82e500981ce04fc8044e3987ce38e28b2c54f0a41345e31e8d16982b1d846698c14a253421c689cd131c65169e020803f0b4d4256455838512911ca668e8eb08b6b1ca42da500d99463da47514eff88ae380620383ea9ae317d430b860f1c0236fa4e1cd211d8e1a0c3b48617225116662e2900d138616643028d710c9d38de82890948b9f1ab46938eff0d0a1da430785cf1c6d404e2099012a2c707a416e51618a5a35028afc6851c2a1eca8aec3df08b91bc624384f509bd0a562a984568443090c0f28295044108b611686f0a2b7103401b804301a636228accd7b076a3d9a8abc41d22ab11b421c515384162682352c6a50dbe05a28a8c1752179453e1cf8ec8a29711b43024ea18b26370472b46d786e6045c732914b1d420efc36b514d84b20ae41b98f54a0e30dac4804351870a0d426a8c6651aa133c63318cf09f7b11cc8384f7b8a5a3dea777c0591ddd3a8e3198ea28b4f18e42d34d7b8c6635ea792c0431e49078e0f18fbca2970dcc08b8e65040a0a1475083bf0136413a8a4c13f0d65451e23684569beb153c6fa476d9a621db28a2c37d06a9450e3b9855e96bb2ffc0d18b5c82d701f40b551419e5a04aa36ec0e50db944fe12b834ca27b0ae4304513b884e149289cc3a507913af66598d311d7905ae0d7816aa26f14b474a4dbb827a36ea75ecebd0a2944d62f88594a26719742fd82570bc51776164865d0a5a120c2ee5131881a12d2897c3b1096932a62a3857286a30d4465a8ca8a25b14f44da512b84b20ae415244f3890e13cc73947bb9ada1eec38f8769090a14dc34385d90a2944a62968dbea24f0fa427245798a8615e268bc2c906fe3c241ab8d171d15449612c82a6a24709ac2f7512181da38ba78cc57f1e321c6a1f1c5bf07c616a27a7c09d084610f2695cd2b1e9e009a88fc25d05053d3e1de84389df3198c6a94e8b9e12390268bc7a10bb6334c68b45d7858a3a2a2e8cef90ba2175c7a7866aa23b14f474a511b806e00c48795119849e3402745c53b1d16143a0e7c3e5075d07360e6804d039d3fa679681329aef109c83645dd9aee17743da85d70f293dc61f48f711fd2139277cc6570f261e543d987a71df11e5e3d387968bbb196c33f87b50bba1eca176c2c705d9445e1c68d1ea22b3e3c21c437586ea197a704c3b51af6382472d4d5d9aba1ed277ccef90cd5444e0b9842d0a4d169e2fb85a68ef70dac3bd4e7b858e39ec7a04ca182c633746505111832606640408178a21f0e048334ca187023282886c1751c4d42b616a90aca2173d941e7840b0c113f562f6842b085a3f5401346918d2219da884c40b08ad2fbe01a803306051e262fb878896ab2fbc5dd81a316a933466688ca2a0b716e482d8ccca20f058c29d8ebb0a1d44163b48ca297372e6c648849d1905440e10585a68bbb1e5469885dca20311b4304505d8a6e35027a7cf4f0f4133ce3318cf299ef11e467b477ba0ba1dea87fc53b1a8142ee82188288927137c27186210c4a124c248804921753a160ba8e84a1fb153c34550fb88ee0f2a87cc37321e143de2108ccb1abe125424b90bba17617ba78dc46d1e3543d65af8bc103463002879c46d083a10ea878c2b921df09646a650ed88da3bea875c40b079d43a60b19086a1cf056c0ec506184ba418219bc2cb02260cdc17f50e5881a0f3a871c1c7031d438606887a49b33120c6cc50df83be0a0286ec4210879436e0aa8118a1b305d41318e24a1af032411e81d09e23031c78850d58bca18aa6fec2cd1bfa389270dc3731c35434e827862aa1a3) (ReplayFast.packedGroup 6 0x3e6a441c5850b123e2a388c5e522a9197e56f858f14f5036e04c865f0c9a036c7e18413962a160c8cc899c81b7197c58a86250c4e160c25980db060625ec209899d0e2229e450b82e912011c462c78a7f093a283a06dc6250cbe12cc58a809900a617942c280051f360b7c06d860304f20ae47e4843b0e2226cc49888e1134e082c55b8a928e23179421d871113c6220c50b49e39f8a220c5478ae315c200fc11981431e21220e56e91a08e23278c4f4849d139d036e04c86090496179c14180db0cbe3e6c1a080350c4a12cc44185e71a9a1a648d081ed13461c444b6488390ae11c4039465f8132192432f84110c09197e0ae8b150132014c2c285890b0e192430286070cbe093c0708225001e3ff400880272052220c54e85a115e92c5604c8b0c95bb0ed44b64ac994ba29aa3f6c7ed11bd2b0e2f3862721260d92509c5e70509104e5648ac3093a284a04cc4130c0202642f28d96956f2a3c21889d88133104c2e5864704a6026441a8dbc8133104c32386010132192c2bd47eda2a624ba209c0990c8e378a04cc9970132179c2c280530b12094c11284130c020a9c06a8ce90c8e192c5838a6d0ab2113458a44138c8e192c7d08efd156d02664cb80990c8e192c2c280530b12094c112841306861fb446f8d931f422a741458601155d1fbe4a7837b125d1fb63238add00a60e7a209c62502aa12c204cc9971a0a0d04323864b0b0a014c2c48253044a237c6c98fa1153a104c30080990fde1fb46d480729b270d043238e090c16037c1ba8d929c130d0432380dd1cba364e41c8f329a13191c1298dbd156d34162c385832046191c325858500a6162412982250686055454e8d0501322acc4704d058c96191c2c385832046014c5598930813316148a940539cba20d441c805301320ce419e918f0c8e0b047d2860a80a7014c5864cbf93462ba6838894e821f20e401985890b0e043c04d8026956f1824323860a95672ba45114a1585ea0a0a04cc099142a36341b98ab28447091c1114ab3906a026450a8d8d1fc22acc31285e70c4e16242c38281031a026c0c28eec956724044d186570b06267431688350b0a268404c8a151b1a0da47f085e70b12161c14080a506de026c4b6894f1a1a009c163898f025245f44c28f6f0f4d285604c8fe10bce189c8d78a1505fa20d44808a1101d63494556c09b05092a1e41a85e50c4e41c4823894e942b0dbc04c8cbe8b6b062c14045b380d201b40ec44d5846e08ec53842af94ee2acc1738a1481330abc3298fad01320dcc19b4099855e194432985ff0b963eb401a8fe10c4e0dcc17f810f01310abe1578fe100a61794313858309ce16cc30491af1e0209dc13c815105fe13548cd850109f210ec70445b3806a3f842e585cd0c8a3e9c30580731a3646ba157c3b3055e0f4e2b68f528767194c2fe8650855f014c15784111fc20c1c313861f0b0a16cc55f864f028a180c5568837106608ec06483b309ea0f4c1d58af28b6707b42c18fad0c0226744d185930e561e9c8ba84110c4e0bfc0ab8fca866308ec06482b2855f00d47f0830714d629547d686010b9a0b7c529823b055e34241448d331e15014e2d7910f0ca6193c34f91a100a6180c2da8a870b0a26842d980351fc20c1c2c28589156e0b7c1008d091e16088c1448f53055f295452983311a0a0aba684c41102a2364c0398a5514a602e47358330956f104431385830b12081c6848fa500da0c9c20381d91f452a1e2d786530822193c30186270b0616142c4919d040e34241158327080e268441b88330b622adc0a28fb5150d46762d786530c9e180c8ce91aa950f2a942d08a86956f2a242d08ab6a357189c1b982fea33b10447f0815705f63f2e01a85e70506080406d80729b1b179c13f4aa394e2163c55145b58b5e443c32980530822193c30191a10bce160c2c3828123320fb621b83c880a746842d7910f0c9e1a7c3298fe10bca160c2c38609235e05441f6840709aa014c01b83c9087a036415f807289ab00d41248d8c80a716bc30485e50b0a162402982432339014e55a85af1f920c1c6ba8052880f16142c384d507d50fb62d7910f0ca618248d781512342193c34f83070b0a1624035807107da13e4206840723561bfc0ec85b500a62ad22dad1af0c4e3c0413b8f2105fd014e11f8fcb14ba05148d8803f00a629f453d80cb0b4216d2029c58f03b62b8456f80cb00a546c6537858f151d46ae2d786090bca189c2c2858906464676111919d08b141168228366a33712b45734cbf8c4e0ae415f827b1a6646ac19140999a4a161c7a48099197d443e2d7910f0c1220e441a83391f4a11c46164ee1806e160c2c3840b1dc230b2887c839106a160c4ce89a305720ce448088df2336253c2f8910f116146be31385850b120c9437f8f0a94bb297452751ad830e05ec6fc51ab8bce0a0415c839c9a1b16242c38d0ca353033c03951a7858e1ad2704c99d134625ec4c2896d0c5a38228d2c2471a65468e2c289a09a1b3e4c6af4ae7881a40da1d9c583133a25ec68683ed076640dc57343d3955a010455f8585028a03244d083d3130946862c1899ca33f060c088818d1bf14676313829f053a0c8a8cdc5e50c4e411a8ccca810b1e2b928cbc5e50c4a160c2c3840b081a10f425883cca007000c8014fe581e63f9260fc2e505ce307a74fcbef1d3d)))) (q (q (ReplayFast.packedGroup 6 0x2a2e020803913fe100c1424a6d828e051455d4a198806116250bc2391b6d283e016802913ad1b0e056819d0d85282e1158d331ba927560658fde926300ac0168a0e850b00dc31285830b0e40dc1e484b11e9e04446924131808600dc31285830b0a161c2018d371f1e11541e484df09623d3c3f640ad95ca282c53280ad00860344098893102a606240c380370bca18942f385830b0e0a0c1428fdd049239cc03983cd081610f2498c13101a217943128583126212c481b8f8f0816409c22b413181a2043e0ad856f03b102b65328a0b015a2b940878a2b13aa15c42b581312319275608789d512631894037815b126127560ec85830b0e01ac50c410f942e102c81b89d5021d033e52c8a4f048629440ed80e300fe033c50686250c4e289407e830d030a083452b86c70825282e0568a0b14d928661e485e501be3e1a505cae51416466c515815b15ce179450c843d09fa2a1e06b81d89433466c2368a2a94172b9432686511e4a282a4eac043140902b60568a6515ca160c2c38a8b08160fb481b83c9085e27544f2849b01be029c3128a19145e01140a6810f150d286681686bb0d963cc478a8a4502f628624eac5830b0e102c1e4903707da037c053803708d6275402486250c4e187c6fc81110962101c6ff4a8b95ca029c50b80a70bca04c422c4a418d7a0242098c5e50c4a160c7c7845b09a212c2056cae5148204c40564a17830e285a098c1310bca0f44053845894ab189425841318c4a102c06f903714aa04c42584a558b06161c20583c907da037c0a98a54950f40bc2584a55a13207624eac62503b205ec0ad84b08df3179422c41318ada439a056c5830b0e298420583ed206e0f244ea842f005201dc05d80930d761adc6d280ad051204c48d28a51051a180452941318d961c9424d803b14d60fd437c8a632336283478a8a25026229540a0823f0d6104c6098831f863e220a098ca6b07ea0f444d38a5107b60a4425c813114b11be61fa86f9007618942739055096229547e18a4f0472415c51280eb1d1e40d4183831f14b240945284a799606130c51a4a758902129a520c5e507a2029c2308458945718942c18587079a0f2420684b0942f17942c18587087a0f341e4805d232e043e088810e87db160c2c3840b07d927f65848aef098e28d24fac62d1ded278e0a68ed08fcb011407987e493bf179422d479f89861e7a443c625106f011402484e08ffb010c74947ed81d63492041c043010510162c2858708091f962c48587006245da121c243053a34ca2c8c5f30b211c0611e8f228b6301dc048441385d20412196c03f04661a9a158c62704ee0bfc78042af8bce2ab2087c033235901f6380819b033a27d2029c07d06f2043c46f82af00a6179c313883511620df4822894e855f179c02180470555043e029807d070e22c2029c053125d01f6029892f0826237c15c807c813316142c48243044901f602982b10132043c03e839a8133026403ec2af00fa0db448040998b5e026415782b100fa104c029858312020cb43f2899d0ffa194c2d887ec8ffb16bc04c8583133a2a8c8cd86528fdb466c0c48a5c8fcb02640298627065a0c022d8c0c9047a16bc04c80530c4e160c2c28901134226744198837065a16c432983011c3a466c0a28ab48e0328940d789f6855f0abc1b7807c810700cc2c48587010603b4013410f8bce0a940878ada855f179c158807d0132014c1968281031a0e6c157432d8bce16140028da08563104c46f410f8b0a162406dc247044901f620991a3021e2b0404c80530c4e036c515807d1d1e0bfa03ec07d1201036e03e80991562014c31385830b0a162401e830b02762a2c112822905463394002822b048e27f455082fd159a02fc3f089130b62387203ec0991562036c02985850b120cb43f28a8b044a08a41518ce5000a01b44fe8aa114221fb4515807d14823e544ef80770e0101f603e81af05611fb6075812a8fcb026455882df00a6160c2c4830b14561f94095806d0296081c53a47e585be026455885830b1203ac53a8fad040e2b3403885a1158a101c32940db808a011c06d410f8132160c08787ed002e1f94508867b110e0dac56187fc8fdb043c72e8a871345043e20980990c4e0bfc46f810f20bd104e02985850b120a24114841307321fb454644138512014c313914e81b728ac1858a8a8133026406d8413142e3a944f14a178d3e104a4f4c06f00e20d0a4f1cae70c9926ce4f18aea934f26cc52f44138132104c4d386490c09269e2c1858701b6104c20683c9134e00dc04c84791b1219243034413813219344d3809901b6160c2c3841308063e3c1e4846d0c12093c2f28625087a12c406c8d0090f721ec20083ff15ed21ee7798b048827104c8d1446987ea0fcc5824413934e104c06d8053110602642f385830b0e3bc4577846913c6180c20583c9086e0a02234c3f30082014c44180990826375406d85e50c4e160c2c384610c12093c4f4806f0686285c1e6842f087a11a467389b288d3051c2ae80cb10f611a250bc6251ce527a601b85830b0e40dc1e4876f093610bc3c889b293c72bfc2d08a92936729442d08a6a934f036c2c1858700ba35641e4441388262c3a498c4b1206d104e3248fc30826036a470c5f10c5a40e472b44138bca18942c18587096240dc1e6840b1c89036e06d841305ea) (q (ReplayFast.packedGroup 6 0xabc359830903a61ba4375809313b61c044f241d3815a2b9419683ed01560abc0e946b3815a2b9419683ed01560abc198813f0d6e1acc80280ad15ca01dc8cd80ab055e0cc409f8a2b085e2b9c24d86c90126042c4ee82df05ce3eb44eb46b3815a2b9403b919b065a0fb405582af066204fc515842f15ce126c35946b7815a2b9403b919b065a0fb405582af066204fc515842f15ce126c32586b393de4014049cd9d0d92400c04944d584562b9403b919b14562b9c11d822f157e2a2423c80470a0634ba196c0ab0c1202ac03b86450c15074e198813f03a50c7e06481d286132b9403b8ae70b0a13d469b40d980ee03644ff84d1140d0366225844d15e102ae06c8ae500ee466c515842f15ce126c056833113d6030c0558aef063e0c2452440ab95ca01dc06c89eb233628ac2f2843d085e103422584d1080e28145848a35037a02aa18fc0ad15ca01dc06c89eb0186466c51585e5087a18045868331027e00ac2178ae709360fd426a8a05205a1aec6ce86cb1e460cb478a823f152e28d418f8abc89ab2b9403b919b1456179406c843d0c022c344f5833115ce126c05680370086090c7f28a971f3228d2234c0c306133c3476d901881b32b9403b919b143e0c240c28ae500ee2b9c24d80ad01b213545028a491e1a1b1c6d2809681b302b409f8309030a036457283ed00ee2b9c24d840d233600dc3128627008601fc1218d2501c603f40a8840700e626cc577822b04a211a435983f107ea2bfa184c0d915ca0fb403b840d006e1794184915b1b2a3622184c0ad066204fc5728077233609e44988ae70936284408586cd061211a426a855b15022af4584823709a22bbc02083f11aa9135657283ed15f111a6572840b87da02b40658af8865f0a7c05b430995ca01dc573849b066202b409f82792336284408586cf0e2e03641f6840b009e032c4ea8ab900fe090c1978a930612119605b829f159d102e572807715ce126c19880ad027e09e48cd8a1102161b24802433195ca01dc8cd8a1e855b179c5388a151f350a1681986a6839726cc18f8fb6826308f411a823b150a3f0c55f412b935e02c634f864c815f01143f64097833a3bd203bc0ad15ca00dc31285830b0e01dc20790230792126c2588e73022a10bc7d6809707da06040508faf151e0a146768045008600e402380eb13aa02bc57b8a7f15da2a541f88464815f1e445238aeb0f3e28c204bc0770b0e2b942c1840f0792179421e8601155627ac056807715ca103c2c185870792179421e8601055e18948118e731f5a12c4088842f022a00dc2c480b1012e0114095802700ea024c35d87131dc229b418383331579025e572803700ee103c2c185870792189481184b1022a39cc7d685e5087a02c44f580ad0c020abc21785851f6603ac69b80af012e1afc383813106622aea098c647160d02c630084d5046a08bc5398cf714dd02be7db8cc307e62bba054c1d30dda0ab203bcae5015e189420590370962044403b80a908d22b9401b80450816189481b84b107da37e42258f21089a1372054cae5015e102c81b8625096204442c3803700ee01142c183c9022a0fb40538df91b1e11bc03980a9211e194a054cae5006e02a412286528153189c66f407795ca02bc20590370c4a12c408881151ce6160c1f680370bce16240e580a700ee005c8cf8f0280ef02b42c28ae51f6634dc09880eb1f6e0fb44f58ae507da283c05680bd0b06161c20583c9085e00dc2c2858900ee40b435d86b70d6236941158dd51416011c1128289004e01cc05480e10162068c26a831b1451072e57280af081640dc31284b1022204540e54469810628120e5cae507da16147d98d37026227ac50280ad018600a42c28ae508163ecc69b8fb70b06161c1e4842f07da00dc2c4804301aa009c03980750456072a157c0c90186276a0e5c0eb0d4e367404989ea826311a4576840115e503ae0a38139146502be0568ae51f5e21ec5478a8d01d627540578131140627e454582ae826302b457280eb0bca072c0a381391466011409841cb815a2b945478a8d01d6275443d8faf0bca1b0c0e58dd5008e04c20e5cae5151e2a340e5803b015a3ebc6db41cb805a24c45078181147902be05680eb13aa194c5728a8f151a21ec7d78a09160a2a1401d8147005a1b0c526879d03961b9c3758da50d62282c14480ae8f3b068c0d48a39211e2b6a157c147005a285a098ca19050903ae5728a8f151a02b47d780370b0a010c09882af01d6349403f85a70486264c3ce89b3808200fc54845a78bce0a02075cae5006e04c40218d0d055e169c53c85e5136603ac4e249b38bca189431385830b0e26ca53cc0430bca18947f284e1052927167228a2a936703f40888e4507991a6e53c8aee8b4f1a4c32642af815a19340e38575055e2a7402942af8c9a1a6c2c285a7133e169c05681c70aea14a45728043006e34345478a8d0bca189c2c185850b0e411c722894b079a28ac0888d25055e0da44d9866d0f42327c6698619070a22b24d9c5830b0a27141a888c88b4f02b40e385750a5235843db8d6b0b4e1e76572813100862a3c546887b015a3ebc01b85e50c4a160c2c38e45079a28ac24d8e730222349403f8a0f0f3a090c6ea89b31de2032c0a38d0a953b1a248504a8f80e2016c1424a8d8bca18942c185890b0e081c7228e730799) (ReplayFast.packedGroup 6 0x1274276400793d60314555809700fe3ecc202804b13d602ec00080b900ee0ec42c185850c0202b40038307013233a451289f714c629ac52889a714be0c342618a5913760a7c52e8e2b04ee3f0c0c7400793d602ec04980ad012e180403f8fb3080a012c000804d00a2013c05c8077015e33a45318a51134e297c1d084c307b21d6439a8007042102be056804b000202e46748a24815b025c300807f0ca5025e03f804b13d6031405d80c7000202e403b83b10c4a189c5308a3114022a9c57b8243152633a455c91af061607640a984b314360ac4180849d14fa0b9c473407f93d6031c03f800114c2056c0628aa7009635d203fc0b90096439c03f40938486281203fc9eb018a02ec00089f714a6113422580010c02090c4d38a6b14be010c5128411017201dc1d886250b06161453484e5098e26ec42f8a5d1b12092415881571b15012e4f58001009601fc2b68a6480ff031c0008a610ade2c02025c6250096151c26f404b93d6012c03f80971606024c51a409780ee0ec42f2843e8127155406280bb0002013402880770b06161404989f714a6297c30082430742130c4d383d9135226ec39683b50eae13aa049c571161d01fe4f580c715f1012e2aa89eb0176031c02880770762179431285850b0e1014204843b1462280457b845515fa13040258a47010612cc50d849d0255012e26080770b0603a40d98dbb11720ed4459400b9f661012000c05100ee030c05e80930002279c4e68601048627bc4ec844b13ca0e842d0800b13a2012c4e980e9033601fc1ec86c11f7101fe22589e5098e11344f6404b80ee112c4f283a1010611344e789ed034e131c39887748017030c000809313ce18044f780bd139a090c4ec844b13ca168402580431fca002a025c0770b06161401a804b10f9002e00080c3012602f44e6824313b2279c30089ef089627942d0804300ee18942c1858513a6002c019814b1e42113426e89ed1b16068412488c90097163c4eb400b818600044e98093017a273412189d913ce18044f7844b13ca168405c80770b061614871827713ae163c005832f13c2067c464400b8002030c04980bd139a090c4ec89d703b601dc4f3860113de273c073844b13ca0e84025802f00ea002c39b83d68003024c06580b90bce189c01882790002275413d8a7d008601fc1218ac7152602b406c8a4706ca025c057832f0606286c56782e9068e067c44540d984f229f47ca8fd91435025e06580011462024c03b827914fa025c2c78aff04a22754021803100fe349405c86250c4e291c07e819b01b21b4c37381cd021a01cc20a8fae81b3032c000809313aa010c018807f1a4a038c1218a93009a02e408f830d08c902b60658001012609e453e89d504862a4c0ed8043006201fc69280e304f6013405c86ef0de61b340568a3101b21192056cac70062048204bc0cb012609e40008a7d13aa090c54981db008600c403f8d2501c609ec563804d012e2b3c05686ef0de61b3406c8a31024302bc2098a1a81b3013c05c830d041902b60ed804f03e9025e049800113aa01fc05c832e800302f45028001008611343f2803100fe34940718a351612069c04b40ab85d21b72029c63d05920d52000c0ab008600c403f8d2501c6024c121860104f2012c026804f00ee00bc225805315e628e454d8a85074202bc0ed8a21015a041436386cd0d421bcc00040ad944209e454282e904f62b32029c09304f2180403f844d089602b405c805303420362029c24300ee179c3138585147e28f452283d703b60cbc2d087350d1e0d9c521894b0df6014c1c1820e81b3024c13c860100fe02ac226844b015a189c31285270486013c05c80770762179c2c28a35065e1a3c1b38053016e0a2406c91b10b1e197c1eb8a770b421cd44a586fb06fe084a06cc44b089a010c018807f1a4a18942c188bf0a6e22e426e8125056a362a056c093048602e403b85830b0a2a645418a4b15e22c4c056858f0b422322056c19f016e0a7c56b40ab80fe010c0188d2501c629240cd8097823601340288077089a112c4fe8aef02420e841ea409381922aaa03bcae5015a02ac03b840b055d01de0568331027e0c240e48ae500ee02b4573849b233628ac2178331012e27ac2348a49006e024c51a804509a63f9458481ab1409024e572807704562c3406c809713d60cc4573849b015a3ca40d383f5012508ae03b81d38c8a2c3a06ccae500ee02ac555919b1456179404b843d01b213543258b0c81b308f411f8239055a2a7a049c09706622b9403b919b145610bc573849b015a024c23489ed09a22792049c0ad15ca01dc8cd809701261b5451585e5087a0cc42178ae70936161406c81d301ca3c540d186cd1f721af425c902d1a6e27920e9cae500ee10340e98af1080e28da0e9c4d1145e134c522409795ca01dc573849b066202b41f681d30fca292478686cd01261b14206840715de01040a88045027e00ac01b8af907e2025c6aa8a05045646a20e9cae507da074c0568331027e00ac0558077065a1b3457c8aab146a156c01e8b09161e134457783f11aaa08f411d8b0d0c8e2af2196c33115ca01dc573849b1e2a28d2184c6e901272b9403b8ae709360cc405686c91e1a466c515842f01263c544f58a490fca28d20e9c0ad066204fc01580ab15ca01dc8cd8a2b085e2b9c24d832d07da))) (q (ReplayFast.packedGroup 6 0x346d7459d801a1672359c00d209d1a860068d888d1f003464d4667801a3e4a32fc00d1e9119060068f4a8c1f003469645e1801a37ea2ebc00d1ab516fe0068d288b4300346e54527801a30b2289c00d1b451446006876e8a1f003465744eb801a3312214c00d085113960068d4489ab00346924027801a009a039c00d00e5035e0bd817f09aa035c76584e520be0e7a272c4d501be1a4c7d344d582fe135427286932096193c326856519d113960bf8ecb073e05f482f44d5801a3b2c26a918f0682056c734839b0d26194226acecb00b207640be869f20be36d41cf44d38c4a44bc03b44c1801a188c16d82d904ba3a5a259c6250c423fa2254c00d082235ba251c63322dd0e1e1c38e98800b00147ac449f859a3a7a248c1531ae90d5631d8354845b00b411644698a5a270a232c5eb189105de0448176809b0e3402644138b124602205c54b1ee11026319916a880f17cc8ac44038be63d9a1c7c5390f1503f61c780fc839f12440e743d98a9e46221b3c6310ef5022e2f2808a869b14b46554251801a10541288d9a86131aa465982c71e8217541a640f786520c8c07b907c820b010c024845d020a154c2138458824739842a941058f86041465e8818820b3bec1a7881d197a20e4021804908ba14a400a8013020a05e41848367003201741e38e5d02450d9e20d8e6307aa1fe2091c7fb10aa058c1c28be70a1e1e8420341059df60d3c40e883900b2015c691812303b20412091c83b024645844234123808e18e469d8844820b006402e83c706ce12e4021804908ba14a402c8057008a016c20d840306de04141ec85110ed21eac33d8408820b30345c28c0b176605840c0901517021cbc39b80e5026e1b2436d8f15020a048c241849f0bad100e1b38043009211742948403181a10c4591440388360d9c02c8057002a016c02e83d90a221da43d58403033204647fb84099012101e1da8e331b9a21fa201c36906e220340e6883087e32f345b681a318250fb65e681af16d90f66021804503360f5e0ce8b3a87ab058c75d8d6286131fdc0b191071d763a04184434f890e0d3a1d0c48709ea12c21b3c043008a30245b381a317910d3e024804509ea13821a3c57b030e12da198cca31ed235ea0bbc00d04ce05da197c07707621c42002c0050b7a3e5a196c4530bdd0c360688ce88617053c7f58f0f22810c261c286170c361e3c341422180aa16145888de1044233e215ac00d20250a160148284851f092c17c8f7f0e450a36147828d185d0a2e5ab8b5305162d7a157c8c711260dfc44d42ad829e450214dc02d1db908ae25486130945087e38f8d6d0ed21eb428985d30ce1084600680e10e3a3624327420f8b8a166a106c3250dfe0c9a0facc6d165210c463340658c5e386483f4063801a045c17f8f4d0c52356a030c5bf0c09017e1cb8d78806f1ea43384033835206ec5d440118d2a36d2006c033001a1a4c008403580aa16f434990070636193a019c691001b20d4019800d0cf620ba019c00d06ee20ba018c36b070600c2006c033006a08346ee820d001a017c3f980371cca07d42fa8ddb10421c643eb405f8cce018402f8033006a00dc031806506d22fbc1828629002219242598808841b07d42fa820d0422083c83387dc841f373c3f9420d9bb608341c187d6841b376c1068dcf0fa908361c687c08063095c307400d841e1fa46ed800d1bb208343d08cd30fae1fcc10987dc801b376c10687a1193e1f5c01b8dcd001a00c401b8821102243cc82e8801102e0ed403b9068801b003431c91170f8100360068ddb00be02dc3e08eb90a6a14ec10f8d691e3e21d210fcd6910d1084e1c18eb6841f376c10787d68423376c3eb420f9a861ecc354820d9c6607d688d880083b70b1407441cd8c5e17d470c8ca283933ac43d0818f99a6327c29a83850c31052e2de864c825734c46df41258c5a381a090c4fd0161047e14d8326821b14dc7484107883638d207eced905a6352c10f879881d315f46d340d99ac6178475440cf836e06bc5da40b9969e06cc59a40af97a62d245d740ad981242dc5c040ab8c66383204cc2c70c6e17d41a74097859642c2049c385058e0dac745407f808e010c2f682aa80fb100c89c404f91be01361c288d28097190478c400b8be63e02003ca35000e0004005818714c9002e0038001001605f4532400b80160004532400b8c4a189c07e800b000e013403b83b102b6062c25a804b018202fc57c856d0822142425c8aab04f2287c5248acb150206bc055404b80a22812005c00b009e281431380070016013c03f807d031609e467380c115f22c0c00382790c4a01dc1d884b31f6610143008a1f00ee0ec42c1849d00962bcc5628a7b0cbe3f3a025c0e5009501f6000804d00ee298c50689f71476127407280c100fa041c53086c71f66101436986f514bd01fe2c182790c4a01dc1d884b30002189c0be818514c6283452789f714ae0c0c24e82e90182242453086011591013e00382790002013402780b90c4a189c02880fd02fa38ac14f80ce801700040058a5314c6283405f80cd01ca27dc530844b14be012e261804a8017001c312862702fa03f4028807f0126280c261800a812712e406080bf154e2aa420284c31549002e4fd89ff00163f4203fcaab017e27cc072804b1405014601885890b0e1ff2025c05100ee) (q (ReplayFast.packedGroup 6 0x23464688c1b04723132468c237047e3082464c03b1b7106a60158fc6826f050409f81371755033e05c80cf035206945994705896a103c3828072917322e406180cb164922e658f80c717e102ee45c8b4701762c7a060c8c911a2031c0608b1691a32c8405d8b4a9193030c06580bd1635231e4638b3b034a2d7a463c1a903462f02461c23f104122fe0a2813916e1217e44a837f116120be42f882f165d22f6124824f060122e606180bd163122de2a987e7192922ce0ea81d700e521d609f887490f7011c43d4893867e01ca43ec0bf018a2c5a43dc6b3004e077c1814875828604dc5d848698272051c5ba485f834606a45b94835834606a45e2483381be33a218fc0df0ae233a2085c13f0216341c18f412f81e604ba417c1a5166120b62438e72904f0e2446f482182820cd4085481f903e2c2c533855b15f5207e2aa881f0cc619843f38b0a903f207c310814d02b6137a40fc5e908b61554807481b8cc2198c2a9481985e618aa40bc817103208f41178c2a9033205c6118233186d205e118823f0476309a265c1510dad0ede31d84ca819f2e845e981a3168102e605c81b5033e06c459a40b9815e06740cd8b3880130024067819b03422cf2004c009019e02e2004cb3f173a06f45eb400389e212740018009076d20566468b2d0862320a408c3bb004d0f56297841b07a9203e34985989013058c02948078aee15cc15ac15901be0ad2400c2590b0617ba3ffc53b0ffe120c70a8eb10f661e8434287611d991ffe29d837907160e1487f905d1d6218e43d087611a4e05843ff836300991ffe3ff8ed91296352c4a147ff86c6245a3feccd3193e0b241bf8f6a8ff73a246a147f98c7614c4341400d80860032276c4c301ca13b23f9c15b0a111fc632b8e7a819f067406747dd803a1f723f6c11b170a066c0d18b4280e30eac03883ea8fd318f431c863b12651f9e3eb8db28fbb006c16e4247808e091c03947db80fa44241e747c18c6618dc48942af855e0e143e0893a8faf1f5c29a85330a5e26da3ebc7d7118614ac45e47d78a6214b445b47d5837e2e9a3e0c37d12b50c3e31e830e80e3008c01282dc80db01c403685088f7f1ed42ca45b78b1e0fec2db42a185423fc2286c5d30c2614323d8c32f21751eb6318836b1a2d173e1c2853502c6173a360c42b085a009a090c69f09fa048436086dd068219423cfcee5178d1e7619c864e8f3308ec6db479782c2404236dc42b0db51e4631584af076201da3c7c391200d1e2e03383428bf317e4881477b8906106c1da8ea3201a1dd43bf85570e7e10ca3bac3b51c163a8a3b7c5430d791d6623a82bd0c151d1e3168e028e6f17d47b18e10856f02cc15b91248e6b395c4c447319b9a266a397c5310a5a26d2207d13109610f2e20783a987520f2a396c24f04960a1a37bc0e51f99102e1b286f70c4e0b6c367430986d60c22094c48f1972152c094840a87130e24468837f11a50ede80d8431076d1c9e02381df0d791c662c1862a8e2f190429691048dff14b432086830d0a1da476746ef85960bf2256c157095a4072376c3831dbd190632087b90f5614b476246418dda39743dc852d0c811bb672e852d0f7216544cf46418d061a143a3863b0c811b5627384c88c8317ec2de8d6911c516562fb8dc085c315f417482e1210a165226ec07d1fda439426e44bd9a223f5c78d44378482430210ec113060104a67608d3b048e08741f485ad0daa1374893812902a210a4006845e878b10747c480d31a6e1162176c437013a1b2a014c2ed104e00a4407881b005a00bc1e288151cba20b425e87ff0b9220cc31c916111c2201c7ad881e8b931a4c7f744bd9cba20b437687390e7a1d843d491870a5e1efa1e2c029197a203a014c029103e1bfc1e2402980520f1672e882c8053206c0158029102a13cc41985311ac21ed43d9874b0d52109c25e87bd0b920f143ff45c98f7a381c31886d30fb513ce2a7904a878b0f1470b85030c8112f6403862f1dcd00a640d80290ffe1bb468a8e10805314ac3de802b097a00a44038ee70e921d2c3b08796805300a4017802b1c0a0f142e485c716562e44050811500e512f63de862f0c62201c38c87da85db1c5c17684bd20d61ffa25ec41b0dde1bb440387390e7a13f43b087a9097a1f6c3188e06897b00ac73984f3022e11fc40784b7172e143469b84bc8e3b171474642ed85da336440a470984960d0a360c47d1c75150633786150f610bb638b8827100e20542a087db05da45443f842ed8c5e0dac17687090f4e3ac22a0c7bd0d821fc438e880f091e15046be90790db51c7631786570afe00b4017802b0c7e120453a874d0e921df435a82c305921f9c19c8e1b226a207a38cc117005200bc01583c5196e12d458e81ff013a139238bd06310591c4e23e82c10c191c0634f8def0dba3742265c53d023a132c380471181e238ba383c5c51ba11c0629e8cda8dff00b401788e085db00b4015836b05d91bee2418726806f1cf401b46ef8c5e120c393874d0e7a1bb6014802f0bea3b5a375c93f06d623c2006c00d1b151ba60068d088dcf003468646dd801a463a36dc00d1e0d1b5e00690288dab00347274599801a1662369c00d0dad1b3e0068e968d97003469546c7801a42b2249c00d09251b1600690f68d8700346fe46c1801a42fa35fc00d18791af6006907a8d6f) (ReplayFast.packedGroup 6 0x12c40c08115095e198c28d85ef04b6199c1dc83bf03920a1c2cb82070e5a194a047c5c505e618aa029cf0f0ca500a60298029045239641bc866504ba102c0b087e712fe261c4cb89950c763a0a014c7d700a6154c6478c11192a051c2ae8c8b0c0617f46208c93019208f4200866504ba33ec1598ff108861c0c5ca89d100521ac2029c08f00a6253205ece110ed21902029c931011e014c3978107137d014e4c68df71306268c02988ff058e02f4876896a817b121431d8e1108361d943b48e3501d219042fb85fb1336367c4cf903d11b9014e4d184850c76391c3b88749220e02f44bc84e9181e157c0658053094a08ac31983b10e61014e16f80ff2012014a083c52b139d02067398117199218a4246848b03320c0c04089ba817b045c664816100a73b2c6cf80531259023e49880bd128625144a78f7b20ba18b44a08949011e1cdc7ad893e811f253c4a289431ef618c4476862d12921214298863b1c8e1ce482e89410cd237347ad83b1127e106c21a808f1cd902f60838c5f17f215742ac814718ba31846328449089a316c4e88b9516b617f430183f3005202f46318c39047a360a083c107131e2614838852b0e3a26743168e0321da25b2083c36b020e25f447b85310c761c744c4862d0be2395c74a87a107060dfc64f88d70fff249c6b08952820f041c3ff88e512de458431e8639124a26042de90c691cb45e482e862d0e3a25d23ffce73022e26a2083c52d06d623d48bc905d0c5a23cc47d8f5b0dd6041c2348d210bf60dfc3ff88cd1bd623924a9cdeb131524c64988952883f172c20f495392fe261c6d98485132e18ec4ca917920ba391c31689730f4226447698f5b12c924c645a897f130e265c4ca917920ba18b44b986d3132122d64ca894706d623e21bbc46d06ee20a2439c1b503762e8a142cf4f0509213e20a84110c11210620a84110c19209e03b83fb07de2bca1c0c38106cd1ffe47b8f5d11f91c5e4278873076a21022a6c54d20950dde820845886e335b481d42bd808624c20e6cc871e7a30d207ec36f0b92397407e84fb09f20da44ef82b903990aee15d82bd00e50a4668e86fe839b09dc0e4820f10621fd43ec87811049072615f82c100e503f62e48cbd09ea07240e680fd06e213d44b884f512e614b427a89791ad227944bb89e712bd03f60e4837109ea07240e68291130e0da44538535131a3ac43d08c9f0d5e45c46b0892711ae03f44c5429189ea07240e683690e2e0a443ff8d6913ca267c4e9896a852313d429689e5052107364bd836906e207320e4c369104e07241bb84f513e6254c4d88351116927ce27a897109ea228c4a085cf12f107264138e5d0392261c1b48717932a1ffc45441c989ea0da438b88a7128a07244c6471786d214b44f282910ffe27cc38b896a85230a4445049f3915e27be1c2894c904f13d44bd8e5d104d073645889971346263c29781cd13ca25b2286c6710a1a19ba413c99709ce268c413898e93db196431c8e2d1ac1274e29685f713a5279e6908d6093cb20a43229100883f171436e84790142107a4f0c5f71ef1277e72e899709ea25ec27389a3104e32f44c7482786d23ac43d3874b0c5e120c25083b11b9a2674251915712d910f62f88030883f10f420f90aa852f0a5c2f741aba11a06ac5e581a316d51fbe1c487ef104d277664a8c13034e2f32260cc7d179a06ec5b642298c4e130207bc62901ed089e113822890d31594873480986fe2022268c4d113bd04fe09f886893b713dc85745d78d3e1c1a0e7c425039d08462088210850b18a42eb40c381860a1206cc52f01b1024e31880928d8b198c36249d9992a304c0d08bea93af2f045f081b318f124d649a908d035a069c5e049d58c723502019c03316a906ae0d381ab167524d649a8c10806700cc5ab49d38c723342027c04f009a0e044a749d1808200ec5b448178bd2117a11bc817046d273e39789c6819f17b406749cd8aa627162139010874b012401384e5074a12d243ec5870b0a179477f42299eb208a416782fc904304fc5c446c18d8240423f6c7ed138a06840d38ba28fdb2f545d981b318210fb606a8e2a85430a843d240bb87da02ea032c41b00c904e609f813916ed0bce179824d1e250fb6064887c87af0fb45f542a985522f940d28ba68553067c154429988a60a62148c8a3115e0734453428d90421fb41eb8b8485170a341458291187527165f4819b17950026004882093872ecc0dd8b4c8873179421c429185223092182c2ff060a189c81549bb83f6009a4dbc40d210120863f68ba2825f054409746f999ae439a11bc2371042305c11c8c36851b0a3414544d189a21be238ac1450e2926be13785ee917f179c1414137917e04da138c2710bdd003e0078ffd02f1239e00e89ae9173408478988e6818b22e40624137826e2dbc09d8b7a846f208411b48b9819222e2062c8b9019a031459049b5803e425a067c1eb085102be06780ae935f00840bc49a9891a122488849a78b0e377a471c1b117a102e601e88e2815f02bc05c8b3f03762e72499c19b034a069c5f1493180921172054c0c9015122fe09f88be9227027c0394821847a08d411d8820846f205c11b48e78b1218aa40bcf91102d08de11b823f1831208640b8f9118390b9e11b82e68fbb1f740bc42e385c623ea173c2e71041238e01f803b166d))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1d88fc90b0a161c03a80951c0200bc5328aef15562c34020823d161e192455e81451f69038e0e98074812b13dc07e407580ea0ecc09e8fb10c3e1e440fe403b8076090c4d9407581ce3f0c03a818310b901d604a81950c3e1e4403a80e71f86055417b8d0f02323ecc071840503962c3c323889301d6001c5818a6514922a045868a3515de0a6c0cd86d90de9025603a80e7161e179c0c68fc30c0609fa03ac0e71f86055409e80770762187c2c185850b12161c08480ed13ce0b7c19c8f8b0f2210e47d881810e2e009c03a8af9150227ac54b843101290426073861f02121e447d8819505ee343c075807714ca2be452489eb146a10c435c410994ca0fdc0738fc3027a01dc01785e70c4e160c0008b0f0c8e3ec46af818d06ca2c0c5248a81161a051c11c858f10e227044ac816303a1039e5328b0f01ce27b40d48235033206a44f680e7161e00043238077005e0ec4312861f0b0616142c487e51f6610140e588930d92092c45c8fe304f20b7c7c58fc102111b264f68b0f0c0627b40738b0f0352363411ac647030a0fe4000823487f301dc1d886250c3e160c12582f5117108d632382350c0620f211ac077005e16142c482df06820ce47c58d8f1baa3ecc44184051126042635386c900ee2c0c50f81091469039e0c9823501ce299211ac27b0321039e5878647032209f40008a5500ee0ec42c18b03143e29245558b0d07f212740738235233221448a449ed9f6204f452a81fd80ee0ec421c858303f921760c08a12827b1a7c09e483d8bce3e6c140460180ee160c41e884b076a217209ec13d0c9a18046f14893912601da4f3c0ed0c3e1e4408c49df8fea1f7c1b58830827b1a7c2bd40eb81d604f201dc041007627fa4ebc3731f590fde03b83f707f22bda0d4ca1d1fb5000e03b8b0707f201dc5838b011446000c4f840cd80ee0ec45838ab316022abc5118143019a275c0d448078ae219344038650827b298c09e8a24910700fc01e8a26846b3f0411e823511063f8c54249d7846a08bc53749d198e2157463b49bb903626ea4e7c4e5096127363318cf4938719941ad85ee9377354c2a949b18bde25be222860a91c711142f741a592de06944718bac93530074009801b04be1b3a41acb63106a30120f1cccd03c506960d2819f173d25be5fb8bbd03362f72449c3ef07f22bb243ad0fb11252086879841d1a6e0dda03ec4e100fa12ba3c5c4f50ca5108e0f290de828305040a2882082832fd40a08b8084d3199421182690bdd1d6e2ae8bf68687121c270413f827e0d0a13ac2750bdd0d0e43a8343027a2dba231c3fd08c61d6c3c5495b805600bc5c9495389f613e4039478b87fa13ba25dc0690f1512de25d90c8893312dc24c437187060dc489f436786ce235a2e3c527185237c403943c38b8e0f0a22fc0430092117a498c485090625ba2e1c64303b517062bf89ec8b570b2c18043e187c217042d44217842e170c2d547db874e1f6a48ec26b0ca124260a78f2e8b7708243bb4205840a16ea472c62f0c6223ca1aac2c706a91fc631887f08f2b190c1648794918f0ae430546ed8dda226e65a84429127108421f42d984ce0b640f54873928e265c1c188d88d63461422c44ed89da1ac460148118dce2f4c0df8b9c868704fc43a8b7e822b045408b83428f23189c31287908f0b22bc45288a7114237d444647838f062d7c5e081af17c11e0e4398b4303622cea3b8c98312860dac47a41b5836a1cc40d88b3c836b06d439844ed8d6213b2398cb6117c606bc5e1472f97d22f2c0d889d6823f047c192472d827a050c5b94703852e0e72358c6b112662e940d68ba08dcf06cc0dc8bae8d63067c0cd8bc28cd307dc0f545b7911a22bc1b588948b6300040418f95140a16c44f540a9847602a22cbc8c7138643d22adc63d0c5a3a52157c2af12b6226c1c5891c8a3f18c4163878489db2f5c0d88bb4894b188c1924479988230fc2ac8bf288870e0c6b244359cee353421f825f04b620421dcc48909610d2e24e84ec85e71fa434142b38c5e18b4318890883f307e417e40a398e631b42ae8c008053028c01486250c4e187c3c880770762160c8ab81fd932225cc1da8964814700a40518a65160615642a98b0881471b9c014c67b0051020647b8e1111e100a6014868f010102260fe820e81030224014808101450a2e1a587948147265c4a388a9070a028c62a4081932a22d404089730c5e1c744c885f1132e25fc31d8995128e22a41c2911c84d70d04449422384d6088c2ac855b191109ae6078c110aae303207dc6dd0c9903a623c847700e50226014868f0111028e3318d770739023e11c85b6811303a401486630112108467985ef08da3c6c8ab80a3205611941078f8e811300a404790cd084e41e428f80fb1df20224115c25b004d088e645855d191d023e07480290cc6109c836822b084e143c28c866320da0e742f7825b0cce023c0cc8fd7205609bc107910b075e0f4422483e70c1216bc111828b11a6237c44488db070a1e0a047c181011d08ae1ce8c0f1802013c45184e91149023e790906d0bde023c829826b118e083c45188a1115e2294455820789d238fa047c5ef04b641b41438207011e1822103c449089a0ebc5ca88c72216222469a828a820f304c6488559192903a601480e901ff12244e6852081d300a404086790912) (q (ReplayFast.packedGroup 6 0x1a4c7be87af200e412c330844f07d60eac1088023004a0d6416e8def0b8d187e68d843e80a7194c0298e288c0309dc09945ef9c4e329c1b145e78f3a3b2c75785cb1e7510de0ab84371bad1796101820e8b7714d41c2836b031e0c243d087b3196116d678487fd1a3d16ce24381fc848f07ec12345b1891211ba2d3c2cf217109360e4825d06de41bc141824d1225162631d8de70a6e12146ae422b84be08aa1bec37d129d13b63bb84371d5903f67268718818713b407e80c28b0f10dc193442986d623da1f2c42907ca009a2c2c8c7063e111c6bf43338706235a123c5e105e108ee11d8e6b0665057e193815f048d160e0b18ce2800300044e645698002270a2b2c001135114fe00088e28a3f000441044d9800226ea26ac00121c1134e0008de889a300044d84275800209d2134c00104d1133600089088643000419044af80021c0a254c00110310dde0008376892300044d7446f80023d7a14bc001052d0a8600082a08533000414c445f800240aa138c00104e110fe000900a8873000438842ad80020ab2196c001065910c60009122812f000404b441580024102205c00123051016000919287f3000485843f7800240fa1f7c0011c6d0f1600086ce8767000469c4371800235421b2c00120a10d2e0008ef8865f0004678431f800241b2185c00120d10bd6000904285e3000482442ef80023c5a171c0011dd50b8600082ee85630004800429b80020bc213dc00109b109de0008f2c84a3000467c424980023d82121c0011e6908de0008ec2846b00043d2423380021e32078c00101e108c600084cc845b000467d4211800217ba0fec0010c55074e12b8e0e83a31e8464f87a91ad6433c69e85a506f216ea0e5c53f08cd046608c81a8836b097403a41a9937e14e44e341a7917614dc460419b85960c9a0adc6310c5a241209ec96d1cde2672098c87b20ed046629d912c80a70004029410980021d12061c4ed018620444998ba081fb06b440840ed870a2502075c0010615039e1b5851e81c717ec1b840e18d621172066c1610369030e0d086e681830b248a240a98a66351a047c63505c101de23783c480eb199420540518c661dea01dc0f90fb900be0a280a8802f18cc3ba400381c2104435040018bca000c02b8017000221a422f401780060124022800100ee224c00b818716062bbc51a834b143d005e3128077076212bc00185e5087e221c02480450d361802001c017011e180c00080030bce014401d808f0c8a000c0178017000215b431382ff00ea3632047c003005e000401d815b002e037c20880730bce0844327824d04fd00be000803b02b6005c06f841100e6000c2f38511005d00ee00b83b30076000441980168077005c0008569100d00be125827e802f000401d808f002e00bc24882b0805f0004017808f04a2005c001862705fa01dc1d8858315962af45868a8123320b8a047c02f161e020e322860880eb01dc1d886250c3e160c2d988b8802f005c017403b800200bc2b284f710f900be01786530ca2000c2ff8077076210e430f87910ca600042f3803b00a3061c141403b957a01dc313858305fe287c7d68c1f1f7d00be0008159161e001c6ba869f161d001e323860880070004001815b012a001c2b684110a120624269400780060254000815b000e00bc327856f0312134c66b81d8805f005c00140078006025400084150312134c3f9856510f9000e0008003000e194c18f864c800f000400182b50765000e0008189000e000c0008077076210e430f879104ee160c0c58b03161a2be44f58a1f233210c424e89a48007001c00185ff0ca1000e0008189000e0004323827b1dfa15540014007800e194c1fc802e800f00040c4803b000e189c4eb830080773eb4017c5a703160002003c3f7000216142c486e90c8e38c40e5800705be0bdc75782f51f160332003c0010bce3e6c2da40018186014416f8075161e1914000804701ce01244138039008a001c047400180ea2c3c32280c3000200ec03b802f0762189c071815700a20bf413c824909523f240ca808314ca2c3455e8a050b6203040a2823f1191014658780010c0600ec7ee800101c601d47808b0f0c8a030c0c080eb0222014426840eb80ee0ec47e4802f1a1e001c5328a3511a23fec52440e781ce08fc1198a8881cf2afc1188a9a81c72c3c000860301860004158803b1422189c03a8b0f0c8a01dc1d885e70b0a16247e4819303321f947f38a8102822a5c003822c818701d400bc649161d0006197800109a6045c00084d30076160c00b803b1b19023e03b802f0185005e00b88bf0222026c26a400180ea2c3c324864500ee00bc2c180e301ce0b7c5328aab161a2af4000813107f6023a073c077005e0ec411b8d0f1c5e001c0768a65161a28d452483fb1ff5038e01d80750c9201dc313858305fe3efc5658abd05ca287a061ca650e2a2af2047c7151016208c1da8802807716142c38075012a38045878645104e038c3018649011e063401d8277030601dc5328af9157a23444f58a49028a10c4061408f8b0a161c03a80951c02038c01d827700ee00bc58786490c8a29945408141161a000404740e381c616142c38075012a380403b802f14ca2bbc555800100820fbc58786490c8a2af4586823f028a36c46ab83071cea28d40d381a31612113450240e381c6) (ReplayFast.packedGroup 6 0x3c2724027801e009a021c00f00e500e6007836d093d006600c8c750aba31ba00cc55918d5004e0dd8ba4801f038472e88310032004c01c800f0fbe1eb43f5400f8b5a00643ef882b0fea18c41a3800f002636041bc8362807300e400790650fe900e62d6801900261f7c01c85f70c72024c3e1403990ee16ec3e64019820a006401c80450026011c021837905560e22022c0390032004c41885ad105634f41b987b30d5201147aa8d4d104a04944024045802616b4415867d00fe011c0218603008a0e6c15540458fd6011c1cc8c330fb100e63f58019002619f412c83990712011c01c8043008a18f43de87d90fea17ec6a182c90f6e1ed42d686fd1ad61c3c415871b041617e41fa829316a22edc18780bf047a04ec6c14019a0ea003e3e1801900fe016402b9031003214a4009867d00fe11840248043008a003c0ba85190b2e0e6c1bc839d1932016c40e882b0bee18e42ca87b90d56157c273805d106e204a02ec4e7002605d43fa84e9101a152c1dc831d1061016e02180450032066c03f400f8032016402b805b00ba05e4007419b8ace0fc20bcc05b00ae011402c804300ba0a34332853f00fd006602180450f8606ac3e1801300fe016402b80490032011402e817b07a60764271857102f2325429d885908d633641e38b9b109505e602480450a7a2f2c64284c3191d004e0098838828b0dec31240138d26004c008883881c311cc03f40158be60512009c8390092010c1ec8fef002601fc230846d1cba010c5b68045108e21e4430886d0f9e38442958bcd0ec2068c2b040139fde038403f804900860f6442d8015002601145e68c87098e32544548d79088a0f5c2b4817881c33fbc0cd80e10f8d066e03f804900860f640228bcd0092321c26384610986157c3b986a91cae01642d6804316da015c023805b00ba11b40cd886b10ca17140e6419b8abe1dcc69891431f5606bc3e240e1808601fc02c80451ea20fc203fc67b01c20af4803805900ae0124021804500b6017422c807f033613043e8419b83361f0a1a3cd5910090af6070867b18f9066e1c687d8820b011c022819a81c3012402180e10a521172070c67b020a0d1c021804908b2109c07085af1ab2171415e884910de18ac440834f0c5a380c43142bd8086012433d80e10b8a0d1c22c84270c160af402c80450a9215446ba83f10c6e1f1c3e487470f950d1e72e8830820b35640248b950cfa0de433d80190086017407084590b5e171420c85ed084e0f2433b8633069e0d2408284fd068e20521a4c847108a20fc42189610c7217dc6b0862d0be212143d98e410b821e24698836905860d247c18ed50fed18ce319869b108a20fc41d85f722bd1a6e34d8d211cc63584429467b8d3e041415e86890d3e016402b81d9008601142cb87c28c6f35643e2454b812620347a387de863b060c33d419b8672066a156c31d0559143e0ca91210331110e84d8e64886f1acc0fe41f9803a1acc13581f8844f0b3c1b9907703f60bf411386471d81020631b90d0809b020445a8011009a020445a8437073a09de12c834a825317ec869408181020134418854f04ed020602684430cc632fc2138081063e0b1c46e85b70a6a143c0b086ed0c7618e43b88129133d143e0268831084e143a2a3c02902f60ee2221c94d009b01342798ae8809b013487686ea809b109c040863113be198c2fa831f04ee14a42a587710b6e18ec0268e94886f110c4d185b713de198c213854319b241ac65e880112f225ac3b887db086e266a221c0810b6e253465f82c711ba42f465e81610ee218ec29e86ec886f0ed429e8c6885cf0ae489281df04fd02063ef88ff11da00ec47b8663084e0c7c466808120e20e0c2fd82770a521a143d98cb30d5243b43758e070c2a23943cb844284ef0d2c12d86bc810300ec27988f6807723b42db81630a1623fc21b8547116a126c040852f0b9e23d448084870cc2405c2a886f10b660c8413b903500763ffc7478bdb17b20b9c5bc454791fe10dc45a88ed0a8e41c42e785b68c2314bc60a45478d2623fc4728437116a3fbc47a852b1c0643b4478443791da23fc83585b70dd6058c21b912911e510de2db808111ea151c308853b086d184647681630a162fa458583ee810323b42428081116a16dc883843780222402040c8ed11fe020447d8e570f421d847d581630b6d020647f850b0a5623b47ad86eb0102106c70187670c221cf421b904d0762373221bc5f50fbe118440785c520e2182489982b911990d663498661083a11b41ac8376828b120c20d8e3c8193051406487988353271c0d48ca2866b2744603424381d637b203ec48700f908c6330900720960e5c19c82cb0f3a3abc2e5824304620c9c21b850880cb17d403242e585ca0cd437b46e7899e11ba36cc1550e11171e3d785c68d9f0f04220416d85b605b471346c98c7a44da23ec47d1f4d1ae665187650e96403417484088d630a9c1cf44f78a4e19421adc4f70d3e0d6a1abc5f505660d5a1adc47319510a36146859706b6003a34dc86710d621347de85948c6721fc42a886d0662211a315c84910ae21bc19888808c4f05d43604095812a194a06dc0db1f16194a1bec85f07160df2312c52f0592095c3cd86130a5e058c60a8d650f421c7c33587690ba6358a227c2771b0d0fae15c8661063e1a4c4b7904a86b3))) (q (ReplayFast.packedGroup 6 0x322081c82f16f904064bf853d132d031e7478187015d023e398807b80f606dc0d98b3880f72d040de8ba080f3199425282ae80a3265c1c68385071623644a38ed9125100b62478f7301d6138200bc497004d002e876800a802b3e3c8ab400b92f600b41b7825d12da106c00582d31c4e058484387630ecd002e00b81dd090625b431a83b5001600b403d84a702021bec72e85f3083600542d7857d0cb6142c4d0808f00a224f476082c50b5226fc1e88f750b86190c3bc87390eca18747518ed7210e06a41d181ef00f21a92047c02d12da07742418635076a002c03d84a109ce129c1b785af0b16194c47089e905d20f3c62c4017890625b40ee8635076a00b403d84a706de097472e85f30836196c00b808f0ec618d42c5857d0f5218741ab82c51279005e016836f1cba25b424181dd1b56005c843809182c206d203dc36f04ba106c3b1874c805b00544a74017876a18d42c587670eca1da43be874b0f563a8c25382e906ad005600581dd0c6a005c2c680150f4200b472e8f3f135900b600a87a10e921ce400580170b1e07740f8858d005a0b1c31a858b0836072c4bd84831dae10240a184a10866031c174840100a21a9c6ce8fd3012201ec39040519cba221200ac97b03ba002c00b896d08361d842c781ef0b1a00b416386350b1615f432d84831946421c35a816502ce397402884c5097e160400a84a10e9a1d2c39e87a71dae072c0638fd3110a432a028ce5d03ba002c00b896d0ec2421c0b38165058e18d42be865b09061ad420d858f03de1634016858b00a2005425083ff0e9a1d2c39e87a71dae072c0638fd3110a1aec39286a30b02167c1ed405183ba002c00b858d0b1e25b43b08ca31cba43a420d858b00a210cc39e87a90396268a028c00b0802077416383450c6a0144081814302921d443858cbf05d501462ab84ef21661d5a00bc51103ba0b1c31a857d0cb6014400b86b480a307743bc80511d4625ea0e5c36b06ad01460288e5d135901461b58672802f25b43b0800b083617cc4bd83b500a23a8c201900d21d2005c3bf8401097e1cfc21980c7039505a61b7906e801725ec4b6848303ba18d42be865b0836101c1988d7b0156002c3bc877f07fa155c3b0874f210e10240a18079020207cc3ae86df09de14e425f91a702d107ce063873308cd07762c589071216106c3e081dd080e35ec00580c70ef21dfc3b0874f210e10240a180790e82290436641dd920e0cac1c785551216120c2c587c10be60ed420d857d0cb610d43a68767081212840a1908708021d0436686d10de61d7c1ba84330e761cac751823909de12dc0ee81f286eb1184483832b086a1ea42d78374886b242c2f983b508361df439e8ea3086608e41ff890b076a17cc39e8ed7083610cc06385550b161f043f087e308ce37143a18d9d02861d243b08fd320fd050e24183b50812050c250438f8be6242c1da841b19460cc43b387690b5e1cf43d5843308c20dd61ba8e5712290dd634e86048657242c483838f09ce0cac29483310b5e398c1ba8914871f241c48784830b161f0400a80ab08c216bc25189150d321812195c9071216243c2c587c1076a106c273832b0aae128c2c889150b5e0dd634c864c8657162c487890b09d2243426e9167120d0c4620e8370855314b429d88a883b71714304412b8d2604aa0e3c48f2226003a095c68b0f0e00447f7854f063a04ac454888f112e226444e8e110c86196c24287650ed2076c3d5888b1cae0dd444f412b9fde250c345854f128a35e41bc868b0a521e1c1c7812b09ce071c281850105760aa4303412b890a052c328894b065618fc48b811d11da0b14188812b0e190e3e21a864d0ca2172c1a0838e886b139c0e385030a020e3e15d82a90c1a193c19ac47504d50aa63ac8348838f121418e868b0a9e14a43c381c7071e04ac3a940fb886a01bc07d41c7923624646cc891e833b05840e3819d0552067c5b28e75089a0cd2261c4850a6e170210ac2150cd1024e44d84c2803f096c848401b803e006c04d80928a23120c4bd44f799c219020e7c1cf004d11ee0278dc31161086610c839c8543035415042918522395a030c47b00c1041638981050c0d13ae883861b070a39fa1f5d00707d60e5a272c4710085131e0a8843e898717ec771443781e2436a007c00f086d07e600781f88983003c2a34359801e0d6224fc00f09ed11ae007862688bb003c2e3422b801e08aa1f2c00f07c90936007824c848f003c12341b5801e06d2001c00f000510d6007891c856b003c15a441f801e273a1fac00f12a50f66007911881f7003c07d426b801e09aa014c00f005103a600780e887af003c21a42bb801e0aea1e4c00f083d0a1600782848393003c0e443c5801e1b02067c00f019d0e2600788b286f7003c2cc4121801e0482176c00f05d901d6007807486c7003c3b7434f801e1c02114c00f045105de007817680c7003c0314349801e1b721a3c00f0db50c76007880e861f003c36942bd801e0f12155c00f0d950a4e00786c6851b003c7ea41cd801e1b120ddc00f0d8506be00786be8347003c35e419b801e1ada0bcc00f0b3904ee00786b2820b003c35040e1801e1a3a05fc00f0ccd024e007865e80ff003c3074073801e178202ec00f0b7d016e00785a080b3003c2934057801e144a024c00f0a21011e00784ea808b) (q (ReplayFast.packedGroup 6 0x32e20d6c47108ea01620d0c3f90051067e0cf81a1035a06e45e841a197ee06845ee419f98ae2f7c0cf8bfa841b0ce410683731d65039e1d6849701cd083608b833905160bec19b81fb04020b2c1268cd70a121b5c5ca8f21041a213a126c33905160bec7a683370bce1a4c16586530052172c2ff824d1eee061c1928eab07390a2e19c83730ddd0a1672e899484a739744c6414985aa0522118ce5d1305086e72e821b139214cc4df421b9cba14d429e89b884332614492837f128500d63c3803483930e7c1b8839a822b37b48c88253022900d66bc866104920b2c19c8eaf043200d40e484ab0435087e11982d705aa0f1210dc5870601086601a82308133026403e42078a5e14d44c74101820214cc29a8984840b0ccc4a2400b801626720f3c219064d0726156861f0d1a0c82095c38502c60d52066c66f0ce2184c30a85d5043e0d4a047c12b072d004e066808f00262d1209dd053223d049615c8fd6821b086c01340fb830600a2073c42d004d0196032860b01ce044c07d85cb049903ee032860481cf0b34181827903310356332844701aa02ae1b8823480ef11cc2a9406580ca0d040898e6880cb019419f82cd04020bf2032c47509c9012e72e807700ca229c05582a91152012c45780e71eb622ac3168e571ef61e844528c9f1ad2358445640e780ee19f405588af00ca229c15488a9114235c469084691ac219fc1bc88ad0bf635a444487851bd6340c1ba40ab8156175c45540aba0c622bc03b8065114e18b48bc835b114901de45880770d2222ba03bc0770b92229203bc04b0156039c25c810d11421a4c1ac814b105201dc07d410d80ca229c454852b1c060c7431688aa81cf1a5c23985490ae502ae02580e700ca397445788a7015622c402584f5114a45e4316863111560c3c44640ab8d2202ac0868461115e139c72b87ab0d56157c294904a821b1a4c02585030a02072430540e789fa22a204cc4871ce208dc747406580ca1eec02540659cba22bc02584890cc601944508c9d04a2455c78d8f5b02c20d9412a83bb078222ac0bb85f1112a060407384b1111a2794281813b21aa22f40214065853e22c40258cd9115214c431d8099115a015411981e700ca1e8464f867f0d0617ec4448deb11220df416d846a813322c46b087b30d52019670381250c6222ac38e888c8097228c14288a11cba22bc0258065115a0264452810d114e13cc4588e330a623af2086c8a30096026445284e91cba22bc317828511423dec29588b11b3202ae18e88aa81330194456804b11463974457862f0132229c24180ab0b9222c2055c6390699026603288ad050a228472e88af114618bc33184271972153445881751b020c7c23d40919d7a38ca032c285172a407c6e688ab0b7a012c4518e5d115e228476082071149012e14288a11146012c45588a906b61a7c452848108e601942d785cb0b9a02ac27383890af5019645484730d3e02c4195860c809722a403288a70cc6012c2138800809722a40488099112a222403288a70cc6228c72e88af0c5e195c14282051cca3a3422188ad203e16bc23789db1122229416484810095026604888a900ca430c45340919152043414288a11cba22bc4518065114e013433a87a1193e223444a828b012222c433185f501320dfc448903d115a15fc31c8d610fe214a423f83a38826068a04cc2c7050a228c72e88af114202642ef8161194a2292145c091111a0a144508e5d115e17d4444810d112a11ec833410d80ca454445340918d2a01942a288a680cb0a144508e5d115e228c7198065050a228445187a10ec2328c29486950d1501961428e5d115e024444a8065111222842fa847b20ce223412b841b1d1a22c414288a11cba22bc2fa85b90f1222b2032ce5d012201948a685b68123043414288a10836228c145809120fd0a2e45182851142397468988ae821b0da41b780659146397445788b1050a22842fa86750f4e1ea4317810d114a019420d84830cae225414588ad07d2390a145c57f0bee18e414585e2853f32f4452428587660a14349828521fa228c8358285053e1a4445788a50cc222a4453852b1c2a1d4c3b98ccf08c210741bb83d119aa3df431f88ac853f1724142c89520d622a445188b1050a3974457862f197a229c15491611c2a177431c87b3112222b437f8deb02cd0a16451906b1152229427488b10a6218ec14284211cba22bc3178e4b038245a4854855e850b229445888a9114e154c14283d1228d07063a4874b193e1e9c72441bf9b920a7c1fb407b80f606fc0e081b9166503f607e83ce871f192c306428f851e06620d3c1552149006600c8bff17fa300a08cc119034e232a1bac37d112100060b7817522c600021abc17d10290cc62be857f13550cae282850703910c165ae8bbe85d7072430342e999ba1e843b080d8855f1bfc3d98cb30c821da4275429986fe0b2431e85b4850b13a431d852d19aa16243a985d90ed908e6107843103b5085630b8e9483f31a4c3c341f388da43aa0f8ccff04be0a4c19341ef892a0eba064c55d019100b6331802c83bb19743ca41c78cc6071a0e5c02503f106f61a28dac836f02941eb41a985a20a120b3c67d08f5006e1b9801a82cb009471c414984b608520a3c87521b9034e0698298828709d418240cb8c4609c2064c1470196118a020c04107e6) (ReplayFast.packedGroup 6 0x33bc1f3810c856306ac02540e7820614bc073428d89120a32035c36900d50abe23c8b8712e50ab61c282ae853713ec14d42ab883a0dda140c04d0501005e2b6801683970984173406980d2072a094c38d025107be21581ee853f17d42c140538c52014a14dc06f093d0a5e29d86ad22e10a4e76387691b7d02de0ff80b684fb05d407f419d860e0474299827d178e31fc6038d49033a2f9206ec52901b9093e27a8f46839f1ca435741c3870a095a0d8c38b03861b9437085db20e5055e6c28fa912c1037e0ab86d68017002c4c740dd8cf21f5a062cbed03622f3a03cc07915b102ee29490890fcd026e04d81d70176026c2b788411f3e0e2205dc24f00ad02d605a81ce8137192467480dd01be0e3a022c0c5089a02ea00dc11721f2096415c8373020a006c13f809b008a080438240818cb214c404087be851b12c489d8183098103ee0bd80fa85171a148af8d2112bd0a1e2e2818884d302fc66540178ae2005a01ac6930f1e00d208ac115074104c6238915c820b0b046c840778d3e01da04dc11703aa13fc0cc8e7301360112030c5bd0d3e02c403081050c9d011608b848b091a04c402241af863a06ba023c6650b6613d41348046850300ec47b41dd8afa18b40ee427d897204743cf425786121ecc1b586191ace32c20efc257070617ec34041c79a621aa4286406586da01920d7c6310c5a23ba0cbc7d304fa40420c4c653000e1932070c3bf017d02de7a782aa813f1714329407786b615ec03b857680f30de440f8078810f027c0438456813f02dc15285ed08ad027606f80dd0c15023637581a080d703840264063822e3a740318623013a0d940cb4023825a10fc01185e91dfd00b65cd8972802f194415a864c800f001c0c4808d00d619242a783731e8e00a400b83f90332064c167809f017e00b413541898d260622061c0c300950626046806b000e19241b99079038e00a2078c4710669005e33182f701e20a6c2478028801f198c00b800e803b00740108130811b001c19f83410336192403585430ae901ae2138663000e0d0419c833f0c92191c0468025003a3cac007823303be0a2c03590c3050101ae012834103b201ac00e8021150e20cc0d783c71aea07ec1468189050d0a3607a81f512bd06be22081af07510a2e003808d06820cfc795856b0a4607ec67541df811a001c1a0833f1e560ce4861839b072e1a5434482611aea0c3429182a703be33aa140cd731b8d02360038341011a15ac0d1408d8cc62a1c6ba8373050e0be404682e084fb145c1a341199cba046213ace5d197d013672e804c8077397401d424d9cba27ba0dece5d037908f672e88b4845f397446241eb9cba37ca0f1ce5d11d506b672e8d9e834b39744cd41a19cba25aa0cfce5d1259062e72e88dc82ef39744aa416b9cba255a0a7ce5d127104fe72e899e820739744e440f99cba253207bce5d12b903be72e89a281cf39744e340e59cba23fa05cce5d1221013e72e89bc806739744e5402b9cba25e2003c30b000e198c072833d067603e401581a31e56096c0fe83f901ee1c9c86681850a3a039a015c66301d603e43248007009e10dc025802b031606140a7402b8cc603ac07c80e50c92001c0278437009600ac18b81fd0a3206442b5830d0f0500ae0b580f9005635cc23d402b8cc61924003804f086e039407c80eb065218a4019804b0c8e00aa019c17f227500ae33181910a36134c015844d0c1100ae09f8103106a00cc05d80ef060a00ac05c84011b0505ae89580f981ca198c3248007009e10dc18d80f902d61a2415b839c82d7039418d8007062a198c1588495092e08ac86680bf0a3a09c40f540f98cc60ac418a831b067a03e40bf90bd03b103e624a84970456198c04681eb04fa064428e827081cb039407c8155892e05520a7c663015e030c2298275032103e602580f902b2053c0b58177015e030c229852482ef45941cd416b81ca198c177815584560d2a07cc0070c8e27a4324804f0cc607f407c81e301ca388c213852505de06141158280809f12241dc8183031a05540278525043e388c862413585aa068a07cc0e50cc641641e38fff05de332a07acc7318ce12745c740e789a60a02046c495092e08ac05f80e70346009c04d8191011a15ac18640ef847a08bc61840e58cc612544d3404f8cc61b64078821f0e45001e0258e5d000e039434f86930cc6192477e80f501f2013407786490d261a7c07a80f91dfa0cf43318365026a0c64149804f08561052027cefd22f6013c15d8029005b0f7401641358c92068207cc2d3046e0d7c1b0849502ed03d677e8315034103be0d280eb033d001e077800681cb0c2c07786630c8e039407882ef13d21824024819281cb03bc323913d01de191c3048e5d0d260e6402686490fde314c0778c5101ea27a425d86631c460f64024814f04222e2c5fb8bbd051a03942ae80891eae13c462740f581f2096c07a40f99cba03bc32386091c46053c09a89e9009217b4026869f0d26198c32482ef01f20e643f781a518a2314c5ee8bf7092215747dd8b2681f317b414b81a51152371c628875b18a503d633182dd03fa125411540ef8d3e19240778693106600a2077c1ad0cc6109c10886930a16192425c83f9005a07a4126844b045a371c16e839b16b2314c07780f901ea1cb45ee816b1779093672e804d06ba)))) (q (q (ReplayFast.packedGroup 6 0x36402541258d260444066804a8243395c4ce85c51d1a09d473e8900819b081c06685cf024a3afc0908deb122d04963d98d21038e006c1b490f0819b253c15c8163019a0da413a90ef0e3a04f2066c16305d20332090c5cf23150446349869f131e094c4c3804b02421ed43d9870f0d52049447b8127128a04444c580551bd600ec10489271cf225f2093c693131e1a7c4c3804b02421ecc354812511ee098c0178e24824b094c31885bb128a381c188801a824314d475f87fe82331c744c44111930e0e142dd8d3d11ee1ecc38e86a90e69043e142813f1eba094a079c1430331023600b811880c308c47088252808308c4274802a8037006c0d0403b86e603ca00dc04b003625b401d893f002213cc4b289630a5e010446a814519421844490808d0f42092472b8967061e110a020c01b12da00ec0fc83ea8077199400d896d045a0dbc12e904b20c21a4c26884451efa010200dc01b0cfa0c2c01d869f00ba01dc283834e8077006c1b7867d0076001401781b4800b0ae41b78665063e3c74710825d020a161412f80050d6100ee33e801b0616012c0d085ef02c225944b1829711a9006e00d88d50bf6059c0258061127e068401d89630a760d4414583691e86023201dc0170075006e01d801b002e012c29d8962803724fc0d0804b021e058c01d81c31d763a9c4af801b11e1043e088803b927e00ec1c2804a8077018401d810f05960ce470d410f834224fc08781208077043c01d896100c20684092809712ca259c1488962824b068449f812184ae23c2087c9650a6a012a01dc03b0a7a012a01dc1a100c200ec4af905d0c761a0c3d986a9127e095c0878903009a3ac2087c4b9041900ee03084b9041a068449f82570c761a0c3d986a91966043c30a815b0242240c01d85408243018449f8663084e087c40081610126233a087c1a1127e095c31d89651ef6240c11982c3009a3462030c921127e068403087ad11e10186490810f0242043c49f837f059218f40d0865912be18bc1ad89610902018438e833112d21e4c2fb87b30d0e14dc088c01712c5043e49f810f06fe0b2431e81a10222257c31785d10e3a12044b389611a7e35a44b44111822e0dfc31e81a112ca1c7400e89670c5a17c43648e9512c614a40d1410f927e24840d08369053103ce12c82b904fe0804729810507ea03cc112839b225503ce1f185bd04d6194a00dd14d0035039e1f08ec10a11036e0ff859a81a316f40c44025932e0e2c494401d804a0072067c1111fe502b66a480ad2201031e2f6911508c903160ca81931fae031a04cc0990095030e025822f01cd02ee5ca85bd07a21b540c4405d83aa075c02e8057069215b415f860c815b012c1cf8099a0a624d200bc473002e1a7c2bc40178022109c2a19151217a32ec6be817f02f6278c31480ad002e0e6c6e3809905fe013462a40ad8022150c8a88363026a005c04c81e706490266003809b0ae502266f7845c80bf11b44148251055610747be826f1a6e10ea020c6930572017c8038087045a3394114808909e6258c043904b0aa22584349822d230a16bc294831d03421064242836f1e0a427c0b081ed0a2a01043b3408984f205b40674087a09615443498661044220a420e84910a3d01ee1a283ea80a70dac140402185724492009c04b0026030c03d80d100a6043c0ec8ce900de054c04c85ff0b8a16f404486210c5208d41928087015a0082043c4e308a2124a010c6290c4203441d5808708ae3db406d842500421262056cd3708ae451c7fc409981a2014c674810f0ca5022626f85210fce1cbc025407b81a2014c087857119d217f432940538096014c5f28bc7036631fa029c0c50372014a02ec1d5069202c2029c7d517c9004e03d801280831df42c98966805f0dbc349869f04ba19940b68105017601741418181008200bc0148053065a14fc11482bd039618248a786470b96057a029c04b09c60b8c0d5402f8082097402e8283030205a405d810502ea05b401786930d3e1914324813700a6154c6308bcb1926312c5cc823f05c9014e12e866500a60fd2020c6650082113c7f984cf046d010612e805d02d205b4332804100a707dc15e404182e201740b480bb015a091c0b686650082014c2e28f12808301746a7869f04ba0a0c0c080bb015a0e8401786651d92423c32981fd0b8a17f47b2827b09ae321460882231896323c4ad8041055d017605d825d020a05b434986650c060ae42ff82bf076608b40448099015a03cc029914f00ba049c04f8043074e0f7c20b40f380a616ca056c6930d3e00a204cc3f51fe5022615c82bf0cca0fdc05d825d020a05d4349869f009602241fa855303550226056822900bb08b41d982b901761a4c34f86651d92453c0fe831b00ba00a404482d9013209e414740bb84ba041434f80ba805f1a7c12e802f02fe041405dcde519d2043c056c5ff0ca500be1b785290d261a7c33280f301aa04c47eb8125017602940c08229051244f40ed85b309ba19143238223055e25cc056802f188d04c682f813a81e71a4c34f82b101e614a412e8665020a02ec11482bd0262072c8a78149024e010a158c5290561097e332823501aa231a12dc665046a0cb41c9407584ba0dbc03a41b787e2012a088c6e7089d00fe0528283036e096c12f8f270222107c1e98198807b00fc01e8bb8821b) (q (ReplayFast.packedGroup 6 0x2a06ac011116d034e00881c8819f00444c740cb8022086205dc01108f502be0088dc6815b0044103409b802203ea04cc011037900a60088028811f00443f7408d80221f5a045c01105290226008839e810f00444d04083802224ba03dc011073101e6008839a80ef00441ce40758022154a036c011129d0196008898480bf004407b405d802203ba02cc0111201015e008899c80ab00444bd405180220334011403d8022237a012c0110096030c0b186ec8047008c0088997009600941c2805102ea251a012c025061600f2012c011132e009431e8639125237ac4c9403d802200f447c8947058e08f414286311a32265a01eccbd007a004402a897312fe12044cb863b00960404142862f004a43644a383850cc6195c494839b023a0b247438993017618043a98a2d0f250156008802521b2251c4cb804b070a0b7c331849b0912065c7a38117096a058420680cf0a060e8423782bb12fe24a41cd811d059206c45b9810b1775009602b88f9004a015401e892880af004446c89970096015c4bf81290f6632cc1c68285004a3adc185894680ab236402a8011060e0e7c46c89970096015c4bf81290f6a1c3c1c68025062639e416289471d0a23e202ac209041601544c94057997a009201ec097041900960088025007a0d144398011132e015c3d98d3d1ad2264a02bc2850d520c2447c871d1cae2642023cdef0f5e0d241754025804a00f60028946804b0094008834510e60a144bf898711b218ec24285370bf61a1c3da87b31a6232cc6e98213003623e40bc820d13220774494402380460014012804b130e251c4bf8809025624a410688f88047008c4b98025009600144c38483220e251a012c011132d008e00884f5105a265c025803d004608f401e804b0046261c1a8894680470044243840505e2011c49d814f004a008c49b88e9003614ec1498631042900f600289470096121c4c3803d1ce60044081823d06a100f6416801111f21eb44cb40238bea17c400d8f5b1255004682585510021003603280d7037500262fa82b31d29000e32280030d3e01b466b86f90012015c006803d0c121a7c0088013009624d4715844b088e03545ca802304220fbc13081a2804717ac33184a5054a239c112400d80ae1a7c66b806d02a2132c2638023001a205a01ec0570d3e1be4008804b000601643f6804b0356111c1f682a103920a8c01e40598012020a02bc0090c8a182402586450d3e1be402b80090022154c40d84c7084e017402c806d0006084422481c9172a07bc0f8405d8d3e103425690e501fa083c22f80cb0331016621386090422113422480af03de05bc11540098d3e1be466b806d0022180c00485531036034c26c84270922116406f826d03310026301869f0df20044322804b004601640df845b1f1a0024002808a80471a7c322815101ce008a02cc013227a026202bd1570d3e015c688914713ca107411686f900221914001840d0a12054402e805f002602b414e8ff480af279400885290aa6015c02c405f800600444f2841d0d3e08b402e846d094a0bd411c80590aa501760e484af073a188c08f403d8c460c9a017cb95021a015200bc01719ae01b400880030096086c017801b13ca015c02c8553228e132c01e4059883a11b433190dd082a455c8bf908280af27942368003078614240a88123007b11b468882f5037e01e2017c0170df2012c008842f005e373420690a30a12054401a803d0aa626d43f6403d802e00bc107842f1b9a26dc2e286f90cc60844746866304e609c4287403586160012017c42f0022005c025821b21ca06941da8035061600ba01ac011002e012c10d83b5005e109c1da86630096004407c80ef063e0e141ce8c66805f154c64040178022139c83580170bae006c046802f04a5000e3248002805f36640d240038c96181401a8b11005e057404d864b0822000c2848c430aaa066c2b1833b067e091412589d9192e320c60984cd087200f45c183fb00ad00be0ae809b0c9600d401784110006142462185550336158c19d833f048a092c64b8c83182604bc0d3803d17060fec4ee80578272435a008c011200d00d60ae840d0a1241ac38390e4805f192c302402d88ee1b3a008c011010e006c016807b011d00b6279800480230044279866106f20e441ca804b0d26412c01a852900be006c016904b0a52004401a831d0d2613cc07c894511da250c4a481af1d221ae40448940805b006c016816302ae1dac6b6802f01ca074c0c5402f8836014c14f402d84a60d9c47b400580ae00b4008835b0d3e017412e836f020a05b4025813304be00141cf8596805b00bc825822d0d260c741d9801b088a3e747fc802d06ae01d2016c02f20960ecc11686650d2611147ce831d1ff2015c0b682291c4e01646c38d491d1e090c8ca802c80b300bc12e836f020a1a4c12d81b6805f015c1148e27229e00bc002405784ba0dbc082816d0cca0b4c710878f1c4e08d4017805700b201dc873812d07ea173415f8606825b012c26c812d035501de0828077116d016612e836f020a0b4c713802f0f5e016203bc65505360d2202bc2d31c4e00bc3c7805d00ee09741b78105016201641ad82d302da015c0968cfd064d02c62e58505016104de241852d09ed04c61548e62824f03e4072804d1c3d03664a78275133a19b43d0876119a6) (ReplayFast.packedGroup 6 0x9e3fc80228043126c00580070ca6000e001800a801f198c01b81090016198c01b846f0046126c00780210036005c02580af000614d401c86830f6a1ecc3a587550d5238cc068803d1c26009a01ec92b0152013a01cc0d10fd100de24d800b000e00e42fe803680730834007849b00423fb400d90c30046126c00580af00f2000c05180f5030e07d201bc0030ca5008600580070cc6108401b846f092a051c22f8020806f430c0058023006e332c0578079000611b478d817d014500de0058007092a455c1e590830ca5003e24d800b000e37342e2820f01b6080c007801f00360f0c1de8269017e125c32980b705da1fcc01c401f9b9a0ec424d8017085e407c5ca801f04622604013862f1b0214a41bc87a30195007e00b80230a62007a013c2310122260200fc0170fd2008c2748481003e019c00b401f8c5e070472d400f8016083c10185c501b63734003866308de027c24a8497081a428c00780bf0fe60bb401c8f4e802f005c0028023002e033c025805d019a01b4077803d0c221e8200bc05d003e18c400b8058803f017c00f80590016001c0258023197a009c03680e7006d009e213866300ba0e0418f803c803f109c00580070cc6012c02e90c300da43b400d8e070f4e1e843878cd3008e02bc03c8083059215941088373063e007c12a8f4d007a009c060816502c2021c65c838700c9011e00580070046012404b80378006027c031401780ba18b4317805700aa373410781ff01c2065a005c017006e0c2c0054037817601dc63e401784ee002e0058023006e035200aced30e6e1e84067894503be235a006c8e51d6a1ecc354866f0cd6014c2e98945026e2502005c017001a2394011804b015a03546b4837b0016005400d8e070f42327c6b089991316128c4bb401586f62c4400a82aa801b0354023800d1d5e02bc03c8c7c808f011c06a40179622005c011806f22961ec415585c500ea00dc00a406f804601bc01b801700de35a400d802300ba094c09f89d3005501be00b807501863252023c4fb008d017e876801a804b017431d80230a62121470887650eaa13241e887690f722e540874017804a017401180e500be00ac65e82310082005c240814b1d5e019e09f819f0bee0edc025405f804a03948618663091211bc0cf805f049e08c4011804b00f2067201bd1911bda01f408a4031938a00aa012c2df00ba008c025830b0a6a013407c82c701c609dc0c540218dde06342d540198d3e008c01080cf00ba171432285af00ae27d41d880191caa001406c40198d3e01742e280570b5e27d41d886450bfa01548b9801b0032107421d80a10691008634f80230b7a171432285af004200c4002802501f20ab402540258d3e008c29685bd0b8a19142fe85af004a0b2c03380371cae1e8464f80af0dfd019e34f80231caa06a41d8801b13ea425423440258d3e008c323802506e63a72012c52d0b7a17140128037933227544ba40258a5a16f42d78e571d421e840f68c9f004a358400d8e6312ed00c608882531312262c46b87fb124e074472b4025843a0f22010c5bd0b8a19142d780310d3e008c2968005006e07ac0d280e5027e043c07c86350c721edc3d987b9058e35ac3718cc10986168c2d2802b04620f441048343023600940c580212256029c1bc804b02c60712012c639004900de002869f004614b409280371ac21ecc35481c71cae014c4a44037933223f44a5843d11b500c60888253131223dc46b85f1006200144a24019806e32f401b806f0116006c00c8159029a455c04f8f8f0752138200cc08b0036006423691950045006601b808b0036107400c8ee901a6027c85a800a8033033c01b80230116006c025841d08da12e4033805d0032116403d80cd003611b411a80bb15a22b4c0648a5a80f719940554019806e008c045801b0032012c26d84550b2d006623691471a22207c77782e3010a0f9413381e504c207a4663807b011e0062045c05d0046033c025852f01d100de0118037003603ac01b801b050e027201bc03700ce11b420e808b0cc64374197845f041e031a045c03708da008c03a909d1a22207c1fb81da806f008c02e8037062211b4045804b014a033406740a5a1ba05f40e6408b806e11b404590dd039a0614014408b806e1074236808b002a171489e403780de017400d85f5014a37342e283b12102407c07880f3019e022c20d802908c20da401b843281e701bc6e690810cc60c7a078c1590ca503ae02e80cf011a03a67318054814b006c04ec02300c7015402e85f51e6e1e9c3a580651c26015a01cc0e90226064200fc02306e607ec167801f0b4e394c67386490c06028a006c00d0071012633185b0807f17ac13281e100e612a2016c0a506e6045c845803f005a0124031401d803a045c244840f061e12d47ab83731e8e198c1e980f101e5007608b8489081e0c3c25a8f57202205cc1b9801d02de0e94331831f1e8e140c2058645008d02662fa84690c763a544a2862d023210a202fc1ad0132017a021c33d0676027402183c122ad02760508f1a80fb43b43238b11067a0d242e2864b0aaa01f404e810680fb192c075807d01be01d2009c205019d0046008801281b3004406c40ef80220482066c011019900ee008803a8187004406140e7802209f206fc0110519037600880dc81af004407f400b8022))) (q (ReplayFast.packedGroup 5 0x3ce447b40058006094c65e80008007001407c80050046005c00180af0c821da429a8e9b06a2058c0f1801b06d2024c878818a800b000c057850b0046005c29a80510b9e1bfc23488d30f66006c00686a91eb6395c4a440038016142c00c8023002e14d4000800300a2173c05d88d308d2003400d80430f15000e0118017055a03e2000c023000a000c00b804b049a003c32087690012000411880f900c204ac00d90f901c900260008075001212f400d4009800a000c00b804b049a0004011800907aa003e000800504a500260b580bd02ed001600080050046003c00d80090002005c005808d12fa044400880990029003e004800f0002004c01680531289004e007800b1eb6002400080170222235c4a287811311004608880128013017c0008023002e11a40028001001202ea007c001002e008c876801b001e023400889311a4204c46b88cab1ac218b44bb905b12e900460118001011a003c876801b002e002c4b8897d0222235c719863b1e89003e000802321da006c1188041004a094a004c00b022201440254003800a000602f802300060024000806b1da61e8464f830b002e012c06e80d701be063c75c8d6102e605bc28088d3129637ac10b802e80030024244800b06160004003866305be045c7a3846f0c8a01e40578c7b188a230c5c740098616000c2fa80230002005c025853501da0024026820d0e3a248c2ad89748013008c76987a1193e063c0138950800708c40018001003a00aa001c001000600ac00b804b049a009c3d98cb301ae05840934003800205d40184001800244ec24a81548003003c00b802302ea013402585350002318400080110936146c001828700523e3c0f9817d21ba11641e78f85016645b2000c0110016000424d86630012007c28d800309a643b4143910a803f198c728813520f21c641e6401180020c1c00580070cc6004400f83a3030605fc0a081850936198c28d800309a62e1c62380450475007e0078175009a126c001809b171900460118017009614d40078175009a002c000851918c2002624a80bf0a3a18a40ba80070cc6134c0c2831f084601dc1914001802e008c00080090022146402580af00f214d463c40118012000424a84970cc601e425980110a2e08ac1084009800218a488640018cc60004213823908da007c00d4001800202bc1bc90a68003198c01081fd0586005c2de87e90b5e003c24d8023000205d472f807f003614a400482f30f6e1df46bd80b9006602040274001802e002c01085bd0fd2198c0fe85cb0bfa16bc007849b004601c42138457009614a400082f319961edc3da801b0efa1d540048d7b0079) (q (ReplayFast.packedGroup 3 0xc000800b012e006419c80951e9a0b2c17e82ff0ca61e2c6b48009000e13e427d82bb007e003c00683f4801f13ec27c82bb0bca01a412090e5016a0a9a006c4750c11002619c865309f213ec04a8d6922020aec003c07709d900160008cbd00160004001803b0112089c1b9804b15aa15941f78073018a07f426a82d11cce1e0a001c04b00060024002804d1289001600480050046005c29a80010016003400388ed0c62003c3c58941039e3ac448b87a1193e358475c894b1bd6234a007c5c50b7a25244a585f113c1003600480031289002600280030046005c29a8001070a014c6568257031e05843d08ed30036) (ReplayFast.packedGroup 1 0x108e6000c302800108e61a7c05885cd071211f402d40038d3e000601a8003000202ba001c0050003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22552 : (runProg 6 (evenMask 217) (s22552,get4 s22552 0) p22552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22552 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4422 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z901 86),Z6078,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1838 4),(R (R Z7457 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z206 65),Z4692,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z6386 u46 46) u110 110),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z7812 u46 46) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3233 u64 64)⟩,⟨⟨Z450,(R (R Z5351 u32 32) u96 96),Z450,Z450⟩,⟨(R Z1338 u122 122),(R Z6670 u64 64),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u124 Z2282 124),Z3546⟩,⟨⟨(R u78 Z683 78),(R (R Z5620 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1567,(R (R Z7078 u46 46) u110 110),Z1567,Z1567⟩,(R u57 (R u53 Z2524 53) 57),Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4446 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z6162,Z964,Z964⟩,⟨(R u117 Z1905 117),(R (R Z7562 u46 46) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1169,Z6454,Z1169,Z1169⟩,(R Z2157 u46 46),Z3317⟩,⟨⟨Z515,(R (R Z5431 u32 32) u96 96),Z515,Z515⟩,⟨Z1379,Z6787,Z1379,Z1379⟩,(R Z2344 u110 110),Z3596⟩,⟨⟨Z709,(R (R Z5646 u32 32) u96 96),Z709,Z709⟩,⟨(R u1 Z1663 1),Z7179,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4488,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z6254,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7682 u46 46) u110 110),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z341 4),(R Z5034 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z6534,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,Z2196,Z3380⟩,⟨⟨(R u4 Z560 4),(R (R Z5511 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),Z6923,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2428,Z3689⟩,⟨⟨Z725,Z5817,Z725,Z725⟩,⟨Z1749,(R (R Z7261 u46 46) u110 110),Z1749,Z1749⟩,(R u124 Z2700 124),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4616,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z6326,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R (R Z7763 u46 46) u110 110),Z2030,Z2030⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z379 68),Z5276,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1294,Z6606,Z1294,Z1294⟩,(R Z2239 u123 123),Z3462⟩,⟨⟨Z599,(R (R Z5589 u32 32) u96 96),Z599,Z599⟩,⟨Z1496,Z7006,Z1496,Z1496⟩,(R (R Z2478 u46 46) u64 64),Z3733⟩,⟨⟨(R u65 Z843 65),Z5994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1797 103),(R (R Z7366 u46 46) u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 Z2735 53),Z4309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4430 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z6094,Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R Z7464 u46 46) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,Z6406,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z7833 u46 46) u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3247⟩,⟨⟨Z464,Z5376,Z464,Z464⟩,⟨Z1346,(R (R Z6690 u46 46) u110 110),Z1346,Z1346⟩,Z2290,Z3566⟩,⟨⟨(R u78 Z690 78),(R (R Z5626 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1571,(R (R Z7124 u46 46) u110 110),Z1571,Z1571⟩,(R u121 (R u117 Z2551 117) 121),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4450 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z969,Z6190,Z969,Z969⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7579,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2944 121)⟩,⟨⟨Z302,(R (R (R Z4984 u32 32) u79 79) u96 96),Z302,Z302⟩,⟨(R Z1179 u119 119),Z6474,(R Z1179 u119 119),(R Z1179 u119 119)⟩,(R Z2162 u46 46),Z3331⟩,⟨⟨Z535,(R (R Z5436 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1393 u123 123),(R (R Z6852 u46 46) u110 110),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2401,Z3627⟩,⟨⟨Z713,Z5675,Z713,Z713⟩,⟨(R u65 Z1694 65),Z7190,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2660 u119 119) u123 123),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4512,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z6278 u46 46) u110 110),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2008 103),(R (R Z7723 u46 46) u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u4 Z351 4),(R Z5042 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z6550,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2210,Z3413⟩,⟨⟨(R u4 Z566 4),(R (R Z5515 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1452,Z6937,Z1452,Z1452⟩,(R u103 Z2435 103),Z3707⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5852,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1761,(R (R Z7268 u46 46) u110 110),Z1761,Z1761⟩,(R u124 Z2707 124),(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4630,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z6338,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2056 u56 56),Z7773,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3176⟩,⟨⟨(R u1 Z398 1),Z5320,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R Z6626 u64 64),Z1305,Z1305⟩,Z2243,Z3470⟩,⟨⟨(R Z620 u14 14),(R (R Z5593 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1500,(R (R Z7018 u46 46) u110 110),Z1500,Z1500⟩,Z2489,Z3739⟩,⟨⟨(R u65 Z854 65),Z6010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1808 103),(R (R Z7392 u46 46) u110 110),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2749 117),(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4434 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z6126,Z941,Z941⟩,⟨(R u68 Z1862 68),(R (R Z7483 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z4953 u32 32) u79 79) u96 96),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1146,Z6422,Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u78 Z473 78),Z5406,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1364,(R (R (R Z6700 u46 46) u64 64) u110 110),Z1364,Z1364⟩,(R Z2319 u46 46),Z3577⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5632 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1592,(R (R Z7148 u46 46) u110 110),Z1592,Z1592⟩,Z2581,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4464 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z6210,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z7603,Z1937,Z1937⟩,(R u57 Z2953 57)⟩,⟨⟨Z310,(R (R (R Z4990 u32 32) u79 79) u96 96),Z310,Z310⟩,⟨(R (R Z1207 u32 32) u56 56),Z6494,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R (R Z2185 u110 110) u122 122),Z3353⟩,⟨⟨(R Z544 u79 79),Z5472,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1416 u32 32) u60 60),Z6892,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,Z2407,Z3645⟩,⟨⟨Z717,Z5761,Z717,Z717⟩,⟨Z1712,Z7197,Z1712,Z1712⟩,Z2669,Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4567,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z6298,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2016 103),Z7735,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u68 Z365 68),(R (R Z5209 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z6580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2220,Z3420⟩,⟨⟨(R u68 Z581 68),Z5542,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z6962,Z1471,Z1471⟩,(R u103 Z2444 103),Z3715⟩,⟨⟨(R Z783 u32 32),Z5962,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z7297,Z1765,Z1765⟩,(R u53 Z2722 53),(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4651,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1107 86),Z6354,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z7786 u64 64),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5340 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z6642,Z1317,Z1317⟩,(R Z2268 u60 60),Z3489⟩,⟨⟨(R u78 Z633 78),(R (R Z5609 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1536 78),Z7042,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2500,Z3758⟩,⟨⟨Z879,(R Z6026 u64 64),Z879,Z879⟩,⟨(R u4 Z1825 4),Z7428,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2758 53),(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4440 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z6142,Z954,Z954⟩,⟨Z1871,Z7510,Z1871,Z1871⟩,(R u57 Z2922 57)⟩,⟨⟨(R u86 Z257 86),(R Z4971 u79 79),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1158,Z6438,Z1158,Z1158⟩,Z2131,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z490,Z5421,Z490,Z490⟩,⟨Z1370,Z6719,Z1370,Z1370⟩,Z2334,Z3589⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5638 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1601 u96 96),(R (R Z7167 u46 46) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2607 u118 118) u122 122),Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4468 u32 32) u96 96),Z88,Z88⟩,⟨(R u4 Z986 4),Z6226,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7648 u46 46) u110 110),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3010 57)⟩,⟨⟨Z334,(R Z5023 u79 79),Z334,Z334⟩,⟨(R u120 (R u86 Z1212 86) 120),Z6510,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,Z2189,Z3373⟩,⟨⟨(R u4 Z551 4),Z5492,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1424 124),Z6908,(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2414,Z3671⟩,⟨⟨Z721,Z5800,Z721,Z721⟩,⟨Z1740,(R Z7226 u64 64),Z1740,Z1740⟩,(R u120 Z2693 120),Z3885⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4592,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z6314,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u103 Z2026 103) u119 119),(R (R Z7744 u46 46) u110 110),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5240 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z6592,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2230,Z3427⟩,⟨⟨(R u68 Z589 68),Z5566,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,Z6992,Z1484,Z1484⟩,Z2461,Z3726⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5978,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,Z7317,Z1789,Z1789⟩,(R u53 Z2728 53),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4668,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1114 86),Z6370,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u120 Z2072 120),(R (R Z7791 u46 46) u110 110),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R Z3206 u118 118) u122 122)⟩,⟨⟨(R u65 Z430 65),(R (R Z5345 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R (R Z6658 u46 46) u110 110),Z1328,Z1328⟩,(R u124 Z2276 124),Z3501⟩,⟨⟨(R Z651 u79 79),(R (R Z5615 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z7065,Z1553,Z1553⟩,(R Z2504 u110 110),Z3775⟩,⟨⟨Z892,Z6046,Z892,Z892⟩,⟨(R u4 Z1833 4),(R (R Z7449 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2819 53),Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4423 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,Z6082,Z905,Z905⟩,⟨(R u68 Z1848 68),Z7458,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z212 65),Z4708,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R u86 Z1126 86) u118 118),Z6390,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u57 Z2089 57),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3234 u64 64)⟩,⟨⟨Z456,Z5355,Z456,Z456⟩,⟨(R Z1339 u122 122),(R (R Z6674 u46 46) u110 110),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u124 Z2284 124),Z3547⟩,⟨⟨(R u78 Z684 78),(R (R Z5623 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1568,Z7087,Z1568,Z1568⟩,(R u121 (R u117 Z2538 117) 121),Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4447 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z6166 u64 64),Z966,Z966⟩,⟨(R u117 Z1907 117),Z7567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u86 Z270 86),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1172,Z6462,Z1172,Z1172⟩,(R Z2158 u46 46),Z3321⟩,⟨⟨Z517,(R (R Z5433 u32 32) u96 96),Z517,Z517⟩,⟨(R Z1389 u123 123),(R (R Z6789 u46 46) u110 110),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R Z2345 u110 110),Z3613⟩,⟨⟨Z710,(R (R Z5652 u32 32) u96 96),Z710,Z710⟩,⟨Z1680,(R (R Z7184 u46 46) u110 110),Z1680,Z1680⟩,Z2634,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4492,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z6258,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2004 103),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z345 4),(R Z5035 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z6538,Z1235,Z1235⟩,Z2198,Z3382⟩,⟨⟨(R u4 Z561 4),(R (R Z5512 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1441 u96 96),(R (R Z6928 u46 46) u110 110),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u103 Z2429 103),Z3690⟩,⟨⟨Z728,Z5821,Z728,Z728⟩,⟨Z1750,Z7262,Z1750,Z1750⟩,(R u124 Z2701 124),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4620,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z6330,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2052 u39 39),(R (R Z7764 u46 46) u110 110),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z387,Z5283,Z387,Z387⟩,⟨Z1299,Z6610,Z1299,Z1299⟩,(R Z2240 u123 123),Z3465⟩,⟨⟨Z615,(R (R Z5590 u32 32) u96 96),Z615,Z615⟩,⟨Z1497,Z7007,Z1497,Z1497⟩,Z2485,Z3735⟩,⟨⟨(R u65 Z845 65),Z5998,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z7367,Z1799,Z1799⟩,(R u53 Z2736 53),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4431 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z6098 u64 64),Z935,Z935⟩,⟨(R u68 Z1857 68),(R (R Z7470 u46 46) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩,⟨⟨(R u65 Z219 65),(R Z4938 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,Z6410,Z1134,Z1134⟩,⟨(R u121 Z2117 121),(R (R Z7837 u46 46) u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨(R Z466 u14 14),Z5381,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,(R (R Z6692 u46 46) u110 110),Z1349,Z1349⟩,Z2295,Z3570⟩,⟨⟨(R u78 Z692 78),(R (R Z5627 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1572,Z7128,Z1572,Z1572⟩,Z2560,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4452 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z6194,Z970,Z970⟩,⟨(R u117 Z1914 117),Z7586,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z303 u39 39),(R (R (R Z4985 u32 32) u79 79) u96 96),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R Z1181 u119 119),(R (R Z6478 u46 46) u110 110),(R Z1181 u119 119),(R Z1181 u119 119)⟩,Z2166,Z3337⟩,⟨⟨(R Z540 u79 79),(R (R Z5437 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1394,(R (R Z6859 u46 46) u110 110),Z1394,Z1394⟩,Z2402,Z3641⟩,⟨⟨Z714,Z5693,Z714,Z714⟩,⟨(R u65 Z1700 65),Z7191,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2661 u119 119) u123 123),Z3878⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4556,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),Z6282,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R (R Z7727 u46 46) u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z352 4),(R Z5056 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),(R (R Z6554 u46 46) u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2212,Z3415⟩,⟨⟨(R u68 Z574 68),(R (R Z5516 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1464,Z6940,Z1464,Z1464⟩,(R u103 Z2438 103),Z3710⟩,⟨⟨(R Z780 u14 14),Z5855,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1762,(R (R Z7287 u46 46) u110 110),Z1762,Z1762⟩,(R u124 (R u120 Z2709 120) 124),(R Z4100 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4632,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1103 86),Z6342,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2058 103),Z7782,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5325,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,Z6630,Z1311,Z1311⟩,Z2264,Z3471⟩,⟨⟨(R Z621 u14 14),(R (R Z5596 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1507,(R (R Z7031 u46 46) u110 110),Z1507,Z1507⟩,Z2490,Z3741⟩,⟨⟨Z859,(R (R Z6014 u46 46) u110 110),Z859,Z859⟩,⟨Z1815,(R (R (R Z7394 u46 46) u64 64) u110 110),Z1815,Z1815⟩,(R u117 Z2750 117),(R (R Z4320 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4436 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,Z6130,Z942,Z942⟩,⟨(R u68 Z1863 68),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z250 u14 14),(R Z4959 u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1151,Z6426,Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R (R Z7849 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u78 Z478 78),Z5407,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1367,Z6702,Z1367,Z1367⟩,(R Z2320 u46 46),Z3583⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5633 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1594,Z7149,Z1594,Z1594⟩,Z2582,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4465 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z6214,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R Z7604 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u103 Z317 103),(R Z4993 u79 79),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z6498,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,(R Z2186 u122 122),Z3355⟩,⟨⟨(R Z545 u79 79),Z5476,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6901,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2408,Z3647⟩,⟨⟨Z718,Z5782,Z718,Z718⟩,⟨Z1726,(R (R Z7198 u46 46) u110 110),Z1726,Z1726⟩,Z2670,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4572,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z6302,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2018 103),Z7736,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u68 Z366 68),(R (R Z5222 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),Z6584,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2222,Z3422⟩,⟨⟨(R u68 Z583 68),Z5544,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,(R (R Z6967 u46 46) u110 110),Z1472,Z1472⟩,(R Z2450 u79 79),Z3718⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5966,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1773,Z7298,Z1773,Z1773⟩,(R u53 Z2724 53),(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4652,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1108 86),Z6358,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7787 u46 46) u110 110),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z424 65),(R (R Z5342 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z6646,Z1322,Z1322⟩,Z2269,Z3493⟩,⟨⟨(R u78 Z634 78),(R (R Z5610 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z7044,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R Z2501 u110 110),Z3759⟩,⟨⟨(R Z885 u22 22),Z6030,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),(R (R Z7430 u46 46) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2759 53),(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4441 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,Z6146,Z956,Z956⟩,⟨(R u53 Z1879 53),(R (R Z7518 u46 46) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4972 u79 79),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1160,Z6442,Z1160,Z1160⟩,Z2136,(R u124 Z3302 124)⟩,⟨⟨Z493,Z5423,Z493,Z493⟩,⟨Z1372,Z6725,Z1372,Z1372⟩,Z2336,Z3591⟩,⟨⟨Z706,(R (R Z5641 u32 32) u96 96),Z706,Z706⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z7169 u46 46) u64 64) u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R (R Z2608 u118 118) u122 122),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4476,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z6234,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1973 u118 118),(R (R Z7656 u46 46) u110 110),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z335 4),(R Z5027 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1215 120),Z6514,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2190,Z3375⟩,⟨⟨(R u4 Z554 4),Z5493,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1429 124),(R (R Z6913 u46 46) u110 110),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2417,Z3674⟩,⟨⟨Z722,Z5802,Z722,Z722⟩,⟨Z1743,Z7229,Z1743,Z1743⟩,(R u124 Z2694 124),Z3886⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4596,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z6316,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z7750 u46 46) u110 110),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5242 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6594,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2233,Z3430⟩,⟨⟨(R u68 Z590 68),Z5571,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,(R (R Z6997 u46 46) u110 110),Z1487,Z1487⟩,Z2463,Z3727⟩,⟨⟨(R u1 Z814 1),Z5982,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),Z7350,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2729 53),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4669,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1116 86),Z6374,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u120 Z2073 120),(R (R Z7792 u46 46) u110 110),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R (R Z3209 u110 110) u118 118) u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R Z5346 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R (R Z6660 u46 46) u110 110),Z1331,Z1331⟩,(R u124 Z2278 124),Z3505⟩,⟨⟨(R u78 Z679 78),(R (R Z5616 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,Z7071,Z1564,Z1564⟩,(R Z2506 u110 110),Z3778⟩,⟨⟨(R u86 Z895 86),Z6054,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1834 4),Z7450,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2821 53),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4424 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z908 86),(R (R Z6086 u46 46) u110 110),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1851 68),Z7459,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩,⟨⟨(R u65 Z213 65),Z4731,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z6394,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z7827 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z461 u14 14),Z5357,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1340 u122 122),Z6682,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u124 Z2285 124),Z3548⟩,⟨⟨(R u78 Z686 78),(R (R Z5624 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1569,Z7098,Z1569,Z1569⟩,(R u121 (R u117 Z2544 117) 121),Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4448 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,Z6174,Z967,Z967⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7574 u46 46) u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1177 u119 119),Z6466,(R Z1177 u119 119),(R Z1177 u119 119)⟩,(R Z2159 u46 46),Z3323⟩,⟨⟨Z523,(R (R Z5434 u32 32) u96 96),Z523,Z523⟩,⟨(R Z1390 u123 123),Z6823,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R Z2346 u110 110),Z3620⟩,⟨⟨Z711,Z5666,Z711,Z711⟩,⟨(R u65 Z1689 65),Z7185,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4496,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z6266,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2005 103),(R (R Z7701 u46 46) u110 110),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u4 Z346 4),(R Z5040 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z6542,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2206,Z3384⟩,⟨⟨(R u4 Z563 4),(R (R Z5513 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z6929,Z1447,Z1447⟩,Z2430,Z3691⟩,⟨⟨Z731,Z5823,Z731,Z731⟩,⟨Z1755,Z7263,Z1755,Z1755⟩,(R u124 (R u120 Z2703 120) 124),(R Z4076 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4626,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z6334 u46 46) u110 110),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z7765 u46 46) u64 64) u110 110),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5314 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z6614 u46 46) u110 110),Z1300,Z1300⟩,(R Z2241 u123 123),Z3467⟩,⟨⟨Z618,(R (R Z5591 u32 32) u96 96),Z618,Z618⟩,⟨Z1498,(R Z7008 u64 64),Z1498,Z1498⟩,Z2487,Z3737⟩,⟨⟨(R u65 Z849 65),Z6002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),(R Z7369 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2747 117),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4432 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z6110,Z938,Z938⟩,⟨(R u68 Z1859 68),(R (R Z7475 u46 46) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z225,(R (R (R Z4939 u32 32) u79 79) u96 96),Z225,Z225⟩,⟨Z1135,Z6414,Z1135,Z1135⟩,⟨(R u121 Z2119 121),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3259 u119 119) u123 123)⟩,⟨⟨(R u78 Z467 78),Z5389,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,(R (R Z6694 u46 46) u110 110),Z1358,Z1358⟩,(R Z2316 u46 46),Z3574⟩,⟨⟨(R u78 Z695 78),(R (R Z5630 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1573,(R (R Z7133 u46 46) u110 110),Z1573,Z1573⟩,Z2573,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z6197,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z7597,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4986 u32 32) u79 79) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6486,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2177,Z3341⟩,⟨⟨(R Z541 u79 79),(R (R Z5441 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1396,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1396,Z1396⟩,Z2404,Z3642⟩,⟨⟨Z715,Z5707,Z715,Z715⟩,⟨(R u65 Z1703 65),Z7192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2665 u119 119) u123 123),Z3879⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4560,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z6286,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2012 103),(R (R Z7728 u46 46) u110 110),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u4 Z353 4),(R (R Z5195 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z6562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2216,Z3417⟩,⟨⟨(R u68 Z577 68),(R (R Z5519 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R (R Z6942 u46 46) u110 110),Z1469,Z1469⟩,Z2439,Z3712⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z5954,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1763,(R (R (R Z7289 u46 46) u64 64) u110 110),Z1763,Z1763⟩,(R u124 (R u120 Z2710 120) 124),(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4644,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1104 86),(R Z6346 u64 64),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z7783 u46 46) u110 110),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5327 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,Z6634,Z1313,Z1313⟩,(R Z2266 u60 60),Z3472⟩,⟨⟨(R u78 Z631 78),(R (R Z5597 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2498,Z3750⟩,⟨⟨Z864,Z6018,Z864,Z864⟩,⟨Z1818,(R Z7396 u64 64),Z1818,Z1818⟩,(R u117 Z2751 117),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4437 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z6134,Z945,Z945⟩,⟨(R u68 Z1864 68),Z7492,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1156,Z6430,Z1156,Z1156⟩,⟨(R u121 Z2126 121),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z479 78),Z5417,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1368,(R Z6706 u64 64),Z1368,Z1368⟩,Z2321,Z3585⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5636 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1597,(R (R Z7154 u46 46) u110 110),Z1597,Z1597⟩,Z2585,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4466 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z6218 u46 46) u110 110),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R (R (R Z7629 u46 46) u64 64) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u103 Z323 103),(R Z5014 u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u86 Z1209 86),Z6502,(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R (R Z2187 u110 110) u122 122),Z3357⟩,⟨⟨Z546,Z5479,Z546,Z546⟩,⟨(R (R Z1420 u32 32) u60 60),Z6902,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2411,Z3649⟩,⟨⟨Z719,Z5794,Z719,Z719⟩,⟨Z1729,Z7199,Z1729,Z1729⟩,(R (R Z2691 u56 56) u60 60),Z3883⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4584,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1023,Z6306,Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R (R Z7737 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z5235 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),(R (R Z6588 u46 46) u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2224,Z3424⟩,⟨⟨(R u68 Z586 68),Z5557,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z6973,Z1473,Z1473⟩,Z2454,Z3719⟩,⟨⟨(R u78 Z797 78),Z5970,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u39 39),(R (R Z7303 u46 46) u110 110),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2725 53),Z4198⟩⟩,⟨⟨⟨Z175,Z4654,Z175,Z175⟩,⟨(R u86 Z1110 86),Z6362,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z7788,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5343 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z6650 u64 64),Z1325,Z1325⟩,(R u124 Z2271 124),Z3495⟩,⟨⟨(R u78 Z635 78),(R (R Z5611 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),Z7048,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2502 u110 110),Z3762⟩,⟨⟨(R Z887 u22 22),Z6034,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),(R (R Z7440 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2761 53),(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4444 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z6150,Z958,Z958⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7520,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z263 78),(R Z4973 u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1161,(R Z6446 u64 64),Z1161,Z1161⟩,Z2151,(R u120 Z3304 120)⟩,⟨⟨Z512,Z5424,Z512,Z512⟩,⟨Z1373,Z6740,Z1373,Z1373⟩,Z2339,Z3593⟩,⟨⟨Z707,(R (R Z5642 u32 32) u96 96),Z707,Z707⟩,⟨(R (R Z1603 u79 79) u96 96),Z7173,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R (R Z2611 u118 118) u122 122),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4480,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z6238,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7663 u46 46) u110 110),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z339 4),(R Z5028 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1218 120),(R (R Z6518 u46 46) u110 110),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2194,Z3376⟩,⟨⟨(R u4 Z555 4),Z5508,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1430 124),Z6914,(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2420,Z3675⟩,⟨⟨Z723,Z5805,Z723,Z723⟩,⟨Z1744,Z7248,Z1744,Z1744⟩,(R u124 (R u120 Z2697 120) 124),(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4600,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z6318,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R u103 Z2028 103) u119 119),(R (R Z7755 u46 46) u110 110),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5245 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,(R Z6598 u64 64),Z1282,Z1282⟩,(R Z2236 u123 123),Z3445⟩,⟨⟨(R u68 Z592 68),Z5586,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1490,Z7004,Z1490,Z1490⟩,Z2472,Z3729⟩,⟨⟨(R u1 Z819 1),Z5986,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1793,Z7353,Z1793,Z1793⟩,(R u53 Z2731 53),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4674,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1119 86),Z6378,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u120 Z2076 120),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3211⟩,⟨⟨Z436,(R (R Z5347 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1336 u122 122),Z6662,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u124 Z2280 124),Z3540⟩,⟨⟨(R u78 Z680 78),(R (R Z5617 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1565,Z7073,Z1565,Z1565⟩,(R u57 (R u53 Z2512 53) 57),Z3780⟩,⟨⟨(R u86 Z897 86),Z6062,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1836 4),Z7455,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2902 120),Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4429 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z6090,Z914,Z914⟩,⟨(R u68 Z1853 68),(R Z7460 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩,⟨⟨(R u65 Z214 65),Z4732,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z6402,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u121 Z2112 121),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3237⟩,⟨⟨(R Z462 u14 14),Z5362,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R Z6686 u64 64),Z1341,Z1341⟩,(R u124 Z2287 124),Z3550⟩,⟨⟨(R u78 Z689 78),(R (R Z5625 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1570,(R (R Z7114 u46 46) u110 110),Z1570,Z1570⟩,(R u121 (R u117 Z2550 117) 121),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4449 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,Z6182,Z968,Z968⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7576,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z2943 121)⟩,⟨⟨Z281,(R (R (R Z4983 u32 32) u79 79) u96 96),Z281,Z281⟩,⟨(R Z1178 u119 119),Z6470,(R Z1178 u119 119),(R Z1178 u119 119)⟩,(R Z2161 u46 46),Z3327⟩,⟨⟨Z529,(R (R Z5435 u32 32) u96 96),Z529,Z529⟩,⟨(R Z1391 u123 123),Z6839,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2347,Z3621⟩,⟨⟨Z712,Z5671,Z712,Z712⟩,⟨(R u65 Z1692 65),(R Z7187 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2639,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4508,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z6270,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2007 103),(R (R Z7708 u46 46) u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u4 Z347 4),(R Z5041 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z6546,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2207,Z3412⟩,⟨⟨(R u4 Z564 4),(R (R Z5514 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z6934,Z1450,Z1450⟩,(R u103 Z2432 103),Z3692⟩,⟨⟨Z758,Z5837,Z758,Z758⟩,⟨Z1760,(R Z7264 u64 64),Z1760,Z1760⟩,(R u124 Z2706 124),(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4628,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z6336 u46 46) u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7772 u46 46) u110 110),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3158⟩,⟨⟨(R u1 Z392 1),Z5317,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z6622,Z1302,Z1302⟩,Z2242,Z3469⟩,⟨⟨Z619,(R (R Z5592 u32 32) u96 96),Z619,Z619⟩,⟨Z1499,(R (R Z7012 u46 46) u110 110),Z1499,Z1499⟩,Z2488,Z3738⟩,⟨⟨(R u65 Z851 65),Z6006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R (R Z7373 u46 46) u110 110),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2748 117),(R (R Z4317 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4433 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z6114,Z940,Z940⟩,⟨(R u68 Z1860 68),(R (R Z7479 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2914 57)⟩,⟨⟨Z228,(R Z4952 u79 79),Z228,Z228⟩,⟨Z1137,Z6418,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R (R Z7843 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨(R u78 Z472 78),Z5402,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,(R (R (R Z6698 u46 46) u64 64) u110 110),Z1363,Z1363⟩,(R Z2318 u46 46),Z3575⟩,⟨⟨(R u78 Z699 78),(R (R Z5631 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1590,(R (R Z7141 u46 46) u110 110),Z1590,Z1590⟩,Z2576,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4462 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z6206,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R (R Z7601 u46 46) u110 110),Z1924,Z1924⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z306 u39 39),(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z6490 u64 64),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,(R (R Z2183 u110 110) u122 122),Z3352⟩,⟨⟨Z543,(R (R Z5442 u32 32) u96 96),Z543,Z543⟩,⟨(R Z1415 u32 32),Z6884,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2405,Z3644⟩,⟨⟨Z716,Z5754,Z716,Z716⟩,⟨Z1706,Z7193,Z1706,Z1706⟩,Z2666,Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4564,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z6294,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2014 103),Z7733,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u68 Z361 68),Z5196,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z6578,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2219,Z3418⟩,⟨⟨(R u68 Z580 68),(R (R Z5520 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z6943,Z1470,Z1470⟩,(R u103 Z2441 103),Z3713⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5958,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1764,(R Z7291 u64 64),Z1764,Z1764⟩,(R u53 Z2721 53),(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4648,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1105 86),Z6350,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2060 103),Z7784,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5334,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R (R Z6638 u46 46) u110 110),Z1316,Z1316⟩,(R Z2267 u60 60),Z3488⟩,⟨⟨(R u78 Z632 78),(R (R Z5608 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z7038,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,Z2499,Z3756⟩,⟨⟨Z873,Z6022,Z873,Z873⟩,⟨(R u4 Z1822 4),Z7425,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R (R u117 Z2752 117) u118 118) u119 119),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4438 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z6138,Z950,Z950⟩,⟨Z1865,Z7501,Z1865,Z1865⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4970 u79 79),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1157,(R (R Z6434 u46 46) u110 110),Z1157,Z1157⟩,⟨(R u121 Z2128 121),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u78 Z485 78),(R (R Z5418 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1369,Z6716,Z1369,Z1369⟩,Z2332,Z3586⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5637 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7163 u46 46) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2602,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4467 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z6222,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z7641,Z1963,Z1963⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z328 u79 79),(R Z5021 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u86 Z1211 86),Z6506,(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R (R Z2188 u110 110) u122 122),Z3372⟩,⟨⟨(R u4 Z548 4),Z5481,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1423,Z6904,Z1423,Z1423⟩,Z2413,Z3651⟩,⟨⟨Z720,Z5795,Z720,Z720⟩,⟨Z1734,Z7218,Z1734,Z1734⟩,(R (R Z2692 u56 56) u60 60),Z3884⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4588,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),Z6310,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u103 Z2024 103) u119 119),Z7738,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5239 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),Z6590,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2228,Z3425⟩,⟨⟨(R u68 Z587 68),Z5564,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,(R (R Z6978 u46 46) u110 110),Z1476,Z1476⟩,Z2459,Z3725⟩,⟨⟨(R u78 Z799 78),Z5974,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1788 u39 39),Z7304,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2726 53),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4656,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1113 86),Z6366,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u120 Z2068 120),(R Z7790 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R (R Z3205 u110 110) u118 118) u122 122)⟩,⟨⟨(R u65 Z428 65),(R (R Z5344 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z6654,Z1326,Z1326⟩,(R u124 Z2274 124),Z3498⟩,⟨⟨Z644,(R (R Z5612 u32 32) u96 96),Z644,Z644⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z7052 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R Z2503 u110 110),Z3763⟩,⟨⟨(R u86 Z891 86),Z6042,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1831 4),Z7444,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4445 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z6154 u46 46) u110 110),Z961,Z961⟩,⟨(R u117 Z1903 117),(R (R Z7527 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4977 u79 79),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1163,Z6450,Z1163,Z1163⟩,Z2156,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z514,Z5425,Z514,Z514⟩,⟨Z1375,Z6781,Z1375,Z1375⟩,(R Z2342 u110 110),Z3595⟩,⟨⟨Z708,(R (R Z5645 u32 32) u96 96),Z708,Z708⟩,⟨(R (R Z1604 u79 79) u96 96),Z7178,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2621,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4484,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z6242,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7678 u46 46) u110 110),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),(R Z5030 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z6526,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,Z2195,Z3378⟩,⟨⟨(R u4 Z557 4),(R (R Z5509 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1435 124),Z6917,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R Z2426 u39 39),Z3677⟩,⟨⟨Z724,Z5816,Z724,Z724⟩,⟨Z1746,Z7260,Z1746,Z1746⟩,(R u120 Z2698 120),(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4602,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6322,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z7759 u46 46) u110 110),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z5246 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z6602,Z1288,Z1288⟩,(R Z2238 u123 123),Z3446⟩,⟨⟨Z595,(R (R Z5588 u32 32) u96 96),Z595,Z595⟩,⟨Z1495,(R (R Z7005 u46 46) u110 110),Z1495,Z1495⟩,(R (R Z2475 u46 46) u64 64),Z3732⟩,⟨⟨(R u65 Z840 65),Z5990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1796 103),Z7359,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2732 53),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4688,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u86 Z1124 86) u118 118),Z6382,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2083,(R Z7795 u64 64),Z2083,Z2083⟩,(R Z3232 u64 64)⟩,⟨⟨Z440,(R (R Z5350 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1337 u122 122),Z6666,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2281,Z3545⟩,⟨⟨(R u78 Z681 78),(R (R Z5618 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1566,Z7077,Z1566,Z1566⟩,(R u57 (R u53 Z2518 53) 57),Z3782⟩,⟨⟨Z899,Z6074,Z899,Z899⟩,⟨(R u4 Z1837 4),Z7456,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2903 120),(R (R Z4421 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22552 ok22552)
