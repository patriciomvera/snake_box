import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21875 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (node (lf 3825606697) (lf 1022413881831981068) (lf 3825606697) (lf 3825606697)) (node (lf 121510599237843) (lf 8191102044336818536462) (lf 121510599237843) (lf 121510599237843)) (node (lf 114852565098911132447113276) (lf 999917870841004092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1138699) (lf 981880382721572910) (lf 1138699) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1022408385213284378) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956933029675210) (lf 7674674278363839266836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 10182836929063844724740) (lf 15435874358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 1022431476971077688) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143297191) (lf 8191237156723686408214) (lf 131407143297191) (lf 131407143297191)) (lf 810742494416699399)) (node (node (lf 2214813711) (lf 14630649946) (lf 2214813711) (lf 2214813711)) (node (lf 5436416071) (lf 6493929530858903093260) (lf 5436416071) (lf 5436416071)) (node (lf 958563) (lf 7010555471708161441828) (lf 958563) (lf 958563)) (lf 1015813))) (node (node (node (lf 1597575) (lf 94564711514156) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 1022408384407977998) (lf 11745468587) (lf 11745468587)) (node (lf 52232775721031) (lf 7969849201842958352398) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 8191291225207982391364) (lf 3326217) (lf 3326217))) (node (node (lf 1206988890464952324) (lf 102266661453876) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1482805) (lf 1022408385615937568) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 8560289130689348747284) (lf 6510338139) (lf 6510338139)) (lf 3277145)) (node (node (lf 1253401) (lf 8456536118) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 127558583386172) (lf 4228309039) (lf 4228309039)) (node (lf 893003) (lf 7674674281662374150170) (lf 893003) (lf 893003)) (lf 12080685108)) (node (node (lf 6375530511) (lf 1032316) (lf 6375530511) (lf 6375530511)) (node (lf 14564335817) (lf 999876089398919180) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 7674674288259443916838) (lf 2023603) (lf 2023603)) (lf 126452897726542))) (node (node (node (lf 1105927) (lf 1035922480751755308) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1022418280415428628) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068439) (lf 6493929535256949604372) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211553) (lf 8191345279398627213400) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 12080627764) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 124805576097828) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967062742) (lf 7969714098252183502870) (lf 14967062742) (lf 14967062742)) (lf 3457381)) (node (node (lf 14563877013) (lf 102262098214970) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 1022435875957178438) (lf 104465954111648) (lf 104465954111648)) (node (lf 1958059) (lf 8191147090228696973344) (lf 1958059) (lf 1958059)) (lf 1105974)) (node (node (lf 8338730055520019054755) (lf 116556554829908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192783) (lf 8559955861018387841038) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443416757) (lf 855780690384879664) (lf 16443416757) (lf 16443416757)) (lf 119855693693018))) (node (node (node (lf 598057) (lf 837765196658720814) (lf 598057) (lf 598057)) (node (lf 105015240155303) (lf 1022418280549646358) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564368585) (lf 8191075026037589147668) (lf 14564368585) (lf 14564368585)) (lf 3424567)) (node (node (lf 1543675923) (lf 1035926877187637300) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 1022438072832983078) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738600452128) (lf 828744798835245078) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3449251)) (node (node (lf 10805797005) (lf 117661971955796) (lf 10805797005) (lf 10805797005)) (node (lf 116561655931012) (lf 1130525567025397852) (lf 116561655931012) (lf 116561655931012)) (node (lf 8523751535) (lf 7305793446681575456800) (lf 8523751535) (lf 8523751535)) (lf 102261024309253)) (node (node (lf 88859811120685952419553286) (lf 8456634464) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 7010456380421731205134) (lf 14430150867) (lf 14430150867)) (node (lf 1908953) (lf 7674737348549831868472) (lf 1908953) (lf 1908953)) (lf 126452897923174)))) (node (node (node (node (lf 548871) (lf 837764096207568940) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 1022424876948422668) (lf 11879653543) (lf 11879653543)) (node (lf 121510599237829) (lf 8117360104038119899150) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544365527102) (lf 8117459209618201296958) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2885804043) (lf 95665968119854) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 137999044542490) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 936830091722719252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227975)) (node (node (lf 10182981059645284720644) (lf 6443089974) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 68723570860085) (lf 1130525564609478712) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870067985174806694) (lf 8117504223624242528278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981879282806915079)) (node (node (lf 4228128791) (lf 15435874400) (lf 4228128791) (lf 4228128791)) (node (lf 5973286981) (lf 7674566187574735667212) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 8560118002699601379364) (lf 974899) (lf 974899)) (lf 1032197))) (node (node (node (lf 1335443) (lf 954857685445673004) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1022424877082640398) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151126) (lf 7305793436785970806798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 8117504250012521594950) (lf 3293453) (lf 3293453))) (node (node (lf 1171471) (lf 837768493180338228) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1022421579755667488) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701903) (lf 7010456384819777716246) (lf 69825498701903) (lf 69825498701903)) (lf 3440987)) (node (node (lf 5972893719) (lf 12482887738) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 1022438074443595838) (lf 12819325103) (lf 12819325103)) (node (lf 909355) (lf 7231979445490303877146) (lf 909355) (lf 909355)) (lf 954862082686615559)) (node (node (lf 10551960982613441822734) (lf 119853210615886) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 6107553867) (lf 8191237151226128269324) (lf 6107553867) (lf 6107553867)) (node (lf 1859795) (lf 999890383050080294) (lf 1859795) (lf 1859795)) (lf 116557293027412))) (node (node (node (lf 581639) (lf 98967723868206) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1022425976996937748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 7969669061156398088212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227941)) (node (node (lf 5436219409) (lf 954862083760619572) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1022435873675477028) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690051161) (lf 8191093041535610290198) (lf 53332690051161) (lf 53332690051161)) (lf 3309929)) (node (node (lf 7969822190145161576596) (lf 981886981670387770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 1022435876628267088) (lf 13624729795) (lf 13624729795)) (node (lf 1663147) (lf 8191183119025716002848) (lf 1663147) (lf 1663147)) (lf 117656670355510)) (node (node (lf 99517413499043) (lf 981902372954128470) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712328) (lf 6493929531958414721038) (lf 1712328) (lf 1712328)) (node (lf 7986798679) (lf 8191210149419573297200) (lf 7986798679) (lf 7986798679)) (lf 119855828140122))) (node (node (node (lf 1384583) (lf 11677728814) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 1022424877619511318) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52233044189211) (lf 7674584206371291693076) (lf 52233044189211) (lf 52233044189211)) (lf 3227961)) (node (node (lf 10134659219) (lf 98964368916532) (lf 10134659219) (lf 10134659219)) (node (lf 1515689) (lf 124806381404208) (lf 1515689) (lf 1515689)) (node (lf 1892579) (lf 8117396137233185439766) (lf 1892579) (lf 1892579)) (lf 3391869)) (node (node (lf 14832328845) (lf 126458065109076) (lf 14832328845) (lf 14832328845)) (node (lf 98530627489893313900199942) (lf 5460875833932270125068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 8560181050895361425440) (lf 7449927759) (lf 7449927759)) (lf 14228185172)) (node (node (lf 8486285992611741450374) (lf 8456732772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 8191048001141289992206) (lf 14698602707) (lf 14698602707)) (node (lf 1108019664322756792) (lf 8560226100085774745656) (lf 1108019664322756792) (lf 1108019664322756792)) (lf 98967589650476)))) (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1022438071088152588) (lf 12416524453) (lf 12416524453)) (node (lf 121510330671253) (lf 7674674275065304383502) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 8191291221909447508030) (lf 3416479) (lf 3416479))) (node (node (lf 13624254603) (lf 95665834033198) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 1130517866014703642) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605909) (lf 8191210134026410508308) (lf 68725718605909) (lf 68725718605909)) (lf 3408207)) (node (node (lf 14295670933) (lf 981902372551442486) (lf 14295670933) (lf 14295670933)) (node (lf 1423205656064065580) (lf 124807723647036) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 62129454243913) (lf 8560289131788860375062) (lf 62129454243913) (lf 62129454243913)) (lf 94567060717612)) (node (node (lf 6375858209) (lf 917604) (lf 6375858209) (lf 6375858209)) (node (lf 7047159881) (lf 7010555458514021908492) (lf 7047159881) (lf 7047159881)) (node (lf 2023669) (lf 7231979450987862016036) (lf 2023669) (lf 2023669)) (lf 116557158711374))) (node (node (node (lf 106501) (lf 981879283209945132) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 1022438071222370318) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 7969930266636251168782) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227925) (lf 8560262136579375169606) (lf 3227925) (lf 3227925))) (node (node (lf 95667176464518) (lf 116560312827956) (lf 95667176464518) (lf 95667176464518)) (node (lf 33538661720085) (lf 1022435873407041568) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364451415) (lf 8191048005539336503318) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 3825475609) (lf 12483035194) (lf 3825475609) (lf 3825475609)) (node (lf 1564857) (lf 1022425980218163268) (lf 1564857) (lf 1564857)) (node (lf 1958125) (lf 8191210137324945391642) (lf 1958125) (lf 1958125)) (lf 98965107015732)) (node (node (lf 1319065) (lf 8322285646) (lf 1319065) (lf 1319065)) (node (lf 52232238784583) (lf 8191345237617185357836) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566565) (lf 8560145025396877279270) (lf 8389566565) (lf 8389566565)) (lf 981902375437156438))) (node (node (node (lf 1630343) (lf 95662746550318) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 1022438071625023508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 8191048004439824875540) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 14026940559) (lf 981883682330198068) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 1022413883576811558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690018337) (lf 7674593214670058078230) (lf 53332690018337) (lf 53332690018337)) (lf 3408241)) (node (node (lf 14698111123) (lf 102263037919290) (lf 14698111123) (lf 14698111123)) (node (lf 11953868501719538221060) (lf 1022439175163199568) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389533805) (lf 972865486348320800) (lf 8389533805) (lf 8389533805)) (lf 126452897726518)) (node (node (lf 810740302977712260) (lf 1035945568885309526) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027391120) (lf 7305586271203111387150) (lf 14027391120) (lf 14027391120)) (node (lf 2023639) (lf 855785088431390776) (lf 2023639) (lf 2023639)) (lf 126450683084807))) (node (node (node (lf 1646725) (lf 95663954706478) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1022435872735952918) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 104576584825608357357895706) (lf 7674593213570546450452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391803)) (node (node (lf 10403111059) (lf 102261024309302) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 1022435874480783408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 999881586957058070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506557)) (node (node (lf 14832279693) (lf 119861129461846) (lf 14832279693) (lf 14832279693)) (node (lf 127007083520195) (lf 7674485122781442850828) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449731119) (lf 8560226086891635212320) (lf 7449731119) (lf 7449731119)) (lf 14630838362)) (node (node (lf 1384489) (lf 124805308178464) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 720654009731645454) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8560280143281303289912) (lf 1007675) (lf 1007675)) (lf 8043591158634331406380)))) (node (node (node (node (lf 1204357) (lf 11543642156) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1022399588314824718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9002984002601856041108) (lf 999877188910546958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 8560289153779092930622) (lf 3211529) (lf 3211529))) (node (node (lf 7453250302387237781643) (lf 12080037940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1130524463084568602) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 83573018345606) (lf 1035947767908483126) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 124809334456380) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257865) (lf 8191075029336124031002) (lf 15638257865) (lf 15638257865)) (lf 95666438127662)) (node (node (lf 4228079631) (lf 15436054630) (lf 4228079631) (lf 4228079631)) (node (lf 15638012103) (lf 8560081960708442816524) (lf 15638012103) (lf 15638012103)) (node (lf 2007219) (lf 8117360117232259432486) (lf 2007219) (lf 2007219)) (lf 119855693643854))) (node (node (node (lf 1155205) (lf 94565516967980) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1022405086275698708) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804250415303) (lf 8191345238716696985614) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 8191327260602071187536) (lf 3162391) (lf 3162391))) (node (node (lf 2214731791) (lf 12080414772) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319140) (lf 1044959918857977888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364418639) (lf 6789122477532624715798) (lf 69825364418639) (lf 69825364418639)) (lf 3514795)) (node (node (lf 10805780631) (lf 12483264570) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 1022439174357893188) (lf 12416589985) (lf 12416589985)) (node (lf 1941675) (lf 7010501426313609642016) (lf 1941675) (lf 1941675)) (lf 98964973010996)) (node (node (lf 11208532131) (lf 126452159529038) (lf 11208532131) (lf 11208532131)) (node (lf 100949364644900102929465414) (lf 666610814203101198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564533) (lf 8560226090190170095654) (lf 7852564533) (lf 7852564533)) (lf 117656804655190))) (node (node (node (lf 335889) (lf 102266258800686) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 1022405086409916438) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691792317210304249880) (lf 7231844334202947633172) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211569)) (node (node (lf 14027071633) (lf 1035926877187604532) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 1022424878693253158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555735073) (lf 8560036930209727168534) (lf 53332555735073) (lf 53332555735073)) (lf 3359091)) (node (node (lf 120409073868947) (lf 14630469710) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 1022439175700070488) (lf 117111478853827) (lf 117111478853827)) (node (lf 8389500973) (lf 7969849211738563002400) (lf 8389500973) (lf 8389500973)) (lf 9060728886)) (node (node (lf 56628540203047) (lf 119855223930970) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107603027) (lf 8191029986742780477454) (lf 6107603027) (lf 6107603027)) (node (lf 2023609) (lf 7674701319752812838968) (lf 2023609) (lf 2023609)) (lf 9060712544))) (node (node (node (lf 1384601) (lf 8043735274921919152174) (lf 1384601) (lf 1384601)) (node (lf 62125695688721) (lf 1130525562327777302) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 8191147083631627206676) (lf 121510733439131) (lf 121510733439131)) (lf 3195197)) (node (node (lf 14161240211) (lf 639030) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 124806918275128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 7969849206241004863510) (lf 57731273252903) (lf 57731273252903)) (lf 3441023)) (node (node (lf 120957017735308) (lf 14362312790) (lf 120957017735308) (lf 120957017735308)) (node (lf 8486466154191170060422) (lf 7674512144379207122956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992464) (lf 8191345248612301635616) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1089636)) (node (node (lf 7046766631) (lf 1022401787203895308) (lf 7046766631) (lf 7046766631)) (node (lf 46734814781461) (lf 8117288046444081840142) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792364093) (lf 1044939574134423612) (lf 68726792364093) (lf 68726792364093)) (lf 11543167020))))) (node (node (node (node (node (lf 90119) (lf 837764093925867564) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1022418279878557708) (lf 7046832169) (lf 7046832169)) (node (lf 119311307530389) (lf 7010555459613533536270) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 999920069864292412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1006739467) (lf 981880384600621102) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 1022413882771505178) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675162) (lf 8117396136133673811988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227973)) (node (node (lf 10182981044251920580612) (lf 917558) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 1130517868027969592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266394310) (lf 8117459187627968741398) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 837764092583575559)) (node (node (lf 4228128795) (lf 14630748250) (lf 4228128795) (lf 4228128795)) (node (lf 5973286983) (lf 8191029985643268849676) (lf 5973286983) (lf 5973286983)) (node (lf 958547) (lf 8191147092427720228900) (lf 958547) (lf 958547)) (lf 1089660))) (node (node (node (lf 1204363) (lf 94565516820524) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1022413881966198798) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 8117423154432903200782) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149))) (node (node (lf 11610988683) (lf 837768491972378676) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579237) (lf 1022413883174158368) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332690001999) (lf 5903651740395191353366) (lf 53332690001999) (lf 53332690001999)) (lf 3342681)) (node (node (lf 1677910037) (lf 126452293746742) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 1022424880303865918) (lf 69823216672815) (lf 69823216672815)) (node (lf 892971) (lf 8191183115727181119514) (lf 892971) (lf 892971)) (lf 12080021511)) (node (node (lf 6375858199) (lf 981902372551442510) (lf 6375858199) (lf 6375858199)) (node (lf 15638077641) (lf 7969849200743446724620) (lf 15638077641) (lf 15638077641)) (node (lf 2056419) (lf 8117396146029278461990) (lf 2056419) (lf 2056419)) (lf 8926396494))) (node (node (node (lf 122887) (lf 94566322405420) (lf 122887) (lf 122887)) (node (lf 130304007577741) (lf 124804502355988) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 6789077440436839301140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 8560289170271767347292) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 981883680853704756) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 1022424878559035428) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967062742) (lf 8117288050842128351254) (lf 14967062742) (lf 14967062742)) (lf 3408231)) (node (node (lf 12416458905) (lf 954865382027067450) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 1022438074980466758) (lf 4765294659) (lf 4765294659)) (node (lf 1859787) (lf 7674674284960909033504) (lf 1859787) (lf 1859787)) (lf 8926117942)) (node (node (lf 1351717) (lf 116556689047636) (lf 1351717) (lf 1351717)) (node (lf 62128917192777) (lf 5682272792713718054926) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 999895880608219184) (lf 8523800679) (lf 8523800679)) (lf 119855827910746))) (node (node (node (lf 79791760605869320014184452) (lf 116559910174766) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 124804636573718) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564368537) (lf 8560009907512451268628) (lf 14564368537) (lf 14564368537)) (lf 3522871)) (node (node (lf 1812111379) (lf 98964503035956) (lf 1812111379) (lf 1812111379)) (node (lf 1515701) (lf 1130525563401519142) (lf 1515701) (lf 1515701)) (node (lf 12986944728738332016672) (lf 7010591492808599076886) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3187075)) (node (node (lf 14832378011) (lf 119860995244116) (lf 14832378011) (lf 14832378011)) (node (lf 1630279) (lf 1044959922884509788) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 8560172043696106668064) (lf 7584211023) (lf 7584211023)) (lf 102263507877946)) (node (node (lf 127005338443943) (lf 8456732768) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698586323) (lf 7674539167076483022862) (lf 14698586323) (lf 14698586323)) (node (lf 1908921) (lf 8191246182614638837816) (lf 1908921) (lf 1908921)) (lf 9060728956)))) (node (node (node (node (lf 155659) (lf 837764097147093036) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1022425976460066828) (lf 12416524455) (lf 12416524455)) (node (lf 121510599237781) (lf 8191147080333092323342) (lf 121510599237781) (lf 121510599237781)) (node (lf 115457101795695841518534718) (lf 8191246185913173721150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9597722763) (lf 95665968152622) (lf 9597722763) (lf 9597722763)) (node (lf 797232803100295312) (lf 1022424877887946778) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1810525) (lf 999880487445430292) (lf 1810525) (lf 1810525)) (lf 3293511)) (node (node (lf 12147925139) (lf 7516831798) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860077) (lf 1044959920468590648) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 8191291199919214952470) (lf 1908841) (lf 1908841)) (lf 94565516541959)) (node (node (lf 6375612439) (lf 917600) (lf 6375612439) (lf 6375612439)) (node (lf 7047028805) (lf 7010501415318493364236) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 855774093315112996) (lf 811091) (lf 811091)) (lf 1089662))) (node (node (node (lf 1597587) (lf 954857687324721196) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1022425976594284558) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215052822) (lf 7674728318260832927758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326221) (lf 8191291226307494019142) (lf 3326221) (lf 3326221))) (node (node (lf 5301985295) (lf 837768494254080052) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 1022424878290599968) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510338127) (lf 7674539171474529533974) (lf 6510338127) (lf 6510338127)) (lf 3473755)) (node (node (lf 2214797333) (lf 116560715481146) (lf 2214797333) (lf 2214797333)) (node (lf 12819316910) (lf 1130524465500487742) (lf 12819316910) (lf 12819316910)) (node (lf 811083) (lf 7674701303260138422298) (lf 811083) (lf 811083)) (lf 981883683739484212)) (node (node (lf 1318945) (lf 119855089664078) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 8560172032700990390284) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 1044926379994873894) (lf 1859763) (lf 1859763)) (lf 116557293060180))) (node (node (node (lf 1171591) (lf 810743598894448686) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1022431474555158548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061472918) (lf 8191029990041315360788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260709)) (node (node (lf 9731956877) (lf 954862084565925940) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 1022438072698765348) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690051153) (lf 6494001593950499291158) (lf 53332690051153) (lf 53332690051153)) (lf 3457387)) (node (node (lf 1269787) (lf 102261293056058) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1130522267685158992) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023323630321834) (lf 8560118000500578123808) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 119855827861558)) (node (node (lf 99517413531813) (lf 981902374967394390) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027391120) (lf 6789077437138304417806) (lf 14027391120) (lf 14027391120)) (node (lf 7986798647) (lf 8191291214212866113584) (lf 7986798647) (lf 7986798647)) (lf 119855828156506))) (node (node (node (lf 1646727) (lf 11677859886) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 1022425977131155478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133398212635) (lf 8191093040436098662420) (lf 51133398212635) (lf 51133398212635)) (lf 3277113)) (node (node (lf 10403094675) (lf 98964503134260) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 1022424879364341808) (lf 1515673) (lf 1515673)) (node (lf 1859779) (lf 8191183113528157863958) (lf 1859779) (lf 1859779)) (lf 3416479)) (node (node (lf 10805747853) (lf 14227996756) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 5903597691702104670220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 7969930276531855818784) (lf 7449927727) (lf 7449927727)) (lf 14362386518)) (node (node (lf 1035920284480454790) (lf 126452293828710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 8559982882616152113166) (lf 14430134467) (lf 14430134467)) (node (lf 1024123) (lf 8191327247407931654200) (lf 1024123) (lf 1024123)) (lf 810742496161595436)))) (node (node (node (node (lf 548883) (lf 119858310889516) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 1022439170599796748) (lf 15637749925) (lf 15637749925)) (node (lf 9003002018649834406084) (lf 8191183109130111352846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 8117540274411494113342) (lf 3514795) (lf 3514795))) (node (node (lf 10403045515) (lf 95665968250926) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 1022435873004388378) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057749) (lf 8560145015501272629268) (lf 68725987057749) (lf 68725987057749)) (lf 3457359)) (node (node (lf 7822230218758660702340) (lf 1035945568885194806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 124807857881148) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 6789122479731647971354) (lf 62129454227529) (lf 62129454227529)) (lf 95666571755566)) (node (node (lf 1812127759) (lf 1015908) (lf 1812127759) (lf 1812127759)) (node (lf 13490512069) (lf 7231916387398939181068) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 7969849213937586257956) (lf 2056437) (lf 2056437)) (lf 116557292929102))) (node (node (node (lf 172037) (lf 981879284283686956) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 1130525561790906382) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 8117504219226196017166) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277077) (lf 8191345269503022563398) (lf 3277077) (lf 3277077))) (node (node (lf 95667109314694) (lf 117659824472116) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 1022438072430329888) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451407) (lf 8559982887014198624278) (lf 69825364451407) (lf 69825364451407)) (lf 3375457)) (node (node (lf 5972959257) (lf 12483067962) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 1022431477776384068) (lf 12819243169) (lf 12819243169)) (node (lf 1941731) (lf 8560145018799807512602) (lf 1941731) (lf 1941731)) (lf 1035926879402246196)) (node (node (lf 1319057) (lf 8456503374) (lf 1319057) (lf 1319057)) (node (lf 44535523106831) (lf 5534689832924518449166) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 8191246172719034187814) (lf 8389566549) (lf 8389566549)) (lf 981902375571374166))) (node (node (node (lf 139271) (lf 95663954509870) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 1130525562193559572) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 8559982885914686996500) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 10805715085) (lf 981883683135504436) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1022418281623388198) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 7969741119849947774998) (lf 53332689952801) (lf 53332689952801)) (lf 3441009)) (node (node (lf 12550627467) (lf 102262903799866) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 1130525566220091472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194605) (lf 999887084515196960) (lf 7584194605) (lf 7584194605)) (lf 8926494774)) (node (node (lf 810742502000967812) (lf 117656066588758) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027391120) (lf 7674521152677973508110) (lf 14027391120) (lf 14027391120)) (node (lf 16577781975) (lf 936849882932019256) (lf 16577781975) (lf 16577781975)) (lf 7516979205))) (node (node (node (lf 1253521) (lf 95664223141934) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1022438071759241238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825607806998102042) (lf 8560036929110215540756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440955)) (node (node (lf 12013723795) (lf 102262098051126) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1022438073504071728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 1044917583901851670) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359103)) (node (node (lf 87971266199692) (lf 14362083414) (lf 87971266199692) (lf 87971266199692)) (node (lf 127008023044291) (lf 5903624713299868942348) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 8117540257918819696672) (lf 16040911023) (lf 16040911023)) (lf 1089632)) (node (node (lf 2751782949) (lf 1022395190134030348) (lf 2751782949) (lf 2751782949)) (node (lf 1744981) (lf 7010483402019495477262) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 8560289150480558047288) (lf 2056411) (lf 2056411)) (lf 810742497369554988)))) (node (node (node (node (lf 1138823) (lf 11543740460) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1022401787338113038) (lf 3154485291) (lf 3154485291)) (node (lf 9003002017000365523092) (lf 7231979438893234110478) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 9887652990688889487364) (lf 98962489393204) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 1130525562596212762) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 8560226080294565445652) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 963853893275631750) (lf 119855223881782) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 138003473989692) (lf 4228341807) (lf 4228341807)) (node (lf 15638257833) (lf 8560036932408750424090) (lf 15638257833) (lf 15638257833)) (lf 95666572345390)) (node (node (lf 6375563279) (lf 15436071014) (lf 6375563279) (lf 6375563279)) (node (lf 14027399365) (lf 7674674273965792755724) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 8191147093527231856678) (lf 2056439) (lf 2056439)) (lf 119855827861582))) (node (node (node (lf 1220741) (lf 94566322274348) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 1022407285298987028) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441649815) (lf 8560289127390813863950) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 8560262142076933308496) (lf 3326231) (lf 3326231))) (node (node (lf 3288473615) (lf 126455917625396) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319124) (lf 1022408385884373028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376054863) (lf 720658407778156566) (lf 6376054863) (lf 6376054863)) (lf 3375461)) (node (node (lf 12416393367) (lf 12483280954) (lf 12416393367) (lf 12416393367)) (node (lf 1515697) (lf 1130525565414785092) (lf 1515697) (lf 1515697)) (node (lf 1958115) (lf 8560036935707285307424) (lf 1958115) (lf 1958115)) (lf 98965107228724)) (node (node (lf 12013838499) (lf 8456732750) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644900102929465358) (lf 7010429358823966933006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852433461) (lf 8191345251910836518950) (lf 7852433461) (lf 7852433461)) (lf 117656670568534))) (node (node (node (lf 598033) (lf 837765194645454894) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 1022407285433204758) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564384981) (lf 7674566191972782178324) (lf 14564384981) (lf 14564384981)) (lf 3244337)) (node (node (lf 14027202705) (lf 98963563479092) (lf 14027202705) (lf 14027202705)) (node (lf 1405154423445192728) (lf 1022425978204897318) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287299617) (lf 6789194535126662774806) (lf 53332287299617) (lf 53332287299617)) (lf 3391859)) (node (node (lf 120409073868939) (lf 786510) (lf 120409073868939) (lf 120409073868939)) (node (lf 109964384813188) (lf 1130525566756962392) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941676) (lf 8117423164328507850784) (lf 1941676) (lf 1941676)) (lf 12483338298)) (node (node (lf 88858040197222780681601030) (lf 119855224160346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 8559964868217642598414) (lf 6107619411) (lf 6107619411)) (node (lf 2007273) (lf 8117423177522647384120) (lf 2007273) (lf 2007273)) (lf 126452763508836))) (node (node (node (lf 1646745) (lf 954858784957300782) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 1044959918186889238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733373595) (lf 8560081965106489327636) (lf 121510733373595) (lf 121510733373595)) (lf 3244349)) (node (node (lf 7748434236364146507923) (lf 14227767350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1022421581366280248) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 8117423158830949711894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473791)) (node (node (lf 120956615032972) (lf 14362329174) (lf 120956615032972) (lf 120956615032972)) (node (lf 1035945575395639430) (lf 8191020978444014092300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577312605488510992432) (lf 8560289137286418513952) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1089648)) (node (node (lf 3288670245) (lf 1022405085738827788) (lf 3288670245) (lf 3288670245)) (node (lf 51133264076869) (lf 8191075022739054264334) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020088513050675347548) (lf 999906875724562492) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 94564442882092))))) (node (node (node (node (node (lf 155655) (lf 8043618180232095678508) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 124803965485068) (lf 7046897705) (lf 7046897705)) (node (lf 121510330785989) (lf 7674638246268285353998) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902529086) (lf 1044957166320730172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812045835) (lf 95665028595758) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 1022418280818081818) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029609626) (lf 8191183112428646236180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260741)) (node (node (lf 83418980840614172431630340) (lf 1015862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1022435875017654328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394278) (lf 8191246163922941165590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 11543814188)) (node (node (lf 6375612443) (lf 14630764634) (lf 6375612443) (lf 6375612443)) (node (lf 7047028807) (lf 6493974566855176880140) (lf 7047028807) (lf 7047028807)) (node (lf 958515) (lf 8560081973902582349860) (lf 958515) (lf 958515)) (lf 1015815))) (node (node (node (lf 1335435) (lf 94566322126892) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1022418280012775438) (lf 12550774955) (lf 12550774955)) (node (lf 48934106488855) (lf 8191210130727875624974) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 8560262135479863541828) (lf 3244301) (lf 3244301))) (node (node (lf 11611021453) (lf 7822257255745224917044) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834789) (lf 1022418281220735008) (lf 33538661834789) (lf 33538661834789)) (node (lf 69825498701911) (lf 6493947550754970746902) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 2214797335) (lf 8456634422) (lf 2214797335) (lf 2214797335)) (node (lf 8523341879) (lf 1022431477373730878) (lf 8523341879) (lf 8523341879)) (node (lf 909411) (lf 8560117997202043240474) (lf 909411) (lf 909411)) (lf 12080701492)) (node (node (lf 6375858191) (lf 117654187327566) (lf 6375858191) (lf 6375858191)) (node (lf 15638143177) (lf 8191210129628363997196) (lf 15638143177) (lf 15638143177)) (node (lf 2056403) (lf 8560118003799113007142) (lf 2056403) (lf 2056403)) (lf 9060712526))) (node (node (node (lf 188423) (lf 94566456721452) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1130507970007253012) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191327264458147414166) (lf 7010438369321756573716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178789)) (node (node (lf 3288604689) (lf 98964368638004) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1022425978070679588) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827034) (lf 8191075027137100775446) (lf 1827034) (lf 1827034)) (lf 3424615)) (node (node (lf 14563942553) (lf 963872581281824826) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 1130525565549002822) (lf 13356277955) (lf 13356277955)) (node (lf 1859755) (lf 7969822190140798730272) (lf 1859755) (lf 1859755)) (lf 9060335670)) (node (node (lf 55528894341157) (lf 116556554960980) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502259728) (lf 5903633721598635327502) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 7969849220534656024624) (lf 8523800663) (lf 8523800663)) (lf 1035947770123173978))) (node (node (node (lf 1187975) (lf 117659421818926) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 137998776107030) (lf 105015240155279) (lf 105015240155279)) (node (lf 977398781112287384) (lf 738671706776043540) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178809)) (node (node (lf 3422724115) (lf 1035926878664048692) (lf 3422724115) (lf 3422724115)) (node (lf 12416622761) (lf 1044959919260631078) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 7674674279463350894614) (lf 827491) (lf 827491)) (lf 3219847)) (node (node (lf 10403094669) (lf 14227865684) (lf 10403094669) (lf 10403094669)) (node (lf 56630687899719) (lf 1044959923018727518) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 8117459193125526880288) (lf 7584210991) (lf 7584210991)) (lf 1105998)) (node (node (lf 127005338427555) (lf 126452159529060) (lf 127005338427555) (lf 127005338427555)) (node (lf 14295916739) (lf 7969687072256372719630) (lf 14295916739) (lf 14295916739)) (node (lf 1777849) (lf 7969930289725995352120) (lf 1777849) (lf 1777849)) (lf 6862972516317008347180)))) (node (node (node (node (lf 286731) (lf 11543363628) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 1022431474018287628) (lf 15637749927) (lf 15637749927)) (node (lf 119311307415701) (lf 8560081961807954444302) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 7969930293024530235454) (lf 3162371) (lf 3162371))) (node (node (lf 10403029131) (lf 1035923579323858990) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1022425977399590938) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 1044916484390223892) (lf 53332555817045) (lf 53332555817045)) (lf 3342663)) (node (node (lf 14295408787) (lf 8322138166) (lf 14295408787) (lf 14295408787)) (node (lf 68723570810925) (lf 124807320944700) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 8191327228716233981974) (lf 62129454243941) (lf 62129454243941)) (lf 94566926483500)) (node (node (lf 4228128783) (lf 1015904) (lf 4228128783) (lf 4228128783)) (node (lf 5973352521) (lf 8191093036038052151308) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 936838887815741476) (lf 679987) (lf 679987)) (lf 1032199))) (node (node (node (lf 1597603) (lf 963864884700430380) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1022431474152505358) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038389123694614) (lf 8191237152325639897102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178773) (lf 8560226107782356140102) (lf 3178773) (lf 3178773))) (node (node (lf 783705509597364358) (lf 837768495193604148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286613) (lf 1022425977802244128) (lf 33538930286613) (lf 33538930286613)) (node (lf 8523620447) (lf 7969687076654419230742) (lf 8523620447) (lf 8523620447)) (lf 3490139)) (node (node (lf 3825410069) (lf 117660227125306) (lf 3825410069) (lf 3825410069)) (node (lf 12819308721) (lf 1130525565012131902) (lf 12819308721) (lf 12819308721)) (node (lf 614443) (lf 7969849208440028119066) (lf 614443) (lf 614443)) (lf 98962489376773)) (node (node (lf 6509830161) (lf 119855223881806) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 8191246158425383026700) (lf 14698504331) (lf 14698504331)) (node (lf 1728691) (lf 8117423167627042734118) (lf 1728691) (lf 1728691)) (lf 116557159039060))) (node (node (node (lf 1237127) (lf 837765192095285294) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1130517865612050452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 8559964871516177481748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 10805715087) (lf 963869282746941492) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 1022439172210409508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690051105) (lf 6789149499130388987926) (lf 53332690051105) (lf 53332690051105)) (lf 3285391)) (node (node (lf 6107389979) (lf 102262903668794) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 1022438075651555408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 855771894291857440) (lf 1941613) (lf 1941613)) (lf 6442893317)) (node (node (lf 6641602578041397330052) (lf 117656066457686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027391120) (lf 675618013457858574) (lf 14027391120) (lf 14027391120)) (node (lf 7986667575) (lf 8191345257408394657840) (lf 7986667575) (lf 7986667575)) (lf 6711672839))) (node (node (node (lf 1187973) (lf 11677958190) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1022431474689376278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825608357357961290) (lf 6789149498030877360148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309881)) (node (node (lf 12013707411) (lf 98964503232564) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1022425978875985968) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 8560117995003019984918) (lf 1859747) (lf 1859747)) (lf 3441021)) (node (node (lf 14832378005) (lf 14228095060) (lf 14832378005) (lf 14832378005)) (node (lf 98531217821732469624815622) (lf 6493893502061884063756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 8117504229121800667168) (lf 8523735119) (lf 8523735119)) (lf 14362402902)) (node (node (lf 1035923583082487942) (lf 126452293927014) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14430134419) (lf 6493974567954688507918) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 8560262128882793775160) (lf 1040507) (lf 1040507)) (lf 7822230229749414133804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543511084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1130525561656688652) (lf 12416589993) (lf 12416589993)) (node (lf 8117540287063797563540) (lf 8560117990604973473806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3383707) (lf 8191327250706466537534) (lf 3383707) (lf 3383707))) (node (node (lf 11476787339) (lf 95665968349230) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 1130522264061280282) (lf 12550840499) (lf 12550840499)) (node (lf 14832853205) (lf 8191237155624174780436) (lf 14832853205) (lf 14832853205)) (lf 3244369)) (node (node (lf 5838921751) (lf 117655261069366) (lf 5838921751) (lf 5838921751)) (node (lf 34638576148527) (lf 124808529051708) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227497) (lf 7010483408616565243930) (lf 62129454227497) (lf 62129454227497)) (lf 11678031918)) (node (node (lf 4228079639) (lf 1032292) (lf 4228079639) (lf 4228079639)) (node (lf 14027399367) (lf 7674638245168773726220) (lf 14027399367) (lf 14027399367)) (node (lf 2007267) (lf 8191210142822503530532) (lf 2007267) (lf 2007267)) (lf 117656670355534))) (node (node (node (lf 303109) (lf 981879285088993324) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 1044959917650018318) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804653084887) (lf 8191291195521168441358) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293461) (lf 8560289158177139441734) (lf 3293461) (lf 3293461))) (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 1022439171941974048) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087631) (lf 6125039690877872898070) (lf 6376087631) (lf 6376087631)) (lf 3408225)) (node (node (lf 5973155865) (lf 126456320278586) (lf 5973155865) (lf 5973155865)) (node (lf 1564849) (lf 1022435875822960708) (lf 1564849) (lf 1564849)) (node (lf 2056429) (lf 8191291202118238208026) (lf 2056429) (lf 2056429)) (lf 98964972994612)) (node (node (lf 1335331) (lf 126450683117646) (lf 1335331) (lf 1335331)) (node (lf 52232238784527) (lf 5903624714399380570126) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566517) (lf 8560181054193896308774) (lf 8389566517) (lf 8389566517)) (lf 117654187327493))) (node (node (node (lf 335879) (lf 95665028251694) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 1044959918052671508) (lf 26941189349391) (lf 26941189349391)) (node (lf 12691760790363645214744) (lf 6125039689778361270292) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3359023)) (node (node (lf 11879456909) (lf 981883683269722164) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 124805710315558) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555800657) (lf 8117315072439892623382) (lf 53332555800657) (lf 53332555800657)) (lf 3457393)) (node (node (lf 14698111115) (lf 102263038017594) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 1044959922079203408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501029) (lf 7231979448788838760480) (lf 8389501029) (lf 8389501029)) (lf 9060712502)) (node (node (lf 1368103) (lf 119853479100506) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 7969669057857863204878) (lf 1728595) (lf 1728595)) (node (lf 2023657) (lf 999900278654730296) (lf 2023657) (lf 2023657)) (lf 7516979207))) (node (node (node (lf 1384593) (lf 1035923578652573742) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 1130524462816133142) (lf 1450033) (lf 1450033)) (node (lf 122610379350227) (lf 6789194534027151147028) (lf 122610379350227) (lf 122610379350227)) (lf 3506491)) (node (node (lf 14161207443) (lf 102262903357494) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1130525564072607792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 7231979443291280621590) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3383707)) (node (node (lf 990879889287708812) (lf 14362116182) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 963880284776317062) (lf 6493920523659648335884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040902830) (lf 8191327234213792120864) (lf 16040902830) (lf 16040902830)) (lf 786439)) (node (node (lf 3288670247) (lf 1022398488668962828) (lf 3288670247) (lf 3288670247)) (node (lf 51132995625029) (lf 7674566188674247294990) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056379) (lf 882809985133166652) (lf 2056379) (lf 2056379)) (lf 810742499382820908)))) (node (node (node (node (lf 1204359) (lf 11543756844) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 1022405085873045518) (lf 3959791659) (lf 3959791659)) (node (lf 9003002018649834291348) (lf 7305766415188206534670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 8191246189211708604484) (lf 3260681) (lf 3260681))) (node (node (lf 1206973497100812292) (lf 98964368441396) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824083) (lf 1044959918455324698) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 8191345242015231868948) (lf 53332690034767) (lf 53332690034767)) (lf 3211609)) (node (node (lf 117657945956486) (lf 8322285622) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216705583) (lf 124809468690492) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108541313192) (lf 7010555466210603302938) (lf 128108541313192) (lf 128108541313192)) (lf 98965106638900)) (node (node (lf 6375858203) (lf 1015920) (lf 6375858203) (lf 6375858203)) (node (lf 14564270277) (lf 8560117989505461846028) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651)) (lf 8926265422))) (node (node (node (lf 1351813) (lf 94566456492076) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 1022408384810631188) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415255) (lf 5903633724897170210836) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490079) (lf 8191345275000580702288) (lf 3490079) (lf 3490079))) (node (node (lf 5435957263) (lf 12080513076) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1022413883442593828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523604055) (lf 7010483406417541988374) (lf 8523604055) (lf 8523604055)) (lf 3391845)) (node (node (lf 14563877015) (lf 981886979388588090) (lf 14563877015) (lf 14563877015)) (node (lf 1515681) (lf 1044959921273897028) (lf 1515681) (lf 1515681)) (node (lf 2056431) (lf 7010555469509138186272) (lf 2056431) (lf 2056431)) (lf 102263641554998)) (node (node (lf 12013854883) (lf 8043744303011894837332) (lf 12013854883) (lf 12013854883)) (node (lf 100949364644900102929432590) (lf 7674512145478718750734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007253) (lf 8191183127821809025072) (lf 2007253) (lf 2007253)) (lf 117656804884566))) (node (node (node (lf 335897) (lf 837765195719196718) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 1022408384944848918) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384969) (lf 7969714097152671875092) (lf 14564384969) (lf 14564384969)) (lf 3260721)) (node (node (lf 7674638256168252850316) (lf 98964368785460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1405154423310975000) (lf 1022431475763118118) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12986944728738600517712) (lf 7010555464011580047382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424627)) (node (node (lf 981886983751221386) (lf 1015886) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 954873085387358340) (lf 1044959922616074328) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1957999) (lf 8191210140623480274976) (lf 1957999) (lf 1957999)) (lf 12483354682)) (node (node (lf 88859811084653856798556166) (lf 126452293746784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151171) (lf 5903651735997144842254) (lf 5839151171) (lf 5839151171)) (node (lf 2007257) (lf 8191210153817619808312) (lf 2007257) (lf 2007257)) (lf 8926494820))) (node (node (node (lf 1646761) (lf 954858786031042606) (lf 1646761) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 1022405086678351898) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245066907) (lf 828743699323617300) (lf 122610245066907) (lf 122610245066907)) (lf 3309885)) (node (node (lf 1220629) (lf 14362001462) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 1130507972423172152) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563297027211302) (lf 8191210135125922136086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506559)) (node (node (lf 120957017686156) (lf 14630518874) (lf 120957017686156) (lf 120957017686156)) (node (lf 1646665) (lf 8559955859918876213260) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510795824) (lf 7010510435711887654948) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 917511)) (node (node (lf 3825541157) (lf 1022407284762116108) (lf 3825541157) (lf 3825541157)) (node (lf 48933972254741) (lf 8560009904213916385294) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088513050675347516) (lf 972891874627551292) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 94566321930284))))) (node (node (node (node (node (lf 286727) (lf 837764095133827116) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 1022421578413490188) (lf 11342766245) (lf 11342766245)) (node (lf 121510330785941) (lf 7969786151448175050766) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544902398014) (lf 7674737351848366751806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812062219) (lf 95665833902126) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 124804905009178) (lf 11879686313) (lf 11879686313)) (node (lf 9224362949183415074970) (lf 8560117993903508357140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342661)) (node (node (lf 10182981059645083369476) (lf 1032246) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064504365) (lf 1022438074040942648) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076843046387410583718) (lf 7969930271034297679894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 954857687928700972)) (node (node (lf 2214780943) (lf 819296) (lf 2214780943) (lf 2214780943)) (node (lf 5436416069) (lf 7010483400919983849484) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 7674674287159932289060) (lf 974931) (lf 974931)) (lf 1106044))) (node (node (node (lf 1597579) (lf 8043735273822407524396) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 124804099702798) (lf 11745452195) (lf 11745452195)) (node (lf 103367511432038939215151174) (lf 8560145012202737745934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 8191345268403510935620) (lf 3260685) (lf 3260685))) (node (node (lf 774698310208405636) (lf 8043618184630142189620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 124805307662368) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510338135) (lf 6789095455934860443670) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 3825410071) (lf 8456732726) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 1022435875420307518) (lf 8523341871) (lf 8523341871)) (node (lf 909387) (lf 999883785980313626) (lf 909387) (lf 909387)) (lf 954862085975212084)) (node (node (lf 10551960982613844508694) (lf 117656200593486) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1663051) (lf 7674728317161321299980) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 855775192826740774) (lf 2056371) (lf 2056371)) (lf 116557158809684))) (node (node (node (lf 319495) (lf 6862999539014284247086) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1022424877485293588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 7674521155976508391444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195173)) (node (node (lf 5436088337) (lf 954862083492184116) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1022431475628900388) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827030) (lf 8560009908611962896406) (lf 1827030) (lf 1827030)) (lf 3539303)) (node (node (lf 14564139161) (lf 981886979791339578) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 1044959921408114758) (lf 13624713411) (lf 13624713411)) (node (lf 2056363) (lf 8117396142730743578656) (lf 2056363) (lf 2056363)) (lf 116557158711350)) (node (node (lf 88253503491431971867082756) (lf 116556689178708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12396716473473078722576) (lf 6124994650483552600078) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523800631) (lf 8117423173124600873008) (lf 8523800631) (lf 8523800631)) (lf 119855693922394))) (node (node (node (lf 1253511) (lf 119858445107246) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 1022421579084578838) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794139) (lf 7010501419716539875348) (lf 1794139) (lf 1794139)) (lf 3211577)) (node (node (lf 5570207763) (lf 1035926878798266420) (lf 5570207763) (lf 5570207763)) (node (lf 12416622745) (lf 1022418282294476848) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 7969822184643240591382) (lf 843875) (lf 843875)) (lf 3375485)) (node (node (lf 14832328853) (lf 14227898452) (lf 14832328853) (lf 14832328853)) (node (lf 56630687948871) (lf 1130531064717836382) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 8191246169420499304480) (lf 8523735143) (lf 8523735143)) (lf 14228168788)) (node (node (lf 783718705347707014) (lf 126452293746788) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14295916691) (lf 8117261024846317568014) (lf 14295916691) (lf 14295916691)) (node (lf 15638143161) (lf 8191291218610912624696) (lf 15638143161) (lf 15638143161)) (lf 810742494550982700)))) (node (node (node (node (lf 548875) (lf 116559775957036) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 1022435872064864268) (lf 11879653541) (lf 11879653541)) (node (lf 134704738771093) (lf 7010591488410552565774) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293443) (lf 8117504245614475083838) (lf 3293443) (lf 3293443))) (node (node (lf 11476770955) (lf 1035923580263383086) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1022431474957811738) (lf 3691421747) (lf 3691421747)) (node (lf 68725987057755) (lf 7674701299961603538964) (lf 68725987057755) (lf 68725987057755)) (lf 3359055)) (node (node (lf 117110136283283) (lf 116556688949302) (lf 117110136283283) (lf 117110136283283)) (node (lf 1423171021246464044) (lf 138001460478012) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731273498697) (lf 8191345243114743496726) (lf 57731273498697) (lf 57731273498697)) (lf 94566926499884)) (node (node (lf 6375612431) (lf 1032288) (lf 6375612431) (lf 6375612431)) (node (lf 7047094345) (lf 8560036924712169029644) (lf 7047094345) (lf 7047094345)) (node (lf 111830139851395718072385586) (lf 999889283538452516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1106046))) (node (node (node (lf 7158066364012550996100) (lf 963864886713696300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1022435872199081998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610110882003) (lf 8117459183229922230286) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195157) (lf 8191327255104513048646) (lf 3195157) (lf 3195157))) (node (node (lf 79174434898054) (lf 12080234548) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 1022431475360464928) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909938767) (lf 8117261029244364079126) (lf 52232909938767) (lf 52232909938767)) (lf 3539291)) (node (node (lf 5972893717) (lf 119859250413626) (lf 5972893717) (lf 5972893717)) (node (lf 12819308705) (lf 1044959920871243838) (lf 12819308705) (lf 12819308705)) (node (lf 109412288176133264657432618) (lf 8117423161029972967450) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 98962489376775)) (node (node (lf 1297089471455625232) (lf 126450683084878) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 119860392116362) (lf 8191291194421656813580) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224480056518695862450) (lf 8191210143922015158310) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116557293256788))) (node (node (node (lf 1368199) (lf 11677384750) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1022435872601735188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 7674539170375017906196) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 11879456911) (lf 981883681256456244) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1044959919126413348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018385) (lf 747680005542428694) (lf 53332690018385) (lf 53332690018385)) (lf 3375473)) (node (node (lf 12550627475) (lf 102263037886522) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1130524466708447312) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 936836688792485920) (lf 7584194661) (lf 7584194661)) (lf 9060483126)) (node (node (lf 774711505958748292) (lf 117656200675414) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1712272) (lf 7010438366023221690382) (lf 1712272) (lf 1712272)) (node (lf 2023655) (lf 8560289146082511536176) (lf 2023655) (lf 2023655)) (lf 126450683084805))) (node (node (node (lf 1253509) (lf 11677974574) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 1130517865746268182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 104576584825608357357961242) (lf 7010510426915794632724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359035)) (node (node (lf 14161191059) (lf 12482723894) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 1022431476434206768) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 855766396733718550) (lf 57731139018789) (lf 57731139018789)) (lf 3473789)) (node (node (lf 14832377997) (lf 14228111444) (lf 14832377997) (lf 14832377997)) (node (lf 118210990497987) (lf 7010402336126691033100) (lf 118210990497987) (lf 118210990497987)) (node (lf 8523735087) (lf 8191291205416773091360) (lf 8523735087) (lf 8523735087)) (lf 14630821978)) (node (node (lf 1035923583015338118) (lf 8456732784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 6789122473134578204686) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8191345261806441168952) (lf 1007707) (lf 1007707)) (lf 7896017206044386557996)))) (node (node (node (node (lf 1138821) (lf 11543543852) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 1044959917515800588) (lf 15637815465) (lf 15637815465)) (node (lf 9003002018649834406036) (lf 855761998687207438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 8191345265104976052286) (lf 3178761) (lf 3178761))) (node (node (lf 13624270987) (lf 837768490630168628) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 1022438072027676698) (lf 12148170915) (lf 12148170915)) (node (lf 14832845012) (lf 8191246162823429537812) (lf 14832845012) (lf 14832845012)) (lf 3342673)) (node (node (lf 84023517546404981246148614) (lf 117656200593462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 124809065988156) (lf 4228341815) (lf 4228341815)) (node (lf 13282160193960214593576) (lf 8117288053041151606810) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 95666572099630)) (node (node (lf 6375563287) (lf 15435956326) (lf 6375563287) (lf 6375563287)) (node (lf 14564270279) (lf 8191147079233580695564) (lf 14564270279) (lf 14564270279)) (node (lf 2007251) (lf 6789194543922755797030) (lf 2007251) (lf 2007251)) (lf 117656804573262))) (node (node (node (lf 565253) (lf 981879285223211052) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 1022399588717477908) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110881943) (lf 8191327224318187470862) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326229) (lf 8117540284307098763344) (lf 3326229) (lf 3326229))) (node (node (lf 1140973581) (lf 12080382004) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 1130525562998865952) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8523604059) (lf 6493974572352735019030) (lf 8523604059) (lf 8523604059)) (lf 3490145)) (node (node (lf 10268893333) (lf 12483166266) (lf 10268893333) (lf 10268893333)) (node (lf 1564833) (lf 1022438074846249028) (lf 1564833) (lf 1564833)) (node (lf 1941707) (lf 8191345245313766752282) (lf 1941707) (lf 1941707)) (lf 98964502642693)) (node (node (lf 2617548835) (lf 8322318414) (lf 2617548835) (lf 2617548835)) (node (lf 52232104501263) (lf 6493920524759159963662) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564565) (lf 8191291208715307974694) (lf 7852564565) (lf 7852564565)) (lf 117656670437462))) (node (node (node (lf 204817) (lf 95665967775790) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 1022401787874983958) (lf 34637904994343) (lf 34637904994343)) (node (lf 12691792317210438467608) (lf 720657308266528788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457327)) (node (node (lf 14026940557) (lf 98962758172724) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813337) (lf 1022421580158320678) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555800609) (lf 8191102048734865047574) (lf 53332555800609) (lf 53332555800609)) (lf 3482023)) (node (node (lf 14698373275) (lf 102263038115898) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910847266820) (lf 1022438076188426328) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693613) (lf 7674701306558673305632) (lf 7315693613) (lf 7315693613)) (lf 8926511158)) (node (node (lf 56628540137507) (lf 119855089713242) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839167571) (lf 8117243010447808053262) (lf 5839167571) (lf 5839167571)) (node (lf 2023641) (lf 1044936275599523896) (lf 2023641) (lf 2023641)) (lf 8322285573))) (node (node (node (lf 1646737) (lf 95665028448302) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 1022439171270885398) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610379350171) (lf 7674638249566820237332) (lf 122610379350171) (lf 122610379350171)) (lf 3522875)) (node (node (lf 12013756563) (lf 102263037575222) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 1044959919931719728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 7674701301061115166742) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 120957017735316) (lf 14362214486) (lf 120957017735316) (lf 120957017735316)) (node (lf 1035937878814244998) (lf 7231790286609372577804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 8560262115688654241824) (lf 62129454063665) (lf 62129454063665)) (lf 1106016)) (node (node (lf 3825541159) (lf 1022399588180606988) (lf 3825541159) (lf 3825541159)) (node (lf 51132995624981) (lf 7969714093854136991758) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329235005) (lf 999903577189630012) (lf 68727329235005) (lf 68727329235005)) (lf 837764092583657516)))) (node (node (node (node (lf 1335431) (lf 981879282807193644) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1022407284896333838) (lf 3959808043) (lf 3959808043)) (node (lf 1761367) (lf 7674701296663068655630) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7969930296323065118788) (lf 3293449) (lf 3293449))) (node (node (lf 1206988890263601156) (lf 98964502659124) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 837768498751226002) (lf 1022407286104293408) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701915) (lf 8560280123490093989908) (lf 69825498701915) (lf 69825498701915)) (lf 3227993)) (node (node (lf 117657878806662) (lf 8456503350) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341883) (lf 138003608223804) (lf 8523341883) (lf 8523341883)) (node (lf 909421) (lf 7010591495007622332442) (lf 909421) (lf 909421)) (lf 12080021509)) (node (node (lf 4228046863) (lf 1032304) (lf 4228046863) (lf 4228046863)) (node (lf 15638012101) (lf 855760899175579660) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 828753594928267302) (lf 2023635) (lf 2023635)) (lf 9060483150))) (node (node (node (lf 1613957) (lf 1035922479812231212) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1022413882368851988) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 6124994653782087483412) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522847) (lf 8560289163674697580624) (lf 3522847) (lf 3522847))) (node (node (lf 2214731789) (lf 12080611380) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1022418281489170468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604047) (lf 7674566193072293806102) (lf 8523604047) (lf 8523604047)) (lf 3424613)) (node (node (lf 12416393365) (lf 102261292908602) (lf 12416393365) (lf 12416393365)) (node (lf 1450145) (lf 1022431477910601798) (lf 1450145) (lf 1450145)) (node (lf 1958091) (lf 7674638256163890004000) (lf 1958091) (lf 1958091)) (lf 1089590)) (node (node (lf 12013887651) (lf 963886876006727764) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 8191020979543525720078) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 8560118009296671146032) (lf 2007221) (lf 2007221)) (lf 117656804900950))) (node (node (node (lf 598041) (lf 837765196524503086) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 1022413882503069718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564384921) (lf 8117288049742616723476) (lf 14564384921) (lf 14564384921)) (lf 3309873)) (node (node (lf 1204243) (lf 98964503003188) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 1022435873809694758) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517664) (lf 8191147084731138834454) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3252619)) (node (node (lf 10805797013) (lf 1032270) (lf 10805797013) (lf 10805797013)) (node (lf 116561454579844) (lf 1022439175968505948) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211047) (lf 8560145022098342395936) (lf 7584211047) (lf 7584211047)) (lf 954865384510095418)) (node (node (lf 88859811120682653817520134) (lf 8322416736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839151123) (lf 6493947546356924235790) (lf 5839151123) (lf 5839151123)) (node (lf 2007225) (lf 8560145035292481929272) (lf 2007225) (lf 2007225)) (lf 126452763705446))) (node (node (node (lf 7379454317793767374980) (lf 954858786836348974) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1022407285701640218) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245001371) (lf 7010591491709087449108) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 46732801155093) (lf 786486) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 1022424879901212728) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 8560145016600784257046) (lf 128108608413863) (lf 128108608413863)) (lf 3539327)) (node (node (lf 2214813719) (lf 14630551642) (lf 2214813719) (lf 2214813719)) (node (lf 4899528773) (lf 6124994649384040972300) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 6789194542823244169252) (lf 974965) (lf 974965)) (lf 1106032)) (node (node (lf 7046766629) (lf 1022408384273760268) (lf 7046766629) (lf 7046766629)) (node (lf 51132995510293) (lf 8117315068041846112270) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020088513050138345532) (lf 999913472794427452) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 94566456148012))))))
set_option maxRecDepth 524288 in
private def p21875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46602681188a0f13a4283450589d21412281c4e90a05073601e81cc83a300f40e841d3807a074a1adc03f06b50d7e01f835e86bb00fc1ae4361807e0d8217fc5f505fd397e2f58e5e9e3b17ac78e401f807a007a770c5f31dc13b0e0278ec29ad300fc6b44e4f807e393a306c60d00293c9606280c91a85025e0568095012e152a791c063020218bc30c43ed86f213ac1a585ae87d70fac1f6802e9e4315147904e87825e00dc7434f218a86026475b4f1f82fa05dc04680a68caf025c057425f8ade12fc0558e790cae097a78ec5ef0bda276a78dc05108893c5e276854503a2092a4d5c9ab1e2d3c6622d8444935712a424f89aa9e2f26c425989d69dd316f41f185ae803f01a400f81d0992f32645df83b3192d382e6128e110766382a30ac5eb0c2913ee273856b0b9613ea374cee90dd113ee0ec84fa8c0b17ac3024e9f8b6215542fec5eb0bf9397601d803d14862b041578af89bf3087c72e46058bfa3a7c3024df59bea37e2349c6d70d2537d62778df48cdf12c430146158c2a19ba743c3fd1d0d10c621885ae9e2b0a7c2d74f13807600f417182b68ce719cc2c746558dea1952788c1c515813c3e0f98ae49e033c040314f0d80c63c040504f0b87c6125420d46c18dae1b0230dc6df0c36018a749c0631d26071a784c6bf0dc21bb231cc6e30c711b6e37586db0b1d39ae2478e6a8f2f0ecc21287968c3b18740314e879e0a040c34e862f8dca18ba311c6231d0e0a02403c309100d3c1e3fa830910153c161c484589e07018c04d8f019dea186277fc643035d3bf6247849112c93be677c8efb9df6126c24e849f134d3bee77d89b3095e273a77dc4b10966269277cc5f31df227644e4c9a90972272277cc5f31346272e4e584a31359268e25284a913453bde4c1898d091a25b26bbcd770c45198637086608b7316e436ec6e10dba163a34fc6df0d3d3bd637286229de70b2474b4ef181b201fa749c6470c31187630e81030d9a18ca728c45900c63a4c35046498dbe19220a3c14700fd107672885b30a4217ea20ac4150b2e1072777c5f106321ada76fc5cd1dbd1a6e370869a9ddb036c03f46778d0219da753c5f106323a9a379c5f105260c5c17846058de619bc2f686050b120bc2775ce730dcd11c62f8814d094211c2774c6eb0d693b9e0ab83009dcb055c72a468f8dea1a3a754c4e71d513b8e2e185670c053b862a185a9090d3b7e08a82d09dbb033c0574e49873e01fa181c5f51c8e0c0c724829b053a3aea76dce9300c5391e2fa8549045608b47234ed98c8619a636f86688cdb1ac433646cb8ac2180a297c6cb0a5d3ae62fa85ad05360a7475c84889daf17d424185ad0609184630886e88c2b185437385fc860317d4114832906013b16762869a9dab16642d684168d4b1bd43524e5b8bea056c1d68e5b1da918262f686089dab17d4116815b06053b4e2b686089da3045467e46b78b8e181a353c5eb0de61bdc30a86110dce1a9c76846138c261ada74ac0631d2a0b72768c47108de14842c185fa9d9f03c408f4ecd8ac239e2765c5f506013b26228842888970f941f3802e888b112c2cf84449d8f15bc2f685c706461812762c6e10df113f627384fc9d8713a427681e88d5b184c3564ec18bea0c0a735c4b30bda3afc2fd86e70c2a1a943798e6a9d7f12cc1d4856d0bda15fc2c18603079e11b275ec6eb0d4d3aee1d68eb9875600ba1e7c3cf0d4d1b1636286f89d6f13ac276802e9d6b171425c86029d6715ec37486eb0da11b3e72686ce9d631584757c5ed0c093ab674f86f28d8b1b843624eab8a8214c41244ea986ce13f2753c29305e10956291852d0afa09541dd4ea58782097c29683ba9d4704f408c46038bda180a750c6a51d3f1bd437346578cae1b5c37d4e9d83ce15cc0f54e9b81d2044a74cc04f03ce15cc73f4e9785b6018c74ac66b1d271b3430e4e91868a0dda160c03d040e06e40e842b7856e16641604d778dca1902076c0ef01da16ba17ec29505f910d62d085ad088510be21784350b5d35c66b88d77071e35aa6b8c391071a35c2747c1b9039d35a6275835a9ac7082410382489ac335846b4837f1ac535861c2838b1ac13a362fa82250a953a2e027820b00fd3a2610082d888ff11fc2a54e878dca1962742c39507a13a0e0b582be9d030cc419d8d3c8c8f1b943234e7f840e013c0dc81ea84c30984027820903d939f62f5866f0cea185430986e70d5a11bc23885830a42180273dc2e905d601fa73cc5ed0b8e0c943054e77874601fa339c6dd0dc219ca73ac07308c939ce37a866e9ce317b414985c705f2398c3024e6f9cca13721e7c6110ded0f261e48077079d396e2d684889c8b39142444e558bea39522abc4e50b72155c72d4e6d822205da735c5ed0ada0ea4301858708d939a617182ba9ccf053417c4e659c9a1aca72fc5b50ab20c342fe46718bda399217ac5ed1cbe185437382f50ce2184437b8e658c0e18242bf851f0bf90bd6179858505e9398e37b8e618dd619c272fc5ed0cde1bcc17985890c0d397614882f09cb7071427a42f585ea148c2fe4e598bea0bf272bc5ed0d4a1a9c30a86110dce1bdc2fd851f0c05395611283009ca7053410f846f0b1a0be2728c5ef07b212442364e4f868a0e4c2de835c9c9b1bd43794e4b85c6044415d4e49890e16b41814e47890e39161f783f1005d) (ReplayFast.packedGroup 6 0x384081464d80423922314c1bb03a1017e02f805b00c2071c32686350c523fb6080800b01353fae21d811a9fd3193431446498c92189404d4fe781c6040a7f2c62f02053f8e1a2835a9fc3022c06580ae9fbf3abc7eece6305e13f6e10781d09d673acc2fd4fd98b82044415d82bf1faf08440e74fd5891e127c3534e49807e39227e9c08b014d37f61f484469aa338046fe84d31aa13f462e0844b083116262c482f09f9b02ec05c8d3e9f2f031c05e8bec83c307d40f04ec9871a2d5233ccb4115be13e45ae45178c3219e428b49d38ab216cc2fe49c587d6111a4dfc5a10b5a111a370c3930dc1232e0db81c6847f08fc0e7487d90fa262a448c5c71f4921f6262849508ea11dc1808903133e0c9435b86f90dee198430889c5112221f44658f9690fb3f347cb85cf0b0a16cc4cb887d1dbe26fa4e2c4c508ee240c4cf85c7064a125423a848b1f9e26744658f951f4922462e389c51122274c7dc81150df21a6c7644f9789163e5a7e7c5d11f9b17d414a85bf1d8215142d74fcb876610b27e4c13902393f1e0c98bf29f8b0c1414e811e9f87114426f4fc18c4e18ca7dfcedb0d4211527dec0f10235161e2c3852708d90b3e08a82ce9f6f1abc35686770dfa3eda35bc3250d6d3eee29682f89f730c9c3034fb7863e182430385290b120be27dac3271f691af618486bc9f6b15bc30446cd8636087c35786770d993ece110826e9f6309d40d583409f5f02fc0504fad829a0bda7d5c3d908dd3da60888f689dbf076476f4fa98cb63e9e33482dc9f4b17ec75686069c9716f414a8e4a9f47174c2d74fa18a5611b27cfc08b005d3e762ac85fa9f1b159c7c686f91cf1232e2da85b3119522362b7888c9f030ca47c04f9b8ada39e27ccc13702313e5e2fd8f958aaa26427c9c5c70d521ab436e86fd0a4a39e240cc55910313e4636284fa9f1f171c20e4f8d89ce172c36e4f8b852a0bfa7c4c31712a91a9e35386069f0f170408884189f0b08b47654f83829a0be429684709f0308a417e4f7f843a0c2c3794f7d823e3b3c07982fe8b1f163c3734f7b85263b7a7bcc1150b9a3b261eb8ec89cd316fc7344f778a9209327bac3a9015615c41dd4f73827a04727b8c321062e21727b7c5c10222105a7b6c39306b53dae1f084169ed3170415d4f67866a39627b2c22b1cb13d8e03983d29ec30a5415d4f5f9a1a061c61b4f5d827204627adc62f0c2d3d661128e589eaf0a542d74f558dee18442fd4f538aaa16c42fd4095812a02ca7a8c22505f93d3e1158f4d845a112a20ec3d908393b761948edc9caf395c23685210a4e17ec7568602883b16cc248841d1cae11b437b8f4c88533b142144f4d8a4e180a7a5c50b06c6140a7a4c3e308253d1e75685fc9e8b15cc2814f43837607327a0c15706053cf614883091e793cfe1a283749e7b17f477582f29e770f842094f39841a079a79bc1bd03cd3cd675e846c9e670d4433f80628d33184434c4f318db61bda797c2a509e53cb604980ac9e5703a408c4f2981e23c9e09d81189e1b08947604ee9812602ca13fc6190ca609fa76ec2291cb13a5e0d68e96883b3af4308841c9d03024c76e4e71812602ba1e6c0d90799399e1f184809ca703440584e45842e14726fcc3d90deb0ea423646eb85120a1c03f46e581e20462371c6190ca60a02213c69b084d1b861a283788dbf04c474b460d8c1a183a36cc0311e1909562b882548daf0c6c72940978096025a20ec5eb08391b562f98e4484bf0c8412f46cd8be2399a364c3191ce11afe2f98ee88d7b17c46fc46b78bda1ada35cc3a107951ac619e8e8089e313942784101806604020e3c035038d0d4e01b835286a300dc1a84355806e0d5204fc031013d026e018809a813b00c404e40a18062028208bc045022d0416019810483bb011c0ee41df808e077a0edc04703b50426019810886af00dc1ab41e1808e0782083c033020d040e019810286d701241b5436d80920db21b4c04906d1181e2f686068d131bac35e458f8dea163a342c6cd0d09192e366864a8c4f1b34313465d8d9a1972341c6df0d05194636f86508c631b7c31846818dbe1a22331c6810cc518fe340863e8c7b1ae431e452f8dae14ba351c6d70da91a1e37086be8cff19fc34346978cfe1a8a346c67f0d2d19f633f868c8cf31ac4364465f8d6219f2329c6b10cbd193e35886528c9b1ac432646218dca19e2306c6e30c19187e371864e8b1f1b642c740638c42018a30cc61f00c5185e30c80628c1f185c03140158c1e0052769c5ed1da50bc62f882f085f317c417c42f38be20bca17bc5f105ed17ee2f585fa8c0317ac30045ff8bd617fa305c5ed0c1511ce2f7847288db17bc236446f8bde11ba279c4e509e513d627284f48caf012c32b4ea3809a3a8a76ec04b1db93a661038e989d3b013c74e4e9b80763a6a748c0511d213b3e0268ece9d6b15b475a42fd8bea0bf2747c2071d1d079e02781e683d3013c0f441eb809e07aa0f7c04f03dd0de6028837886f701441bd437780a20dda1bac05106e907b602781ec839f00f40e744858be61212241c5f309050c162fa8304891317cc24444818be61202243c5f3090d070627681c0869b13ac1a640b3809602ca284c4e90a11046e026811a823f013408f411d809a0472058c04b016102b602580ac815f012c05740a78072029a089c03b0225)) (q (ReplayFast.packedGroup 6 0x429629990a4847f083c11f4fcd817a3f327cbc0c91f2d20662a888189f3712fc7cd5021840e408278bc39d1e2d3a660dc8e989d230e4c7484e8f807a3a3a889c21d06320bc2888c1870316304a7aacf552065440614c91009fbf3d1c8194f75896a3dd228fc51f0a463f7a0a3c215028d443e1ad8027014d443610781cca217174c2835109808a04a430d435380c201640508fff06a5441e0688e708d0700dc341861b00120d42882c0cf1e5935de6bb81ae842f174422640db842e036a881c18f1799440614b802ea1ff00b40e750fd81a20f2a36ac6d502b200ba778c1391de13d5e2fa8f569d1b3c3474690fb82a6053c75b4097819e025a138c39506ed09a6138854104d143e637f8608a1ef121424390f587d2131a879c2951cd143c637786c109e943be275835ca027153c8094e658d96399427150ed819a39c2875c63d0df943a62a88f369c5f087c3644c37986e38e41d98e2e9fdf048c7f740f99db61a8422b40f781f203da873c083016e0272872c23d0a95438e1cb807ea1c317742eb80f4a1bf021486c4fd1810a030c78090d884a30abc16e42478c6a19b416e4029848e14e412840198046007400c80291fa118ee08b863b06d93f9622a8fe50d3943761cc8374a1b70d141c9835ca1b3030c04e50d7810a02721b4c38106d1435624a90d387c6121a868c0cd015d433e1d08ffaa19b0e5c1ba50cb8c8206ba864c0e90235431e1f184829fe701247f9505f8182417a00dc1bb053d005e00b801b00fd3fb677a8feca0bf04b41008237055a0b6c80686670016417a862c12d055a3a248048108a1870e841e650c1868e0d6a85fc04906863cca159c2b303a142f60958fe6811f023c048854a820700cc0d786410c8618bc30d8005020542ee1cf835ca07b081c81e461d806618727f4c033025e0e3430e4efd8106026a77bc03901a601fa465c8cb1dee25f4249896291973bf477b409f813e3fa446550b981c60abc08050b7827a10dc08d50b58c3219b416c41df8c9e077a859c02d03a142c60788ea29ceb01dc73a4f3f87c2116c2de84189cef0e4c79f40db81b639da0f4c26303d2009405646c3947a13e4524468989e61a24361506d8aee41b2857ca0d09b6283a593cb2709b62c92856c0931d6d2a4e54984db151d42962a290a49de72cbc5038afb15ae299c1028031017e04c477950ab9602136c58250a9a11a2afc57c82b11481429e05c8a2ca14b093c7ed824ca14715dc55750a19472427e0978ab0a13b030c050509b82d205bc53e5087855a04b40804ffd87423ff2842d085167a0e1c5aa4f0fa10e3c3c56750998562232a84bc1330256293a6b1cd6303d541ee065907aa12b00f401c824ea12702fc848c08501353f6e2768fdaa11f0ac4464508da11a290c1558a3aa11b0ab41578ac0a1172b541568a3ca1132c5426d8b16a10f07fc0fc8abaa10b0e3c1c58b329d2706dc7495081a102185a841c0bf018e28327f6c62f1fd942063178108a0ff10441af42b5856a414283ecb5509b62d72510c0470086288283dc08b015909f62bb827ca0f341e457b81f515c941e610181f915a11f3602387cd15c941861cb906096b32d445588ab5099e2aba5a8cb59169213445a84b5989b6134c5ac5077949e136c525507581c63a1a839cb4d0aee2bca828c4ed20a141c62778aaaa0df01240228a6aa0db0314371506b8b3a16a427484eb06ee112282cd069156641645585069a0d2136c26c8b56a0d32d3426b8b48a0cf13b4832c21303a1418e55583fd15613c5e275840906b901b6036807501ae036c78b506189d213ac219837884fb096413e505f9dea026a82ec39b06b5416e1648a58a0b31354557504d807641321abc0630cfe0d5a82bc39b1ff54156274806b00d214723e8cabf09de2bfa3e6c4e90f9a1f4428687d4a0a70b0413549a5897e2692828c21103a1272677d89c8a09f2a9454f82af14714136075808d1d6d412e274904980f601e428e504782aa054401750458a6214e41375043837a0a7a7f5c13d1fd5410607a811ea07f082c0f54e9b826e3a6a81ec1b903993d9614d8f649e73142479c850282b7056c7c2503b9742363c11a8dc2a07317642ef85aea06f03347964eb98b5a3ae281ac549045608b436a50338b8e3aba818c5c507b640be2478e5688fb16b423a847d1c8e0c12816c5fb1d421bd275cc489075a3ae2815c3e9088519be2e2866e860711f41814eff8c363bfa32cc0c104f6026c77a8658a053174c2815027873e0d82812c39f06b5408e10e82f0a04306e40f34f4d8b5a403c7a68ec0a03f0eac1ad501d8b420ae280dc6890da140661d183d0a02f0a6408582baa02b0f8c24a8f6ea027143427850118b3e17a279bc5b5061217f2415c6cf0af11b1e24985b30bf5198e363866305a120a628d8f370a11209e4149011104e123c4155011891a124c41a4829905220c4248883a81eb03d407985ae8c1f401c307500f853608ac760500d8202402e16c90098cda18d27fbc37f0686040c7fb8350a00f187c0ed82530159401605f8031008a038430e463b8cfa18ea801c3fd06860d42329c049008a341213ec6190ca609f2800c3511fff19fc3154ffd81b60f4a7fdc0d707a13fe62c8859f082d3fde33f86369feb01f403a83d09d6715447594ff3870a186a7f8c5370a9209227e9c0cb1fa503de07b85ae9fdf) (q (ReplayFast.packedGroup 6 0x3e660748f988cc7014487144fd8cc613f22b7c56f0afd3dee18b8f7a9f0b02b47968f848ceb12c41ed86751f760be437b85290c1517261ca83788ad317242b44fdd8b7e17cc2a183ad22993b662f991510911274e14889d28c2b15648e6454f89ca153a17bc61505ed3abe06b90188c0b3b640d7457f8c0a15fc2c28fdc8aff3abc2bf8604a3d70c2c88950dd863240ca2fec5510bf90d2628485050692437235ec5510d7947a610981ce84570a6c11583049d53305c6a6818719dd15a62b48ea8a3cf12c42e28e56a3cb023401751418be645028f1c5bf007a00ec15e49cb9df6272a8f0c4d31c19477e00381c6a3bb011c0f94fad829a3eb42c6846e9d0b035c74251c5898e12024d6c4ab13590f3e6fc83cf2389476e1d4895ca3b304c40d78ed905b1475e70b818d1871162618f8588a3ab12b47da51d39d5a18228e8c5550d8d162630486070a521622753c6fb1f6937d66fa8d8a8ce717b414986731d4d473e2b086089f871ba47e151cd843a0c2c379451f8b8e147a36bc6a51ce61b5a310c621061d472e2a886c69d431b1c2508ea0a393094c19551c7819a02b28e2c56d0966180a8dbc3a9236d470e1cb83789f87129c7e151c18ba217a2415c56110561b2a8dfc41302da10628decfc11fdd46ee049815ca373081477f51b78ada3cd28dac4a50b8a1b2a2fdc3c10aa2137437485faa367123c7a9441d893e10728d8c28f0b761b6a749c3e108b6111a0f9c1f31d2546be08e81190ba203d20a3c39d007e012c0678146a35b0a741825189825e038c8c445c1822217047b044af87b612bc37a4f09a23e3c247a950939e02424a8d5c0e10c39459e2d59166a063127c81850298b8a40a28d4c5f31f4544462a89110856706ec159460f808e183a8d2c2df23491bfe14186fea34f04ac30e51a584260ada8d1c3071089468618b82f89dd71564775519f8d4646762b183c10af1466e2a8899e9f77398475e8fba8afb0f042be51998ac215e28cbc2370cb146561e0899c9027123c4094fa5893e123c7d24fbb9f7611ca8c9c1150fdd46461ad841aa31f12a4769518d873a106a8c5c34f08351bfe11082488ceb19dc37f86750d5a0f6c258860b0a4e11ca8c4cf5b0209461e25483c109b940a62b684b90c15147e14983190a3e17f48149156a30b174c2b98504847708ec120854aa2ff03ac8934e2f8ade38ba8abc51f1e8d40a637385291ce63a9a300c21f0c013e8e2748fa29eff15cc814401d803a45fa079c0f3023d180630082f09dd70c2c7bf86019dd6180288cd15722313f7e2b08fdea30715442fd518187360f428bfc067022545f6039828a9f2712dc7c9458f89ca163c7a94f939f2611ba8bdc6f71d7a44cc4d84159853a056417f4fa387d23e8a7d0c6ed0dce1b743528fa0a2f30c9447851778ac23d524e9c21d0616274c77582f0a2bb17bc30186f922ba1bda8bac31f204545ce36e86a908d91aee73986baa2e3063c60b513f875244fa213c4270df145be2a0824c9f5705541d6848893a70c2c4e94ea19d423eaa2a7c54f0a5d45b60bb817d011a05720f4c20903d145ae0ae8172a2d320642fd51678b2a3a3c15c51659fc209b28b1c21d0de5458601e803b057d457e69e8cdd030e300a7dbc14d096e3edc237515d8dba3af47d049a5897a269225ac4b5135312fc25b89a8896b276425a89b2a2b7055c7c55159984633ec0c38d5a9e730dcc79c4df9891a12746fc5157805205c415b5155827e044a8a9c6310d2945462a185aea29f0e4407c4ebb852e3aea8a6d1010b5d452e2bb8e189f5712447d54fcb822a17347e581a8a023165c8085149871e186a167c5cd059d451e2e78502a28b16642d085e8a27f15c42974f1581c60402327c4e7227d00563278014805700ac0168f14a2870eb41d59101005e072415c514187d216ba89fc5c90db9070614b81c0a27b03ac08942239af62ff40d08cc68383088c0e0513b8a6e15241275139807a00e40145137831e300a888c54f132532ee015815c81ab03540534bf7998206845fb43af97e232ec0d08d52868f0d1c1d7510397f2330c0d08d7897df2fbc8818cf097df062c0c38c1897972f2c6a48cb903422fba5e5d11119d6063c5e55135987a31840d08bb4a2670f6425a83a908e544c60c78bc8a06b08a47654eb9a06a3ae4760512f8ba2111a80dd01b0af544b62b2857aa257173c282512982fa035478f51278282044a1b9c05106e600ba892c50d13d9448e73882689daf3b5c2a48484886b10d4751844ca24340d475c83049e6b19bc1ed84b11e6a1bda80ec5912039447e2aa85b109e53aee2d682991d76122288ec3ef075612020e0c1c90381446e14a8f0ca22f445c2d68480a2330adc7f8802902ca121a88bc4850902165c1f782b90392411a379c5fd1dd61bca344ce5f1d5a3ed227dc54f0a1a1a2427d4f479e8e3aba35ecf371dd61af227dc50d09f5408e14883072045040e09581029eab15447aa4fdf8aa23f7a7f2c12f1fc942fe1bf90be813f07cc04f500d825a4032414c5a110513e4e2f68f929f1b17b47c643ed80a20fb236bc5f10dad40160929004860711d418151138526444a819c56120653bc60268ef0a17304b485c5115817a3bf284cc1f3213107a606781e8a0070e0c801487d893221f2087c4ad0d6d006608780188567084415950c9826e4322036c53300d9) (ReplayFast.packedGroup 6 0x15141358ae504ae215a39bc4e91cfe1cda2afc739124d04de2af8eb281b713a409b89230eae1d644908927123e249428680db13ce070c784848b091e47d448d40db826e247c49387570eb217848258739066a0cfc06d87e1964e2aa239cc7390e6f248434e85450b5614cc2ca87368fbf3c4444f47398eb21a7490490668e6f092415c87ff241e227a38cc4e909da08240f5470f8fbe2a92361ca590326287227dc03b09da13ac04980eb005d098627484ed041a07aa09bc4fb0d861c3c586869d15f21c6409b82611cba4832130c69d04c22be438c8739241909862d58af909d2165415c82bb1cfe1f8209bc69d0b5616541308a63026e3e6415d4137866a2ba409b80bb0182289c7f08a04826f1a7457c813704c2298c19a8ae9040223b447185550b6222b439b865b22c609ea39bc69d15f20cd457482011f32290c287c12d1f4d098609b869d15f216ac27484ed0b2a0114164812715aa07ac0f7826704c239fc0f8820d144e2ba415c8b2101761cdc47191fd0a1e09fa09bc69d15f21c6427484ed05aa04dc56a81eb03de099c1308e7f00f2289c5748ac121523cac5318193150e413450282350e37020c32c41378d3a2be415084ed0592298c38d811900f204dc0e8908c8e370a8434e8af909d213b427580e9211a419c0e88b2100fa13e41bb8b128e3301340278f668e1f1c6c27d853b0a8a14cc27489eb214a1c64141870f04911c662a285ab112a212c184871910c127ae2a285ab12ae3b7438cc7191d81255e7468957234623b24f3c69d165e0cd490c471b8d8613ec34e85ab0b2a0ae438d88e789da165434e85ab0572279c0e7807d23d247c44f584e90b2a1a742d582b91cfe0aec8f1853b0a8a13ac906901710c23adc136826b01263e641bb88e713da05fc19b924093db297453d84f914d527ae4f389a1061620724f3c5950d3a16ac15c81c30a8a14cc39d888b0499239e5408a5705922a12445c5ab23c616548cf473b89d209d4141888b112a224c22c855523fe1cea38dc4e91cfe14ec2a284ed00d2012c38d81cf050609b2420cafb15ae0b2453347dfa0b62a8239dd01b223d1b0e27489ed09f6223c34e85ab0b2a1b0c57c873b0fbe0aec8b387e19f323d9a3efc4e91082279c27681d31e22239a39dc4e90a761514299828304920934387ce7f22c91b0e27485ab1dba24d43ef87e10d3a1514299859506160c2442088e70506473227dc6c309d213b412981ef2486076456b83350e1e25444ab89eb0b62070c27d89548e1f2b5456885450b563b0439d908b13fe08dc387508b95aa1a7456985ab09da165484581650576074c3fa823315751cee2d585451d821a74569853304624254126908b0b561514760869d0b2a1cec0b28f60a117059484552438d8613a43f087df241a24d27b3ca6305922b52783c5450b563d9a4f5cabb0d3a15142d585330b2a2b5412482b91e0d1b0e12984e90d8607644cd46c385da13a427681ef06562b5a34ed2370662491c34e9243062a1b0c56b469d8d3a16ac2a283311cb213a44a8893513d314344aa46c3a48e16ac2a283311cb214ec19d923704d613a49219245161a490c92381d909d214ec19d8545246e0cc413585ab1cb21b0c34e89eb05c627a418491fca48f1a742748921124614344925245862a1b0a921c69d0a760cec2a29237066209ac22c46c3926a0764430469d8b5615141988e590a760cec91b826b0bc62b945908af7165e095c430885705de0b2c54e86799e5229ea22cc4e9111e224c286888a820b19e422c869d0c5e04143618a54a47b48f459f5241a4762ab2764cec907220e3c5a44ec99d922d7291fc4eb20b948f65aa84f915b948ee55084f9157143c62aa85b121e23d4a91cc38b07222cd291bc4e909da40fa91ac4e909d60dda919cb3109de2b12918ca09141e0ff44fa522f8eb21f840ec871a93d313a44f45063a0c628e2916d071157147e68fc8af0a41b15142d5920ca457249c44f830911ed47c627691f0a40f2a8c1198aa69e0f3a3490388ec9d1b3c1c186830b11591cee29d85430b5614cc456873b1d1a1fd2914c4eb06bd489e90089e28e331c6438d90faa44b29ec0bf8a9c8e2327ec5518235153d1c3e388870f21f5286e52b8a1b030e29f2911c0a3049d488654f8aa505562a9a90cc5330a8a092490c8af6a43f2b9c55f8235140548760fe82011579486e1a78418a43316542d582b916162b3c59082ab04661fd290bc4e909d610ec1bc5215957613bc56c5213892625ba908c40d23e5483e1868f10a41b43ec7605071a0e22a7a892c16b02be3c82844d089154d27a689289e8a4172b3c1558b20a41316ac8f185450a6613b42ca82b9202e47a475b80a30499481e4f481c5108947f627491fca40b16ac2ca82baa40700d40fe8efea4032614247898ea3eb13b427591f4a3ff15942af888ea3fb238c28688e6a3b303148ec51fb82663bfa8fcca3f07fa2baa8fbc07700ea14728fad0471dc147ce1ce90eea3e3083c0e75073a0e62d8a851cab921462a8a8f7cacb09de2cda8f6c5a909d616541ce841706bd424e5558a09151602fc0959092a39b09348cfd01701463ada856c0f12159454671e8c39076638ca8a6c5551dc614348cf86fa9acb061c6b283b31ad93e8e0268051089910d62d0843480e301441f485f30b5e3e8c2758eb700e20dda871c4cf1aad)))) (q (q (ReplayFast.packedGroup 6 0xaec06b80fd0e722bac0218aff025a00cc27682c120ce074c56c8b3d046209f2002c73b0c66013406b8aff025a0014561803d215a2a2c07183110201001639d863300de2bac02f8b330ffe01b402680d715fe04b401982af217204045458005002242b430b80390c8e282411a81c680df013406b8aff025a03f439c8ac3055e42e40808a8b01be42b403781188fff03240638aeb067e2aaa39dc05f1666192c39d87ed819202f444a8aeb14522b643efc2090eaf098c761473b80be2ccc03680d715fe04b4019859d0b2a3b6c0248b310e760e5c1cc85e88e7700cc02f8b3300da035c57f812d1db6012491a8b3080db0df41c683810e762cd202fc05f1516038c06b8aff025a143c08086350cda01b406b875715fd19a604280c10135143e06b831115fd017e06b8aff0622035c07e85ab0b2a017c504850f15860af458890a504721fa2287c05f01ae03f42a2853309da1ce43ef824d03a5017e02f81611555017e02f80b91095017e06b8aff00da017c188c2ad162101b627481f1040a2cf41d1851c80bf035c57f812d0cd21ffc59181af0a1e189433d865b00da0cd406b80fd0b56165415e8ac315fe04b42d48aeb1016017c5048169166e106c58882330622124c3f6405f806608d404d8fed0e02003402f861690171514299824880db035c07e84ed0e722bac3ef81d3058208c40368ad904f6094c12c8f2d14511f7e06b80fd2409143e06b850f15fd19a606b8aff0c8619a456187df0542202a3efc0d715fe03f439c8aeb040204b401984e909da13ac83381d1167a01f47f987de9017035c57f80fd0cd22b0c39c8aeb0402143c3214757825a0b72334c6430cd2094609681fd04a1035e40580d70eae2aac1988b230fff063442547578ffe2bac06b880b0eae3bd40b08b11141208dc060809b0106212e8838a288fff035c3ab862f09da1ffc5048039011a08fc5618b1105620584555812b0202037c0708eb7009a29a23ffc7571dea1ffc4258a290106026c11891f1111e2b0a425c7ff10961d5c4568ac306722aac0958fed111f08e458847ff817e1ffa425c2a120a2223a0a1c2651e59035e0a18aab0eae3bd454580d71412212c19c8aea9097030444f909082872a2c095814281af2a2c42588e715d6035c0a1cb1101c61d5c317810105420ac48288ac281af050c40580d700721d5c323812f02462cd453483a11d163bc456c821115862c44119909891cf202c01c80e30eae18bc10a88e7020204bc0918b3514d20e8477848e789da08fc447cac305622c42425caab15163f840c08a2890171d5c3238033246e2b64023889510962bac0fa88e7155604ac405825304b228a483d892111ce48dc56c884b15d607d4023888f0066282444f90929243212c575923715b200cc02387570c8e22540fa88e7155604ac40582591452094c774480b9666202c447827e91cf212c57587570c8e48dc56c88951dea03f42d4859511ce28240b0816f166e106c77088ca91cf028444fc4ed046208d47eb8ac290971d5c323923715b2225477a884b1452239c5048083013608c48f8889f1585239e276823f158648dc56c87570c8e18bc58882b1213208c406a808d1516038c080812b0ffd212e3ab8647246e2b6444a88ad1095238e1588100915b012c10a87571dea13b401e9051039e08fc150823114123fb48488123151642b4534484b8eae191c91b8ad91586212c504889f962208e484c484b9fa6212c5884895966613b406480bd01862bac5148a09047e3f4c5888ac3109708c484c4757a46e1d5a3ffc33915551f7e1bb8b308eaf2b643ab8a690246212c02380330fbe02d430b888f01a203643ff488f911e2cca3efc75714d214ec2a2833b112a28a43ef8b2304d606547968a8a912b067c3ef8b22911f0e3484285e71669202e2bb880a8eaf2b6419d8aeb03ea011c01985e3167a1d5c44a8617018a223a44ac12b111f0cf4555484b83f2202e2f18b3c8fbf1f7c19787ff9452061c55547df865e2aac0bf8e7115151d6602381f90c2d1d5e1be9239070a1cee90b8b308e7316ac2ca82bb1fb51cde0708f228da707dc16481da8da3482c58546c381720314511469d8a8a14cc9114687807644922afc6c302fe060450c44598952453206dc0db0abe1b4c22c83130a8a14cc18b832110c21b44343828304911a1e06d831308b21b4c2af8321062e218436884e9126a22b439b869d101607144f486868e6f0c5c4a846d381b60c4c2a285ab1cb11b4629d854509d239fc7ed826a88b31b4c27484ed03de036c2af8459058a0b1c52e804d0da2223c4738ad48da3157c19080da88b31cdc0e1854501b60c4c17e84e909da1b4c0f7869d0abe2b4c92284590e7647c222cc6d309d2151406d831305fa157c27681ef0d3a2b4c922873908b21b4239cc4e90da613b40f7869d15a648bc90447378d3a16ac2ca82b88da7036c189869d0a7615142d584e90b2a1b4c1358e7f05711b4e06d83130d3a0a0c29d85450b5616548b382b923e209aa368cb0b058a2b92343cabf159e0b141308aba8abf24942af8f0709d2248c39b88570ad62484493855504ea1a742d585950a1a15ec36986d10d0e184488f8e9f03860ae491547378abe1a742d5859505061ffc8f88f07057248ac490869d0b56165415c87de8abf249449384e91246248428687370abe2bdc06d83130a76) (q (ReplayFast.packedGroup 6 0x2abc1c780e524222ac40ba8aa3214607cc06483c7221229640748eb701161c44125883f207e13ac7b69240878f03249088ab10d2a183c55984d5078d183e275907e82eb039490881478b3a165419d85e881cb2ae4557838f147203944fd80c302ea183c096812f154a051c558460f81322a7c3ef8aa1036e011c55c81ff006a00fc27586170c5e183c53e864f1fcd183e3ef8aa1019e012c04990ad14b2183c1658143155105d655780e513f6030c51c8ab9071e026454f81ff006a012c01f85450a66428c388824b0e1605d48568a5909d6193c19941758e1627ec51c8a7d212218940ba861b1e2e427a072ca3909d6039409788131561039602584eb09da00fc045802f01be28e45578ab901322a7c0ff80e501922a8c3ef8aa1036e1d6408086330c96071c1188fd28eb30cec827475795522a7c3ef8aa1036e037c04580cb147229641659007154e18b447140e581ca012c27584ed007e022c01780df14722ae4557838f01322a7c0ff835f07e61872072c4eb00923db4556409981ca02641e241f38b3a165422785e8813302642ce8595242217a2072c0990b3a165478b85e881332ae491f8aaf071e13b4275821120a20ad40e782a1147200cc40f8ab1025e0f1404c823f06be0d6c55183f30726426c0648203155a01248c44099806608c41c785450a6627ec12680c31fda1d643ab8aa0810f001404c80e5000a021c27590bb23e602a62ce8595067a17a2043c0050152200c3f685a909d6165440f841702c605bc1ad807d067e021c05b80bd1419021e27685330a8a09340e784e91d2207ac0f983b3151e2b745778b15141a021c139c1f5046e096432c41f38086282c5a08a4915b62b141398b1300620e3409782b1047207ca40fc4eb10270e741ad480b96aa0ecc5a34803a47e0012343c2c9201903962748e91155a0ecc0724099800a13a404c86871d222ab2343c00509d6417400287a101521fb4343816f07891ffe4db8821061624fa343c0a90f2e292413980bd008600fc2758a0b01060d6c1e2806b00fa0e745a0812f02c63c84546920d01be0d7c1f98fe70d0e18cc1188627013509ce2748e91167d0266002809904e603923f6c16d077d09ce3d0923f06c614ec054854509d20cdc59287ed0e3248f456e827304ba21d23f6cb2516aa02a429d854509d22bbc137825b10e621d428688768c9f0fcc1af4333824646aa130c1990666281a073c4e91c890396275905d155d02660029229013200141b187a109d213b4275835b00fa039407389b481cb13ac002836304c20264559835b00fa104451c83f31e2e1e8455c8ab113e202f402184e909da03944dc80e783d64902072c12f00660e042d88f5321e21bb40ff8fe900c6004c07380e50cfa0dac32783688f4313ac812409981320012346cb57084a29ca04cc543015202f4021803f0a8a16ac29984ed09d6165434683bf1e2e058c0b680991d820d7c1ad806b00fa0e7c01780df0d0e42943d0824c8d0f0fcc2d584e909da073c7ec87ed0d0e2b247f481eb1e1d1a1e3438b17164207fc7f447ed93ea290c51d823909f61fae412830910051e8619c82ba8d1b05bc346426186c602a41c0800509161fb41df82608d1b05ac1e24687856213ee45188c506161faa1e2c5a909d616541af835b073a105a1dfc4eb06be0d6c03591ed021a1a1a130ca7d04c202f427589fb06b6020c04e839d0c562ac434684d50789098601f84ed09d6143c52c82610f4a411c0d084c5156909862878a5902ca28e41df80bd09da13ac27d904704c212442478fef22a60f1227dc4e9009e13ec3d085e124810986553850f14b21e6c87d893d06160c240cf881f1186098455447ed891616a42a1814b090e15142d58ec1125205344ac479789d23a4239dc9a31391172609c8fbc8a1f0134078827c89f72abc558804d00a20de452c87971559017e4c1814d127100160028a471f32172402f83790b52165453484fb0a1e2cdc20988ca86f316742d4804d00a2112202fc5c900be10dc53483790b92017c21b8a6909f62cdc0028a470a8616a40af848708b6232a323c81b102620522e4c005148e432453484fb0b923b840af83788b93130402f44fb800a13ec523450f800a291c01d91f509f705b41bcc379155512060258f9e86f30014523817f030e2a2c0378a28862303a475b40d781d242da02fc54300be0c445048b39166e035c54584690b5212040028a4709da232c088837903a62b0c27d8b110472204c41a44fb93aa233c0e2883086f300145238111214a0c4659c805f166e035c54584690a8616a42408005148e15142d5816b15562c4476084cd0f86251c4eb830905de0c2c4678b2310620986198888a81af0014523806f14522ce40af818f155501be02584fa80db13a427585c880bf0014523805f02da2aaa02fcb3900be0614545405f800a059c5234005800a035c57f80fd040207f457587391585001602f8b3301ae2bfc096800514d2038428781010c6601b432587ec80db03840228b3301ae2bfc096803309d213ac31686330c723b6c1be908507022cc41bc841f022e0b241308ad8800b017c59980d715fe04b4019804d00da1cec31987ff000a28a402186170c8e01bc56182af2172040454580df0022071c13e888f141109f627684eb00724792037c05f16661ffc03680d7000a28a407e85ab0b2a) (ReplayFast.packedGroup 6 0x64c50389f304e2283405880c904ca2802081c0a9141627dc02d859d0b5213a427584990206111c1cb8376820727d40708001069e16742d585a309d216541f683972462283c2118fe4815302a44fb810313e6041450680c914021f7c4ff89f501c200144fd805906721ce450190a90d0d041600289fb0152016c4fb89f501c200041a790c32462283c2128fe4820702a44fa8001068627dc00289fb00b602f405d8a0d1402039450b81031422041427789fd06721ce2082c00107fe0d5433f86371fdd040e00289fb017628040b18102815327dc054800513f602d40a38a0d01920cfc50040a9815228340648a01000a0cfc4fd40a9800a27ec05489f3017628040af810384c227e2054c00513f60d8c05a859d0b5216ac2ca806f13f202a4509844d1db205b4000834f0b52165450890c308d2283c20983fb137902a6025803b0b3a16a40b683cb23ea0e840824005817e02e4081908313e600144fb91070151051e1388a0b084a1ae45074005817e040c002908301ca285c05c89f30fbe27fc1388a0b09f20c4402590ad028d0c4600084e9007a1f6c27789fc828f02fc08189f9020602fc00280b913e6420c0a38183140d051e1328e528207001406380b5028e13ec025808b0fbe2c5456e8311065a2a3c081818316490cb6276823f158e413452590990462029a188c0c7028e13b4002823f158e13ec3ef8add036e012c01c808b1d6e037c02b8059016a19143258633062229b4803841105922c941968b0086232c5401c831111c6292a208c059016a0b2c8034147a19e00140728146878b00041a7923309f248521dfc5c7052619d2138c4e909d609c2081c265015903961d180e6800b03947f086c28003001440f800081330e0476d4087870a3b6a031c26520f50176084862f2195000600287a1078e000402e8b5d03f248dc56f405d80020f1c081800100c607e404c83c7000a48fc04383bf15ba136c02e43bfa46e0f1a02ec05d00b207c42769237147a27fc7879051039e0a8411883c480c70264000805d00b207c41e38005247e021c276907d14aa018c82881cf054208c41df8a17078b3fb48654143819e050a1dfc3c70002040e03184ed047e48dc83c409980020f1c15a8063a46e3c3a000c005013213ac83f80010d2a2d040318087000a48fc5a480c716ba425c52780331fe61b42031c001000a026491f8ec9010e13a45a88063141e040c37090db087e0fcc2088a71200a41da081c3c705a6018c1e28001141e001491f8ec90d3a021c0028099247e2d2406384eb06be0fcc208909720ee185c77a861d00160272031c087000a026491f80011692031c1e38ec909d641fc84b907706be0d6c1f983930d3a19e40b48a9280030f1c002923f010e000426d8063018a0cec5774063810e000426d83c7000a48fc76486950d3a04cc27581030066018c34b835f07e60efc22a410588921302081c0870002001404c923f09d641fc83b40018132001491f8ec90d2a1c2c275835b00d60d7c20883f3078e021c099803f09d248340818a430e2200043eb87610f9e0c2491b81048e231a748fd470b800a48fc04380c7018a13ec8418aef20f60a0c7e946d18c8606bc04343c5806600d401883c513e91a7691b868c877f107c0438133000a48fc59f8049084a29b409d8fbd151e19e41df8a4a8d2b1e5c002467981c61872327c4e90a39183e10181fb04022b3c15a8b0a878b27f415a8a02877f107c21290c914d90c460268310813300142759025000a48fc04c40e5818a02fc50040a982fe27e204cc087000a41a4764864f077e026427d8679015228bc50f860f0d3902a604380050c9e0efc1e2803f0b5213ac0548133024a2d245648a71009a35a41c9835f16823dbc1d98b17241a1ffc45781c50fd502a633c8087000a193c1df809909f602a4764869501ca07fc101833b15790396002864f077e0394021808720d23bfa072c03501ca1c2c0b28a7e8cf3021c04c80a9146a1a5454e81870cf11a7609980350e210f1601f84eb06be0d6c1e2806b021a1a7475b468d8092011c56d41f38d1a2d0a04cc00509d60d7c02580870356001401f85a90b2a105c086806f01323ada054c0050c9e0efc05481f28c9f01f46b443bf8b5213b427583bf03a107ce04384fb0c9e3b24834800503e628d45128a1f040a00d477f860f80921e5c51541f38c1e021c27d864f1d921a540f987590da229fc1558a868da33b24043864f09f6183c83486950eb207cc02181650da21c2c8dc475980862c2c5428abf03fe059401a861714063bd4873464f8266092e0988b0483e7010c307808709f63b248348005007e151429984eb0d2a193c0b2824f04960d6c035839321f61c2c0f988af10161c460ff8efe83e72b1c56281f315811c2e01a803113f91a560c080868c9f061c7cc8a568c1f0f1400244fb818e429a0f9c3b309f503960198035147502a60028d6923da0014275835f00de021c0d5804b09d613b4002803f021a00bc04cc08b02f1021e002808701320394054833d03e60f1e2ca859d0bd10efe7b7835e849716a42d584ed0b2a3dbc15c90ef00fa073a0f9c0cd242205d605780e98116024c0bd40a9810e001478b80990151039604c8087000a0efc78b80a881331e840024087800a021c50e84eb204a48fc55c8099153e07fc01a804b007e151429984e909da))) (q (ReplayFast.packedGroup 6 0x12c02684d9186a061c68544b980a2012c6b78bfb0766359a240c4d51add1106028804b22a10af68e58ead236904ee2df82bc823b04ec08c811d088203d2238c2370cd111a601d8e7a802b011c00a81dc88ab382461183b31c1d10fe6488bbb03423112208c5bd082d027e11c809e87f302fc86b43ed806600c45b9439584b609646d6437b98122ffc12b8c2286db0a0c7d982691d323aaa15cc5bf05710d561988f58867300dc1c38f32866716d41848600807700ec3c540978b6a460a038c18d033e32da01fc0831e0500e601c8c2b185a0ec4614403b80761e0a01ec309007900ee01d8772807b0c74038403b8ef600ec01e86f70c22472c3b3403d807a475438a403b8ef600ec01f80970dce39343b991b51e7e1daa04bc09709163d4c3bc4097807600fc3b985bd1e7e106c3b585ad07c61dbc81885b522c21c82038c21f0add01b6185857e807b00f404b878b00e201b47c7873e865b0a3c104406d80da1dba0e2c6cb1d5a460a038c06d00e21e2a036cee700da3c4c3c5803d012e1d6c38281c50e410a2e2b083251ea909967398e4d095a16220e2c31f13a500f61328ee70f8e025c1ec826500da1c347c087350fba07142dd83290f1600ec01e803f06023b740a58753051a3e4c1928c6707fe3642132c76304ca1d4a138c6fb0d464662132c06d0e1a025c3ee85b709ca3c4c3c585c7007600f410e8735060e0714339826507f23192132c70d0e6a444c35d855684c715842bd4097812e1de2130c0450665025e13182610e7e1dcc3c585c70b7a17b404b86f70f06139401d803f0b623d4c245848f08360f542d683e30db64584147872a812f1e2c01f803b1e7e025c3c585c70c061b2c2b687a284c31e2c3a382650e8e098c37b8e6104c21e2c3d691eb1cbe1d7c7c0872684c71e2c3738e4d04c61d1c132c5c704e2099430142718f4e12a43c842658ada1e42131c78b04c6171c2de803f00763cfc3738e4d04e215843018f0b04c909c63c586e71c9a1eec75a87a284cb09943db849f0f61099625284b10f81098e01f803b1e7e1b9c726878b0e923ad43a1426180da1c1a121c3fd1c4d09061378e9d04d1082627285b883d308dc6c141df8aa217fa0e3c4710a5a3eb2082c19b03263312081cbfb032e2f12072c5ad083502a668a8fc71979025e04b8795094a1e7204bc4a909721eda038c0710f8212a43cc4071893e12cc3ce406d850644e2031c31f05220c248ab4055896e12fc3cd4007808e335c32980551a22018c1ca80071a15018e0218bd900c643f468540638ca6011c66b80551a22001e003877c80ab08341cc84ff0a39014e1c98fe2800f001c2bb8cde800f011c66b804317b229dc53c865300c6011c66b804317b2098c10480cf0516001c19d8cea800f090c5c1804317b208c4001805300aa19240238cd70ca6001c53c8a7700c608c41208cf119920aac0e3406384c607a4280809680b7096413d40578aee0e3c13f4039807238841d98e1c80730edc1da8e1a80230014000834f0b5216ac27685950022015c52c816f02d605845398a37083603ec53183ff0072286405d805b14be29ec11f8a5b1d0613bc847405b80ae02f405d8a6d01ca297a02bc011000a150c2d485450b5613b402b816b02ca05c453e8ab3090e2a9c760805b047e01b455780bd143a00e4086810b00e224e41778063155101c6038833b244101c645a8491116101b6002801100ae05ac02d816500da13b411f8001069e05ac072922d0b5605942a28ec1154e13a43ef803904e24904085893511c20c244f2405b8022015c0b2800502d616a42a18171090e13a455180bb01922874557803904e204340858aad00b60ad416090670e1e48ec480405b8a662acc2a28249153e481c413405780220014000834f0b521654038816102d228e4559841b07fe015c55180bb1fc2287202bc005154e28e40088001069e16ac2768595047e015c54f82bf00b62872038c011000a16a42d580fb007201b42d485ab01f600442a1816f090e01c40548193152d02a6000834f0b2a16a420d88ca80e316a42a1816f090e00041a78595083600e44658a3080db157c53e405b856202f44648aaf01ca48b202bc4ed002208fc002805700b202d42d485ab007203ec0b08f2d04ca1d5a01cc03909da13ac2404011800a015c000834f0b52165403880c1020a0984054806d00222bb45518a5f15e210948df805b02da28fc8fc80e11fed016e000810315e500461308105015201b403880b7000a02d4000834f09d2039419680110e320ce452c8a1d15622ae45509241155a0b2c2128aa913a209948388f2d056a05ca008c32d00e202dc00280110fbe0ce450e4011865a09840728105015201b4002805700b60164000835506722ac45509241155a0d0c212836d0c761a2c00881de86ab0cb4002833914b10cb613080e5020a0f1a054c59d0b5202a4224431195ca0b24585426184c201c2082c071020a09860618005155e030419f8aee828f00041a784ef242a1f441648a5a820b0e8405a83d082070fec4b040a9872a41aa038c0a9141627dc00289fb00020d3c2a185a90b2a01c40b6815f1422121c4fc88cb082641840cb8a1280e302a450584e909d60dec2d48001069e16540548a0b0206284c830841913ee00144fd859d0b56165408289f902c62844465815102aa01c2082c0b5032a) (q (ReplayFast.packedGroup 6 0x162c2c0902c877f05341df406d843a01b23a9cf911d8d19f61028033025a3fca315d0ff20490dae1bf8343076644541b5867d0c551d3e0a28464820b0604082473f80f245f2012c0250e7d07ae0de81ea8e931fec08a882c8e8f171c2e185c512251d0e3a18b79018231da3a1c0c301922dd23a0c34f204a0004015422f837e08bc39fc023053d1cf614785c722b91cee73191ce841b013c106807e837706ec0e9472ba07607a60f4823304722e5a0f4c1e91719181630282dc8d2f0c7c34b47279bf6322c1fe8e008e4b0c943fa470784721bb627788168dd3174474946af926e24c41e089288d2f1a5c48f46a9895a272a34bc317129d0c5634b894f123e0c5444446978d2e216c19188f08d2f0c7418c88528d2b0c8418d832711ed193e430832510990b362e382cc8c9312ac25389a68c7f12b44d2455d9df615722ffccb1030e2fa22cfc07d00f211922aec73b1396276228bc4ef0716145a2aac3270fc9147e19388468a0b16d4184851e85eb0c7c17a4473852e073a216c3ab0e0d101e27086e90bfd10162d7841306b30d3c000433386b2118420c42a98a160d8c88542a798de0cdc62a420980f63d8a007c2a9054e082400783d50916241c49d829308e62652154c00f13410a9e007878f0d2e0aa41538209001e1254200840507c2101c2d683d50916130c32486951cb2052c0b483130666126c23789070d521abc08a869b0c7e312c6868b831a0210b40d490031ffe439a199c91b022a129c6258cf11c960cc446a82ad19d50aa6007898e854f003c1f0897a8413003c1f0820912f50a9618a83328413003c2e68906801f0f8439e800f041217144594209801e1cf424a820911690a8e3f8830b114d0826395873d0e7e003c24f83d509161c943278fb71141003e395873f092a0f841ea8209001e171c2e288fc801f16d4007897e84131cac2da873f07c20f5424a848b1ea61b9c7268209236a0a8c007872685471cfc395848b1ea61b9c7268209236a0f842e388fc84131cac39f873d092a3c741f084070b3e0f5410485c70b8a2452104c48b1ea61b9c72685b5001e11cc14782090e4e129477186030aba246428282c109860a8c15282a919150a8e63582a71b1d082624584731ea61bbc36086ed0aaa16d42858f0904120aa415185e318f91cfe39e872b092a0f841ea873e84133cbc104473f891625cc45b85b523ce25f239ec4070e6b16b4734472b892a0f844c1848b12f226742b091db1e691c9e08789108e43463420b460b8ace1584446452781c2421a178c30905e11496293852522e5181e80090d88b0f055c382452b893e1c5c30386090d5a161a02bc20300ad09be114832904dd11b62e387170d5a127c2f6848d07b211b4293852b0c1646c437b4717893e1bf4303849f0dfa18242b685c7093e1bf48e7890a811f023c053427784ee44b2389c5b7202510a625e811508521c4a38ac0ed224d15a619185688e2712f473c4711892a1a9a01dc03b21591c3e01d90fa8e1b00ec906470b807647d2383c03b1fb9198e01d86628e0b00ec89046eb80763ce236dc03b1d711b5601d914286e700ec1b946d1807644a2365c03b1d751b1601d91168d8700ec88046bb80761b52353c03b1e811a7601d904688fb00ec23e469780763d3a34ac03b1e990c0e01d83028d1700ec4e243eb80760faa343c03b1e3d1a0e01d8f208cff00ec37546758076391a225c03b089519ce01d8eb6805f00ec017407f807601fa2b4c1d90ad119a611b86e28ca716a48c580008ad315a436290288c9f00ec7a785ad1e9a39640a583130d4d19262d4859f0b4a165c8204645a3a617f231dc03b07423bb204cc049013118de1908ede80b702ec02d433385220cca300c5c50ce910d62d684348b7300d48ee44738b6211ca1d1c3a30c9d0d2629f83488b23038c843458f8b7e3d822b7c5bf1ead148e2df9016857f16fc15f42bb8b7e0aea27dc3e109f5001e02280068a0312ec7e544738bd6163a22ac5ef1f410ce62f7913e813b00dc85f400f893e40ba001c6830c4a0274001800f06710266063809885e3184473082911e6e148c17843a787c2116c20840558f1e1ddc3b2805507821dfa02ac7650eee12a402a845507e615bc035802106b60e9c3bb8765095201540288187033e3b4c37e861309c6113c23984c70a021db22b7c04d1a1615bc263445588aa16263b484930f0d15fe0c6819f197d15ee1ff80e102463fda1d3c7770eca12a42b680550af61bec34983bb0a5a0e9c87b874102961b240ab875c8af73e6c3a044558096013422a456f87d215ba22acd091866014422a8d648adf13ec3b44557864a0c7c39e445580a2012c026855707661154681455780a2012c0268d0908ab067c19b84548a03109471544b980a201341f484b889f70144026845b09731744224447387d201440268f490b221122220c28b0e9d085e028804d07d2085a02ac04b009a13143c7805508821f0c3cf83a909f612e42808ed30dee3af42ab8bd908e605fc89987a88aaf014402681871a0a0ecc68544738f860144025804d17b205fc23983db1e321ee2280c04b009a13fe0c6818917b113ee028804f00960cfc19b8e0b04d20c9c38b444180aa0144027804b0882012c026879b0f4a123c61c8d0f030e067c6bc83371c2d110622084fb09720cfc19b82691c160c94193871289f7) (ReplayFast.packedGroup 6 0x106c0bb817b022e415c6238c4f032a0cdc64746358d721d0a153c2c705920a9a29ac6b9188d140e0b0905718b5110e870811a828704c40d5800d040615dc08885bf05420fcc7b485ad0286110c28181730b2605fc62745038a4617040888fb10a0612540b4820302ba0204049818717722da411b91c90cb1140e2bb8f690b5a06ac04c81ab022205f40c38fe1177910ee0c48bba82873da42d68131035600341018577022216fc15083f3028605cc2c983510886311a1a8c5bf0a463da42d0843a828704c4006820305420fcc2218111001a15dc07e83c9188d03f67b485ad0a461704751901502ba009c1a84099822216fc0be90570835003600685c102220a841f985230132352c64380c5025604243178641035e03f4676818b02fe061c6f98d25182a441c0498de902ba136423b8df081fb3a8c08c8ded0412136c6f440998a463da400685c102220a841f982010286140c04c853501fa0b2469d817f1a3514d629a8c628133080408882a107e6026424a81690c6a03f47f782c90c6634ec6d58b8f0c4e031411b809b0102057231ac127008a08046398c63191a18d45be82c9018a08dc0188e89216a19ac1be83c30cba326c02d83d301a22f0204cc127040216b408885bf05420fcc0be841b03b6415c31c803301fa3fbc16486331a7636d404c8db88c73318c64d8c9f09b218d61008c7318c60b248ec45939ff6415c2c0c3a10831140e08882011ed2168429185bf05420fcc2238c4d087717a4231845b02350d4685881191f0e01ec1ad41db80a210ea0a1c00d04023da42d08111056e0a841f98e991cfe408428181db024e050c1238fee8287013c0888c6302860d4429ac17f18a5050e129814304ce062464941db9ed2044415b82010a460a841f981db088f04b4221c247021110ee088817d02ee0d462d681110b7e05a4046841b068a1b0a0edce990b4239fc28185ad022231347f580531f0d0036070800c828708046468b7d178208dc38d40e1809e04440d981b11ed20adc73f85a10b5a3a64103850300fe198c1c98f86801b038413a875d02220fcc0a18c871b4a375c00683371bbd00367f7862d0c3e0b2c12b81db032a00346928161173a08dc06085808287038413a875d05420fcc0a180fd058e0b2419b8db08287044407082750eba0a846398c8d02860cdc6494143824e0b2474486650c3e095c369800d032a314c0b0919716f9038608880e1189a045e09c85230231041e3128631020d03f6096900b021103861f981b10a46046466c8ced19e60cdc86282c519fd002609590bd0cf218cc004868506a1000e221800301c2134c32f8a4d02ce061454840e18006110c2f98b5314a6136c26c8b5b0ebe2d82001c443000603845a984db0bca2d6a070c4d109a617945a540038886000c58484d31605000e00185930006110c5a984db09b22d6c5b080fd0b4e0aec0708f7314f1038658f82ad0256151c29a85270312061c0bf8635165a28cc54d866d028605a457a824d142a08dc8c98e888007110c09580030bea107c2238b5309b62d6c21d8a7901c22c7c843862d0c7206240c38117165a28cc164832b04ce2b8a223c4d109a62d2c21d818b14dd110e2238443156d197e26984cd169d000e0018443895a1d9a001c443088e17cc55b8b53168a1364024838116c2197c19d8b09026217845b382050005197e5a98af50cbe1794584465f968a0e0402485f3040204c4001c497018e0fcc205840914a62cec33c8003153605a450a459b86560d02221c4470b4a166c2218ef9156e2d4c26d8b5a888f111c3b5833f066e0cf43548b5b163e13545b0816302de05b432f4447888e1dac354833f0bca2c242f08b6715ea15dc19b8b2d12063f241638a788edf0c7c42e46a9888e164e2f986a8888f111c3b58337163e1dcc5878163033a2a22223c5930ede03c422381188b27111c2d2859b1f461dac2f98779067e164c19b833d0efa132c2678783152a2a6422d84968f071e2c3c1819d14891e2e0ce8afc8f070ab42c8812d0c6a19b416e81f1036601fa3becaf516122a6c52982ad0402164409682468cbf285457a8b091536294c5968237055a04b432f47799f321dba2c9c59b0b261de419e845d0bd11de62d2859b074a0e64221476f867e1de43b7816f02da169c2a385350bea093419b833d0576255c2568b2d14f2285457a8b0914a61dee163905e8ef31de43b7833d067e0e9c2d382bb0be61dec0b088cb14ea2d840cb8a988ef717cc2a385350bea09344658957095a2d823bcc76f0b361dac2f985f502be0cdc3578e9311962a641778b2a8edf1dac3b78773963e132c58d476f82c62c7c53281971511111e2d2859b02720514223476b96a612b45a987678be61d8e25089ac8ec30e1c7e8475f8816125a3aec75d0ebe080c0fa8da48ebf1d746cb81f91b7d1d760fb8205040236723adc13124051d6610291488cbf3c5417786350cbe0c3a3abcdbd1bce15dc6f944298b8a10a237ac29d08691aae1938325109d18766ac8c21030e33e22f5cca91a2a061c5f04105820a06640c1819517890416054818102fe2f3a081c013020a05fc0c28bd88027004c082810280272f7465181a11a31002e74383fd0016004c3034581a37a026a2b8c12d0c3914be1c380028a4b14948ae421b8ab2086c2f583a90ae2160429786ab0dde1bd42c18f9c8b03))))) (q (q (q (ReplayFast.packedGroup 6 0x2eac2bb8ba6817b02f407ec2c10eb902f60fe82051b0902661c38efe811708cc40b408783fa0abc223405d855a111a01ac03509de0e2c1ab403f808e010c5e3401780863c02006c017001a00fc24a80991fc20a9c0454017801a005c01f849505c601747b4808b0b4e1684043408b8222170429180bc810f012c08880cb01163f4c08482e705ca01fc08b83e507ce03f40434117822216fc16c83330d85042608885bf1ed20adc0a485e90b5a072c7248f868033006468e819f1949003601f800d002e017204cc33d022d0176088800f05c63e1c0d881b31ed245148d2864d204900660cc819319b900361e48111002e057400c85bf08320f842d68f6905c2046c00681090a6a0a841f9833108e605d404c805d0896136c603415d8212005c01f84950222057406e82e30b823da429182b7228a40941098021004e0e6a0bac44b18090576084801705c608f48a28f6882130cec19f8111007e005c7b482b7052e16b47c3823f02e6148c2e0849502ba009c812914481a700cc84040bda37605ca00bc2e30bc20a84088800d007e005c24a83f308b615742618dcf1b7a164c63c40178676044431582b71ed20a5c00b8289039d005e19f8111007e18ac15b8f69052e08fc0b985230b8212542318461002e057205bc1050bd606340c48bc2807f044401f80bd1ede02dc2d6810902f902f605e83a1079a034a066c31710ad02f6088803f019a02f4069c03f022203340be80a505c604442df8f690b5a106c390835b0042118c03f40cd83960b7c15b40b7814604447b7841507ca0f9c07e835b00d6021a01fc43b007e03340888174807f10ec01f843b01a60cfc05b8f6f0b5a042619e8f68816f04440bd90b1016e02f60d981b1022216fc19e8f690b5a1c8402a807e816f0e9c006811105420fcc0f882df017a02dc31680b70212301460685e7179102de05b80c3180918b65db81098062010c87386250c6204246208c7718f631d409387588c57083c10a82b682133fbc084812d19b502f65ba8b6d17322e545c080bd0bcd034e21d80d3036218ac19e81110b7e3da42d68721002e029a315c1110b7e01f428885ad221e106a313c627017e031c5ca4627970a030c69f461f8c3e18ac313457f8afe2fd2315c0c3017a2daa313cb89016e2fd230fc0bf018e02e45b8443b887601d408886868bcf0e3c130457f8afe355a2cdc1870316302a2c9c205088d160602580cb00fd10ee171843a8a6b3f347cb8c0488e72fb465b819f0d6110ee08882b708e63da204cc09908762eca288c2df1ed1140e5f68cb703423502225c071030e3372204c3e506b50e9e08885bf074e1024225817d02f6140c2f383a508c6170415b8f690a46084c2d6841b0366005c0ae901f2389140e08887351edd112e08885bf014a112c2f383a508c60adc7b482130b5a01fc20d80212049112e0888f6f082a0f94812440982220b8c73482b7052e47a214cc29705321b0c1f6c37306990e7e62d8c47030e2ef21acc815078220321a8c201088d003600685e306a1036609580d886a300342f0800d02220adc7b485ad06a2125410985230b820d647c390250042009c1cd81b322d50e6e1cf807f036245aa1acc3590bc600321c0c0bb17e908f62f08111056e3da42d6835102de084c2d585a70b8208f21acc00d0bc2003408882b71ed216b41a8816f0b4e084c2d585c104ea08f67c3839f0c56430428e823d048a152c2b9859a86a317847b742d98b7e3e1c1ac85ae857f0e0471842a782223ca40b9427b80a61122006c2e3001903f602780fc83c308d440b41db80862f420e0c2350dd9050e1a5841a820f063c0c38d1081fb1b0c01781b9057d03860c78187189503660978123198102d60928133189102660c3818d1889021e0e080a3089500fe06c86b9022203648c08414801b04442df82a107e600342bb803f010e02640b1816f1ed216b416c8c811a422e6c6e980e3020e11c204cc087007e00342bb83c907e6044464082a11a8604ac08486330c4e3c9424a85c10a46374c04c816902ba2e6c04080fc8133350c690835102fe3392043c00d0aee00fc04c8143010e051408885bf1ed20adc2d6872101c202d405d80c118222e6c02580e91dee072c05340e1810e04440068577007e0264640820307e60cdc08b80e11bb233946d08fef04c20b2c12b862d0a22187c0f04087822200342bb803f01323204019820305420fcc6a18f250256042431980871bc2076c7b440878092021a04cc09901b21ae40a1cf6f0b5a3da202ec12b00b902667b485ad013100fe006820305420fcc223803e81fb08dc04d403f9ed216b40a1800d0aee09d4088827b01fa00fc05a82a70e850b660d983d32302160201fcf690b5a03f4088803f02e606cc08b833705b20e6c153c6b9054d0e6e6278195191d0b660d98111188e14d4153c3d307363e1a07ec1110b7e05bc2c98c5a807f080c08882a102c605a462d8c5716e60fb407e8237187a011409382a718ba102435c8c5901a20e2c01f8bb4854f0e4474a427b84ea00342bb81431ed216b408885bf1ede106c31c850302fa06cc31a8111001a15dc1018f690b5a3dbc0a185bf083618e4281817d0366045c0708535024e0a8419b82a705b219ac32e865f16f231c4647825704f608dc644465f822205f40d985bf1ed216b439083d08c7304447b485ad0b7e) (q (ReplayFast.packedGroup 6 0x6c646582e30a460a448b640f182a21574263851f0362232c7018e410f461d0c148916d193a03c41fe8d0f1c4e109486d8e32836305442ae814b098e147c0d88e031316489c49882f3088d06c60a5821d052206c4208429181d646ec3cc421da44e24c42238291063e0c2430041518a3e12ec10e851f02a2131c0a59015223a0d7c17a898d102a0c2c498421d8a3e0544263814b0f4e0f2425d8dff0d5e22dc4c68815052220642da821c82a3131c31f82e302a21b54362463f8a3e12ec31f4743939a251418488cc8c7f147c26387430296147c263911d06be0bd431f893085eb37ec17a8e0307f638023a1ce670a6e15241e484bb0f2a145c73b8165049a44ec1418e8120421a5c1958e0b069236bc484887103b226ba31fc8b70612263225dc63f139e12ec4d942df8e860b7c8ac47b18b6a0a2a3d6c947129a12444a146978d2e45e44a747a9939a278c4ef891d0ac2045473c90eb035118064eb860113991e9e3d487a7061a201a3d4c8dd11520c2c3f947a790760c1c4a642f59382250c17a89c28f4b0d841af807d21651e8e4e089430612231a3d0c129026a32e23cfc131024a339a3cecfe100251e6e68c819519891e66864829886a30ab41fe83508ef306c420b41bf837e16ba327c64f0ef11e5e2ed85d50b5d1e561f1841084e309c48e747478e8e180a3bec5ff133d0d262e783488a3f0f2428f47799f12240a327c325120506de0db831f10120c3445544d58efa1de426a84d71aad0336066864e8f23484c4d0478b824e33023c1c5b30b6216d4464442d857240742d6842d090d1df63bc8e0d09b235622aac1e504d9147e26384808993132418f851f061a15523bcce131c1e136c6ad44c9863e0c9c42f4481890213223b9d1f720310bce14882f28ed7061c61845178b7a3d22264c4c90ed613442698e36899335cc6bc84cf1ad91206264848083ff07fc28b476b9c7a136c72044cd87c6132e263848289031dac2408d748993132426684cb1ad51dae26b84d91c711d9e2288c368a4b2fec0cf8cc4818f16fc1f480c6806b000401a809d15890abe15782350fd1123624f848d07b214923b1c199033e32ba3afc867091e21b217bc14d13ad087610e82f68eb323a424788d08e871d0c0c4818718451d0e67d818d17ad1cee68581891c211cd610182011be50dfe000838b06fe2d1a390c477042d19de33b90f88e3730e40c08d368cf319e469e46d38bda170c7988ee28d63137c3098716836f0c7c4a940159e1e000401b8a8f167e2b745068ac7247a02141a181b7002919269128ab88bff263c1e0895e8533440c3588d0f030e30e200cc0190da5031e14c91a88027040c00985ff0316031a297c0c30a5d19162b08644875f2fbc1d741038296040a1dfc319077d154e256864884ef154c13b46ed8aa2467202dc1f500b502d609580b48077012c01d46eb806646220e3c4a1038d015e064805680c716d403145d38ba61baa36ac5bf0da91b4e6018bc9032a2f7a038d15f00e22f240c48bec85e70c7c17946cf864e0c7c32746b18316063c5eb46a9a3ae35e2342c185031e2f9a25ac4b5095a1d8a32fc65f1b910bce39d82f28cbf44dc69e45978cbe21ec43f848f10f11136015835c81fb17442cb8e4f089902f607e80bc8cf32e1c11a8d388ccb0b1c1628cd48cbf197c24684931105197e4408491110d098e75886cf04c51976708914b1b91194e6bd8d410aee35ba326ccdf1a1615dc688463998f232842bb8c988c6b370c70285771bfd10ae2e286031d8a10aa0dfc01b053e06fc12446318256320a315c8b90a1a22ea2cdc59b0c5606140c58cae8b37345c66181971af1157e0688f2c8447157c7144107820e088a281c5030b3644c466f455f876e30ca04cc0011dfe02641bf8b3e8293157c50d40dd81ba11a2082c105029118b617182b88bd717ac6558be3033e34aa2f5c62d0bd62f4a316c199032633da2f5c195183d0e5628d807e86f70e541bd85eb1b8d18ae69b817f1a1d0b7e661819f17f1041e08382de8c4f023405345fd88ee125a2f5c25d1b3103ee2d585a901f5179e36182ba8b833f8405445a780d6019c23242e19de62aa20edc04503b5042601b80310211045e88e82e0817b02f408b8d7f03fe36fa2b8cd61154a15c451c4395872a0dea2c9c1311d29093e2998545049d14d61f1911d232114c62998545049911ce29b8f76889714c48b7436b8002490450e8aaf155a0dac4fd4447917e22d424788b6887724741e0890c87cf33846e882cb1b3d091612290e487370f9c1cd8c89055e363220cc67f06810f9e1cd82ad055631a21e6c191031e307a1d3c5b50bf90e6e6c38c810562374a143c28706810b9e019803700622dda172c2e705c9076e02481da870322dc1adc3c1115d0d5e0f881ed0eb902f608b80bc821304245c94333808e011465a42e7818a189a172c627019203045c442e1804e32ea16fcc3b03162f6a16cc1891a1d0a9e2058172851300040148a0115d22bdc3838abc847b2ff4663819f1abd072e2ca8652816f0b1c1658da2815302dc05440e58b3203920d8c3e707c645b207dc0fb0ce500ae275802a807f011401f40c7831e2f0a04cc037018e0262082c0c50a6902a6054810517ba067c6514149829214d20bac17f0312062c698415d97a615dc5ed414981920e0208bc20303f6080407e8d888213) (ReplayFast.packedGroup 6 0x2b1a0e0c001140a2b040e08b2084fb01ac03283ca80170f242808001070e002c82c843104fa19b44b283fb07fe293a13ec50100021ddc385827d01be232c3508b568863002c7708501119610c2005c5010ec6002c387c5fd16b1002e1718169001642943bb870f0f4d1d8e19d87628ef3424484e8a8e8edf42bc4fd4763870e14ec2a285ab0a661d0c2f182e3246e0cc482890791d8209ac06d82490ec6422426487e08ec71f343454749943a28b426d8a2e8e87001455780c915451b8607585a30226059c2024623800200dc30b8eff1dea2abc53e90df13f50fe60008037035e3bfc32086231dea28041fc8a828da72a9c0998b1680170e1c0008b17162a28140058a428d433a1c528469b80022c5c5219075150d1a2e3458001006e3b6c77f86a1156219a47824631954207dc552424b8c6248740fd8abe826b04d41258ab0871301240218a2a870f00041c3838916911a2e84b90a08cdb00045ab8b4d14a2002c508466980020d3c8314619800200dc30c866d05ba2b9c90f86e28ccb2d7c5a684d31565196e54f8aa713f61c1c55c4659878e19467fa83a2826b04d40998aa48c6348745734627808e011452e462383f607d455d457f8afe2a940938a588aff04940988a6083df240c27484ed03de21047b8890288ff17cc23f423d8afe15dc11e460183a200a22cbc38d0dc516462c881950312344a2c8ccb90306329a15fc38f071a0afa2a3c6270f3e1e2c6a243e78a8e0932152c2a50b2e0c8c3b782a483bb16441f38cef0592369a02dc1f504b2016c0ee86510cb5166e5d18dc5046a364a209c44900a6104a2c8c3e7058e0b1466740b7816e1994674449b893604c4318449b9a8e04b462f42cb988631b41658c7e888b0f8422440d99aa2166c24d40b5816a036221cc44500a21a2a121cc9d04863902218c00114a22a5c83a8b56844710e4218412984460ec41da8c2e81b303642c8812918790e2e31186011c760e2c70f463f86e607ba311c38d0c45165e47985971249189e09987a08c470e1c1c78e24872b0e54895460187120e4471145f9806600dc64a45f788be117403f43958a320e5206ec0dd068106fe07681be88af0e3422b459b89a2133c6a7441787c6105a1c0c3811179126e6ff84db1aa511561ed849b08a90a964f7919b12aa27bc4758893054a2492196c5cd06590d2e1a590cc8aab15cc8a3450986c6142228dc4e70da5089e113855483c7078c28d912a8b2f0c7418c88548a1315cc0f28508880b167420243498b6a16c446b425d8b9a0a4c36e425b84b609746cd41e183c237020a1d1c30dc2050a10ec349043a3572100c2d91a2a068c6514083810609641004273810609ca2c8c0b501b2317228fc0331eb616421afc23706bd14062ca85a92436000223ec47d090d10162ca85ab0b521012108c78322d1073610881cc892312446118cfb032634ba248c76317ce06545eb4471a06a3e12212c42508e233e40c98c2088e306540cc8bd4882b105417b819517b10fc66e58d351bfe2ebc64c83f11bcd088611090528403080432c41e19bea362c0f08b9e885b0804334440981820804204442597ca34b40cf8cac882b066417b4409846e188c23843f18b223f04238435f8192080436c4349843a1e6a17bcc251a62064c67e42f5818202ec5b7412f825204bc62242f39b86306412c8da8843b08740ba8cb1032232a216cc197033a32f210ec18302fe33f20d8c0e1177d03c6002806f209a28c477e8a10817f03c405f86a70ab902fe07884c7017e0c040bb8179219241ec00940bf81e2131c28f81b11c8235e4099821d02ca43245d88d0f017e06bc3208ef505b20ca40c48e1685b335e45d880bf2192343c70182d90e921e6411b91051b990b665d882310136020c7748c38843b35e410e83291c2e3df416c421d82fa41ec7678298836303c4353821d0362044446541b181e2087486486a7098e147c0d89227088e20544c6830d1aa633c40c48df706521a2443442ab984a33f40c38d5c836308740b284c70a3e08c40d88e011aa62e8409980bf035e190477a8fae836303c410e8165052243240a986a70362232a148c32905063b741a082b3005106c60a5851f10d202cc28f9227064e111c26381b10b7a17dc2fc8fb50df61be437e86c10d261a6c31e82910556104c1ea897311fe256c4be85011ee90aae1a784f5130d0a460e182ab00520cec5e5421d81e21a9c2638291043a05f476788cb075e3b5476e907a852343cc078421d81e21a9c263851f043a0a4441382f3139a278c17a83291efa24741928ed085eb147c41382f31382278c4e685c513ae052c2cb917b1f710bce18688cf0922231a148c21d02fa105431380770812104210ec0f10d4e232c20a8ff91daa10442de83e506aa40942f441b1936202ac3d440f18a3e12ec07841518d960aea078c4c702a2354c0788d27052205da0a8c0f102ee131c10e84c701e205e40a8851f0f4e39b417181b1104e1eb418589e313ae27341df891c83631214241842d075a40440538e8f069247da0a8c0f102ee131c0a881b11a4e354c148d0c902fe33c20a8c4c701e205440bb8e6d119608720d8c0f102ee131c0d8821da192166a0d8c51f098e03c40a88931088e0c2417b821c82a305e40bb84850906431c1f8815105c61b520a8ce9b0f3903c60788151098e06c42df81110ef1))) (q (ReplayFast.packedGroup 6 0x2e1e4800a802b1514299824900020d3c58c8af316c62b2c8f7808a8017005400581cb022200ea024c001006e026201dc00b002a072c276803b03a6007c298810d014619ca01dc0090bc2179427484eb002a116c8e1853300161514124803b00920a240e080570136191a02bc009002a116c00585430b524712024c00908c6116c0e581651fa6043404f403b8e86000401b8ab316c62c1c8398b43159604c402481fe802b0f2400580090bca17840008037069e16ac2768743210a005401d82a10572015c8b381cf20f201a4058870b02f2232c0378ab3160e28842c940b1800200dc7e9870b1442232c04ccab30b262c1a02bc743046214c40b28ee111962acc5798b0720e6183c14081311f5100ee00a800900163a6c893801d0e1603ac011c8cb09dd005600485e1001617942d584ed057600540e981d1003e081c118853100020d3c2d582bb017a42143a1803702ee1c2c28788cb0afe189c57990730dc500562d580090bca0aec299800b0a8a13b427590a9049222dc343817700ca1a7446584c50cc9002e1e480090bc200041a790850e86179401b859d0b5215142d5853309da1654005840b02ce05c424b824d1db2418400a81d31d1e073c150810b20f21a34034807501ae1a0c2bf864901623b6c129866b05ba2c0402b8ae6802b16ac2ca85a90b3a3b648308001006e0ae41448e9b224e15fc83786490046037c1a081490166094c13380570029002e00485e100020d3c84287430bca00dc2d584e909da13ac15d80bd01320fcc79f91c30076074c0e8801f040e08c4298868d014600bc06f8571234e002c51f8a5520da292a04fc11b029100ee000834f001217842f285ab057602f484285330e8615148548249013e3f4c0b9865b051200ec005906f01a6186452a85771495027e1c480810702002c0698a4a813316ac00485e5057616742d484ed09d6165424b809903a6074400f85310146167c34e80fb086e3b6204cc009092e14cc2a28249013e038c24b80990e4205ca071c59d0b5216ac2ca8fd302d23b6421b8148813f125c2ce85a90b5613b427585950b4e1a742638ed8813708cc11b89fc813313b427584970d3a05ca042c2a5165102062d5813b027d002e0958131148100262d184ed09d6002c1e3813500120214075806f01360e8c04c840520b21ddc0b2869d0ce6187c465808115662d345088d7721b1026e2d5807904260ae43704099810a059c004408580160f1c04280990016196404285010e1e002204cc65120b1021600583c70b560aec83390a9116d0026004800b0cb100260048ee10b46101400583c709da0e1c82c808501ce0e6402c8179119608fc5598b07159600143ad4085801241642d184050eee3b8400581350e86232c5ab8ab3169a06bc05f8643083e1a7c22b400980160f1c27487730a8a16ac760800b078e142c276809b01ce0e64004908902021dbc04291e905720cd43f0809914fa488417788a081332a4c21882ef04722002042c0590ede00041c3848b026a08c412781c301322ac45578a7d155a030c84e808506861b6431283530c0e1a047848451232a0da204cca9303060cd43f0405987121f7c3464009813615142d58ec100160f1c276800923d20ae419a87a7154e2a1c0c18b0c8013002c004809b02e20f1c82a8135214a042c34187df0132016431882310a8a16ac76081af0c820cd41418ef5062a1de4503409980160f1c04d80e7073241540048171214a042c34187df0d1a08c41c3813501322abc4fd80c30db1026600583c70136039c1cc9055001205c4852810b0d061f7c3468001026a00dc002809881370e1c2a285ab1d8200240058135078e14cc276874301c64224080824d0ede47a415c824b01362abc5529221153e481c551870106bd026e1c38001006e2a4c218817f010a08e404f809b1d36189424a861b0e120534381410182e20022071c00b0e860e1c0048135078e151429984ed02e209348f4824b0eea188a04fca6d09b629c2004c48b00160f1c0048eaf02e5002600583c70b560aec833809f04a2002204fc00b078e16ac15d906721521514760850101c60cd415a87e12112027c53e866905de2292071c00b078e09d42d582bb20ce42a4280850b026a08c409b80e3147219a45528087153d038e1c38001006e001483b8a930862038c08086330c5e192c1fc81fd21550fe68ef8616826f13a446b88d9118e236c46e85b7026d09461c3800b078e16ac15d90672152151429987430492092c12883f90e5e1a2a128c501156228e453e866904a10fe65498fd303021d2215ac5450b563b043d3869a84a31ca4375413f955e413c1c0409f83062a4a004c00b026a00043a1824b013e1dbc0048aaf0cd214ba04fc743070e1dd4345400984960e1c0009077152610c400483fd160a42e4804825080170f2400582b5027e168c27484ed09d60fe407586e1054240fc336840520b205943bb870b005e232c0408acb14222c6404f8ae08cdb002c0b383f889df2acc54b817f14e50fe6277800b056a00042f183f90ede4224127865b20fa1c1c21843f980160ad427785e30cb6001412785450b563b041c382e3246e0cec3d387cd0da60fe232dc24f0cb60002277c00b056a00042a285ab0b46178c336840520b23b8476088cb152e2b2c5b184ef13aa05344a5466d82e2002a218cac909b6) (q (ReplayFast.packedGroup 6 0x13e460083b31b6d07fe028804b1c6a30ec1d98e3e83f3158c2be4129825245420f9c17922fe05f20f1c56b03c507be2e6848f08a9078e2e581d909f9074e31480e683a302fc0af8794823b12fc2b680ab0239073e25086d683971f9c185889c80931b3c02441c799fe064c61341c187c2104a0dfcd1f19c6064c607409b813610f47b941b9852a18b20d8c50b089e47020d7c58f02be3e2a0c2c2ad048e149a0c1c403010104e609c86e482eb00a422582208293136c6f5414789a613446f241418ed6341a09fc29d029e3c3201cc039192e0ff461b413b9cfe06e474e9146826f342c6f382c91b6d026e04d8ea2826b04d4151830d0612201209ac949106a0c1c4694131809a3c6a095cf272289047e04d811e823b0eec3498ea682371744058410d829a0f6425b8fba821712b418f830904ca0bc437386f70ce1040e24781c681e725e4079897b11fa25cc08583250b8e24b4773811b060103ce47e897310ca0c844bd810b0b8e24b4079876d02ae131c36d40f392e625e44bd8865021a22cc25686891022047419a8337044a16d44b884c31faa3e940a5854d1e1a0934079907b0205047672a8ee50237052c7ea8970821b25ec4bc8973023621948ea86f70c22043408e8960821b25cc725810c823b47444ba411b92e63e04086c92d021723f44bc810b12c2141408688b28217124c085410d801a25da085c979063216cc8bb8976820317442de83e1010103d614b80f481f7171433784b107b6109a07bc16700250336105912280931a540664035843a012401a40f583920ae2078c5d107d6027a000c00108fd03b6000822281d700040df40e780021e5a071c0012071037e000824481b70004221408f8002023a06bc0010e29034e000811c819f000411d40b180024502051c001235d027e000856e813b000407b409b800203d204cc0010d7d024600080ec8117000421740858002152a040c0010b5d01be75691ce80db07d40fd8d7c80d316d42d888b880cb06c489a405980b22fdc0c7818b17a901667af8d7480af041c281823d0aee0f3439d4035843a00d41008175195101260c882008083052c20a403b88fa3b5a01bc829228d00d60c282d880470a4c8d0401f894e3de200ec091068d005e2b98226802b15cc0f1401180661d82005c75f10d100262ac806c800b04b428f4001801201ac03283d100020154004400180020024028804f009a00142d584e902da17942f082bb003e42a439887330e3a0f1418889ec8003005c00285a90b2a00041a791bf00120de4028804d0eda1ddc2c481f28013002c00290c3000a0cfc008870b0a661c3400580050a7615142d584ed003a178419b8009002a05ac12681cf03a63a3c288826b11963e6483981ee802b14ec2d584ed03960aec46581d3044241cc0424009800a14cc2a28249002a232c22d81cb098215740b58009163900762f2800a80231c34002800b067e00140b7816d0916113c2a285ab0a6613b412685e50576074c8548011000a06ac27487a701b612b426f86b50d6618447268ee3132e238447285b12305002e002800b002e1c34385833f000214cc2d18405000a151419b88cb16522d5c58c8b0715e60d44528816b02be28441268a97046e0bbc40040178b56002c002816d057605bc2d4859500020d3c8df83c720ce42a485281630916150c2d484970912126406d88bf04221b9c7268ee309d222ea008c5ab057642945748a43158228141578af880170cf4002400980022d94509870715990016004800500ca1ae4005803b0b56007415c91f1046213b411f82a100121784002804f010201441bf8001006e010402680110afe185c31780171dea012c1b5814902ce01247d7877709b2283200ec00b007600242f08005009e0204028837f000200dc020804d002215fc30b862f002e3f6c01a801c802f0144027804d0b5613a439c813b21521c743988733028e27b45858b210a4e2952002c0090bc200ec0058001006e0d3c2d584ed000a050402b8023057208fc10791f10c7608c484281110e1605e4465806f15662d8c5838a3101e2187c0988205002d008e002805700121c2c0058fdb0bc2000401190a500b203ac89384c508b615745098b65159a1c1c58e40598046015c0bc40238016015c002800902821c2c0b2802308b6118433f8fd321920522011ce9b0045015e00480050282178401d800b089e000401b834f0b3a16a42a285ab09d21654245840b02ce3b040b8805705420ae4291820f23e21a0c31d87df019e42142fb8663092e432402c8ed90022126419a828301b60b8430583150e8e1bf430984df00d20206040820503f22b4a040cb0b03ee2b92034c5930b21015e002800908163a6c005817102ce3ff4005803b0e32189c7ed80090bc23c3c2bf80110cb6000401b834f210a3b6c33583351de6036c2c8832505b50016004800b1ffa00ec0058739215200242f08001069e151429984e909da421400281cb0e1605dc368817d1196143c1188d631596126c57080110b71001600485e100020d3c842803b00161ce485484e909d6015c79f91c30009015e00485e100020d3c842803b00161ce4854859d0b5216ac27684eb0b2a125c34e8ed920c2001602c85ab0276000401b838101022c04563800503fa164a01dc5e5001100d6008800109d213ac1f9845b013a470c5a3906f0069) (ReplayFast.packedGroup 6 0xa440a0875d22560b942a383410626014c018805501fa0424329842301f1015601481c905820a441a08313089644ac118814100a600c406c848100aa0ab40b380c68063011c3ae82e50a8e062c02a84d109b62ebc09b80311d2d062e3ae80fd0316042407c8757022a1d3413b4109920622144cb87d313c204548a7875281fb1d7411080fd120622140ec899681fb03e407e864c80a70e2c029824481fb108425e891f1112277414781e281f303e43da810901fa4702110cccf199a33446658cd916fe0e3c2bb80310441011e02380450666001c6688cd31996336426885770fa905061608141008e0114199872f000e1344669414185821d74172834105f6151c18982ed052a0b2c02987a507e63ba40a0854705b2036402a82dd0c42199a16cc72d1ca20162165c2e70716186c76d867b0cd60b7402a88df11b623741a4889b061e3f7a14ac1670592174405f420182ce02fa0e4c4730052446c0e482e321e63e047cc82db0402059c0a980f1017d080614a85f50bc2175c0b3809f059608040a988cb01e239d416c42dba1e6057c88d41259a1e2ec47138d791c7a049429742019cb6080423c911c8307449c207818281c304e47cc817c80cb44d40708bb303160192164c2c90bea07fc0be8f990596232c89e807305b33cb414c42cb8b7a020420185e8859317d40ab84970b7a020420085e8858b48044d0405180a235648718d5c84fb09f46714187830e0fec30e418799ea306c0c38d54857f03cc4ae89a1120a21b42b4899884ff19e426b859a828335c412282bf028104b6096827e820739f437386a50205092629586f71cc21c5c356824881f715b41b380fa84b336bc6e482591849034e2f980d284bb17c412e410d863e043209dc207027509161c18244858715447ca41e180520782110c0c10859033e0678220857717bc24642b599160ffc6fd42af82a600ba152c1730bfa05f2151c1570989072e15181cb061a0c243fb42a38ffa23d4183889c8397072c44b429782720a5a144c2cb051231bc1648c4485130b1c1628c3e816f02dc144429785fe0a747ae428b834606945e642899b5a02dc67d82c91bb508361d2820c81d303a4868402da0ca00b48124287992231440ca8c4a850337dc67781a1182d09de02282770dbd09f66ee81a1181d09de08a80f884d70bdc0cbc26b0336065c5e7426b97c2068465442678bea1a5a132c8a104c7003401e42519e763a4422240d387d2034c815411f823e3dcc7cc8ff8849f08b40a98eca849b45d418f867684970f042e184a91055082e8e584931f85034e069844883733d6472a86290566058c14340ed812202740b940c798b6133c630405580aa35146a184cf1a9100f64b7896d01da2594125892b007a042c458403d92da03b41718523049624ac4658965091625ac2a8803d10c61584256831f0012182440786fb050608443608967041616c487a820b12d6446424381c302aa13cc27a850d069e25a406384c681db25b44b588fb12ce16c4145403d92d625b42a880ed116200f449585b5064e23ec125917681db093c4b5896d049a142c129856105c603b4495831d0012203c4b3852309ca16c447d831d0bda171c76382931c5e45dc37c86dd0296122c46583d50422121a076c5bf0b9e0b8c2f485f5052a06e404f90210a0e03b41a5424d91f60994495821f063a09344b585610bda171c7638e2f0df61bdc17186a30c2225b413b855104a2203c13181c304ea18b44b385ad0a9e3d4c88c846b12c5099612688fb037225b40e182519d8e1bec360911f12cd09364b588b111f63b1c37b861112da025c874824c849f25ac4b4824f0a1a259a127c9690ea623ea126c92b0497122c0ff88ca84933edc2c6831f1f0506be19e8337035d091e2558406848b0e341c88e2c81b704f406d41d181224552099c1331f7d008601081d0847f008438840f1804203c20a8c02102a108f6010839481bb008406e403b804200ea063c021018d02fe01080be847700842f3422780421062111c0210b0d08760108704842f008436d421180421b52107c0210d95082e01086c4840b0084361420180421aea0ffc0210d4d0526010869c828f0084181413180420faa07bc0210cfd01fe0108674805f0084017406b804201fa033c02108d101560a381491bcd01460288e1509b63842028c4d123c1013e1718340809b067c658404b83162fca01cce6f0c05008613e878f0f0e00843bf84990096013401c8557239d00e601c86f70c22460c7a985b300aa12543d5404d809e0152025c05500960134027c4c309f6125a026c48b092a1d143c985b30515012e2458499098a131c23b8475092a12e47e7844f0f0617ec22040218eca0084026804b0f1d01363c780f300421d9402684b300a2013c098805509163afc2f085d122163e8c1ea8e570b8e170c3a8404d8eca01343d787e30fb20f3c2e38754809b1d9402684fb0f7901363f1804ba36e00e62458054804300e43e482050eca1ebc3ec802100a900e601c8769040a1dc201cc76500ce0144025806b07e616cc3bb8493025200843e584a900721ecc23287668073014402781310ba217842f28fa3221607fc1ea87c50a3608043a58db30586378a010c3f3004201ac1ae8217007212a425187be807301ac03383f308ca0144025804d007205b407b4205892a0152100c04f0096)))) (q (q (ReplayFast.packedGroup 6 0x4ec1038662819b0cdc32780cc81bb049c0918c8481b306dc4ab40d3893e1ac2010c4950042132a068c4a90315020e0418cfa819733c46ea82c71bed030e24a84cc816b22dc01e91cb117901be03791ca816702cc68b8bf9033635e2059c6850e3502be272819c815b461c0d8919c813b1a3c32a8565015612ac75240999e5246b4793409591de00de4998931127224ec01b89351252116449b4037926e00dc49d89291272154404a800d126212a47668e6b0df624bc351919d0a16173c2de8555012200ac22d90cc812b24ec49c89290b8e00f449885b30952124c0e24037927624a42b685c712722164191893720661bec37b86a30c22025401b803d239624c201bc5cf127624e449b8551125216f400688a1061a200449886af095209c473581f90a1624bc13a80990056024422d846106ea04a401b90211d55025649d89390aa23d1c1d385b304c9024600d85e8810b142c0b3407f845640d476582ff0a8208b414e85d280ef197403340038006099a030c1b300c1019e6e48d311bba10245d240618bc2175c19e90c902d6057c0b6833f066e1ae403385a50b5a100c07781830e9e0ae41cb813b0252131c03040718f22263a030c071090a152429f865704da031c03080e7007a21a424982be80e3157426188cb00c1019e26384830aba018416280670cba014418f8471126224bc247893880cf262c4c0848f133901866f78e431c7a380c69b8bb11b9a15dc204405b906620e4247884280af018402e404b8342012a029c229012901462f580190aee01440298beb032a0572029c19f033232ca028c0190bd615dc0e380fc80370b8c00d404999e22e847028c8b1b8637fc0618203008900ee1e98480806b01fc115803b060a0eac1d6802f853a00ba00dc5f305d6177c051803509320cec19e83310bb217942f182d3098e046c06983e9051a0144029802500ae024400d8113053e410c7a48251036a0e4c27b912b230a078c75580b302ca021416f8071009209fc75487f912ae1adc37c8661059a016c61084d717e5015e2f9841702ee05f404e8fe11d0a410c134804921b613544b2818705bd014e2ef85d906620cf401a81ff00a317cc17580a308ee12540e885c1054900d6175833d066217cc2ec85df0bca028c6fe80bf00a211e401a4051867a17942ec85f305d6177c05182e906760cc42f180e300a6019c1be80771bfa02fc2f98223092a3eac0e880ad016a02bc11883c900ae01240284057820a01940838057026600cc10187d50dc502be0568f43014e021406c918103c2255c26484ad0555021634b87a71d51019e03b85f305d20214012806704d20db482180a701d9021603b815902b6038409281ea80cf01dc7d580ae80a717cc071833d0bca176417585df014637f405f82e906760cc42f18067010a032c02980dd01a2088c24a81d1089a03644b287a709761c9a06cc0d900a2072c4ab40dd87920372029c58104d207ac0de80530aaa00ac1ba40cb86da032c0ba40858be6038c15985f301c60cf42f285d905d6177c051833b0662178c6fe80bf0be6088c24a802b03a207940b980ed005211ec821822f0ab60dd404281290ae907960b4803483c301240f0402b8be60fbc01541e3a182434a009c1650025007e8e58699003d074e24791830dde1a8c3498551093a0f0481682550b160ce20e7c1cf03a62e441198b8a83a708e411b8d80839f362c6e08235173d072e19281ca83830f0c28985788037024400d80808373154c25d419d87ae16dc12e40cd9c16033460f83b71c0d065e247814d0942073c37391830b061614366846e83170f0413840cf88b6033c0e04167a30a3dfc0f28372817737e405d4141805e04c41f6413781ee0352073c0e704b1027e04f837b016e2142026c04104d601345f441338cbe04cc0d2819117d904ce605818d1a8104a62e78506824b146403d80770ae6155411e837103ca00ba084c325063e23ba07ecd331a5615dc68e40458246011207cc15f0401039e12d8c0104ae302a022c04500661cda070d123206902ee2a883a90ac6127437683c103f212bc1dd83b909ba138410180bb070a04ca067cf991ed503361da83b11839031e0cb81a3034a06745e140b1834a068c5eb409f86ee04a2041ce170342308a02ccf650c01015603a80cc80a7079c74e826e8063003c1128161066e3b2a007c029006207240238053001e0cdc0dc400f8052175c2ee800f05660d0417d82a7092d003e11285f51d82003c0404053808e00a40e482c1006217d40298291027e05f40bc81f31d46100c1f985bd08b610342ae8055058a002c1938ee905560bec2eb808080ab36ec6e68bb11c0609cc0fa8c390abe0492029c225006211cc22580290bea072419b80cf1caa40dc0af81390582014c2f0875d008e08c425a8055058a232c00583f305e60c9c6ee805d087d01566f78dbb1b9a2ec40418c38808f055c10b4031805200c4159835480630f2402c805505f60cdc02381c9052200c476785d10591011e1e48055066e016401485d5008e00c400780e080ab00a47b28f5100aa3d6202cc029044a403c88d8ec100ab1804109914480a70acc1978e58808f084c2fa809f03a500c61a082fb052217d401885d50bb6039c00780bf0dd202c44658ee90531003e23c800f092d00c614880311dd20162018c02903920b0402382310896) (q (ReplayFast.packedGroup 6 0x29c06a8fd300ea3d9412040379dba024c773830101163e0401b8291010201e47388e8100ea3d0c39540799dba0c4c0498301029e3e0404f8229002a012c0518f990232026403c82091e860e6a01bc3131eca024c7738301029e054c76e8435006e1664098808b02d205947f0841b11961aa2051c43b064a278c1e089ba81273b9c049409f91da0c9444e409386260cfc7c08301036605840708175207a020404584c50e55022e4d5808a81031fe4192884480ff006c1a040778782043c37d86a30d260c94256856104aa0474055825f0a420ef40ea82a901a1005e00b832a80c715441e0824680c30f042b186930d460ee47a5919c8097012c05140598b32026a028c7ef0f6220ba025c09f00962f3c0c78cbc809b014400a403b818e0132013c5f5004e020402c85e50bba01841a0832905f641ec01d800f028e01da030c225066e40dc0b082fd02e90166013808100c243cc02c833700c640da02cc02700b20ca47744059804e020404982251eb23d941a085a100360ba404c806700b205a405f4061804e020403082fb02be01fa040c283220901fe1a082e902ca0162030c0271dba3ba201dc5d70bba0202013c0b306620cd40a98157004e43cc07a816501e2130c0e4402781660cd40ab82fb06620cdc2fa807f02d2059401d80610bba01dc013403b81660cd419b82fb00fe02940b2816902ae04fc2fa80bf0202232c1518299023201ec1b0803b12ca12d4121407f82ae01fa059c0b3067e0a8c01840b381663d642d08f6502a6055c05b80670bca117422f8226816f157426180a281673d642fa806105460a7409581191d9e093c03290488147028c15540b1827246b47ae40278532009c22340a389fe1492024c5dd009242c40bc81771fc2432421b80b2809304f402480a280273e640094083810602c461c819f1a1d0286140828b19e2067c60c409f809606440d28bc48117278c25089da810f128408181de80ff1314007407d801a005203bc08b098500861f1802080d716f4061845b2381019e262843880cb0a7414d83730de900be14d802e80c705840ba40618bba026a02ec3c109560eea02ac21500a901667a8805880b70c7c124404b8346012a024c5f31195005600a899e806f3d941a28e9100fe053c15740159316005425b89030d6e1bdc308899d2366264200ac037002a260201bc049006e240a024c99f1206193c149898100c2016c061814b03723bbc37b8e6105f214a471789811206171c02d805d009221aa02dc98100b625ac1f485d108b6125420885171f3209ea030c05b12d501764ce88bd00c624da02dc99f13162674481805b095a16cc249831f11220b0c4ce405b9206016c4cf899d1316171c20e898080b7005404a40578b7a116c1f085d11e7e3cec075817107cd01267c083e3092a04442658e6902aa08142638116808306b42c94033808200cc60c818d1bed01066a68bf1034a354a019c19122e100a648289a1085203ca013c3af003b2f2c1568064802b07fc0ab887d042d0046156801100ae114c30240118066164a000c0010989001e6788df70312354a002c3c112b9000e86181b3028a001403581f108ca0fcc19b8061067e0cf4001816302de1254260855d0bc20fc400e800712060c943be400780ce37da001c1b3028a00140358041066e0cfc0018269040e083423285bd00c200540a180e31f92411426380070aba07c41f9833d089e1bfc00e8903132e032c008830102c2002a008c1ab026a1e9c4ab80cd01b2034c3ac856712820934411400380820184002814508ca06cc03584c7000e157419f81f107e60cf4001820d040e00747b98061000a051423281b300d6001c2ae81f107e60cdc19f833d004e058439580110052016a013c027050e021c02e8d8e804f377460981991a45007631a875700ba18e2005c72b002200a4323400380820184002814508ca131c003855d067e0cdc19e80e71ee6000c00580108007001419e8337098e01840a28465036601ac003855d008216f47b985d70bc20cfc073800300ee039473b85070aea086400e80df014e009c024407781020f941ba85070093002c04f400380062cb2020c06101d1001e2de8534800b0cdc030833f067a0df41d2839d072e1184002816102c6172426381b9007a00444658155223a08ec05e8041056a001c6de8cdf18f2049c0c2404196f62eb45d4857b1705001e00380c1046e1b6405080dd0c4a312c6888ceb0cfa3412008cbb11c2e37346f78d0f193a1dec7014005867e0e841cb839d074a0df419b8061067a004400282531ee63f840ed81b9098e17e402885eb00320a1c02080c90e6a04b46914005802205bc230833d066e0e841cb839d074a018483d80491ee60cfc0ed837d00fa124402885eb0032032403b835703da240c14481dd064a06fc002805d07fe34a203bd1470a7e43dc4654049802241ec0b78461067a0cdc19f83a1072e0e9403e8049228e14f406d877d0bd501260d58fc903da012405b8051138e27bc24989e08023131c00840499206247c48789170416249a008c33d066e118419f8061074a0e841ce80ef0be6036c0a880bd037208741be83f1002201dc3be831f0d5d00460038ba11bf6349c6458dc3009233c4060801101fe0982077c49702f503b60768109120d03b618b8094808f1264023855c81c70cf40a2820d056e) (ReplayFast.packedGroup 6 0x26a2001c0030012001400091cf0dee18448c1848b0c8a005c00383350016004c2fa88cb001a111c2de830d0c8e0064261811f017e003c2f2907b0022007200cc5bd0ba2033a00bc0050002000c004815703fe08fc10b848b007a12648bb806f11fd00262d9826300d100160028095000600242828017116a22bc2b68319116e463c37b86110032398437d86a30d2612a400a835b0dda142c00d806b0296008c717852d10920ee41b185550c55006605a8002802f001404a80030012141400b84b3115d005e00480951dde1bf430986f71d7a1bec35186930006001423385050e3e1c8c45b8447115e02ec00a4009800a02540018899021623fa002c003000a23fc2df801505c601f42a8803d0d8e124c15e86ef0de203cc3518613015a23e2002c07d012a0c6414985c7000617b401e85b3000a124c00a8eb10df2002436e84e5130d002604a8003007a001424982e30a46232c18c80150ac2002440a82110b8e3ac437d86c10aa2122c2d983d507ae0fd424380f3029605544c38e2f0e2613c443480851311001600185b3012a0c648bb80148007263448280170b8e0054002802f1d62260c45f86f908da0a3c330803d0b7a000c0108013000e21b400c80250b9e17444cc863701e5009619885e88033142c88880188043241400b88bf130611b401e85c71d621bdc14780950b7a260c24f8905002e017c1df805b1f7603cc24583d51ed63e64262912e802f000418c8094800b00544c68905005e22fc00b8021133200144ae85d1051e444403b802510da3b9c04a4025863212a476686fb0d46467428586f90cc21a4c2b085c700ee21b42b98f7f230a01841b181d50a5a0ef416881930d9100864c6911113261434125895c802f00bc45f80f3002e2664019803d0b7a000c01040178b9e26348da86f9005e22fc2f989050bda264c19683d507ae00f42de8495047e000c28b87410121000e017844f002e118c230845b0006263407991b50dfa18f437b8e610df2198425288bf0f0a1e042b08905051e00944cc802b130608fc04a8319018600a416781151ef6052c1ee83df05aa0b5c21581a70352075c3648365035a0224306402b81f62572012c90501e622fc2f6802b13060f6c012402b8b9e24144c680f3094a22fc11f809500560c64811881b01ee030c03f811502920cac284842a802f263401788bf0bda00f401a8999002e03cc8da83d70df22414012c32d1325005e45f803d0b7626342b080171196260c1ec849f0e7a241200bc98d12ba12a400285cf0be6035c8d4845d08be113c2b089050b8e399401c81ab091607fc0f981770056009409b8fe10292005c03f4035805e22fc01e803301e617444c688bf007a16ec2e18905051e0aec4c185f301ae113c04d84ad021e3e3437e8613006a00f4227898d12ba0f24002918709160fdc0f98fe1073d00d60d5800509c500ce2e184e7131a17b48da83d70dee46c4482402f920a00bc28582e3001a16fc150803310da44444c985130a2a14344cc85cf0bd2113c76386fd0c261bec35185c7131a00f43c2878112ba0f2400284a9079e07e48c384e3130609e424581ab0b2607fc0248ce5012a05fc71740339f02025486e86f70df20a4c2e3802f0a160b8c291800d007a16fc2f6899309ca16dc28680af021a1b744cc80f313060f542e78f452382059c018c4331f5500be4c69111120a00bc482886d06460062017cf81012a0c6400cc0d112b90016002898c80270ca40034011a0f6004a005c337000f006401880190002001c027824f02ae3d941a080270bb23ca42f185e50016019c26080471aba37dc6e48d9519fa385470c80c503f60e4407c8c9105620112003c0191eca00447c082fd1ea24414116800701e2456c05b4011805e3d9400c8001004e44340ab84c5096a012c0198d5d184a36543728f291f3242c402180b9024237746488e1503fa0042018c00102720cf40ab816302be06bc87684c5014209f421f8083055a111a017ce8100330c041278031238e0a5c01d8019006a131200cc301049e00c48e3833f052e00640d982ff053a00bc7c5822b1caa00040b6816f05ea00dc1a282e70376073c01d84c70c7e10cc1b7803f00da10941e5812f0bd60d642cb403780620a5c180824f238e00ec19f8ecb0a920bfc2d6802f069a00dc02684c5092a409a01bcecb0a92093c01882ff0b5a00bc1a681b3230100c676585410a720bfc14e83011caa17d4018817320f602a408c8073011d00c67658f9900a602a2005c1cd221a0d02003cf290dca1cfc1a0400180021aac4378321120d000677384c50002001c1808313067e3a040254001800e0a1476e85a10b320c4c180833b045217d400580590dca01ec2f4800102a6019428e400186021b9403d8301050608a4722855b0ae60002005cecf1f89001e01b8edd051a0c4c7b28301000e3e041148157002a002c1a08027013207342f289bf008e02fc24581690e561fe419280510e4a20dc41e85b503de025a005cf65060208a402a80311f0206cc070903d060205840b1815f045202c40ab82e9096a002a02ad0ed048100de77384c4800f3b9c04983130602001c01b8ecf016d001e03a809306263b9c18080270102022c01b8ecf098601e402a8f811dba001c7a1833b03d100de77384c5006d01e6189809306023a041a0407586260c04013808d0452))) (q (ReplayFast.packedGroup 3 0x2614162814d000a021c01e8309001a2302004c003131e005404a886f06361af4460800d007a472c37886130dce39cc37786a300e20b8c2df8197130a159410f85510f121e34483832b003e008c079814b0236083c4ca849912be17fc1e481c1013a13846ec81f70081001e031818100b900162a88ea08003004c0008003131d00060038003000a00044c2890702ae08fc10b803d093200542b291cb0dde1b9c34986a312be17fc05586ed013a0ef428581d503b20d8c094899a800b001c0028003103a000c00488c10b6a257c0e980148013009c88d4007800621ba002c0030942123c10d895e8007005400b8003095a) (q (ReplayFast.packedGroup 2 0x1544001898f00120a0c07689070016230418485b51e7a0bc4379814b0d22006c294852d000e01c486a80c300d614dc7f8802d00ad001e001800712bd002e1418003131e16fc00682e301ea148c01e8071132a084400f80f307d2174488c81c31e1243c4285850d069e02444cd855500620502002c003131e) (ReplayFast.packedGroup 1 0x626840008095002a000c002881d000e2304006803d00e216cc7758906800f000c2da8615120d001604a8015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21875 : (runProg 6 (evenMask 217) (s21875,get4 s21875 0) p21875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h112 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have good : Claims4 f s21875 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5103 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),Z5982,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2163,Z6968,Z2163,Z2163⟩,⟨Z3183,(R Z7760 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z175,(R Z5285 u112 112),Z175,Z175⟩,⟨(R Z1208 u32 32),Z6242,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2342,Z7122,Z2342,Z2342⟩,Z3620⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5449 u38 38) u91 91) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),Z6510,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2658,Z7269,Z2658,Z2658⟩,Z4127⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5683 u38 38) u102 102) u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1825 4),Z6752,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2916 57),Z7503,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4505 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5142 u103 103) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),Z6050,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2194,Z7004,Z2194,Z2194⟩,⟨Z3359,Z7805,Z3359,Z3359⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z5328 u38 38) u102 102),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1288,Z6298,Z1288,Z1288⟩,⟨(R u15 Z2405 15),Z7170,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3729⟩,⟨⟨Z546,(R (R (R Z5498 u91 91) u114 114) u127 127),Z546,Z546⟩,⟨(R u15 Z1570 15),(R Z6562 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2724 53),Z7347,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4266 u38 38) u102 102)⟩,⟨⟨(R u15 Z723 15),(R (R (R (R Z5707 u38 38) u102 102) u126 126) u127 127),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1862 68),(R Z6845 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2938 121),Z7582,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4536 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5186 u127 127),Z88,Z88⟩,⟨Z1115,Z6126,Z1115,Z1115⟩,⟨Z2234,Z7041,Z2234,Z2234⟩,⟨Z3470,Z7843,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5362 u38 38) u102 102) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1340 u94 94),(R Z6362 u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7197,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3780⟩,⟨⟨(R u68 Z587 68),(R (R Z5538 u103 103) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6634,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u117 Z2745 117),Z7431,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R (R Z4324 u38 38) u91 91) u102 102)⟩,⟨⟨Z859,(R (R Z5772 u112 112) u126 126),Z859,Z859⟩,⟨Z2038,Z6899,Z2038,Z2038⟩,⟨(R u121 Z2982 121),(R Z7643 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5234 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1160,Z6190,Z1160,Z1160⟩,⟨(R u124 Z2282 124),Z7079,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3575⟩,⟨⟨(R u1 Z389 1),(R Z5403 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),Z6434,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2478 u64 64),(R Z7238 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3861⟩,⟨⟨(R u78 Z680 78),(R (R Z5663 u38 38) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6692,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2808 53),Z7461,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4393 u112 112)⟩,⟨⟨Z942,(R (R (R Z5849 u112 112) u120 120) u127 127),Z942,Z942⟩,⟨(R u121 Z2112 121),Z6923,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7712,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5111 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z5998,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2173,Z6978,Z2173,Z2173⟩,⟨(R Z3235 u64 64),Z7778,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z5297 u112 112) u127 127),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u96 Z1222 96),(R Z6256 u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2347,(R Z7131 u94 94),Z2347,Z2347⟩,Z3645⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5457 u91 91) u103 103) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1507,Z6524,Z1507,Z1507⟩,⟨Z2665,Z7279,Z2665,Z2665⟩,Z4159⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5688 u38 38) u102 102) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1833 4),Z6787,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2922 57),Z7520,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4509 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5150 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z6070,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2212,Z7009,Z2212,Z2212⟩,⟨Z3378,Z7819,Z3378,Z3378⟩⟩,⟨⟨Z281,(R Z5333 u112 112),Z281,Z281⟩,⟨Z1296,Z6314,Z1296,Z1296⟩,⟨Z2409,Z7179,Z2409,Z2409⟩,Z3737⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),Z6586,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2729 53),Z7362,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4275⟩,⟨⟨(R u15 Z731 15),(R (R Z5725 u103 103) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u53 Z1885 53),Z6860,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2942 121),(R Z7594 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5196 u38 38) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1124 u94 94),Z6142,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,Z7048,Z2239,Z2239⟩,Z3491⟩,⟨⟨(R u4 Z353 4),(R Z5376 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z6382,Z1349,Z1349⟩,⟨Z2455,Z7212,Z2455,Z2455⟩,Z3799⟩,⟨⟨Z595,(R Z5564 u126 126),Z595,Z595⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2751 117),Z7441,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4334 u91 91)⟩,⟨⟨Z895,(R Z5789 u112 112),Z895,Z895⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),Z6905,(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7657,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5251 u38 38) u102 102) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,Z6202,Z1176,Z1176⟩,⟨Z2299,Z7089,Z2299,Z2299⟩,Z3583⟩,⟨⟨(R u65 Z415 65),(R (R Z5413 u120 120) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z6454 u94 94),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7244,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3874⟩,⟨⟨(R u78 Z687 78),(R (R Z5667 u38 38) u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1787,Z6713,Z1787,Z1787⟩,⟨(R u53 Z2818 53),Z7472,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4476 u38 38) u102 102)⟩,⟨⟨Z966,(R (R (R Z5862 u114 114) u126 126) u127 127),Z966,Z966⟩,⟨(R u121 Z2121 121),Z6929,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3102 124),Z7721,(R u124 Z3102 124),(R u124 Z3102 124)⟩,(R (R Z5076 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5129 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z6014,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2180,Z6986,Z2180,Z2180⟩,⟨Z3331,Z7784,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z5308 u120 120) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z6272,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2354,Z7142,Z2354,Z2354⟩,Z3682⟩,⟨⟨(R u78 Z485 78),(R Z5473 u91 91),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6538 u94 94),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2672,Z7290,Z2672,Z2672⟩,(R Z4188 u127 127)⟩,⟨⟨(R u15 Z715 15),(R (R (R (R Z5694 u38 38) u102 102) u114 114) u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1838 4),Z6820,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2930 121),Z7531,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4514 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5165 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z6086,Z1076,Z1076⟩,⟨Z2217,Z7022,Z2217,Z2217⟩,⟨Z3415,Z7825,Z3415,Z3415⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5353 u38 38) u102 102),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1305,Z6330,Z1305,Z1305⟩,⟨Z2413,Z7185,Z2413,Z2413⟩,Z3756⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5525 u38 38) u102 102) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6602,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u117 Z2737 117),Z7367,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4292 u114 114)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1982,Z6878,Z1982,Z1982⟩,⟨(R u57 Z2951 57),Z7603,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4590⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5211 u91 91) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1128 u94 94),Z6154,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z7065,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R u68 Z367 68),(R Z5393 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,Z6402,Z1367,Z1367⟩,⟨Z2461,Z7221,Z2461,Z2461⟩,Z3827⟩,⟨⟨(R u78 Z632 78),(R (R Z5576 u114 114) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1734 u38 38),Z6662,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2755 53),(R Z7448 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4352 u91 91)⟩,⟨⟨(R Z914 u114 114),(R Z5802 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6910,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7688 u94 94),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5261 u103 103) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z6214,Z1180,Z1180⟩,⟨Z2319,Z7101,Z2319,Z2319⟩,Z3591⟩,⟨⟨(R u65 Z424 65),(R (R Z5424 u91 91) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,Z6474,Z1469,Z1469⟩,⟨Z2581,(R Z7254 u94 94),Z2581,Z2581⟩,Z3878⟩,⟨⟨(R u78 Z696 78),(R (R Z5672 u38 38) u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1794,Z6725,Z1794,Z1794⟩,⟨(R u53 Z2822 53),Z7477,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4484 u38 38) u102 102)⟩,⟨⟨Z970,Z5895,Z970,Z970⟩,⟨(R u121 Z2128 121),(R Z6936 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7728,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5134 u38 38) u102 102) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z6034,Z1018,Z1018⟩,⟨Z2186,(R Z6998 u94 94),Z2186,Z2186⟩,⟨Z3352,Z7794,Z3352,Z3352⟩⟩,⟨⟨Z225,(R (R (R Z5315 u38 38) u91 91) u102 102),Z225,Z225⟩,⟨(R u121 Z1271 121),Z6280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z7160,Z2401,Z2401⟩,Z3718⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5483 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,(R Z6554 u94 94),Z1566,Z1566⟩,⟨(R u124 Z2700 124),Z7304,(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5700 u38 38) u102 102) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1854 68),Z6827,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2934 121),Z7574,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5174 u112 112) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z6110,Z1093,Z1093⟩,⟨Z2223,Z7031,Z2223,Z2223⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5357 u38 38) u102 102) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u94 94),Z6342,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3763⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5530 u38 38) u102 102) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),Z6618,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2741 117),Z7402,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5745 u103 103) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1998,(R Z6891 u94 94),Z1998,Z1998⟩,⟨(R u57 Z2955 57),Z7621,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5223 u38 38) u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z6174,Z1135,Z1135⟩,⟨(R Z2268 u60 60),Z7074,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3546⟩,⟨⟨(R u68 Z378 68),(R Z5398 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1415 u32 32),Z6418,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2469,Z7225,Z2469,Z2469⟩,Z3833⟩,⟨⟨Z644,(R (R (R Z5655 u38 38) u102 102) u103 103),Z644,Z644⟩,⟨Z1740,Z6678,Z1740,Z1740⟩,⟨(R u53 Z2762 53),Z7456,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z935,(R (R Z5822 u112 112) u127 127),Z935,Z935⟩,⟨(R u57 Z2089 57),Z6914,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7699,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩,(R (R Z4668 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5269,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1192,Z6224,Z1192,Z1192⟩,⟨Z2328,Z7115,Z2328,Z2328⟩,Z3599⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1473,(R Z6494 u94 94),Z1473,Z1473⟩,⟨Z2623,Z7260,Z2623,Z2623⟩,Z3883⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z5678 u38 38) u102 102) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1815,Z6742,Z1815,Z1815⟩,⟨(R Z2880 u64 64),Z7483,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R (R Z4490 u38 38) u102 102) u114 114)⟩,⟨⟨(R u4 Z980 4),Z5966,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2145,Z6942,Z2145,Z2145⟩,⟨Z3178,(R Z7739 u94 94),Z3178,Z3178⟩,(R (R (R Z5090 u38 38) u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5104 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z5986,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2166,Z6973,Z2166,Z2166⟩,⟨(R Z3232 u64 64),(R Z7763 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z5290 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1210 96),Z6246,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2344,Z7124,Z2344,Z2344⟩,Z3635⟩,⟨⟨(R Z462 u14 14),(R (R (R (R Z5450 u38 38) u91 91) u102 102) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1498 u94 94),Z6512,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2660,Z7274,Z2660,Z2660⟩,Z4135⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5685 u38 38) u102 102) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1827 4),Z6761,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2917 57),Z7509,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4506 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5144 u103 103) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z6054,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2196,Z7005,Z2196,Z2196⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z262 78),(R Z5329 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1290,Z6302,Z1290,Z1290⟩,⟨Z2406,Z7173,Z2406,Z2406⟩,Z3732⟩,⟨⟨(R u4 Z548 4),(R (R Z5502 u91 91) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,Z6570,Z1571,Z1571⟩,⟨(R u53 Z2725 53),Z7350,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4267 u38 38) u102 102)⟩,⟨⟨(R u15 Z724 15),(R Z5717 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1863 68),Z6851,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2939 121),Z7584,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4538 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5188 u120 120) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R Z6130 u94 94),Z1118,Z1118⟩,⟨Z2236,Z7042,Z2236,Z2236⟩,⟨Z3471,Z7849,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z347 4),(R Z5365 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,Z6370,Z1343,Z1343⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7198,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3786⟩,⟨⟨(R u68 Z589 68),(R Z5544 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z6638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2747 117),Z7438,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨Z864,(R (R Z5773 u112 112) u127 127),Z864,Z864⟩,⟨Z2047,Z6901,Z2047,Z2047⟩,⟨(R u57 Z3010 57),(R Z7649 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5248 u38 38) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z6194 u94 94),Z1161,Z1161⟩,⟨(R u124 Z2284 124),Z7080,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3579⟩,⟨⟨(R u1 Z392 1),(R (R Z5407 u114 114) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6440,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R Z2479 u64 64),Z7239,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3866⟩,⟨⟨(R u78 Z682 78),(R (R Z5664 u38 38) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1765,Z6694,Z1765,Z1765⟩,⟨(R u53 Z2809 53),Z7466,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4414 u126 126)⟩,⟨⟨Z950,(R (R (R Z5852 u112 112) u126 126) u127 127),Z950,Z950⟩,⟨(R u121 Z2115 121),Z6926,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7715,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩,(R (R Z4732 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5114 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z6002,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2175,Z6979,Z2175,Z2175⟩,⟨Z3237,Z7779,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z5302 u114 114) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u120 120),Z6262,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2348,(R Z7134 u94 94),Z2348,Z2348⟩,Z3649⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1509,Z6526,Z1509,Z1509⟩,⟨Z2666,Z7280,Z2666,Z2666⟩,(R Z4175 u120 120)⟩,⟨⟨(R u15 Z712 15),(R (R (R (R Z5689 u38 38) u102 102) u112 112) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1834 4),Z6797,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2926 57),(R Z7522 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z4510 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5155 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z6074,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2214,Z7010,Z2214,Z2214⟩,⟨Z3380,Z7820,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z301 15),(R Z5336 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1299,Z6318,Z1299,Z1299⟩,⟨(R u15 Z2410 15),Z7182,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3738⟩,⟨⟨(R u4 Z557 4),(R (R Z5522 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6588,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u53 Z2731 53),Z7364,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4282⟩,⟨⟨Z758,(R (R Z5730 u103 103) u126 126),Z758,Z758⟩,⟨(R u117 Z1914 117),Z6861,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2943 121),(R Z7595 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5207 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z6146,Z1125,Z1125⟩,⟨Z2240,Z7050,Z2240,Z2240⟩,Z3493⟩,⟨⟨(R u68 Z361 68),(R Z5378 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,Z6386,Z1358,Z1358⟩,⟨Z2456,Z7215,Z2456,Z2456⟩,Z3806⟩,⟨⟨Z599,(R (R Z5566 u112 112) u114 114),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2752 117),Z7442,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4340 u91 91)⟩,⟨⟨Z901,(R Z5795 u127 127),Z901,Z901⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6906,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z3014 57),Z7675,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5254 u38 38) u102 102) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,Z6206,Z1177,Z1177⟩,⟨Z2304,Z7092,Z2304,Z2304⟩,Z3585⟩,⟨⟨(R u65 Z418 65),(R (R Z5414 u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6462,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7245,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3875⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5668 u38 38) u102 102) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨(R u53 Z2819 53),Z7474,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R Z967 u91 91),(R (R Z5865 u120 120) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2123 121),Z6930,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7724,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z5077 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5130 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z6018,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2183,Z6989,Z2183,Z2183⟩,⟨Z3337,Z7787,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z5309 u120 120) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),Z6274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2360,Z7143,Z2360,Z2360⟩,Z3684⟩,⟨⟨Z490,(R Z5476 u91 91),Z490,Z490⟩,⟨Z1553,(R Z6542 u94 94),Z1553,Z1553⟩,⟨Z2678,Z7296,Z2678,Z2678⟩,(R Z4196 u91 91)⟩,⟨⟨(R u15 Z716 15),(R (R (R (R Z5696 u38 38) u102 102) u114 114) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1848 68),Z6821,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2931 121),Z7534,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4516 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5168 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,Z6092,Z1087,Z1087⟩,⟨Z2220,Z7023,Z2220,Z2220⟩,⟨Z3417,Z7827,Z3417,Z3417⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5354 u38 38) u102 102),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1316,Z6334,Z1316,Z1316⟩,⟨Z2415,Z7186,Z2415,Z2415⟩,Z3758⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5526 u38 38) u102 102) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),Z6606,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 Z2738 117),Z7368,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4296⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1984,Z6884,Z1984,Z1984⟩,⟨(R u57 Z2952 57),Z7615,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4592⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5215 u91 91) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,Z6160,Z1129,Z1129⟩,⟨Z2253,Z7066,Z2253,Z2253⟩,Z3505⟩,⟨⟨(R u68 Z371 68),(R Z5395 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z6406,Z1394,Z1394⟩,⟨Z2463,Z7222,Z2463,Z2463⟩,Z3828⟩,⟨⟨(R u78 Z633 78),(R (R Z5582 u120 120) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1735 u38 38),Z6664,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2757 53),(R Z7450 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R Z915 u114 114),(R (R Z5812 u120 120) u126 126),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6911,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z7691 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4657 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5262 u103 103) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z6218,Z1181,Z1181⟩,⟨Z2321,Z7105,Z2321,Z2321⟩,Z3593⟩,⟨⟨(R u65 Z427 65),(R (R Z5427 u91 91) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1470,Z6478,Z1470,Z1470⟩,⟨Z2582,(R Z7255 u94 94),Z2582,Z2582⟩,Z3880⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5673 u38 38) u102 102) u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1805,Z6733,Z1805,Z1805⟩,⟨(R u117 Z2845 117),Z7479,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R (R Z4486 u38 38) u102 102) u112 112)⟩,⟨⟨(R u4 Z973 4),Z5954,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7730,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5136 u38 38) u102 102) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z6038,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2187,Z7001,Z2187,Z2187⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z5320 u91 91) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1279 121),Z6284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z7161,Z2402,Z2402⟩,Z3719⟩,⟨⟨(R Z543 u91 91),(R (R Z5487 u91 91) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u15 Z1567 15),(R Z6556 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u124 Z2701 124),Z7330,(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5701 u38 38) u102 102) u127 127),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1857 68),Z6833,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2935 121),Z7575,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5176 u112 112) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,Z6114,Z1103,Z1103⟩,⟨Z2224,Z7034,Z2224,Z2224⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5358 u38 38) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u94 94),Z6350,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u15 Z2419 15),(R Z7192 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3775⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5531 u38 38) u102 102) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6620,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2742 117),Z7421,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4312 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2001,Z6892,Z2001,Z2001⟩,⟨(R u57 Z2956 57),Z7627,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5228 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,Z6178,Z1137,Z1137⟩,⟨(R u124 Z2271 124),Z7076,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3547⟩,⟨⟨(R u68 Z379 68),(R (R Z5399 u112 112) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6422,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2472,Z7227,Z2472,Z2472⟩,Z3835⟩,⟨⟨Z645,(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),Z645,Z645⟩,⟨(R (R Z1761 u102 102) u114 114),Z6680,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126),Z7457,(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126),(R (R (R (R Z2805 u102 102) u114 114) u120 120) u126 126)⟩,(R (R Z4374 u38 38) u102 102)⟩,⟨⟨Z938,(R (R Z5837 u126 126) u127 127),Z938,Z938⟩,⟨(R u57 Z2095 57),Z6915,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7701,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5270 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),Z6226,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2330,Z7116,Z2330,Z2330⟩,Z3601⟩,⟨⟨Z436,(R (R (R Z5444 u38 38) u91 91) u102 102),Z436,Z436⟩,⟨Z1485,Z6498,Z1485,Z1485⟩,⟨Z2635,Z7261,Z2635,Z2635⟩,Z3884⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z5679 u38 38) u102 102) u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1817 u103 103),Z6745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2881 u64 64),Z7486,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z4498 u38 38) u102 102) u120 120)⟩,⟨⟨(R u4 Z982 4),Z5970,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2147,Z6943,Z2147,Z2147⟩,⟨(R Z3179 u64 64),(R Z7745 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z5095 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5107,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z5990 u94 94),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2167,Z6976,Z2167,Z2167⟩,⟨(R Z3233 u64 64),(R Z7766 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z5294 u112 112) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),Z6250,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2345,Z7125,Z2345,Z2345⟩,Z3637⟩,⟨⟨Z464,(R (R (R (R Z5452 u38 38) u91 91) u102 102) u126 126),Z464,Z464⟩,⟨Z1499,Z6514,Z1499,Z1499⟩,⟨Z2661,Z7275,Z2661,Z2661⟩,(R (R Z4142 u38 38) u102 102)⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5686 u38 38) u102 102) u127 127),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1828 4),Z6781,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2918 57),Z7510,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4507 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5146 u103 103) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z6058,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2198,Z7006,Z2198,Z2198⟩,⟨Z3375,Z7810,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z268 78),Z5330,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1293,Z6306,Z1293,Z1293⟩,⟨Z2407,Z7176,Z2407,Z2407⟩,Z3733⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1572 15),Z6578,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2726 53),Z7351,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4268 u38 38) u102 102)⟩,⟨⟨(R u15 Z725 15),(R (R Z5718 u103 103) u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1864 68),Z6853,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2940 121),Z7586,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4548 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5192 u126 126) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,Z6136,Z1121,Z1121⟩,⟨Z2237,Z7044,Z2237,Z2237⟩,Z3488⟩,⟨⟨(R u4 Z351 4),(R (R Z5371 u103 103) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z6374,Z1346,Z1346⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z7199,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,Z3787⟩,⟨⟨(R u68 Z590 68),(R Z5552 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),Z6644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),Z7439,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z882,(R (R Z5784 u120 120) u126 126),Z882,Z882⟩,⟨(R Z2052 u38 38),Z6902,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3011 57),Z7655,(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4632⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5249 u38 38) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,(R Z6196 u94 94),Z1163,Z1163⟩,⟨(R Z2290 u112 112),(R Z7085 u94 94),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3581⟩,⟨⟨(R u1 Z395 1),(R Z5410 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u124 Z1435 124),Z6442,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7242,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3868⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5665 u38 38) u102 102) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1773,Z6702,Z1773,Z1773⟩,⟨(R u53 Z2810 53),Z7470,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R (R Z4472 u38 38) u102 102) u103 103)⟩,⟨⟨Z956,(R (R Z5855 u114 114) u126 126),Z956,Z956⟩,⟨(R u121 Z2117 121),Z6927,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7718,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z6006,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2177,Z6980,Z2177,Z2177⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z206 65),(R Z5303 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z6266,Z1235,Z1235⟩,⟨Z2349,(R Z7135 u94 94),Z2349,Z2349⟩,Z3651⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1518,(R Z6534 u94 94),Z1518,Z1518⟩,⟨Z2667,Z7284,Z2667,Z2667⟩,(R Z4182 u126 126)⟩,⟨⟨(R u15 Z713 15),(R (R (R (R Z5691 u38 38) u102 102) u112 112) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1836 4),Z6803,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2928 57),(R Z7525 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R Z4511 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5158 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z6078,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2215,Z7013,Z2215,Z2215⟩,⟨Z3412,Z7821,Z3412,Z3412⟩⟩,⟨⟨(R Z328 u79 79),(R Z5339 u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1300,Z6322,Z1300,Z1300⟩,⟨(R u15 Z2411 15),Z7183,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3739⟩,⟨⟨(R u4 Z560 4),(R (R Z5523 u38 38) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1637 96),Z6592,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2735 53),Z7365,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4285 u112 112)⟩,⟨⟨(R u15 Z767 15),(R (R Z5731 u103 103) u127 127),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 Z1917 117),Z6866,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2944 121),Z7601,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4582 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5208 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1126 u94 94),Z6148,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z7051,Z2241,Z2241⟩,Z3495⟩,⟨⟨(R u68 Z365 68),(R Z5383 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z6390,Z1363,Z1363⟩,⟨Z2458,Z7216,Z2458,Z2458⟩,Z3823⟩,⟨⟨(R u15 Z615 15),(R (R Z5570 u112 112) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,Z6658,Z1706,Z1706⟩,⟨Z2753,(R Z7444 u94 94),Z2753,Z2753⟩,(R (R Z4341 u91 91) u112 112)⟩,⟨⟨Z911,(R (R Z5800 u112 112) u126 126),Z911,Z911⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z6907 u94 94),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z3015 57),Z7682,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4651 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5256 u38 38) u102 102) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,Z6210,Z1178,Z1178⟩,⟨Z2316,Z7096,Z2316,Z2316⟩,Z3586⟩,⟨⟨(R u65 Z421 65),(R (R Z5417 u126 126) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z6466,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7246,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3876⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5670 u38 38) u102 102) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1789,Z6719,Z1789,Z1789⟩,⟨(R u53 Z2820 53),Z7475,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R Z968 u91 91),(R (R Z5868 u126 126) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5131 u38 38) u102 102) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z6020,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2184,Z6990,Z2184,Z2184⟩,⟨Z3341,Z7788,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z5312 u126 126) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),Z6276,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u78 Z2381 78),Z7149,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3691⟩,⟨⟨(R u15 Z512 15),(R (R Z5477 u91 91) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1564,(R Z6546 u94 94),Z1564,Z1564⟩,⟨Z2679,Z7298,Z2679,Z2679⟩,(R (R Z4206 u38 38) u102 102)⟩,⟨⟨(R u15 Z717 15),(R (R (R (R Z5697 u38 38) u102 102) u114 114) u127 127),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1851 68),Z6823,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2932 121),Z7536,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5170 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z6094,Z1088,Z1088⟩,⟨Z2221,Z7024,Z2221,Z2221⟩,⟨Z3418,Z7830,Z3418,Z3418⟩⟩,⟨⟨Z334,(R (R Z5355 u38 38) u102 102),Z334,Z334⟩,⟨Z1328,Z6338,Z1328,Z1328⟩,⟨(R u15 Z2416 15),Z7189,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3759⟩,⟨⟨(R u4 Z566 4),(R (R Z5527 u38 38) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6610,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u117 Z2739 117),Z7385,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4306 u126 126)⟩,⟨⟨Z811,(R (R Z5738 u103 103) u114 114),Z811,Z811⟩,⟨Z1986,Z6886,Z1986,Z1986⟩,⟨(R u57 Z2953 57),Z7616,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4593 u112 112)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5218 u91 91) u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,Z6162,Z1132,Z1132⟩,⟨(R Z2266 u60 60),Z7069,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3536⟩,⟨⟨(R u68 Z372 68),(R Z5396 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,(R Z6410 u94 94),Z1396,Z1396⟩,⟨Z2465,Z7223,Z2465,Z2465⟩,Z3829⟩,⟨⟨(R u78 Z634 78),(R (R Z5583 u120 120) u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1736,Z6666,Z1736,Z1736⟩,⟨(R u53 Z2758 53),Z7453,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4364 u91 91) u126 126)⟩,⟨⟨Z917,(R (R Z5817 u112 112) u114 114),Z917,Z917⟩,⟨Z2083,Z6912,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7694 u94 94),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩,(R (R Z4659 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5263 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z6220,Z1182,Z1182⟩,⟨Z2322,Z7107,Z2322,Z2322⟩,Z3595⟩,⟨⟨(R u65 Z428 65),(R (R Z5429 u91 91) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1471,Z6484,Z1471,Z1471⟩,⟨Z2585,Z7257,Z2585,Z2585⟩,Z3881⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5674 u38 38) u102 102) u114 114),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1813 u103 103),Z6736,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7480,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,(R (R (R Z4487 u38 38) u102 102) u112 112)⟩,⟨⟨(R u4 Z976 4),Z5958,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2141,Z6940,Z2141,Z2141⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7733 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z5087 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5137 u38 38) u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z6042,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2188,Z7002,Z2188,Z2188⟩,⟨Z3355,Z7800,Z3355,Z3355⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5325 u91 91) u126 126),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),Z6286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,Z7167,Z2403,Z2403⟩,Z3726⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z5492 u91 91) u112 112) u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1568,(R Z6558 u94 94),Z1568,Z1568⟩,⟨(R (R Z2715 u114 114) u120 120),Z7334,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u15 Z721 15),(R (R (R (R Z5703 u38 38) u102 102) u120 120) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1859 68),Z6837,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2936 121),Z7576,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4526 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5177 u112 112) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,Z6118,Z1108,Z1108⟩,⟨Z2225,Z7038,Z2225,Z2225⟩,⟨Z3465,Z7837,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5359 u38 38) u102 102) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,Z6354,Z1338,Z1338⟩,⟨(R u15 Z2420 15),Z7193,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3776⟩,⟨⟨(R u68 Z581 68),(R Z5534 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6622,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2743 117),Z7425,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4316 u91 91)⟩,⟨⟨(R u65 Z851 65),Z5753,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2002,Z6895,Z2002,Z2002⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7640,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5231 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,Z6182,Z1146,Z1146⟩,⟨(R u124 Z2276 124),Z7077,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3548⟩,⟨⟨Z384,(R (R Z5401 u112 112) u126 126),Z384,Z384⟩,⟨(R (R Z1420 u32 32) u60 60),Z6426,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2475 u64 64),Z7229,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3837⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z5661 u38 38) u102 102) u103 103) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1762 u114 114),Z6682,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2806,Z7458,Z2806,Z2806⟩,(R (R Z4376 u38 38) u102 102)⟩,⟨⟨Z940,(R (R Z5846 u112 112) u127 127),Z940,Z940⟩,⟨(R u57 Z2097 57),Z6917,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7702,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5273 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1205,Z6234,Z1205,Z1205⟩,⟨Z2334,(R Z7118 u94 94),Z2334,Z2334⟩,Z3603⟩,⟨⟨Z440,(R (R (R Z5445 u38 38) u91 91) u102 102),Z440,Z440⟩,⟨(R Z1495 u94 94),Z6500,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2639,Z7262,Z2639,Z2639⟩,Z3885⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5680 u38 38) u102 102) u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1818,Z6746,Z1818,Z1818⟩,⟨(R Z2883 u64 64),Z7492,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4499 u38 38) u102 102) u120 120)⟩,⟨⟨(R u4 Z984 4),Z5974,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2151,Z6944,Z2151,Z2151⟩,⟨(R Z3180 u64 64),(R Z7754 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z5100 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5108 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z5994,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2169,Z6977,Z2169,Z2169⟩,⟨(R Z3234 u64 64),Z7776,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z5296 u112 112) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1219 96),(R Z6254 u94 94),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2346,Z7126,Z2346,Z2346⟩,Z3641⟩,⟨⟨(R Z465 u14 14),(R (R (R (R Z5453 u38 38) u91 91) u102 102) u127 127),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1505,Z6518,Z1505,Z1505⟩,⟨Z2663,Z7278,Z2663,Z2663⟩,Z4150⟩,⟨⟨(R u15 Z710 15),(R (R (R (R Z5687 u38 38) u102 102) u112 112) u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1831 4),Z6784,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2921 57),Z7516,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z4508 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5149,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z6062 u94 94),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2210,Z7007,Z2210,Z2210⟩,⟨Z3376,Z7812,Z3376,Z3376⟩⟩,⟨⟨(R Z277 u102 102),Z5332,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1294,(R Z6310 u94 94),Z1294,Z1294⟩,⟨(R u15 Z2408 15),Z7177,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3735⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1573 15),Z6582,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2728 53),(R Z7359 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4274⟩,⟨⟨(R u15 Z728 15),(R (R Z5724 u103 103) u127 127),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6857,Z1871,Z1871⟩,⟨(R u121 Z2941 121),(R Z7588 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5194,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1123 u94 94),Z6138,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z7047,Z2238,Z2238⟩,Z3489⟩,⟨⟨(R u4 Z352 4),(R Z5375 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z6378,Z1347,Z1347⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z7200,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,Z3792⟩,⟨⟨(R u68 Z592 68),(R Z5559 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),Z6646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2750 117),Z7440,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4330 u91 91)⟩,⟨⟨Z885,(R (R Z5785 u120 120) u127 127),Z885,Z885⟩,⟨(R Z2056 u38 38),Z6904,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3012 57),Z7656,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4642 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5250 u38 38) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z6198,Z1172,Z1172⟩,⟨Z2295,Z7086,Z2295,Z2295⟩,Z3582⟩,⟨⟨(R u1 Z396 1),(R Z5411 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u124 Z1436 124),Z6450,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7243,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3873⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5666 u38 38) u102 102) u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1782,Z6704,Z1782,Z1782⟩,⟨(R u53 Z2817 53),Z7471,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4474 u38 38) u102 102)⟩,⟨⟨(R Z964 u91 91),(R (R Z5856 u114 114) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2119 121),Z6928,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3098 124),Z7720,(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R Z5073 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5128 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z6010,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2178,Z6983,Z2178,Z2178⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z207 65),(R Z5306 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z6270,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2351,Z7139,Z2351,Z2351⟩,Z3680⟩,⟨⟨Z476,(R (R Z5472 u91 91) u127 127),Z476,Z476⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6536 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2669,Z7287,Z2669,Z2669⟩,(R Z4186 u127 127)⟩,⟨⟨(R u15 Z714 15),(R (R (R (R Z5692 u38 38) u102 102) u112 112) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1837 4),Z6816,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2929 57),(R Z7528 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4512 u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5164 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z6082,Z1070,Z1070⟩,⟨Z2216,Z7018,Z2216,Z2216⟩,⟨Z3413,Z7824,Z3413,Z3413⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5352 u38 38) u102 102) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1302,Z6326,Z1302,Z1302⟩,⟨Z2412,Z7184,Z2412,Z2412⟩,Z3741⟩,⟨⟨(R u4 Z561 4),(R (R Z5524 u38 38) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1638 96),Z6594,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2736 53),Z7366,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4287 u112 112)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5733 u103 103) u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6871,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2945 121),Z7602,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1127 u94 94),Z6150,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z7062,Z2242,Z2242⟩,Z3498⟩,⟨⟨(R u68 Z366 68),(R Z5390 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z6394,Z1364,Z1364⟩,⟨Z2459,(R Z7217 u94 94),Z2459,Z2459⟩,Z3826⟩,⟨⟨(R u78 Z631 78),(R (R Z5571 u112 112) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z6660,Z1712,Z1712⟩,⟨(R u53 Z2754 53),(R Z7447 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R Z913 u114 114),(R (R Z5801 u112 112) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),Z6908,(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7685,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5257 u38 38) u102 102) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,Z6212,Z1179,Z1179⟩,⟨Z2318,Z7098,Z2318,Z2318⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,Z6470,Z1450,Z1450⟩,⟨Z2576,(R Z7248 u94 94),Z2576,Z2576⟩,Z3877⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5671 u38 38) u102 102) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1793,Z6722,Z1793,Z1793⟩,⟨(R u53 Z2821 53),Z7476,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4482 u38 38) u102 102)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5871 u120 120) u126 126) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2126 121),Z6935,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7727,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5132 u38 38) u102 102) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z6022,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2185,(R Z6992 u94 94),Z2185,Z2185⟩,⟨Z3351,Z7791,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z214 65),(R Z5313 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),Z6278,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z7155,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,Z3696⟩,⟨⟨Z517,(R (R Z5480 u91 91) u127 127),Z517,Z517⟩,⟨(R u15 Z1565 15),(R Z6550 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2692 u60 60),Z7303,(R Z2692 u60 60),(R Z2692 u60 60)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5698 u38 38) u102 102) u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1853 68),Z6826,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2933 121),Z7567,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5171 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,Z6102,Z1090,Z1090⟩,⟨Z2222,Z7028,Z2222,Z2222⟩,⟨Z3420,Z7833,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5356 u38 38) u102 102) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u94 94),Z6340,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u15 Z2417 15),Z7190,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3762⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5528 u38 38) u102 102) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6614,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u117 Z2740 117),Z7392,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4309 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5741 u103 103) u114 114) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1995,Z6889,Z1995,Z1995⟩,⟨(R u57 Z2954 57),Z7620,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5221 u91 91) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,Z6170,Z1134,Z1134⟩,⟨(R Z2267 u60 60),(R Z7072 u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3540⟩,⟨⟨(R u68 Z373 68),(R (R Z5397 u112 112) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1397,Z6414,Z1397,Z1397⟩,⟨Z2467,Z7224,Z2467,Z2467⟩,Z3830⟩,⟨⟨(R u78 Z635 78),(R (R Z5586 u126 126) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1738 u38 38),Z6674,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2760 53),Z7455,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z932,(R (R Z5821 u112 112) u126 126),Z932,Z932⟩,⟨(R u57 Z2086 57),Z6913,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7695 u94 94),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩,(R (R Z4665 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5264 u103 103) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z6222,Z1186,Z1186⟩,⟨Z2325,Z7112,Z2325,Z2325⟩,Z3596⟩,⟨⟨(R u65 Z430 65),(R (R Z5430 u91 91) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,Z6486,Z1472,Z1472⟩,⟨Z2613,Z7259,Z2613,Z2613⟩,Z3882⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z5676 u38 38) u102 102) u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1814 u103 103),Z6740,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2878,Z7481,Z2878,Z2878⟩,(R (R (R Z4488 u38 38) u102 102) u112 112)⟩,⟨⟨(R u4 Z978 4),Z5962,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2143,Z6941,Z2143,Z2143⟩,⟨Z3177,(R Z7738 u94 94),Z3177,Z3177⟩,(R Z5088 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5140 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z6046,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2189,Z7003,Z2189,Z2189⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z5326 u91 91) u127 127),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1282 u91 91),Z6294,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2404,Z7168,Z2404,Z2404⟩,Z3727⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5493 u91 91) u112 112) u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1569 15),(R Z6560 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2721 53),Z7344,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R (R Z4265 u38 38) u102 102)⟩,⟨⟨(R u15 Z722 15),(R (R (R (R Z5704 u38 38) u102 102) u120 120) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1860 68),(R Z6839 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2937 121),(R Z7578 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4528 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5183 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,Z6122,Z1114,Z1114⟩,⟨Z2233,Z7040,Z2233,Z2233⟩,⟨Z3467,Z7840,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5361 u38 38) u102 102) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1339 u94 94),Z6358,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2421 15),Z7196,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3778⟩,⟨⟨(R u68 Z586 68),(R (R Z5536 u103 103) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6630,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2744 117),Z7428,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R (R Z4322 u38 38) u91 91) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z5757 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7641,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5233 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,Z6186,Z1155,Z1155⟩,⟨(R u124 Z2278 124),Z7078,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3550⟩,⟨⟨Z387,(R (R Z5402 u112 112) u127 127),Z387,Z387⟩,⟨(R u96 Z1431 96),Z6430,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2477 u64 64),Z7235,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3854⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z5662 u38 38) u102 102) u103 103) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6690,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2807 53),Z7459,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4382⟩,⟨⟨Z941,(R (R (R Z5848 u112 112) u120 120) u126 126),Z941,Z941⟩,⟨(R u57 Z2099 57),Z6920,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7703,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5275 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),Z6238,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2336,Z7119,Z2336,Z2336⟩,Z3613⟩,⟨⟨Z456,(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),Z456,Z456⟩,⟨(R Z1496 u94 94),Z6502,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2649,Z7263,Z2649,Z2649⟩,Z3886⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5681 u38 38) u102 102) u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1822 4),Z6751,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),Z7501,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4500 u38 38) u102 102) u120 120)⟩,⟨⟨(R u4 Z986 4),Z5978,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2154,Z6967,Z2154,Z2154⟩,⟨(R Z3182 u64 64),(R Z7756 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z5101 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21875 ok21875)
