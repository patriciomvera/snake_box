import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s11330 : Store4 := (node (node (node (node (node (lf 155659) (lf 1646665) (lf 86870479323166) (lf 1080977167783559246)) (node (lf 10805715087) (lf 53332690018385) (lf 125353386295396) (lf 1153022669743390742)) (node (lf 55528894341157) (lf 7852564565) (lf 86869740470302) (lf 140750106329144)) (node (lf 103916265447589) (lf 3440961) (lf 8322187310) (lf 103916265447589))) (node (node (lf 1220741) (lf 1712325) (lf 131950321729582) (lf 131949717749846)) (node (lf 98966046916740) (lf 62129454243941) (lf 94561087356956) (lf 104466222415934)) (node (lf 3825541157) (lf 1720444884832075870) (lf 837756397881344030) (lf 1153035867104346182)) (node (lf 12416622761) (lf 3440993) (lf 837768495193604148) (lf 12416622761))) (node (node (lf 1646727) (lf 1712209) (lf 8926494774) (lf 140750105968652)) (node (lf 14563877015) (lf 8389501029) (lf 5637586972) (lf 118757993988184)) (node (lf 103915460059301) (lf 3260687) (lf 86867861749790) (lf 103915460059301)) (node (lf 4228341791) (lf 3187075) (lf 113255469662262) (lf 4228341791))) (node (node (lf 9887580933094851559428) (lf 12617996333166656897046) (lf 125353251864660) (lf 1153035863346249742)) (node (lf 10805829783) (lf 16175194319) (lf 125351037239324) (lf 7674701309857208188966)) (node (lf 3288719405) (lf 3440943) (lf 94566322192428) (lf 3288719405)) (node (lf 12819316894) (lf 86870478536732) (lf 102261024522298) (lf 12819316894)))) (node (node (node (lf 1138821) (lf 5436416069) (lf 94566926155820) (lf 125351037239380)) (node (lf 11879587985) (lf 827491) (lf 131950456045680) (lf 855766398881218582)) (node (lf 56628540203047) (lf 1777849) (lf 810734800117071902) (lf 1153025970560024632)) (node (lf 103366442524820) (lf 3260743) (lf 6845890606) (lf 103366442524820))) (node (node (lf 188423) (lf 52232238784583) (lf 9060728878) (lf 125352782102624)) (node (lf 84023517438318590189256710) (lf 1080992018976014504) (lf 102258474074140) (lf 17181409440)) (node (lf 15637749927) (lf 14093884496544365527102) (lf 927828390294700062) (lf 140751984640088)) (node (lf 11585104751532957909034) (lf 3424615) (lf 98962489638964) (lf 11585104751532957909034))) (node (node (lf 1646725) (lf 16174948497) (lf 1026922978548154426) (lf 855771899660582926)) (node (lf 12416458905) (lf 1974509) (lf 8456159260) (lf 6789149506826970382372)) (node (lf 130304812884133) (lf 3227927) (lf 1026907583170740254) (lf 130304812884133)) (node (lf 8523341879) (lf 3416479) (lf 8322203702) (lf 8523341879))) (node (node (lf 81605370651179753903570950) (lf 12691792317210438467608) (lf 9060712532) (lf 140748226986004)) (node (lf 12819095703) (lf 141303419363537) (lf 8456732700) (lf 1153029267886997542)) (node (lf 7583703057) (lf 3522869) (lf 98962489376814) (lf 7583703057)) (node (lf 175926021652528) (lf 9060401180) (lf 102261024538682) (lf 175926021652528)))) (node (node (node (lf 1335435) (lf 7047094345) (lf 8925921326) (lf 8456503380)) (node (lf 1220755) (lf 129757943210148) (lf 9060728956) (lf 140747555454998)) (node (lf 92370185240710) (lf 1040507) (lf 837756396002263070) (lf 140750777450566)) (node (lf 34638441930775) (lf 3539285) (lf 131948912361518) (lf 34638441930775))) (node (node (lf 1237127) (lf 100949364644900102929465414) (lf 98964972814388) (lf 131949717749856)) (node (lf 86871553228934) (lf 892971) (lf 6442827804) (lf 972881983854805054)) (node (lf 3959808043) (lf 3547567) (lf 927828391502659614) (lf 3959808043)) (node (lf 12819341499) (lf 3375473) (lf 98964502921268) (lf 12819341499))) (node (node (lf 1384601) (lf 12544308436063486623812) (lf 102263642112058) (lf 1153012773601722382)) (node (lf 1532063) (lf 1941677) (lf 102263037575196) (lf 140750106165284)) (node (lf 8707709976289488437388) (lf 3490077) (lf 1026907584781385758) (lf 8707709976289488437388)) (node (lf 69823216705591) (lf 3539325) (lf 8456503350) (lf 69823216705591))) (node (node (lf 927828394321764486) (lf 53332690001951) (lf 9060712534) (lf 792721505414152214)) (node (lf 88521290481808) (lf 8892402629997261095088) (lf 774706005648179230) (lf 7969849220534656024624)) (node (lf 131953275011216) (lf 3359035) (lf 6442893358) (lf 131953275011216)) (node (lf 4765294659) (lf 9060728860) (lf 102263037886522) (lf 4765294659)))) (node (node (node (lf 106501) (lf 15638012103) (lf 8926167086) (lf 8322285654)) (node (lf 83418980732527781374738436) (lf 13208364209916567371846) (lf 86867055984668) (lf 855780696961564720)) (node (lf 2751782949) (lf 208915598884980) (lf 86867861487646) (lf 1153030369009254462)) (node (lf 11437260579666835947558) (lf 3342681) (lf 98962489393204) (lf 11437260579666835947558))) (node (node (lf 1106053) (lf 130855844044998) (lf 8926167094) (lf 131949851967590)) (node (lf 5972893717) (lf 15973843114) (lf 8321875996) (lf 140750643003460)) (node (lf 26941055082509) (lf 3293449) (lf 86867861733406) (lf 26941055082509)) (node (lf 12685099180) (lf 3359091) (lf 98964503232564) (lf 12685099180))) (node (node (lf 1006739467) (lf 52232775720983) (lf 113258758373454) (lf 7969849201842958352398)) (node (lf 34636696838159) (lf 7449927759) (lf 6443155484) (lf 8560118003799113007142)) (node (lf 34637770711055) (lf 3260711) (lf 1080950780444147742) (lf 34637770711055)) (node (lf 69823216607263) (lf 3441023) (lf 8456732726) (lf 69823216607263))) (node (node (lf 5435957263) (lf 69825364418639) (lf 9060728928) (lf 87970997321750)) (node (lf 2617548835) (lf 13651140117477859147826) (lf 86867190333470) (lf 1153030368069730352)) (node (lf 3959857203) (lf 3522875) (lf 1080966172666970158) (lf 3959857203)) (node (lf 1630279) (lf 86870478995486) (lf 102263038115898) (lf 1630279))))) (node (node (node (node (lf 286731) (lf 4899528773) (lf 94566925844524) (lf 113258019946574)) (node (lf 11879456911) (lf 1585320401457315920) (lf 8926494822) (lf 140750106050582)) (node (lf 88253503491431971867082756) (lf 7852433461) (lf 86869874688030) (lf 7674701319752812838968)) (node (lf 103916265447573) (lf 3522881) (lf 8456405038) (lf 103916265447573))) (node (node (lf 1351813) (lf 1712269) (lf 131950455947310) (lf 131949851967574)) (node (lf 98966248267908) (lf 16175145189) (lf 94564442800156) (lf 114361827065936)) (node (lf 3825606697) (lf 1720444884832075838) (lf 837756398552432670) (lf 1153040265150922822)) (node (lf 12416622745) (lf 3490145) (lf 927840484922605620) (lf 12416622745))) (node (node (lf 1187973) (lf 62128917192783) (lf 8926511158) (lf 720658413281001486)) (node (lf 10805780629) (lf 7315693613) (lf 5771804700) (lf 140751985180760)) (node (lf 103915728511141) (lf 3195157) (lf 1080950779504410654) (lf 103915728511141)) (node (lf 8523341883) (lf 3219847) (lf 113256140750902) (lf 8523341883))) (node (node (lf 774698310208405636) (lf 53332287348821) (lf 8926314580) (lf 140747018584078)) (node (lf 10805829775) (lf 1974385) (lf 131948912312348) (lf 7969849215037097885734)) (node (lf 62125695688749) (lf 3457327) (lf 1080958476085887020) (lf 62125695688749)) (node (lf 1564830) (lf 3087237125) (lf 1080966172667183162) (lf 1564830)))) (node (node (node (lf 1335429) (lf 5973286981) (lf 94566926303276) (lf 6845890644)) (node (lf 14027071633) (lf 843875) (lf 131950321844336) (lf 1153025968278323222)) (node (lf 88858040197222780681601030) (lf 17248887001) (lf 810734800788160542) (lf 140749837156408)) (node (lf 101167217803412) (lf 3457359) (lf 131948912312366) (lf 101167217803412))) (node (node (lf 319495) (lf 44535523106831) (lf 98964972421172) (lf 131948912361568)) (node (lf 711652314142883974) (lf 909421) (lf 113254932529180) (lf 882809991307231294)) (node (lf 1400875) (lf 2105584) (lf 927828390428917790) (lf 1400875)) (node (lf 1414197357364863026) (lf 3457383) (lf 98964368687156) (lf 1414197357364863026))) (node (node (lf 1253521) (lf 1080978823360086160) (lf 1080966174210916410) (lf 972865489972428814)) (node (lf 14563942553) (lf 16175177901) (lf 102260219002908) (lf 7010510435711887654948)) (node (lf 6936768500368374268044) (lf 3277079) (lf 1080950779504492574) (lf 6936768500368374268044)) (node (lf 4228243487) (lf 3441021) (lf 8456421430) (lf 4228243487))) (node (node (lf 113810124972175) (lf 14564262040) (lf 8926511188) (lf 1153018271562596372)) (node (lf 12819095695) (lf 141303419347153) (lf 774706002963824670) (lf 140748629196838)) (node (lf 91882494582086001678942224) (lf 3473719) (lf 98964502642734) (lf 91882494582086001678942224)) (node (lf 21475344440) (lf 9060483100) (lf 102262903586874) (lf 21475344440)))) (node (node (node (lf 1335443) (lf 13490512069) (lf 9060139054) (lf 131949851967572)) (node (lf 1237139) (lf 1062977070777794724) (lf 86864505847836) (lf 855774099891798052)) (node (lf 11275657350) (lf 1007675) (lf 927828389891850270) (lf 140751448539216)) (node (lf 31339772698647) (lf 3424599) (lf 131949717749806) (lf 31339772698647))) (node (node (lf 1368199) (lf 100949364644899552838074382) (lf 98964972994612) (lf 131949851967584)) (node (lf 1677910037) (lf 909355) (lf 125351036829724) (lf 104464342827070)) (node (lf 12550774955) (lf 3383707) (lf 8855364983772758523934) (lf 12550774955)) (node (lf 104466222637226) (lf 3408241) (lf 1080962874132398132) (lf 104466222637226))) (node (node (lf 1646745) (lf 12544308436063486623764) (lf 113258758062158) (lf 1153018271159943182)) (node (lf 102265185779850) (lf 8523751535) (lf 6443139100) (lf 1153025969217847332)) (node (lf 34637904994343) (lf 3195173) (lf 1080950779504541726) (lf 34637904994343)) (node (lf 69823216705583) (lf 3359103) (lf 131948912361526) (lf 69823216705583))) (node (node (lf 927828394254614662) (lf 69825498701903) (lf 9060728918) (lf 103364831658006)) (node (lf 10805821592) (lf 9445818464107209818288) (lf 774706005782396958) (lf 855780692532379696)) (node (lf 131953274978448) (lf 3391803) (lf 8456159278) (lf 131953274978448)) (node (lf 13356277955) (lf 86870478667806) (lf 1080966172667330618) (lf 13356277955)))) (node (node (node (lf 172037) (lf 14027399365) (lf 9060401198) (lf 8456503382)) (node (lf 83418980840614172431630340) (lf 13208364209916567371814) (lf 86867861291036) (lf 96767761432624)) (node (lf 3288670247) (lf 208915598884972) (lf 86869740535838) (lf 1153035866567475262)) (node (lf 1515577) (lf 3318163) (lf 837768492375031860) (lf 1515577))) (node (node (lf 1187975) (lf 114363102445710) (lf 125353251864630) (lf 131949852065904)) (node (lf 5973155865) (lf 1941613) (lf 8456093724) (lf 108862389338182)) (node (lf 11068532859376786292772) (lf 3195149) (lf 1080950779504394270) (lf 11068532859376786292772)) (node (lf 1564735) (lf 3424627) (lf 102261024309302) (lf 1564735))) (node (node (lf 9597722763) (lf 48934106488855) (lf 113258624172110) (lf 855762000834707470)) (node (lf 52228882882575) (lf 7449927727) (lf 6845808668) (lf 1153022670817132582)) (node (lf 91277957943850287122169894) (lf 3457325) (lf 86869875327006) (lf 91277957943850287122169894)) (node (lf 12819316894) (lf 3473791) (lf 927843783591706682) (lf 12819316894))) (node (node (lf 3288473613) (lf 52232641437727) (lf 125353251881060) (lf 140748227002390)) (node (lf 11208532131) (lf 8389566565) (lf 86867861422110) (lf 1153035865627951152)) (node (lf 3959873587) (lf 3350935) (lf 102263037575214) (lf 3959873587)) (node (lf 56630687948871) (lf 1080950781048127518) (lf 113256140816462) (lf 56630687948871))))) (node (node (node (node (lf 548875) (lf 5436416071) (lf 94567060062252) (lf 113258154164302)) (node (lf 14026940559) (lf 193520556818520) (lf 8926511206) (lf 7674701301061115166742)) (node (lf 99517413499043) (lf 2105577) (lf 810734797969588254) (lf 7969849224932702535736)) (node (lf 103915996881045) (lf 3547567) (lf 8322203694) (lf 103915996881045))) (node (node (lf 1613957) (lf 129756332327052) (lf 8926494766) (lf 8456732758)) (node (lf 47832447049751) (lf 16175145161) (lf 98959536537628) (lf 118759873577048)) (node (lf 11342766245) (lf 1720444884831944766) (lf 837756400431480862) (lf 140750776680518)) (node (lf 101716906541208) (lf 3514795) (lf 927840487741177908) (lf 101716906541208))) (node (node (lf 1253509) (lf 16174948559) (lf 102263507550266) (lf 792721504877281294)) (node (lf 12416393365) (lf 8389500973) (lf 6442893340) (lf 127554087092318)) (node (lf 130304007577741) (lf 3162391) (lf 86869740797982) (lf 130304007577741)) (node (lf 4228309039) (lf 3375485) (lf 5772050486) (lf 4228309039))) (node (node (lf 43433863667727) (lf 48934106603545) (lf 131950321729620) (lf 855771900063236116)) (node (lf 12819112095) (lf 13577312605488510992432) (lf 8322285596) (lf 855775194974240806)) (node (lf 7583703087) (lf 3309873) (lf 1080958476085936172) (lf 7583703087)) (node (lf 4228325425) (lf 3087237127) (lf 102262903570490) (lf 4228325425)))) (node (node (node (lf 1138823) (lf 7047028805) (lf 94566926483500) (lf 131948912312404)) (node (lf 1543675923) (lf 57731139018789) (lf 131950456062064) (lf 1153030366324899862)) (node (lf 92370185240710) (lf 140753059381432) (lf 810734802667208734) (lf 140750240579646)) (node (lf 103366241058964) (lf 3375445) (lf 8322285614) (lf 103366241058964))) (node (node (lf 581639) (lf 52232238784527) (lf 98964972666932) (lf 8322334816)) (node (lf 83573018345606) (lf 893027) (lf 5637521436) (lf 891817190561988670)) (node (lf 3154485291) (lf 3416479) (lf 927828391100006430) (lf 3154485291)) (node (lf 1414197357364863018) (lf 3539303) (lf 98964502904884) (lf 1414197357364863018))) (node (node (lf 1384593) (lf 5839167571) (lf 102263507877946) (lf 87970460450830)) (node (lf 1302675) (lf 1941733) (lf 102261024309276) (lf 1153012775078117412)) (node (lf 8707655931444491223180) (lf 3326231) (lf 86869740879902) (lf 8707655931444491223180)) (node (lf 8523341871) (lf 3473789) (lf 131948912312374) (lf 8523341871))) (node (node (lf 711647915559436422) (lf 53332690001999) (lf 9060728916) (lf 140750106034196)) (node (lf 855771900802154638) (lf 141303419117745) (lf 774706003098042398) (lf 140750106263600)) (node (lf 97318323159184) (lf 3522871) (lf 102258474139694) (lf 97318323159184)) (node (lf 21475344432) (lf 9060532252) (lf 1080966172667281466) (lf 21475344432)))) (node (node (node (lf 1597603) (lf 14027399367) (lf 102263507337262) (lf 8456732756)) (node (lf 1220629) (lf 129757741613220) (lf 86865042718748) (lf 855775199403425830)) (node (lf 11208507526) (lf 1711436586065756268) (lf 86867056181278) (lf 140751985410136)) (node (lf 30239992635415) (lf 3178841) (lf 8456732718) (lf 30239992635415))) (node (node (lf 1630343) (lf 114912858267791) (lf 98964973010996) (lf 8456732768)) (node (lf 3825410071) (lf 811051) (lf 6845480988) (lf 1044939577892864062)) (node (lf 837764100167843978) (lf 3211529) (lf 927828392979054622) (lf 837764100167843978)) (node (lf 103916399665325) (lf 3457393) (lf 1080962874132447284) (lf 103916399665325))) (node (node (lf 1646761) (lf 52232775721043) (lf 1080977169327194190) (lf 140750105985038)) (node (lf 19059154964) (lf 7584210991) (lf 8322187292) (lf 1153018272770555942)) (node (lf 26941189316623) (lf 3260709) (lf 86869740929054) (lf 26941189316623)) (node (lf 69823216672815) (lf 3383707) (lf 131949717749814) (lf 69823216672815))) (node (node (lf 1140973581) (lf 53332689936415) (lf 8926494816) (lf 855771900197453846)) (node (lf 10805821584) (lf 9445818463007429755056) (lf 86865042849822) (lf 1153025970023153712)) (node (lf 1080961228892078224) (lf 3440955) (lf 102260219002926) (lf 1080961228892078224)) (node (lf 13289160899) (lf 837756401169678366) (lf 1080966173472718906) (lf 13289160899)))) (node (node (node (lf 303109) (lf 14564270277) (lf 125353251864622) (lf 131948912361558)) (node (lf 810731505810817156) (lf 13208364209366475784230) (lf 86869740339228) (lf 140749300826160)) (node (lf 3825541159) (lf 1711436586065756268) (lf 86869874753566) (lf 1153040264614051902)) (node (lf 3825655861) (lf 3375457) (lf 837768492509249588) (lf 3825655861))) (node (node (lf 1253511) (lf 1071971074416623758) (lf 8926314550) (lf 855771899526365196)) (node (lf 10268893333) (lf 8389533805) (lf 98962489376796) (lf 140750777221190)) (node (lf 11068532859376786292748) (lf 3211535) (lf 86869740781598) (lf 11068532859376786292748)) (node (lf 4228341815) (lf 3252619) (lf 1080966172666970166) (lf 4228341815))) (node (node (lf 1171595) (lf 52232641372183) (lf 113258758389838) (lf 1153025967741452302)) (node (lf 52231030431767) (lf 8523735119) (lf 8322203676) (lf 140750106181670)) (node (lf 91277957943850287122169870) (lf 3522861) (lf 94564442816556) (lf 91277957943850287122169870)) (node (lf 1564858) (lf 3506559) (lf 927843784262795322) (lf 1564858))) (node (node (lf 5436219409) (lf 69825364418591) (lf 125353252061284) (lf 1153012774138593302)) (node (lf 11476967587) (lf 8389566549) (lf 86868264075294) (lf 1153040263674527792)) (node (lf 1482805) (lf 3375425) (lf 5772050478) (lf 1482805)) (node (lf 98530627489893313900199942) (lf 86870479306782) (lf 113258019864654) (lf 98530627489893313900199942))))) (node (node (node (node (lf 286739) (lf 5973286983) (lf 94566925910060) (lf 8456421460)) (node (lf 10805715085) (lf 193520556818512) (lf 131950321827952) (lf 7969849206241004863510)) (node (lf 125906229502117) (lf 2105529) (lf 810734799982854174) (lf 855785090578890808)) (node (lf 103366442524836) (lf 3211591) (lf 125351037239342) (lf 103366442524836))) (node (node (lf 122887) (lf 1695823) (lf 8926511150) (lf 125352647884896)) (node (lf 84022336846697872777953286) (lf 16175145129) (lf 3624255516) (lf 12617777246)) (node (lf 11879653543) (lf 14093884496544365527102) (lf 837756400565698590) (lf 140751447769168)) (node (lf 1531963) (lf 3408231) (lf 98961818550324) (lf 1531963))) (node (node (lf 1384581) (lf 16174948553) (lf 102263641784378) (lf 103364831592462)) (node (lf 14563877013) (lf 16175177957) (lf 8321941532) (lf 17181179998)) (node (lf 103915460010125) (lf 3211543) (lf 86869875015710) (lf 103915460010125)) (node (lf 4228309023) (lf 3391869) (lf 131948912214070) (lf 4228309023))) (node (node (lf 81604190059559036492267526) (lf 12691760790363645214744) (lf 131950455947348) (lf 87970863104020)) (node (lf 10671546511) (lf 13577312605488510795824) (lf 8456503324) (lf 1153025969352065062)) (node (lf 7583703085) (lf 3424565) (lf 94566456721452) (lf 7583703085)) (node (lf 175926021652528) (lf 102263641554972) (lf 102263037788218) (lf 175926021652528)))) (node (node (node (lf 1204359) (lf 5973352521) (lf 94566926499884) (lf 8322285652)) (node (lf 10134659219) (lf 129757943210180) (lf 8926511228) (lf 1153040261929697302)) (node (lf 92370185240710) (lf 1024123) (lf 810734802801426462) (lf 140750643232836)) (node (lf 34638441930791) (lf 3424597) (lf 8456503342) (lf 34638441930791))) (node (node (lf 1171591) (lf 52232104501263) (lf 1026919680013271092) (lf 8456552544)) (node (lf 86871620378758) (lf 893003) (lf 5771739164) (lf 936853186835775550)) (node (lf 3959791659) (lf 3514795) (lf 8412643126002923978782) (lf 3959791659)) (node (lf 11585104751532957909034) (lf 3285391) (lf 98964368703540) (lf 11585104751532957909034))) (node (node (lf 1646737) (lf 48933972254741) (lf 102263507894330) (lf 140748226936846)) (node (lf 1302667) (lf 15906676909) (lf 102262903357468) (lf 1153018272636338212)) (node (lf 8707709974640019669132) (lf 3391773) (lf 86869875097630) (lf 8707709974640019669132)) (node (lf 8523341855) (lf 3506557) (lf 8322285622) (lf 8523341855))) (node (node (lf 927820697673220230) (lf 69825498701911) (lf 9060483158) (lf 140747421237268)) (node (lf 88521290481808) (lf 9445818464107210014928) (lf 774706003769131038) (lf 7674701315354766327856)) (node (lf 131953275011240) (lf 3277113) (lf 5771804718) (lf 131953275011240)) (node (lf 175926021652528) (lf 9060712476) (lf 102262903668794) (lf 175926021652528)))) (node (node (node (lf 7158066364012550996100) (lf 14564270279) (lf 113258623778862) (lf 131948912312406)) (node (lf 46732801187861) (lf 57731273252903) (lf 837756396002066460) (lf 91270203293734)) (node (lf 1384489) (lf 1711436586065756268) (lf 86867190399006) (lf 17181409374)) (node (lf 34638307581975) (lf 3277145) (lf 98961818304564) (lf 34638307581975))) (node (node (lf 79791760605869320014184452) (lf 131405666967695) (lf 102263507337270) (lf 131949717749862)) (node (lf 5972893719) (lf 1941675) (lf 131948911902748) (lf 140750240350270)) (node (lf 1417261) (lf 3260681) (lf 927828393113272350) (lf 1417261)) (node (lf 12685099188) (lf 3482023) (lf 1080962875072053300) (lf 12685099188))) (node (node (lf 7379454317793767374980) (lf 52232775721031) (lf 113258624155726) (lf 7674701296663068655630)) (node (lf 1302559) (lf 8523735143) (lf 8456405020) (lf 7231952430489609371686)) (node (lf 34637904994319) (lf 3227943) (lf 1080950780309930014) (lf 34637904994319)) (node (lf 69823216672799) (lf 3408255) (lf 131949851967542) (lf 69823216672799))) (node (node (lf 3288473615) (lf 69825498701855) (lf 9060712544) (lf 972865490509299734)) (node (lf 10805772432) (lf 958515) (lf 86867056115742) (lf 1153029268558086192)) (node (lf 3691421747) (lf 3473723) (lf 102261024309294) (lf 3691421747)) (node (lf 1613893) (lf 86870478979102) (lf 1080966173606936634) (lf 1613893)))) (node (node (node (lf 1155205) (lf 14564335817) (lf 8926314542) (lf 8322334806)) (node (lf 83572884127876) (lf 1908841) (lf 86869874556956) (lf 140749837697080)) (node (lf 7046766631) (lf 208915598835820) (lf 837756397747126302) (lf 140750239809598)) (node (lf 11511025036863824265240) (lf 3408225) (lf 837768495059386420) (lf 11511025036863824265240))) (node (node (lf 1384583) (lf 130855844044942) (lf 131950321729590) (lf 1153018271025725452)) (node (lf 10805780631) (lf 7584194605) (lf 102258474139676) (lf 140751448309840)) (node (lf 97318390292621) (lf 3244303) (lf 86869874999326) (lf 97318390292621)) (node (lf 4228341807) (lf 3449251) (lf 102263037575222) (lf 4228341807))) (node (node (lf 11476787339) (lf 12617996333166656897094) (lf 9060401236) (lf 1153030365788028942)) (node (lf 52231030431759) (lf 8523735087) (lf 8456421404) (lf 7231979452087373643814)) (node (lf 1450033) (lf 3359023) (lf 94564443127852) (lf 1450033)) (node (lf 12819316894) (lf 3539327) (lf 102260353433658) (lf 12819316894))) (node (node (lf 9731956877) (lf 69825364353055) (lf 125353252077668) (lf 1153018271696814102)) (node (lf 1351717) (lf 8389566517) (lf 1080950779504082974) (lf 140749300285488)) (node (lf 11363716797751741530132) (lf 3408193) (lf 6443139118) (lf 11363716797751741530132)) (node (lf 109964519030918) (lf 86870345105438) (lf 113258154082382) (lf 109964519030918))))))
set_option maxRecDepth 524288 in
private def p11330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4321c2c3cf02e20a121bdc6c30d7a096c33d437780ba01b21b5c107030d0da6162810c86cf024c069436582620434054c757015107fe042807083e707cc0ff4313861e0ab202fc02f00bd0a6e1878730835f07440d741fd85160a6a0d6c31306d5058e014837681eb0c3c07a410385aa058a054c3130359018600e81028033006403040a7805202a204dc029014d019e00d809a804f009c0334069804e01a2085c02b0215026600d8098805b00b40fe434f87920d3a1acc3af06b10d561d7835486830ebc1a04363875e0e221abc3bd06ad0d261de834886bf0e141b4435d870a0d721a8c3a506a10d6e1db83b486730efc1b34333877e0e3a194c37b07310c8e1cd8364806f0ce401b41a9862606a20d5c31303550c6e187831a847f091411f42db85920b6a18bc127021d02c601880b085870b743a1409d8042027200ac12900290456019811483ff00d40ff41138066044a050c0210141027e010809e80df00bc0374073805e01ca056c031015902be01880ae80e300bc038406d805e01b2055c0310155028e01080a2851f0b1c147405f80da017c15c429b85ae0a6a080c2c3020204ea18ac65d02aa1b9a179c2f304e609bc2fe42f38c0609e430c42ef819603da0fac217043a07d211fc2e1047d0b6e170824505e5079e14582db03cd066617d81d30331079e084829a83330b7c0adc30f06c5053e17d82c1021b0c3c18b4039876e0d6a005c14f004a0a3c0cc815b065200e4005804705de04340ee86e7062a0b7c18781e702120c8c23d83d305820cca194c15b004a0a3c19481c9039a1042194c039008e002c0868329062b107420f82c105f60c52194c30f0042008c19484310676062c0da819b0e5e102a194c2df0042008c3a383d307b60f541db837d07560ca40c5819b03d50ca6217842b02120ca219dc021004606320f3c43b05f606920adc15b004a0a3c01c80470016043401180250886109c23f848503ba113c0e2828905b6042436f86cb02620a341ba833b0535056e01080230886109c21a8485038a0b6c084818d031606d40cd840f025a05840ad81e70ea20d7a0ccc14f004a0a3c0cc82ff072a0bfc18781cd05be06940ce83230e5a07aa1cac41d0822107c1c5c2c106db072418a41a5887610f4160831483330094147804502fa011c0d2803900160434221842708fe12140e28177033a0a2416d8109072a066414f836d05360e141d6437382620dd218cc30f06310dae098873286c70c5c1b1875886c30edc1c542ef839a070c20a41e987a20cc40f4414f85de120c21282db053e0094147847d05120f04220810905360e9c1d483ab07920efc1db837306c20dac1e18433029e0eec206832782c20c9a0a7c4250086007c011804702be05b40ad812b0262053c0da844c878705dc0ce81988783073424743bb803e008c0a6812b026611341ba8440872b008c01286c90db20a3436b42ef85de123a17ac56506f90bbe17a845705c2091417743298512008c01286cd05360a343744327825a056a17ac2f504e611d217ac2dd0622109422081d506520f4c1ea837d084a0754193875305e90c9e23a824508ae0904193428f85460a3a193c27305ba0c441ca8327039a10921cac3d307aa0e7414342b5806e0ad40814345872a0f041a2434387860d0a1bbc08d01510be61df83bb05f10cee3ad8376866b0f0c19d42b5856a0cd2240c47f0902015a3aec72d03d10e4e1df839286f30e141bc475b876e0eaa0aec16102b91d661e986388eaf15941e24375862606f41ba43b985160ee23aac2d706411d4e0af81ec853307ec14c475187aa0df23a7c24504790c7618e80368e930b4c19043c785961d22192c30f06490cb619683c686670bec19983c5062d1d361888326874707b41bfc3c707920dfa197c2e1022105c619783a28163024c058406b80d605b20b7c171009a05ba3a5c2df06220754191474985c20ae218ac311062a18743a3c31105ae0c8a14ec28b05390c7e17e831e8e8b059c17245f38be60f623a1c27906410ece1e383c907650ec639583b08e830b44088473b85a618e618883228c3b0d8c1e945f3877e0ea20b1c12d02c6056a1dcc1fb05390dd60bd81a886e3093412f432186220c821b1c3d507890d4e1db8362866f0d8c1db83da863b0ebc19b410f8066043a10cc08901ed005610c8014822304cc15c40158066005204ec091018a027200ac111002a07fa031c01f00c50ad61e18352824b049401980fb02210ab6156831d078a0ccc1b883b903520ad417c42ad855a0ac417c81a907760efc1ba4591809609aa066c2630509005e06680cf002d15961ea8370835f0c440bd81af0e720c8a141c5b50505154e31c855304de18722a9c6390aca154c06885f30e76164239fc16103d91cee18881d305be04c41938739035918de0ce81ea8ba70d241de833e87070f7c0f6833186620e0a2dac72b0739159631c856504ee035c07986a68acb18e42e9863906221cec2f9873f06660f1431b831906360bfc16285b5036a159239fc3d30c7209dc39e473b8e7618da39ec31106491cc60d582f70e611cee13b873586221cd419983c506320bdc19281ab0e730f5c39bc3c906e51cd618883d306491cce0bc81a88e6306b415883168ba7075c2e9472f82c20b7c0e681e906461cb61be872b87aa0f4a07ac2c5063503ce079804b01e9) (ReplayFast.packedGroup 6 0x7c4016409b8212026a14cc5d3053102fe01e80f6815f02fc0574413832e104a1aac0e501e5041e0718106833f03242574061833e0d54030456d839215b21c1c3830e8d0da60e381bd0a4d0d76196814e82db011c021816c83d307a40a742a786d20d74080424b843e092a152c2a5054e015a330c661045e1c82115c7270e4a08ac33146b9807a010413546b585c200d4017874e852f1b1414b86ba82bb04b40ae4579839a0daa2a1c5790d6a1ae42a182770c2d1ae6137827d0a95094e17e82528d6b156431182710c6515e606885788d5f1d2c2e645798bee17d435785790b791abe1da85e28af30f14395874b0af11ab614086ae8d57095c12d869086c300d41b043b985be0ee22ddc1d1021511fe13e874c877f1d5c1da43ab85f60eaa1dcc15b0c720bdc1df43af83861cf21b5c2df0e7e0f0c1be42d985b20ee20e2c1c508fd03160da83af018a0daa0d4c1c3026b11d42dd81a9021904660118021031500ae015811881fb03f409a428d8dee0a3436742f381c60bca347c1c302b519de395874a8cd31cf40e781c909290ede0e4873c86df07341db431f85820c7a128c24d04c609421aac35506dd193615e831e8c970b7c0e98639055318741da405380a60144154830c86cf01741b340cd84e20332315c2710709186602e80d2811302240ba443185a6059c218435784de1d221a4c21f047509960e784d082330464132400786920d5c00346038dfa19ac12786f68bf71ae4361824f0cd10c4e16483128473091411c45bf85ba09e43a6423382f6074411945bb88ea056a1cec2bd021904be09781ae8027004c069412985a60e72089c12902250f060e982df02620f02054c0a9063110ae0e18734810f021c21545b58e7206aa2c8c2e1048a0bc2119c475075508c6118827d046508c611885408b1f03b402e806e84a70b7c12945538e2a1c3c127866c896f0b140ad44b3837e163a23ec7170caa036c3414375826211f41ba4359849a0ab2189c24504490bb61768224861f00940118294855b0c3c0de817b0559042e0bd82fd02150a2e17e830f049a0a2a085c24d0625042608583590695040e084810289630b34149428b85160be20d5c1bd035512be07280ee89570a7c167414b8046007c0a544a9838a07b21e4c67701b6192a062c0c50791129e0da81b2894b155428d81090a011286018802f01d90c960e7827d0649124e0e4873a85671cac2b2863905660dd2172c2d505c904060b0812d02011216098814f0eae0dd21d5c10d078a15940e183750566056a0d4c3c5056606a2197c2cb065d0d761ae83d0873b0af40ad433d84de0e72172c2bd05c9023e04783aa82d701d419e4163816e05aa031c0b302c500de01b84a880b7016c031448381860f2223fc16503d20f4a23dc47b0c1a0af4307447d86f20f4418c41a98aca06a223dc61108f60aac30782c10c120a8c16785a905fe15fc129c1cd04a618e223dc55f058a183a23ac2ab05620f0221ec2df0c71020e04183768803022c17743e5810a01ba1f1c2e1072f0b2415c42e582ca0b92179c08100e10aee1798634841308240f8822905750136028804c86c3085c02b4151863a0e5c134414b82960adc0a840af81c202ba056c09301590aee12e802c853b10041ff80568307024414e409d8306027203fc159004d018e03f8062846f08dc15c42b5837e06b2157c1c9033a1d7431c429d818e027a027c04f0b210a66059808d0135099607c82b484bf0d2c05340a38186028a050c091014108460e18210846709e4296423184fe17ea108c1c90b75013602680f683f7099c1b1839683df023c05e80ac823f193433c80d90d65041e0408376806f12e421e84bb01a2124c0e784af04fa1cf41eb832d06d212841ef833107b20e4c1ed875b06c20aec25b83e507c611d415582af0e820b8425a84ab020e08c40fd8299053a08cc108811f00f212b4126825f04ca00dc0f7447587ae0cb421e810c85330a2c14c42bb857612ea22bc0f30cf10ece1b483b308ad02ae02580aa85770aec258436d87120c8215dc2d305760c841eb832d076212e215dc26f095d041e1b682bd096e041c15184750965041e1b682bb05820b1425984a10522041c252819d094d11d6160836d887a0db42534457857e1d12118c1fb058609e41ed8361046110f625c82fd095910c60e783830c710ec615e831a87530ec419042cf859e0ea2191c5530c5501b602d807f00d905ae127808d00cd00de01b832302d510be0e681bf038a16fa003c09b000e042a215c0c901ed0f5617183d48817097434743d5811205cc02880f687a70af417f810c8793024404f420d841a1ac4107820b07a61aba106c20d0d5e0824355820503e61ab2106c3c90d6a08341e9c2210d550cf602c806900320cd419e43c986161ada1e1c72b0c710f0631c83bf8e7206a2109c08300bd07ce10981f2877b187418d42538c3a0c620bfc263012e09341294177860606740bb809702fd0dfe1bf863687770bf41b443a187420a121dbc2df0e990ed617e8318875f041c0c643ad83621ada1d5c0bd01550ea60838290874f17cc0f343a585fe0c620d5c17b035505260a482b8873f041c1678294873b098c39e85b505090e6e0d881de870b0bf41318385063106ce09981b287330bf41318285073e0e74196872b072b04341558320871f03cc35b43898c3a)) (q (ReplayFast.packedGroup 6 0xbfc2b44007800e186c2f886330ba218bc0bd8022800f001c0dd806b0bda01442f7406b800e06ec03586310e760f5c39b858d06e6173a035c007037601ac19181010e8d01ae00381bb00a31cec1eb832d0761008e31a861105160f2c326400780460cac028861b0be218d42e881bd0e1a1c7c38e81b9036e095c12a8719055a07cc17d800680a30cac108870d037206dc028829105a60af439d815b07ae0bf439b832d05361782028c187095606a2021c2fd0495008e028810b0046010c17083e301de091411f806b027e07cc1024043809e0a840214105836e06e4082818a8217008c027805102e503ae0ee858e8047008c150804f02ae010e06780d100de07b2011c2a100860a84195810b01d60c24011410b85420344085815501820a920aac0510545042e1958051009e0a841148295057609e41d883c50aca06ac153815501da06ec08542a783aa170a0f6c1ed054b0774076410b87620f14395873b0c3617c42e8810b0c210a8e027826b01560d2213cc5e904f217c205ac65b0e0e1bcc34486e500ef01dc05a42a1809e0bba13cc2790bb90a5631986170c62180430682a905850a4e37a868b0cba1c2405a86e6852318cc30b86310c1a17342dd85ec851b0ec41da853a850709d4361427b81de07cc18940938396024a13ac6c705021afa134c0550c36153c13d8604830f18c431681a90542189a07ec0fd030d09961db85bc84930bf4269424788f609920d0c1a30342092412380568353173c31681a90b1909960cc857e84bf073c359413982721a62125c2ff0b51055e16d830b00270b242c840118022004a0a9c31502a6055c328423981ae03ca08dc27702350096073802480c3048403041cb839612ba0e0c1c104c908c60d881dc827318f409c86928047008c34e40018d2219bc38586630e3e1bfc37580b303220002115c3a905cd07560ea86610455051e0dc81b7028e062a03ec07900fa194a116c67b0d8e036c3274229809e092a000c0770001064e0cb81930e11063e345867d031e1a020a2c4ed070a13aa05ac0b50289081615b8224824b04940c541458326000209fc13f028a0ae20a4c1410291080e05680ec8127024c28881c30a3907b606080ac83d31a6434d80dd0ce1079e019805683cb059c0b2840482ab0304055400182aa0002002c205045200120eac22b045a08a432f41a9874e1d2a07dc0fb062d0696065826a831b05e417f81a882ff070c19e416d84c60d5c13782828267084425985f0823709d413885fe816f015429b854f04da151a02ac23104ee09cc137852a80a30154028826a813716d4249404986660e82013c1c902f6012423a83c50635001e1cf8628800702dc13483450041000608d8007067e009c0008003013504a615e816507460c6a08cc2bd077a0d5a088c2a3059d04260e1863902030f5c39b832d053503be17082388013002415240ab80120d8200bc009002d015e004805680570b642f985be8017083c005401d803a00aa053c2c10755024e0e4836880d309bc1cc406584060422024c1c90565001606d80b3011a0974002825e80170a0400540478d6e1b1c06f864e808b0c0c0bf404386561b1a012c09301560dda002c34106c601a4002802c80471adc0f2869e804302dc053401f858e0a8c148400b8172096406d8269068a018a004c119008a010c0238049059a120408080090232113c21384850885002600481190016109c0108023031a06d4207816102da04040228043003e00940238049059a0c4c240848b06560bec16a828d07650026068811908b60024021806f0016109c0108023031a06d4207816102da01141ff80ef00ca1912080c119091d002e08c8111084e123c005848b07a60f142b282b5089e0f341ad82e5053e00e40228043008e012409481a509020404207400b8016044608c8434801704642478025051e04640228043003e011c0248427090211ac164800b076a04cc1e2840f0aca0ad4227811105d20892099c2ff054d046608c8133090e07540b281cd03da0df433b8440829b05e41e0413383aa07341b581d505be046420682cb026604c40d784408267075416f8119003e008c2268133061e0534219815f06b1075608c84248253008c01284b08233079c149811903aa105420881d1025107560f38119057a07540cc843683ab0a4c0ea41e78526046417181a503ce07a40ea840685270bf417d82cd08c107a608c81e705a6073425b41d58232075409441e782320b8c0d282d30832104420182fd039212da0d2c043003e008c02382d1026605cc0a6419983a60aba0a5c26f06d904660d2811903d2052c0e6841882970b24011802502960b0420c846105260a7c231874707b61d6c0f38438829710b417f83890715046608c81a503d2008c01282c9052a007c204819902960bb40054199836a066415882ab058211240d7843a83331064230819908890abe09883b883d306942324119834a0abc1668461083205840e681e903360462157c1a5083210b416f8161055e10e21c5c01f004a10f431c82dd0626105a0d2c41d07160bf420881cd004a0a3c0d2441d871610fa0d6c1d303590e2e1c585d308410e2e2e982fd083e0094147838b0839174e154874a86b30abc220433b85fa0d62187c1b506750b36166830e84ff09f413f8452895f073c0e0857a863f1d5430e831e8213) (ReplayFast.packedGroup 6 0x1c0409086d10e02047409186dd01f61bb200fc6b30cea18f406d806d0c91006600f84cd00320144271401f89ce007c25180190066138a00fc01909c61394273801f094e00d200fc00703c5006601b801909ce139400f84bd0322131200fc01f0076138200fc4e50032139c26c832507b600e4088801f094603fc097403b89ca006427384d9064a0d741eb4035897a0f4c1e2872b092600ec24982d30c72070c01a815a80770b4c0688017039e11fc2614033807600cc01b84c306a6073408184da807710c400c835707b60d4c01c82bf02ce09bc05580370862006412182bf02ce0b4c0e6812d02ba05ac09e403581a212fa019c3db0926130a018c2e302ce010a017c1e103961ada00bc49f006e127400b83c50e561d2c24a4017876a1262005c00b034100260058008801f002c00b400d80ae002e00680e5006600bc01a800b0476003c229845d02321162007c00f001600d40178030806700bc01a800b0476003c22a803186560752005c00f001602fc01d8033006200f407b84a0806700ec020800b001a00f401f83fd053a0fd415e819907e5002e01d800f006200cc017803f0656002c25381750171002e007832b00fe0034024800b07f502e6002815303ca108a018c241006206ec068800f017202fe246844b0846122432584668173003407280b909221144214846d057a0bf41b240b98172117c08c8468817305b4223841b0c9611c2018c00f00760104120800d007a00fc1fd802d053a0fdc0b683f88017002c1f9400d8062035c01e803b01e20032018c03104fa09c423c403188de09dc239400f817e1ad40078101017200d401886b901a61b0421586bb0cf2096c22380d107f1034e0a680e4801f040435a827f001b003c00680d701a600bc01886a70362047a080c6b508ba11e423684730d7209b413186c081cb001c01640b9817202fc1fe800f001a034c23b849102aa09dc071c1b10d4d02e605f8101094102ae169822a814f1ca4355872480ff0fbc1f883eb006a00cc0178031017e01fc1f08277045a19e434b86bb07da0fa414b825b061605fa03fc0bf07e212841f681bb05ae18e41eb8737065a0a6c06883e680170b8c01d803f02ca002a03ec37305ea04a2033c3a30761010e0b78004805b153428c8043005a0ed41e2872b0926153a02cc1c9070500b62a7854b005a150402c832f0a5a153416183d7065a0ed402140598a9a148c02c850b02221524053851880b3148c2a682ff04661462016c54d09f613bc02183bb078a1cac3a585188033001c24d400b82e6001634e80f30d3a1bfc00586fd000a060c335400581c6194c00c86fb00fa002c37e80cb015e19fc03380050df2013c055401981ca1bd4071865300161bf406580af0cfe019c045821f03ce015c36a81590825002e057867f01ae096407180e50ca600b406180c90cd6018c00583470df60cd400c82230c7d006633586f50cfe016403a807f0daa00640928048805b120c07286f501c6194c057867f04b2019c335808d00161bec045802d00ae079c36a81590835019e026869c805b19ac100821f0436085437e86f70c061be405c81f1045e095c01683870686026403380d982fa012203fc0d9032e0a6403f40438c22010c00385388087183c2bf81d90352178423d85790326157c1eb832d021a053c02180c50c1106a630882470c1d064e3a3860a8323075c17f8191021a0aac31c818f831e0f7a0c8c1d706fd063e1988636806f12e401b83c5076a12b201bc0370976070c3958747096902a621780a90ae606f42bd418d80ba0f920c3c6a10d4e0374339416182c21a820bfc3c90d8105860b086a682f3124c289416181be191a0adc1c10386125a09ac2df0269055613b825e829b09bc139845280cf093c033413b831e064409d413f8dce064c345413b832e1b6a099c71f0e3a0a0438d412b8d0e196438286e300ee1bc2085c1530dea1b540ac8652820303440ee406b8d4a01ac35340a98386042a035c2810d4501260038049020216c42dc81330202012406885a10b7202a42db806b0ad502a6080804901a216842dc82e1072e16b4095856b05fa06fc05441338b4a09b41c285ac8253059425441018092040431283a507960ce40948606820303440038101074a0f2c1998045078a159402485e7056a160a080c049000e1854022839106be04ca024c049000e040413785af027603442ce413b804e165a080c0d1009204042d7859d0b4e0ed41e2872b075d04060038049036e040435387170656038c11f410182760e142cd81010b4504ee2cf817f0b5501260688007009204fc1d283c5079e15941a8813b012e035209dc5df035a15f2024c26f009204ec0a6818d0ae902fe01d80be809301141318048829b04ec2c0413f8b5e16140a685ea827709bc16f832107ae0cb41ec8333029a01141d285e4826b073421e8337064d016e02d823e826705dc2ec412f858a0584096813a825305dc2e5410b839a15b2080c2dd021103be0ce81c480d706fc094405189ca139c16982bd04921a3a003c0d1000d008e38a868304b21c5a003c0070be217bc2bb85e105fa0c641e2872b026610f2003c0070b9e05ec31a83c10b19001e003861b0ba20cec3084007800e04cc01180510ae2162411982d705f604bc2c381110ab901460cc864b08f5008e011817902f61662011c3c1026a))) (q (q (ReplayFast.packedGroup 6 0x16001809d0306016c01f830d03de06c404a8005000e00360798034800b00fc02f83b1000a00342b085c90c3e059c02c400d86ae0f5c1a780d4800b159c2ec862502ce00340028127002a02241bd405f879e0d4406a405b8306000c04e802102fa06140dc8137007e08c405481ef061a1c7438486d30176044c00686e701f2018202bc087028d01460548028808b02a401680b4804f176c2fe85c1004e17fa01bc03d002500660228013006e13a426e827d0cd20f740b884d5003201140668012806f011402880f30026006413b803701c60552028c0450026006426f862b09ad01160688036802f005c053868d04b21c8a021c1cf038e176201ac013073602c401e402b8056047a019c1b90311008e0408022806302cc33a402b8056014433a402d805a0a04095402d8d0a1b8432b86ef00ee1c0a010c05f01e600b40db805f002605840108186805b017c0ed402b80a2037c321401783f21aac20580a68027005c01a8013006600c42904013806a004c016802b0a0e01a42844033806a004c016803300ca15e427b806909f100ce0198013074a0f143958035011a010c3aa836f09f900d60158013005a143c29f8547006a0ed2019c0330056143c009851d01de140a019c013057a00ac01982ff0a0a0ef42494033802600b416982bd073a052c1e2872b0926145a018c031078a1cac016801704de0edc28840318026005c1da851e8057005c0158521005a004c29380690a3d00ae01581b503c606ca015c0650062004c032802d0056151c01983850a7d00ce021805b014900ae00980f5005a15e4015826f09f100ae1e78171078a1cac0168285076e145413184f8802f005c28e801300ae13d200bc013002e08cc1ba8502802f004c00b82f7034e024c23a819900260bf427b401780260bf429f40138a36005c2a88289008a14f41808545049a156c0e4831100ea02ac1ed83d90eb60e4c17c802d04c609bc1b8826103f206542aa802b03fa00cc14f807900e2004c109823c808b146c022855b0a1a07240c7873a808b01140f184a7006213c200bc01709e2156c28084a5026902ae2ad81c9087a140200bc0450a360314286819d002e02ac19c81770a7902ae2ad81c9070207aa001c03f000501162ad851b0a4a05ec1e08500805f0114017401b85c6006a011c023005d016e02d802e814b09ec017400b801600ba050c3c7005d02660ab802e8027004c017408985c60222004c009005d025e1cb802e811b0cbc017408185d600ba03fc2e9005d01e6170802e80eb0b240174071848a00ba035c2f1005d014606e805080cb0194278402f80e201ac017832b038e035c07983ad0d5100be03580d1005e14ea035c06b00e200bc2f180270c2501c62e3802f805e01c403586230676175a038c06b05fa0c641e2872b03861d1c191402f80d60bf42a1802f06320f1439580d100e100be2a1802f00d613fc14683c50e560dbc2ac407184ca17da017c07101ae150c0d380f3005d01c6035807105fa0c641e7817101ae0a14143824101e60cac13a407181ca01ac03885cd077e06aa038c0d700e200642f6854301e61a9c0da85b3012e028433340718b1601ac2b183bb078a1cac357863280d71754038806b01a2155a038c06b0aae001c31d86210bea09bc0e8873d07ae1cdc1b9859280d7188405280d70c6209c4058845680030034000857304de15ba021c043016d01560a1818a806714dc29a80330a5219341e2872b02f100ce299852b0a5200b429b805500d614d4019825103ee0a3c297831f0a6101ae29a82fd0a5100f601e86b680cb00b427984ed04de0512031c1b10005017e0248036808b0b2c175804480af0b7c084402f865600ba01bc03700be04c4031805f00ae0dcc1bc83d107be0ed43a584d680af017c2648057078a0ed4260406389d2131c16f81ae80bf134426584cf04a600da02bc1d305be0f0a029c1ef0311014606d8648808b06e40354043823609a2020c307031100c6018803f85c60caa01ec6c701ba19ea01dc0a90d6d008e042802280730a0c003403587960ccc022801680670e34199872b07960e52014c6b10d5a1aca011c07105c2017a00dc0c90035008607383668037032c029400d827604fa001c6a90006041c32a80750c8201e411187128007010c38a8003001a00fc389400d801a010c38a803b0d060104336808d0166008c23e8021069a00d4194805104cd003600180430e2a1c5c1408713001a006c103803903fd006e021871500061c5c1408713008200d4021871500061c5c14087130d5200ec01182f3044e08d4388801b00ca00f200dc0430076008c38a8683008219b405981fa801b010c38a80030e2e0a0438980850d5200ec0118683008219b404680b3003600a406b8021068e0d2c1a18051063a0034387855302c6036404c400d8436045c01980c90019000e021803b0046015c02880430e2a00ec34180410cda023400186a900761a0c38b847d01ba02040cf870c80af0144021871500761a0c020866d0166006c014803302a101460218715041e082c01e871280871aa411c804300761a0c020866d00a2087410b871100ae018c12e871680af1c3c389803b0d060d2c1b182090e2d01460d286a880871004354404189061aa201fc2810e2d00f6110870e807702bc3544039846a1c4201ac2210aa500c609b80308067) (ReplayFast.packedGroup 4 0x2a4002802900fe014c0a4818a80270034003804b001a033c05481dd000603b4037807100510046006800300f203aa000c021034602bc1aa80cb0186041c07981250042068c06b8003015202d4003802d000201fc020818b0282025a006c00d03be003400880910c32023c0158012802300340ef8017001a004c058802b0042006c00f86a10cca0604041803103d201ec349820d00da00840be801102be04e400e81150d29006e0068092802f003400980b10056008402e80030312062c0dc8141014201ca006c1e300260034058802a801b003400a800300460174041807300f20c140354015800601d2006c0630026011c012803c8003042c00040058152077435b40038006003401f8005002603cc1cd81cf0d6d00160038049001a00fc002800301a206e41688017004e015c00d801503e6089200dc22101160e7c00d80f6804f0a0c11086c70bf609bc2ef809b0b89005e068804f00060bbc01f823100750056068803901c2041c00b81d50476009a006c003001a00fc00a85f9006a010c0688012806b06c4068838e802b00342ec807d0b2900360018231000600fc00680d1002a012406b800501c2041c01f82bd06360f4419880a907aa019c0f5816903360494149401581a200ea002c00300b606c401f81ef000a129c02480a3006d)) (q (ReplayFast.packedGroup 3 0x340038309026500160048021000a00ca004c003001e00340098007000202b401081dd002a005c0048011061a00bc0c5818900d606e40a082370319005e0428050802b003400981dd0002080a009c00f001a00040578355020e013410c80f70116001c06b8021031204140878044801f00340098001020a003c0fa826a801b03cc006401383120082000c021034600040dc8189009600040dc80210346030c05e800d002a004406780fd0571000600080210346005c00280c3017a004a00bc0210002068c063800580aa0622000c0010096000c00680050182026407540058002003400180210346001c00980e903de) (ReplayFast.packedGroup 1 0x1900020344006400180060244000809e8007001401080030016001418381dd0152))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11330 : (runProg 5 (evenMask 217) (s11330,get4 s11330 0) p11330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h87 h91 h96 h102 h109 h111 h112 h123 h124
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u110 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2347 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2348 110)
  have u106 := (R u110 (R u109 (R u102 Z2379 102) 109) 110)
  have u126 := (R u110 (R u109 (R u102 Z2382 102) 109) 110)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s11330 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1818,(R Z4120 u127 127),(R Z5734 u112 112)⟩,⟨(R u68 Z365 68),Z2459,(R Z4692 u127 127),(R Z7247 u64 64)⟩,⟨Z882,(R u57 Z2954 57),(R (R Z4935 u87 87) u126 126),(R (R Z7696 u30 30) u64 64)⟩,⟨Z1325,Z3616,(R (R (R Z5275 u87 87) u106 106) u126 126),Z1325⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u110 (R u102 Z1961 102) 110),(R Z4238 u87 87),(R (R Z5812 u107 107) u126 126)⟩,⟨(R (R Z491 u78 78) u106 106),Z2667,(R (R Z4751 u78 78) u87 87),(R (R Z7444 u16 16) u30 30)⟩,⟨(R u4 Z984 4),(R (R Z3232 u59 59) u64 64),(R Z4970 u107 107),(R Z7822 u64 64)⟩,⟨(R u124 Z1435 124),Z3760,(R Z5339 u127 127),(R u124 Z1435 124)⟩⟩,⟨⟨(R u68 Z163 68),Z2030,(R (R Z4362 u91 91) u126 126),(R (R Z6847 u30 30) u64 64)⟩,⟨(R u68 Z581 68),(R u53 Z2758 53),(R (R (R Z4803 u78 78) u91 91) u106 106),(R (R Z7480 u16 16) u111 111)⟩,⟨Z1107,Z3386,(R (R Z5022 u107 107) u112 112),Z1107⟩,⟨(R u32 Z1556 32),Z3866,(R (R Z5455 u91 91) u107 107),(R u32 Z1556 32)⟩⟩,⟨⟨(R Z250 u38 38),(R Z2212 u59 59),(R Z4566 u106 106),(R Z7026 u64 64)⟩,⟨(R u77 Z732 77),(R u117 Z2835 117),(R (R Z4883 u78 78) u112 112),Z7599⟩,⟨(R u32 Z1184 32),Z3539,(R (R Z5163 u107 107) u126 126),(R u32 Z1184 32)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z3976 u78 78),(R (R Z5544 u106 106) u112 112),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u4 Z1831 4),(R Z4150 u106 106),(R (R Z5768 u106 106) u112 112)⟩,⟨(R u68 Z377 68),(R u57 (R u53 Z2512 53) 57),(R Z4716 u126 126),(R Z7262 u111 111)⟩,⟨Z935,(R u124 (R u123 Z3088 123) 124),(R Z4943 u107 107),(R Z7704 u64 64)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3647,(R (R (R Z5293 u87 87) u112 112) u115 115),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1982,(R (R Z4252 u87 87) u127 127),(R (R Z5842 u112 112) u127 127)⟩,⟨Z515,(R Z2715 u115 115),(R (R Z4770 u78 78) u87 87),(R (R (R Z7452 u16 16) u30 30) u64 64)⟩,⟨(R u68 Z1006 68),(R Z3237 u59 59),(R Z5002 u106 106),(R (R Z7847 u64 64) u111 111)⟩,⟨(R Z1469 u30 30),Z3787,(R (R Z5375 u106 106) u112 112),(R Z1469 u30 30)⟩⟩,⟨⟨(R u68 Z167 68),(R u102 Z2072 102),Z4398,(R Z6937 u16 16)⟩,⟨(R u68 Z589 68),(R u117 (R u102 Z2782 102) 117),(R (R (R Z4812 u78 78) u91 91) u127 127),Z7490⟩,⟨Z1120,Z3425,(R Z5036 u112 112),Z1120⟩,⟨(R u32 Z1560 32),Z3875,(R (R (R Z5479 u91 91) u107 107) u126 126),(R u32 Z1560 32)⟩⟩,⟨⟨Z303,(R Z2267 u60 60),(R (R Z4584 u106 106) u126 126),(R (R Z7081 u16 16) u64 64)⟩,⟨(R u77 Z743 77),Z2893,(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z7611 u64 64)⟩,⟨(R u32 Z1202 32),Z3570,(R (R Z5201 u87 87) u112 112),(R u32 Z1202 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z4016 u78 78) u107 107),(R (R Z5552 u107 107) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u4 Z1837 4),(R (R Z4194 u87 87) u91 91),(R (R (R Z5773 u106 106) u112 112) u127 127)⟩,⟨(R u77 (R u65 Z418 65) 77),(R (R Z2608 u113 113) u122 122),(R (R Z4732 u126 126) u127 127),(R (R Z7291 u64 64) u111 111)⟩,⟨(R (R Z967 u91 91) u115 115),(R u57 (R u53 Z3116 53) 57),(R Z4952 u91 91),(R (R Z7753 u30 30) u64 64)⟩,⟨Z1347,Z3715,(R (R Z5303 u87 87) u115 115),Z1347⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1998,(R Z4294 u115 115),(R (R Z5848 u112 112) u126 126)⟩,⟨(R (R Z545 u91 91) u107 107),(R u53 Z2725 53),(R (R (R Z4777 u78 78) u87 87) u112 112),(R Z7456 u16 16)⟩,⟨(R u53 Z1038 53),Z3339,(R Z5007 u115 115),(R u53 Z1038 53)⟩,⟨(R u77 Z1476 77),Z3826,(R (R Z5389 u107 107) u127 127),(R u77 Z1476 77)⟩⟩,⟨⟨(R u68 Z171 68),(R Z2157 u46 46),(R Z4420 u127 127),(R Z6970 u64 64)⟩,⟨(R u109 (R u77 Z641 77) 109),(R u117 (R u102 Z2789 102) 117),(R (R Z4825 u78 78) u127 127),(R (R Z7530 u30 30) u64 64)⟩,⟨Z1128,Z3456,(R Z5045 u126 126),Z1128⟩,⟨Z1566,Z3879,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1566⟩⟩,⟨⟨(R Z332 u87 87),Z2408,(R (R Z4616 u107 107) u126 126),(R Z7190 u16 16)⟩,⟨(R (R Z806 u78 78) u112 112),Z2908,(R Z4919 u126 126),Z7655⟩,⟨(R (R Z1232 u87 87) u96 96),Z3589,(R (R (R Z5215 u87 87) u91 91) u112 112),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z4048 u78 78) u127 127),(R (R Z5571 u112 112) u127 127),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u68 Z1854 68),(R (R Z4214 u87 87) u106 106),(R (R (R Z5800 u107 107) u112 112) u126 126)⟩,⟨Z462,(R Z2634 u59 59),(R (R Z4741 u78 78) u106 106),(R Z7425 u16 16)⟩,⟨(R u4 Z973 4),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4959 u91 91) u112 112),(R Z7781 u64 64)⟩,⟨(R Z1363 u59 59),Z3732,(R (R Z5320 u91 91) u112 112),(R Z1363 u59 59)⟩⟩,⟨⟨(R u68 Z159 68),(R (R Z2024 u101 101) u111 111),(R (R Z4330 u91 91) u106 106),(R (R Z5865 u115 115) u127 127)⟩,⟨(R u4 Z561 4),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R (R (R Z4782 u78 78) u87 87) u126 126),(R (R Z7467 u16 16) u64 64)⟩,⟨Z1088,Z3357,(R (R Z5014 u106 106) u112 112),Z1088⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z3833,(R (R Z5417 u126 126) u127 127),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z176 1),Z2196,(R Z4548 u126 126),Z7004⟩,⟨Z722,(R u53 Z2818 53),(R (R (R Z4869 u78 78) u107 107) u112 112),Z7586⟩,⟨Z1146,Z3503,(R Z5053 u127 127),Z1146⟩,⟨Z1573,Z3883,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1573⟩⟩,⟨⟨(R u4 Z341 4),Z2418,(R (R Z4672 u112 112) u127 127),(R (R Z7199 u16 16) u111 111)⟩,⟨(R u1 Z814 1),(R (R u57 Z2929 57) u59 59),(R (R Z4928 u87 87) u107 107),(R Z7672 u64 64)⟩,⟨(R u57 Z1242 57),Z3596,(R Z5231 u87 87),(R u57 Z1242 57)⟩,⟨Z1765,(R Z4088 u107 107),(R (R Z5586 u126 126) u127 127),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u4 Z1822 4),(R Z4122 u87 87),(R (R Z5736 u112 112) u126 126)⟩,⟨(R u68 Z366 68),(R (R Z2475 u46 46) u64 64),(R (R Z4702 u115 115) u126 126),(R (R Z7256 u30 30) u64 64)⟩,⟨Z885,(R u57 Z2956 57),(R (R Z4936 u87 87) u127 127),Z7699⟩,⟨Z1326,Z3619,(R (R (R Z5276 u87 87) u106 106) u127 127),Z1326⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u110 (R u102 Z1965 102) 110),(R Z4240 u87 87),(R (R Z5813 u107 107) u127 127)⟩,⟨(R (R Z492 u78 78) u106 106),(R u124 Z2703 124),(R (R Z4761 u78 78) u112 112),(R (R Z7447 u16 16) u30 30)⟩,⟨(R u4 Z987 4),(R (R Z3233 u59 59) u64 64),(R Z4972 u112 112),(R Z7826 u64 64)⟩,⟨(R u124 Z1436 124),Z3762,(R Z5363 u106 106),(R u124 Z1436 124)⟩⟩,⟨⟨(R u68 Z164 68),Z2038,(R (R Z4366 u91 91) u127 127),(R Z6902 u16 16)⟩,⟨(R u68 Z583 68),(R u53 Z2760 53),(R (R (R Z4804 u78 78) u91 91) u107 107),(R (R Z7482 u16 16) u64 64)⟩,⟨Z1113,Z3413,(R Z5025 u107 107),Z1113⟩,⟨(R u32 Z1557 32),Z3868,(R (R Z5457 u91 91) u112 112),(R u32 Z1557 32)⟩⟩,⟨⟨(R Z275 u78 78),Z2243,(R (R Z4570 u106 106) u115 115),(R (R Z7035 u64 64) u111 111)⟩,⟨(R u77 Z733 77),Z2859,(R (R Z4885 u78 78) u112 112),Z7600⟩,⟨Z1186,Z3540,(R Z5174 u112 112),Z1186⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R Z3981 u78 78) u87 87),(R Z5547 u106 106),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u4 Z1833 4),(R Z4170 u115 115),(R (R (R Z5769 u106 106) u112 112) u115 115)⟩,⟨(R u68 Z378 68),(R u57 (R u53 Z2518 53) 57),(R Z4718 u127 127),(R Z7264 u64 64)⟩,⟨Z938,(R u124 Z3095 124),(R Z4945 u112 112),(R (R Z7731 u64 64) u111 111)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3684,(R (R Z5294 u87 87) u112 112),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1984,(R Z4254 u91 91),(R (R Z5843 u112 112) u115 115)⟩,⟨(R Z540 u91 91),(R u53 Z2721 53),(R (R Z4773 u78 78) u87 87),(R Z7453 u16 16)⟩,⟨Z1023,(R (R (R (R Z3314 u96 96) u112 112) u126 126) u127 127),(R Z5003 u107 107),Z1023⟩,⟨(R (R Z1470 u13 13) u30 30),Z3789,(R (R Z5380 u106 106) u126 126),(R (R Z1470 u13 13) u30 30)⟩⟩,⟨⟨(R u68 Z168 68),(R Z2081 u112 112),Z4408,(R Z6941 u16 16)⟩,⟨(R u68 Z590 68),(R u117 Z2783 117),(R (R Z4816 u78 78) u106 106),Z7492⟩,⟨Z1123,Z3427,(R Z5038 u112 112),Z1123⟩,⟨(R u32 Z1561 32),Z3876,(R (R (R Z5480 u91 91) u107 107) u127 127),(R u32 Z1561 32)⟩⟩,⟨⟨Z316,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R Z4586 u106 106) u127 127),(R Z7117 u64 64)⟩,⟨(R u77 Z745 77),Z2899,(R Z4911 u106 106),(R (R Z7631 u64 64) u111 111)⟩,⟨Z1205,Z3577,(R (R Z5207 u87 87) u127 127),Z1205⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z4024 u78 78) u112 112),(R (R Z5557 u107 107) u126 126),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u68 Z1848 68),(R (R Z4196 u87 87) u91 91),(R (R Z5785 u106 106) u127 127)⟩,⟨(R u77 (R u65 Z424 65) 77),(R Z2609 u113 113),(R (R Z4734 u78 78) u87 87),(R Z7402 u16 16)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R u57 (R u53 Z3123 53) 57),(R Z4955 u91 91),(R (R Z7758 u30 30) u64 64)⟩,⟨Z1349,Z3719,(R (R Z5308 u87 87) u126 126),Z1349⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2003,(R Z4306 u126 126),(R (R Z5849 u112 112) u127 127)⟩,⟨(R u4 Z548 4),(R u53 Z2729 53),(R (R Z4778 u78 78) u87 87),(R (R Z7458 u16 16) u111 111)⟩,⟨(R u117 Z1058 117),Z3341,Z5008,(R u117 Z1058 117)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3827,(R Z5399 u112 112),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),(R Z2159 u46 46),(R Z4520 u107 107),(R Z6981 u64 64)⟩,⟨(R (R u77 Z646 77) u78 78),(R u53 Z2808 53),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z7538 u64 64)⟩,⟨Z1134,Z3489,(R Z5047 u115 115),Z1134⟩,⟨Z1568,Z3880,(R (R Z5499 u91 91) u115 115),Z1568⟩⟩,⟨⟨(R Z333 u87 87),Z2409,(R (R Z4620 u107 107) u127 127),(R (R Z7192 u16 16) u30 30)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2909,(R Z4920 u127 127),(R Z7657 u111 111)⟩,⟨(R (R Z1233 u87 87) u96 96),Z3591,(R (R (R Z5221 u87 87) u91 91) u127 127),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u65 Z1689 65),(R Z4056 u87 87),(R Z5577 u115 115),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u68 Z1857 68),(R (R Z4220 u87 87) u107 107),(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨Z464,(R Z2635 u59 59),(R (R Z4744 u78 78) u112 112),(R (R Z7431 u16 16) u111 111)⟩,⟨(R u4 Z976 4),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4964 u91 91) u126 126),(R Z7786 u64 64)⟩,⟨Z1394,Z3756,(R Z5330 u106 106),Z1394⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z2025 u101 101) u111 111),(R Z4346 u91 91),(R (R Z5871 u126 126) u127 127)⟩,⟨(R u4 Z566 4),Z2753,(R (R (R Z4783 u78 78) u87 87) u127 127),(R (R Z7471 u16 16) u111 111)⟩,⟨(R Z1098 u30 30),Z3373,(R Z5017 u106 106),(R Z1098 u30 30)⟩,⟨Z1553,Z3837,(R (R Z5424 u91 91) u112 112),Z1553⟩⟩,⟨⟨(R u65 Z202 65),Z2198,(R Z4550 u127 127),(R Z7006 u111 111)⟩,⟨Z723,(R u53 Z2819 53),(R (R (R Z4871 u78 78) u107 107) u115 115),(R Z7587 u64 64)⟩,⟨Z1151,Z3531,(R (R Z5056 u126 126) u127 127),Z1151⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z3884,(R Z5533 u107 107),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩⟩,⟨⟨(R u4 Z346 4),Z2419,(R Z4674 u115 115),(R (R Z7201 u16 16) u64 64)⟩,⟨(R u65 Z840 65),(R u57 Z2951 57),(R (R Z4930 u87 87) u112 112),(R Z7677 u64 64)⟩,⟨(R u57 Z1248 57),Z3613,(R (R Z5234 u87 87) u127 127),(R u57 Z1248 57)⟩,⟨Z1782,Z4108,(R (R Z5718 u107 107) u112 112),Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u4 Z1825 4),(R Z4124 u87 87),(R (R Z5737 u112 112) u127 127)⟩,⟨(R u68 Z367 68),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4706 u115 115) u127 127),Z7259⟩,⟨Z895,(R u124 (R u123 Z3083 123) 124),(R Z4937 u91 91),Z7700⟩,⟨Z1331,Z3620,(R (R (R Z5283 u87 87) u107 107) u126 126),Z1331⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u102 (R Z1973 u101 101) 102),(R (R Z4246 u87 87) u126 126),(R (R (R Z5816 u107 107) u126 126) u127 127)⟩,⟨Z512,(R u124 Z2709 124),(R (R Z4768 u78 78) u87 87),(R (R Z7448 u16 16) u30 30)⟩,⟨(R u68 Z999 68),(R (R Z3234 u59 59) u64 64),(R Z4977 u126 126),(R (R Z7831 u64 64) u111 111)⟩,⟨(R (R Z1441 u91 91) u96 96),Z3763,(R Z5372 u127 127),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u68 Z165 68),(R u102 Z2059 102),(R Z4382 u106 106),(R Z6934 u16 16)⟩,⟨(R u68 Z586 68),(R u53 Z2762 53),(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R Z7486 u16 16) u111 111)⟩,⟨Z1118,Z3422,(R (R Z5027 u107 107) u126 126),Z1118⟩,⟨(R u32 Z1558 32),Z3873,(R (R (R Z5464 u91 91) u106 106) u107 107),(R u32 Z1558 32)⟩⟩,⟨⟨Z301,Z2246,(R Z4574 u106 106),(R Z7073 u16 16)⟩,⟨(R u77 Z734 77),(R Z2881 u64 64),(R (R (R Z4887 u78 78) u112 112) u126 126),(R Z7602 u111 111)⟩,⟨(R u32 Z1191 32),Z3550,(R Z5183 u115 115),(R u32 Z1191 32)⟩,⟨(R u32 Z1611 32),(R (R Z3983 u78 78) u87 87),(R (R Z5549 u106 106) u126 126),(R u32 Z1611 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u4 Z1834 4),(R Z4182 u126 126),(R (R Z5770 u106 106) u112 112)⟩,⟨(R u1 Z389 1),Z2576,(R Z4720 u127 127),(R Z7277 u64 64)⟩,⟨(R (R Z964 u87 87) u91 91),(R u124 (R Z3104 u122 122) 124),(R Z4950 u126 126),(R (R Z7740 u30 30) u64 64)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3707,(R (R (R Z5296 u87 87) u112 112) u126 126),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1986,(R Z4274 u106 106),(R (R (R Z5845 u112 112) u115 115) u126 126)⟩,⟨(R (R Z543 u91 91) u107 107),(R u53 Z2722 53),(R (R (R Z4774 u78 78) u87 87) u106 106),(R Z7454 u16 16)⟩,⟨(R u53 Z1027 53),Z3331,(R Z5005 u112 112),(R u53 Z1027 53)⟩,⟨(R (R Z1471 u13 13) u30 30),Z3792,(R (R Z5381 u106 106) u127 127),(R (R Z1471 u13 13) u30 30)⟩⟩,⟨⟨(R u68 Z169 68),(R u57 Z2086 57),(R Z4414 u126 126),(R (R Z6943 u16 16) u111 111)⟩,⟨(R u109 (R u77 Z638 77) 109),(R u117 (R u102 Z2785 102) 117),(R (R Z4819 u78 78) u112 112),(R Z7500 u64 64)⟩,⟨Z1125,Z3430,(R (R Z5040 u112 112) u126 126),Z1125⟩,⟨(R u32 Z1562 32),Z3877,(R (R Z5490 u91 91) u112 112),(R u32 Z1562 32)⟩⟩,⟨⟨(R Z328 u87 87),Z2406,(R (R Z4588 u106 106) u127 127),(R (R Z7136 u30 30) u64 64)⟩,⟨(R Z756 u111 111),Z2905,(R Z4912 u107 107),(R (R Z7651 u30 30) u64 64)⟩,⟨(R (R Z1229 u87 87) u96 96),Z3579,(R (R Z5208 u87 87) u91 91),(R (R Z1229 u87 87) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z4032 u78 78) u115 115),(R Z5568 u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u68 Z1851 68),(R Z4198 u87 87),(R (R (R Z5788 u106 106) u126 126) u127 127)⟩,⟨Z440,(R (R Z2611 u113 113) u122 122),(R (R Z4736 u78 78) u91 91),(R Z7414 u16 16)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R Z3179 u46 46) u64 64),(R (R Z4956 u91 91) u106 106),(R (R Z7762 u30 30) u64 64)⟩,⟨Z1355,Z3725,(R (R (R Z5312 u87 87) u126 126) u127 127),Z1355⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2010,(R Z4310 u127 127),(R (R (R Z5852 u112 112) u126 126) u127 127)⟩,⟨(R u4 Z554 4),(R u53 Z2732 53),(R (R (R Z4779 u78 78) u87 87) u115 115),(R Z7459 u16 16)⟩,⟨(R Z1070 u87 87),Z3352,(R Z5010 u126 126),(R Z1070 u87 87)⟩,⟨Z1531,Z3829,(R Z5408 u115 115),Z1531⟩⟩,⟨⟨(R u68 Z173 68),Z2190,Z4540,(R (R Z7000 u30 30) u64 64)⟩,⟨(R (R (R (R Z675 u13 13) u16 16) u30 30) u46 46),(R u53 Z2810 53),(R (R (R Z4866 u78 78) u106 106) u126 126),(R Z7577 u64 64)⟩,⟨Z1135,Z3493,(R (R Z5049 u115 115) u126 126),Z1135⟩,⟨Z1571,Z3881,(R (R Z5504 u91 91) u126 126),Z1571⟩⟩,⟨⟨(R u4 Z335 4),Z2410,(R (R Z4666 u112 112) u126 126),(R Z7193 u16 16)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2911,(R (R Z4922 u87 87) u91 91),(R Z7659 u64 64)⟩,⟨(R Z1234 u96 96),Z3593,(R (R Z5225 u87 87) u106 106),(R Z1234 u96 96)⟩,⟨(R (R (R Z1706 u101 101) u105 105) u113 113),Z4068,(R Z5582 u126 126),(R (R (R Z1706 u101 101) u105 105) u113 113)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u68 Z1859 68),(R Z4230 u87 87),(R (R Z5807 u107 107) u115 115)⟩,⟨(R Z487 u78 78),(R Z2639 u59 59),(R (R Z4749 u78 78) u126 126),(R (R Z7433 u16 16) u64 64)⟩,⟨(R u4 Z978 4),(R (R Z3183 u30 30) u46 46),(R (R Z4965 u91 91) u127 127),(R Z7790 u64 64)⟩,⟨(R u32 Z1395 32),Z3758,(R Z5331 u107 107),(R u32 Z1395 32)⟩⟩,⟨⟨(R u68 Z161 68),(R Z2026 u101 101),(R (R Z4350 u91 91) u115 115),(R Z6784 u16 16)⟩,⟨(R u68 Z574 68),(R u53 Z2755 53),(R (R Z4792 u78 78) u112 112),(R (R Z7473 u16 16) u64 64)⟩,⟨(R Z1100 u30 30),Z3384,(R (R Z5019 u106 106) u126 126),(R Z1100 u30 30)⟩,⟨(R u32 Z1554 32),Z3854,(R Z5427 u91 91),(R u32 Z1554 32)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z2207,(R Z4552 u127 127),(R Z7008 u64 64)⟩,⟨Z724,(R u53 Z2820 53),(R (R (R Z4874 u78 78) u107 107) u126 126),(R (R Z7596 u30 30) u64 64)⟩,⟨Z1153,Z3534,(R (R Z5066 u87 87) u112 112),Z1153⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),Z3885,(R Z5535 u112 112),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩⟩,⟨⟨(R u4 Z353 4),Z2420,(R Z4686 u126 126),(R Z7226 u64 64)⟩,⟨(R u65 Z843 65),(R u57 Z2952 57),(R (R Z4932 u87 87) u115 115),(R Z7681 u64 64)⟩,⟨Z1288,Z3614,(R (R (R Z5268 u87 87) u106 106) u107 107),Z1288⟩,⟨Z1787,(R Z4116 u126 126),(R (R Z5723 u107 107) u126 126),Z1787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u4 Z1827 4),(R Z4130 u91 91),(R (R (R Z5760 u106 106) u107 107) u127 127)⟩,⟨(R u68 Z371 68),(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4714 u126 126),Z7260⟩,⟨Z908,(R u124 (R u123 Z3085 123) 124),(R Z4942 u106 106),(R Z7702 u111 111)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3644,(R (R Z5292 u87 87) u112 112),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1977,(R (R Z4250 u87 87) u127 127),(R (R Z5841 u112 112) u126 126)⟩,⟨Z514,(R u124 Z2710 124),(R (R (R Z4769 u78 78) u87 87) u91 91),(R (R (R Z7450 u16 16) u30 30) u111 111)⟩,⟨(R u68 Z1002 68),(R Z3235 u64 64),(R Z4978 u127 127),(R (R Z7841 u64 64) u111 111)⟩,⟨Z1447,Z3786,(R (R Z5373 u106 106) u107 107),Z1447⟩⟩,⟨⟨(R u68 Z166 68),(R u102 Z2068 102),(R Z4388 u107 107),(R (R Z6936 u16 16) u30 30)⟩,⟨(R u68 Z587 68),(R u117 Z2780 117),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R (R Z7487 u16 16) u64 64) u111 111)⟩,⟨Z1119,Z3424,(R (R Z5028 u107 107) u127 127),Z1119⟩,⟨(R u32 Z1559 32),Z3874,(R (R Z5469 u91 91) u106 106),(R u32 Z1559 32)⟩⟩,⟨⟨Z302,(R Z2266 u60 60),(R Z4576 u106 106),(R (R Z7079 u16 16) u111 111)⟩,⟨(R u77 Z742 77),(R Z2883 u64 64),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z7604 u64 64)⟩,⟨(R u32 Z1197 32),Z3566,(R (R Z5192 u126 126) u127 127),(R u32 Z1197 32)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z3996 u78 78),(R (R Z5550 u106 106) u127 127),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u4 Z1836 4),(R Z4186 u127 127),(R (R (R Z5772 u106 106) u112 112) u126 126)⟩,⟨(R u65 Z415 65),(R (R Z2607 u113 113) u122 122),(R (R Z4730 u126 126) u127 127),(R Z7286 u64 64)⟩,⟨(R (R Z966 u87 87) u115 115),(R u57 (R u53 Z3110 53) 57),(R Z4951 u127 127),(R (R Z7747 u30 30) u64 64)⟩,⟨Z1346,Z3710,(R (R (R Z5297 u87 87) u112 112) u127 127),Z1346⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1995,Z4290,(R (R (R Z5846 u112 112) u115 115) u127 127)⟩,⟨(R (R Z544 u91 91) u107 107),(R u53 Z2724 53),(R (R (R Z4775 u78 78) u87 87) u107 107),(R Z7455 u16 16)⟩,⟨(R u53 Z1032 53),Z3337,Z5006,(R u53 Z1032 53)⟩,⟨(R Z1473 u13 13),Z3823,(R (R Z5388 u107 107) u126 126),(R Z1473 u13 13)⟩⟩,⟨⟨(R u68 Z170 68),Z2151,(R Z4418 u127 127),(R (R Z6945 u16 16) u64 64)⟩,⟨(R u109 (R u77 Z640 77) 109),(R u117 Z2786 117),(R (R Z4824 u78 78) u126 126),(R Z7511 u64 64)⟩,⟨Z1127,Z3452,(R (R Z5041 u112 112) u127 127),Z1127⟩,⟨(R u32 Z1563 32),Z3878,(R (R (R Z5492 u91 91) u112 112) u126 126),(R u32 Z1563 32)⟩⟩,⟨⟨(R Z330 u87 87),Z2407,(R (R Z4596 u107 107) u112 112),(R (R Z7171 u64 64) u111 111)⟩,⟨(R (R Z805 u78 78) u96 96),Z2906,(R Z4914 u112 112),Z7654⟩,⟨(R (R Z1230 u87 87) u96 96),Z3585,(R (R (R Z5213 u87 87) u91 91) u107 107),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z4044 u78 78) u126 126),(R (R Z5570 u112 112) u126 126),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u68 Z1853 68),(R Z4210 u87 87),(R (R Z5798 u107 107) u112 112)⟩,⟨Z459,Z2623,(R Z4737 u78 78),(R (R Z7420 u16 16) u111 111)⟩,⟨Z970,(R (R Z3180 u30 30) u64 64),(R (R Z4957 u91 91) u107 107),(R (R (R Z7767 u30 30) u64 64) u111 111)⟩,⟨Z1358,Z3729,(R (R Z5318 u91 91) u107 107),Z1358⟩⟩,⟨⟨(R u4 Z158 4),Z2013,(R Z4314 u91 91),(R (R Z5864 u115 115) u126 126)⟩,⟨(R u4 Z555 4),(R u117 Z2741 117),(R (R Z4780 u78 78) u87 87),(R (R Z7460 u16 16) u64 64)⟩,⟨Z1076,Z3355,(R Z5011 u127 127),Z1076⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z3830,(R Z5414 u127 127),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩⟩,⟨⟨(R u68 Z174 68),Z2194,(R Z4546 u126 126),Z7003⟩,⟨Z705,(R u53 Z2817 53),(R (R (R Z4867 u78 78) u106 106) u127 127),Z7580⟩,⟨Z1137,Z3501,(R Z5052 u126 126),Z1137⟩,⟨Z1572,Z3882,(R (R Z5505 u91 91) u127 127),Z1572⟩⟩,⟨⟨(R u4 Z340 4),Z2411,(R (R Z4668 u112 112) u126 126),(R Z7197 u16 16)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u57 Z2918 57),(R (R Z4927 u87 87) u106 106),(R Z7666 u64 64)⟩,⟨(R u57 Z1239 57),Z3594,(R (R Z5228 u87 87) u112 112),(R u57 Z1239 57)⟩,⟨Z1712,(R Z4084 u106 106),(R Z5583 u127 127),Z1712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u68 Z1862 68),(R (R Z4234 u87 87) u115 115),(R (R (R Z5809 u107 107) u115 115) u126 126)⟩,⟨(R (R Z488 u78 78) u106 106),Z2666,(R (R Z4750 u78 78) u127 127),(R (R Z7443 u16 16) u64 64)⟩,⟨(R u4 Z980 4),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4969 u106 106),(R (R Z7795 u64 64) u111 111)⟩,⟨(R Z1418 u60 60),Z3759,(R Z5338 u126 126),(R Z1418 u60 60)⟩⟩,⟨⟨(R u68 Z162 68),(R (R Z2027 u101 101) u111 111),(R Z4354 u91 91),(R Z6828 u64 64)⟩,⟨(R u68 Z577 68),(R u53 Z2757 53),(R (R Z4799 u78 78) u91 91),(R (R Z7478 u16 16) u64 64)⟩,⟨Z1105,Z3385,(R (R Z5020 u106 106) u127 127),Z1105⟩,⟨(R u32 Z1555 32),Z3861,(R (R Z5430 u91 91) u127 127),(R u32 Z1555 32)⟩⟩,⟨⟨(R u65 Z213 65),(R Z2210 u59 59),(R (R Z4556 u106 106) u107 107),(R Z7021 u64 64)⟩,⟨Z725,(R u53 Z2821 53),(R (R (R Z4875 u78 78) u107 107) u127 127),Z7597⟩,⟨Z1182,Z3536,(R (R Z5150 u106 106) u112 112),Z1182⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z3886,(R (R Z5542 u106 106) u107 107),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩⟩,⟨⟨(R u68 Z361 68),Z2421,(R Z4690 u127 127),(R Z7237 u64 64)⟩,⟨Z864,(R u57 Z2953 57),(R Z4933 u87 87),(R (R Z7686 u64 64) u111 111)⟩,⟨(R Z1311 u30 30),Z3615,(R (R (R Z5270 u87 87) u106 106) u112 112),(R Z1311 u30 30)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z4118 u127 127),(R (R Z5724 u107 107) u127 127),(R (R Z1815 u107 107) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11330 ok11330)
