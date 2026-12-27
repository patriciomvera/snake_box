import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36807 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 1044919782925074458) (lf 90117)) (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 126459138850916) (lf 5302231115) (lf 5302231115)) (node (lf 1062977070778040516) (lf 7010510422517748121612) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 13624254603) (lf 3359067) (lf 855774093315112996) (lf 13624254603)) (node (lf 97318390292621) (lf 17046683694) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606508239) (lf 972855591482097678) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 8191093037137563779086) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 810742494416699399) (lf 990906273405468728) (lf 14161240211)) (node (lf 34638441930791) (lf 116560447045686) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 1022438072430329888) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 7010501419716539875348) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 1035947769988956250) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 139651667968076) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245066907) (lf 127550328954940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 747680005542428694) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3391803) (lf 747685503100567584) (lf 1335435)) (node (lf 819747502366670982) (lf 117659287601196) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1679437) (lf 9298194966416557129828) (lf 1679437) (lf 1679437)) (node (lf 1044962122311188646) (lf 7674701295563557027852) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11611021453) (lf 3539301) (lf 91263492096038) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 102266661453876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 1130507970007253012) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 990869989521555470) (lf 16980484301) (lf 16980484301))) (node (node (lf 7822230218758660702340) (lf 139646432821255) (lf 8191327250706466537534) (lf 7822230218758660702340)) (node (lf 100617260679318) (lf 1144014369366868022) (lf 100617260679318) (lf 100617260679318)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 7674638249566820237332) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375612443) (lf 16912523388) (lf 6375612443) (lf 6375612443)) (node (lf 14161600707) (lf 125358150811726) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 1022438075651555408) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 855766396733685782) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3162439) (lf 882793492458733600) (lf 319495)) (node (lf 11342766245) (lf 954862082686615598) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1022395190134030348) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608659625) (lf 8191020979543525720078) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 3457387) (lf 8117504232420335550502) (lf 3288473615)) (node (lf 3959857203) (lf 963869283820683316) (lf 3959857203) (lf 3959857203)) (node (lf 14027423888) (lf 82471626965014) (lf 14027423888) (lf 14027423888)) (node (lf 16040911055) (lf 5903633724897170210836) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 9371927876426256826426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 972895731106496662) (lf 1022424879364341808) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056379) (lf 999880487445430292) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613844508694) (lf 139646433361927) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 954875284410613892) (lf 125358553464916) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69825364418639) (lf 5534689831825006821388) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522847) (lf 8560145016600784257046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3260753) (lf 8560262115688654241824) (lf 1253511)) (node (lf 11611234443) (lf 112157702848558) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 1022438071088152588) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 693632411967373326) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3391869) (lf 8191291214212866113584) (lf 14027071633)) (node (lf 33538930286629) (lf 9371972909123995729972) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1022424877887946778) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 693635710502256660) (lf 679987) (lf 679987))) (node (node (lf 972865490711134356) (lf 1144026463994478599) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1423205656064114740) (lf 113263388508236) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 136354006220952) (lf 127558583386168) (lf 136354006220952) (lf 136354006220952)) (node (lf 140204511707358) (lf 8191048005539336503318) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12013887651) (lf 7896017206044386557996) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 139652339056726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 811075) (lf 8117243009348296425484) (lf 811075) (lf 811075)) (node (lf 3227943) (lf 8560009910810986151962) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 7231979445490303877146) (lf 155659)) (node (lf 8412526040113757855876) (lf 7896125292435443646508) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302214667) (lf 139653278580836) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 8117360102938608271372) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3490139) (lf 990882084149493796) (lf 11476885643)) (node (lf 130304007577741) (lf 136347495825454) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1022439170734014478) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 7010510423617259749390) (lf 8389533805) (lf 8389533805))) (node (node (lf 46732801155093) (lf 1135001673158066220) (lf 972881979022753852) (lf 46732801155093)) (node (lf 65424767508519) (lf 119858981978166) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1022413883442593828) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 6494001592850987663380) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832378005) (lf 15301927012) (lf 14832378005) (lf 14832378005)) (node (lf 1556656) (lf 9298185946023162839116) (lf 1556656) (lf 1556656)) (node (lf 9224371956933029609626) (lf 972881979761164350) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8191102054232423186464) (lf 1597603)) (node (lf 1035927981061849222) (lf 9298140892434703007788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 9372063007504822370404) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755045) (lf 8191291194421656813580) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3457383) (lf 999890383050047526) (lf 1171471)) (node (lf 1450033) (lf 9371864822732938641460) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 1022435872601735188) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 936826793187835918) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 927840488345157684) (lf 8560280156475442823248) (lf 5838659603)) (node (lf 66524279119897) (lf 9298077849736501100602) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038389123694614) (lf 1022421580158320678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712007896) (lf 81367887446036) (lf 16712007896) (lf 16712007896))) (node (node (lf 4228128783) (lf 17046741118) (lf 4228128783) (lf 4228128783)) (node (lf 55531042021443) (lf 138552290541646) (lf 55531042021443) (lf 55531042021443)) (node (lf 139103053717709) (lf 999917871176597592) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178773) (lf 1044917583901818902) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3342663) (lf 8191210140623480274976) (lf 1368199)) (node (lf 15637749925) (lf 1135006070465789998) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022405085738827788) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542568) (lf 6493929531958414721038) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957261) (lf 3482023) (lf 936845484885475376) (lf 5435957261)) (node (lf 12282405043) (lf 9298140896832749518900) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1022425977131155478) (lf 6107619411) (lf 6107619411)) (node (lf 7584161841) (lf 675621311724306452) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214797333) (lf 1035927978779656246) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1022438073504071728) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389501021) (lf 7969849205141493235732) (lf 8389501021) (lf 8389501021))) (node (node (lf 1318945) (lf 1144052852273938439) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839556) (lf 138552693194836) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 122610245099727) (lf 666609714691473420) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 8117504223624242528278) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3473749) (lf 7010510435711887654948) (lf 1253521)) (node (lf 1417261) (lf 14227767342) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 1022399588314824718) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 8191048001141289992206) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3506557) (lf 8560280138883256778800) (lf 1812111379)) (node (lf 64325255864341) (lf 9371981916323250487348) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076821) (lf 1022438072027676698) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 6051252713483388846100) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 13825531982) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 954875278705459276) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 107758783856700) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523849849) (lf 720658407778156566) (lf 8523849849) (lf 8523849849))) (node (node (lf 55528894308389) (lf 8486313016404165951532) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1144031961552912470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779)) (node (lf 3309867) (lf 747682204297248794) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8560226083593100328986) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9371864818334892130348) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 139653412798566) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798886) (lf 855760899175546892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3342685) (lf 8191291207615796346916) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 1144052852273938478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491791) (lf 1022405086275698708) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693645) (lf 7231916388498450808846) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645083369476) (lf 116557292929070) (lf 999906875724562492) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 136351656640566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 1022421580024102948) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800663) (lf 7674593213570546450452) (lf 8523800663) (lf 8523800663))) (node (node (lf 990879889287708812) (lf 1089648) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1441952) (lf 9298276018015710412876) (lf 1441952) (lf 1441952)) (node (lf 51133398294605) (lf 1022438074846249028) (lf 51133398294605) (lf 51133398294605)) (node (lf 3260681) (lf 792716001816215574) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3547567) (lf 8560081971703559094304) (lf 303109)) (node (lf 3825541159) (lf 11543642156) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 9298276032309361573990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 5682263785514463297550) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 990883183661121574) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 9298086853637220974644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210991) (lf 8191210130727875624974) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 12080021511) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511308765289616048152) (lf 927843785336537146) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712007896) (lf 972858889278521364) (lf 16712007896) (lf 16712007896))) (node (node (lf 4228079639) (lf 125353386180708) (lf 4228079639) (lf 4228079639)) (node (lf 97926681079912863791333380) (lf 1135020364117442638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135028616763703500) (lf 1044959923018727518) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3293461) (lf 936831191234347030) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3490125) (lf 8191237162221244547104) (lf 204817)) (node (lf 3020251171) (lf 927843783054671918) (lf 3020251171) (lf 3020251171)) (node (lf 130305886822541) (lf 124803965452300) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3473779) (lf 1044931877552980016) (lf 9731956877)) (node (lf 12550856883) (lf 12080513076) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1022438071759241238) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 12483338298) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 9150611983537613340730) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12691900403601361141784) (lf 15234203704) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 139105000063196) (lf 8191345242015231868948) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1335331) (lf 11543101484) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1144030862041284692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530088654) (lf 8191020978444014092300) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178789) (lf 8191345243114743496726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3473751) (lf 7231916400593078714404) (lf 1138699)) (node (lf 26941055082509) (lf 1135024762163740718) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1022408384407977998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 720654009731645454) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3408255) (lf 114354578489400) (lf 10134659219)) (node (lf 99517816152213) (lf 9298276004821570879540) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045589) (lf 1022413883174158368) (lf 64327672045589) (lf 64327672045589)) (node (lf 137454121795762) (lf 720657308266528788) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14698111115) (lf 14227767303) (lf 14698111115) (lf 14698111115)) (node (lf 8523341883) (lf 119860458373196) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 114355853721660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1729451534465302640) (lf 8191075027137100775446) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 88255274414891845003001860) (lf 7527091331768779194412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 136354072559706) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 720652910220017676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 7231916395095520575514) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 738678303577374752) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 9298086849239174463532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 138555109113976) (lf 13893197963) (lf 13893197963)) (node (lf 128108608413863) (lf 1044912086343680012) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 7674638259462424887334) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 819754095744565300) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 124804502323220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 8560081961807954444302) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 126452897726510) (lf 999920069864292412) (lf 117110136283283)) (node (lf 100617327796375) (lf 9150611981338590085174) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317923927) (lf 1022435873675477028) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986667575) (lf 792714902036152340) (lf 7986667575) (lf 7986667575))) (node (node (lf 120957017686156) (lf 16644087928) (lf 120957017686156) (lf 120957017686156)) (node (lf 13356277955) (lf 954876378217087054) (lf 13356277955) (lf 13356277955)) (node (lf 1567303803656110156) (lf 1022435875957178438) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3195149) (lf 8117360108436166410262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3227973) (lf 972865486348288032) (lf 1351813)) (node (lf 7046766629) (lf 9298194935630231552044) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 16845135932) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 666610814203101198) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113259295359110) (lf 3342697) (lf 7674701309857208188966) (lf 113259295359110)) (node (lf 11879686289) (lf 954862084565925940) (lf 11879686289) (lf 11879686289)) (node (lf 14027440332) (lf 1022413882503069718) (lf 14027440332) (lf 14027440332)) (node (lf 8523735119) (lf 8560226076996030562318) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 1035926879268028468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487963) (lf 963872582355566650) (lf 33539064487963) (lf 33539064487963)) (node (lf 118211661586583) (lf 124806381371440) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 891794094777925652) (lf 1007675) (lf 1007675))) (node (node (lf 4228046863) (lf 1144040758115811430) (lf 4228046863) (lf 4228046863)) (node (lf 117111747289283) (lf 963886876006727764) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087639) (lf 639588116927201292) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 1044917583901851670) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598041) (lf 3490127) (lf 7969930276531855818784) (lf 598041)) (node (lf 3154468875) (lf 102262098051118) (lf 3154468875) (lf 3154468875)) (node (lf 8707800064226900869260) (lf 1022424876948422668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 8559964868217642598414) (lf 1007727) (lf 1007727))) (node (node (lf 10805715085) (lf 3449251) (lf 7674728336952530599984) (lf 10805715085)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1022407285701640218) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 102262098051079) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1135009369001164858) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762026649) (lf 124808529051704) (lf 136903762026649) (lf 136903762026649)) (node (lf 139105000063196) (lf 693636810013884438) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11476967587) (lf 6862999537914772619308) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 126458199326806) (lf 118211393151171) (lf 118211393151171)) (node (lf 139652943757518) (lf 675616913677795340) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309861) (lf 720660606801412122) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812062219) (lf 3227993) (lf 855774093315080228) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 15435874350) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 124804099702798) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 8191075022739054264334) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3539327) (lf 127550328635448) (lf 10403111059)) (node (lf 99517749035156) (lf 112162400469046) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307530437) (lf 1022424878290599968) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131061) (lf 8191075026037589147668) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983751221386) (lf 14362402902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 126457528238156) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350171) (lf 138003205521468) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7010501420816051503126) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 7600896322462261133356) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 9371972930014716657754) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132933) (lf 738667308729532428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506479) (lf 8560081968405024210970) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 855768595756974106) (lf 90119)) (node (lf 8412490009117514285188) (lf 9371783753541599313964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 15301738596) (lf 6107537483) (lf 6107537483)) (node (lf 1062977070778040484) (lf 792710503989641228) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403045515) (lf 3391835) (lf 882795691481989156) (lf 10403045515)) (node (lf 95119232770189) (lf 1135032458745249838) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 1022435872199081998) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 6494001589552452780046) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 810742499986800684) (lf 999913472794427448) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 8486457137089800208438) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237829) (lf 1022439171941974048) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328853) (lf 1035947770123173978) (lf 14832328853) (lf 14832328853)) (node (lf 139650796044470) (lf 8486529206778466173004) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610245001371) (lf 127558583386172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7010510428015306260502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7010510433512864399392) (lf 1597579)) (node (lf 1035920284480454790) (lf 9298122878036193493036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458688581) (lf 9371981942711529554020) (lf 51132458688581) (lf 51132458688581)) (node (lf 1071983720075411622) (lf 8117423153333391573004) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13758505101) (lf 3359079) (lf 855775192826708006) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 837768494254080052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1022424877485293588) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 999877188910514190) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 139647037456430) (lf 8117504248913009967172) (lf 1237015)) (node (lf 104465886920854) (lf 9372062982216054931510) (lf 104465886920854) (lf 104465886920854)) (node (lf 103367511432038939215151174) (lf 124805710282790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 8117360107336654782484) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214780943) (lf 16912449543) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 126457662455886) (lf 14161633475) (lf 14161633475)) (node (lf 139103053766861) (lf 1022439175163199568) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162383) (lf 936831191234314262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3211591) (lf 990879885126238240) (lf 581639)) (node (lf 11879653543) (lf 963869282075574318) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022398488668962828) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 5682272792713718054926) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 3506539) (lf 8191345251910836518950) (lf 5435957263)) (node (lf 3959873587) (lf 9298122882434240004148) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 137998776107030) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 6051207677487115059220) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797335) (lf 12214902838) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 125356808634426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962077846) (lf 1022425978875985968) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 1044916484390223892) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844508686) (lf 1144050653720461432) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1026932878448541828) (lf 126458065109076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6376054863) (lf 5903624713299868942348) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 7674728322658879438870) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3342673) (lf 8191345248612301635616) (lf 1384583)) (node (lf 12550758563) (lf 13825065006) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 1022439170599796748) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 7305604285601620901902) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3416479) (lf 8560226095687728234544) (lf 14027202705)) (node (lf 33538930286613) (lf 1035926877858742324) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 1022425977399590938) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 7674539170375017906196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 954876379760590926) (lf 1269787) (lf 1269787)) (node (lf 1423205656064065580) (lf 927853680941187148) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 136354006204568) (lf 104460248924220) (lf 136354006204568) (lf 136354006204568)) (node (lf 140204511707326) (lf 8559982887014198624278) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8338730055520019054755) (lf 8043591158634331406380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1035945569556414550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811043) (lf 8191029985643268849676) (lf 811043) (lf 811043)) (node (lf 3309863) (lf 738675005310926874) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 7674701303260138422298) (lf 286731)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 15435956326) (lf 6107521035) (lf 6107521035)) (node (lf 65427989127207) (lf 8191147079233580695564) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624369291) (lf 3539291) (lf 999889283538452516) (lf 13624369291)) (node (lf 130303739076749) (lf 138546787516462) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439694991) (lf 1044959917650018318) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194637) (lf 7674593210272011567118) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 1144008872278605868) (lf 990896377800671292) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 9298140897932261146678) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 124805576065060) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147479) (lf 747678905762365460) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832377997) (lf 15436128358) (lf 14832377997) (lf 14832377997)) (node (lf 1556640) (lf 9150621000632472748108) (lf 1556640) (lf 1556640)) (node (lf 9224362949183415074970) (lf 1022425980218163268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 8117315072439892623382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 8560036935707285307424) (lf 7158066364012550996100)) (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1117019159479058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 8560226075896518934540) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3154255887) (lf 3506535) (lf 1044926379994841126) (lf 3154255887)) (node (lf 26941189365777) (lf 7896134304032744914996) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 1022438071625023508) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 990869989521588238) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838921751) (lf 954862086109429812) (lf 8560289163674697580624) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 9371864826031473524794) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040040) (lf 855765297222058004) (lf 2040040) (lf 2040040))) (node (node (lf 6375612431) (lf 17046683655) (lf 6375612431) (lf 6375612431)) (node (lf 55531042054213) (lf 139651802185806) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1044959922616074328) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 855766396733718550) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3375437) (lf 8560145022098342395936) (lf 1630343)) (node (lf 15637815465) (lf 12214255662) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129425576) (lf 675618013189423118) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288604689) (lf 3359091) (lf 972874282441310256) (lf 3288604689)) (node (lf 12550840499) (lf 9371927873127721943092) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1022431474689376278) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 675621311992741908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 1035927978913873974) (lf 3825410069) (lf 3825410069)) (node (lf 102816351084699) (lf 138550948364346) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691760790363645214744) (lf 1022439173015715888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8389500989) (lf 8560145015501272629268) (lf 8389500989) (lf 8389500989))) (node (node (lf 158331889188880) (lf 810742494416715820) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 140202699612375) (lf 7231790286609372577804) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293473) (lf 8191291199919214952470) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1384593) (lf 3490133) (lf 8191102056431446442020) (lf 1384593)) (node (lf 24741897609229) (lf 116555749425198) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 1022401787338113038) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056429) (lf 6125039686479826386958) (lf 2056429) (lf 2056429))) (node (node (lf 3422724115) (lf 3539325) (lf 8560289146082511536176) (lf 3422724115)) (node (lf 33538661720085) (lf 1116991671688364084) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1044959918455324698) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 1035941173053407310) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 9371900864724097204300) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398212635) (lf 124807723647036) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523849841) (lf 7231844335302459260950) (lf 8523849841) (lf 8523849841))) (node (node (lf 55528894341157) (lf 810742498443296812) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 6125039685380314759180) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 8191102050933888303130) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 8191345245313766752282) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 113261241024556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 16643981424) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563297027211302) (lf 936825693676175372) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 792724797640802342) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 7822239241346715402292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1022407285298987028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 7674638246268285353998) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981059645284720644) (lf 119855827861550) (lf 1044942872669356092) (lf 10182981059645284720644)) (node (lf 93696104730988573316399126) (lf 138550679928886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573102740) (lf 1022424878559035428) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800631) (lf 8117315071340380995604) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017735316) (lf 917511) (lf 120957017735316) (lf 120957017735316)) (node (lf 1597507) (lf 9372062994310682837068) (lf 1597507) (lf 1597507)) (node (lf 68725718605909) (lf 1022439174357893188) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293449) (lf 7231916392896497319958) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3490115) (lf 87964957212704) (lf 565253)) (node (lf 7046766631) (lf 136350985551916) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 9372063008604333998182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227497) (lf 5903624714399380570126) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 79174434898054) (lf 3228009) (lf 999890383050080294) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 8043735278220454035508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226540187664) (lf 1022405086409916438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 8560145012202737745934) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 12080701492) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 1022438072832983078) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 990873288056438804) (lf 1024123) (lf 1024123))) (node (node (lf 6375563287) (lf 1144039658604183652) (lf 6375563287) (lf 6375563287)) (node (lf 97926681115941660810297348) (lf 1144027563506401358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 5903597691702104670220) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 972859988790181910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3408207) (lf 8560172043696106668064) (lf 335889)) (node (lf 3959791659) (lf 954865381221548078) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 76972458213388) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 7674521152677973508110) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3506547) (lf 936845484885508144) (lf 10805715087)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 999881587292880918) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 7969669061156398088212) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 12483354682) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 9371972912422530613306) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043093) (lf 124807320944696) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980590828) (lf 5903651740395191353366) (lf 16980590828) (lf 16980590828))) (node (node (lf 2617548835) (lf 94565516558380) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9372081013107238862932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610177982670) (lf 8559955859918876213260) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195173) (lf 8560289131788860375062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006739467) (lf 3490135) (lf 7674638258362913259556) (lf 1006739467)) (node (lf 33538393350157) (lf 1144031961552699438) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1022413881966198798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 7305631307199385174030) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3441023) (lf 118753161871416) (lf 10403094675)) (node (lf 12148162724) (lf 9372080995515052818484) (lf 12148162724) (lf 12148162724)) (node (lf 102762974726248130400632900) (lf 124805307629600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 7231844334202947633172) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373275) (lf 14228185172) (lf 14698373275) (lf 14698373275)) (node (lf 4228309039) (lf 9298140910026889052236) (lf 4228309039) (lf 4228309039)) (node (lf 104576584816600607743361050) (lf 124808529051708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 211114689265784) (lf 8560009908611962896406) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 99517413499043) (lf 7822239236948668891180) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 138553095848026) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 7674566187574735667212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 7674638252865355120666) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 738678303845810208) (lf 1335431)) (node (lf 100616656707747) (lf 7896161321232462676012) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698504387) (lf 139654620758136) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 855760899175579660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988683) (lf 3424613) (lf 8117360117232259432486) (lf 11610988683)) (node (lf 26941189316623) (lf 9297978767246163886132) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 81370504724500) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 78069352562702) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147957909) (lf 9060614190) (lf 7969885257028256448574) (lf 12147957909)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 1022438072698765348) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 792714902304587796) (lf 2039929) (lf 2039929))) (node (node (lf 2214813719) (lf 16643981319) (lf 2214813719) (lf 2214813719)) (node (lf 13624713411) (lf 117661569302606) (lf 13624713411) (lf 13624713411)) (node (lf 1567320846287667276) (lf 1022439174492110918) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3260741) (lf 999887084515164192) (lf 1613957)) (node (lf 3825606697) (lf 1135001672419770412) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 124807724097604) (lf 121509793849541) (lf 121509793849541)) (node (lf 108807751456828358694338600) (lf 7231790287708884205582) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3359083) (lf 7969849215037097885734) (lf 1187857)) (node (lf 97318323159184) (lf 9150539922645040398388) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199888) (lf 124804636540950) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523735087) (lf 8191345238716696985614) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870386017198214) (lf 1035926879402246196) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558541550665770) (lf 9298122885732774887482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976533143) (lf 96763667513392) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 936830091722719252) (lf 2072827) (lf 2072827))) (node (node (lf 6375530511) (lf 1144040758250029158) (lf 6375530511) (lf 6375530511)) (node (lf 125907840311491) (lf 119860995244116) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451407) (lf 7674485122781442850828) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440927) (lf 7969849206241004863510) (lf 3440927) (lf 3440927)))) (node (node (node (lf 598057) (lf 3178833) (lf 8117504229121800667168) (lf 598057)) (node (lf 90067113590792198824411146) (lf 1135009369000722478) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 5903651735997144842254) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3187075) (lf 8117450194722365145136) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 1026919678603984948) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 1022413882771505178) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 6125012668180596998164) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 13691297868) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 1144016568390123578) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006221012) (lf 124809065988152) (lf 136354006221012) (lf 136354006221012)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 7527082324569524437036) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 14362214486) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859683) (lf 675616913946230796) (lf 1859683) (lf 1859683)) (node (lf 3326245) (lf 7674566195271317061658) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 882795691481956388) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 917550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945543) (lf 1022424877082640398) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 8560009904213916385294) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3211649) (lf 990896377800671288) (lf 12013723795)) (node (lf 12148048020) (lf 8486421108292781178934) (lf 12148048020) (lf 12148048020)) (node (lf 119311307530389) (lf 1022425977802244128) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 8560009907512451268628) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797013) (lf 1135024762902249558) (lf 10805797013) (lf 10805797013)) (node (lf 12819325111) (lf 13691125836) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 120952923586620) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 7674584207470803320854) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 7822257251347178405932) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 9298194960918998990938) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 7674584201973245181964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522863) (lf 84666422329370) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 936833390257602586) (lf 155655)) (node (lf 8412526037914533249156) (lf 7600977387255553949740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214723) (lf 136354743648356) (lf 5302214723) (lf 5302214723)) (node (lf 1044961022799544484) (lf 7231916387398939181068) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11476787339) (lf 3440987) (lf 936838887815741476) (lf 11476787339)) (node (lf 97318390243469) (lf 126451354222638) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 990869989991612430) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 747675607227482126) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 11543814188) (lf 990910671452045368) (lf 1220629)) (node (lf 65425170178103) (lf 9371900852629469298742) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510599237781) (lf 1044959918857977888) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 7674584206371291693076) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832328845) (lf 1135026961925505114) (lf 14832328845) (lf 14832328845)) (node (lf 12819243169) (lf 1026932872743518284) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956933029675210) (lf 1022424880303865918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 7231871356900223533078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7231871362397781671968) (lf 1335443)) (node (lf 8486322021408760414342) (lf 119858310889516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 1144039658134306916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 8560145011103226118156) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3408231) (lf 936839987327336486) (lf 13758734477)) (node (lf 91277957943850287122137102) (lf 9371783757939645825076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 1022425976996937748) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906480301) (lf 1044913185855307790) (lf 15906480301) (lf 15906480301))) (node (node (lf 3691192343) (lf 819754097153851444) (lf 8191345268403510935620) (lf 3691192343)) (node (lf 855784546461073558) (lf 112162668904506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151126) (lf 91266109374502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8120901689) (lf 8191147083631627206676) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228128791) (lf 16912539772) (lf 4228128791) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 13825343566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853197) (lf 1044959922079203408) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 990874387568066582) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3260743) (lf 999887084515196960) (lf 1171591)) (node (lf 15637749927) (lf 12080021550) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1022399588180606988) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 5903633721598635327502) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731789) (lf 3539307) (lf 96761050234928) (lf 2214731789)) (node (lf 3691405347) (lf 119858847760436) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 855766399216762902) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 6124994653782087483412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 12214919222) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 126456320278586) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917328870719638) (lf 1022431476434206768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566557) (lf 7305766418486741418004) (lf 8389566557) (lf 8389566557))) (node (node (lf 10551960982613844475918) (lf 1144050653854679160) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1026937276495052932) (lf 14227996756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523604055) (lf 6051198665889813790732) (lf 8523604055) (lf 8523604055)) (node (lf 3211553) (lf 8117450180428713984022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187973) (lf 3375445) (lf 8560289137286418513952) (lf 1187973)) (node (lf 12550758539) (lf 1035941170838618158) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 7674539167076483022862) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3441021) (lf 8560262124484747264048) (lf 1204243)) (node (lf 64325524332597) (lf 9150620987438333214772) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 1022431474957811738) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056419) (lf 8191048004439824875540) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 981897977524863054) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 7896161338824648720460) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 104461859536956) (lf 1794139) (lf 1794139)) (node (lf 140204511576254) (lf 6493974572352735019030) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9298194958719975735382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876195) (lf 6493947545257412608012) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 8191093043734633545754) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 8117504225823265783834) (lf 548875)) (node (lf 30239724216359) (lf 8486421102795223040044) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 136354877866086) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 8560081960708442816524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3195229) (lf 8117423166527531106340) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 139646433361966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439662223) (lf 1022399588717477908) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194605) (lf 792711603501269006) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981044251920580612) (lf 1144008872412823596) (lf 999903577189630012) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217428) (lf 90166597746724) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147447) (lf 747678906030800916) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832279693) (lf 15436144742) (lf 14832279693) (lf 14832279693)) (node (lf 12752126112) (lf 1135019264605814860) (lf 12752126112) (lf 12752126112)) (node (lf 9224371956382669815962) (lf 1022431477776384068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8560036930209727168534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3309885) (lf 792721499105919008) (lf 106501)) (node (lf 2751782949) (lf 125355869110316) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 1135033558256975974) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642343) (lf 8191345237617185357836) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3539303) (lf 855775192826740774) (lf 5301723147)) (node (lf 62125695688749) (lf 113261777895476) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1022439171136667668) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 999877188910546958) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517546404981246148614) (lf 12080021509) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 113262180548666) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748167) (lf 1022425978204897318) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040024) (lf 882786895388934164) (lf 2040024) (lf 2040024))) (node (node (lf 6375858209) (lf 17046757502) (lf 6375858209) (lf 6375858209)) (node (lf 55531042086981) (lf 9298185947122674466894) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353237) (lf 1130525567025397852) (lf 16980353237) (lf 16980353237)) (node (lf 3227925) (lf 882787994900594710) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335877) (lf 3440973) (lf 7305793446681575456800) (lf 335877)) (node (lf 1400875) (lf 1135007169977434158) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1022408384273760268) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355080093864) (lf 675618013457858574) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5436088337) (lf 3391859) (lf 990888681219227696) (lf 5436088337)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 972859989528608790) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 7010438369321756573716) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972893717) (lf 1144014369970962486) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 139650460008506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103972048106303450790821912) (lf 1044959919931719728) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389369917) (lf 8191291198819703324692) (lf 8389369917) (lf 8389369917))) (node (node (lf 1319065) (lf 918828887084220460) (lf 1319065) (lf 1319065)) (node (lf 56630151012419) (lf 9371981933915436531796) (lf 56630151012419) (lf 56630151012419)) (node (lf 140202699612367) (lf 7674512144379207122956) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326241) (lf 8560226081394077073430) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384601) (lf 3408215) (lf 792723698129174564) (lf 1384601)) (node (lf 33538124898317) (lf 14362001454) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232104501263) (lf 1022405085873045518) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 6493974567954688507918) (lf 1941707) (lf 1941707))) (node (node (lf 5570207763) (lf 3359103) (lf 104457765879864) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 1135006070466281524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1022407286104293408) (lf 64327403610133) (lf 64327403610133)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 1135020364721520718) (lf 14698111123) (lf 14698111123)) (node (lf 4228341807) (lf 117661435084876) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 108858295500860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817073) (lf 7674566193072293806102) (lf 8523817073) (lf 8523817073))) (node (node (lf 88253503491431971867082756) (lf 9297969755648862617644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 126458467762266) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 6493974566855176880140) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 792718200571035674) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 8560289133987883630618) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8412643133699505373228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 16912449648) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 990868890009927692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 792724797909237798) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 100067638165556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 1022408384810631188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 7969786151448175050766) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 1089582) (lf 999913472794427452) (lf 12147925139)) (node (lf 105015642841255) (lf 139650191573046) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8191102047635353419796) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017735308) (lf 1106032) (lf 120957017735308) (lf 120957017735308)) (node (lf 4765294659) (lf 9372081008709192351820) (lf 4765294659) (lf 4765294659)) (node (lf 68725718605901) (lf 1044959921273897028) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3178821) (lf 882793492458700832) (lf 1155205)) (node (lf 3288670245) (lf 138550008840236) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9372081023002843512934) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738633) (lf 6493920524759159963662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927820697673220230) (lf 3260777) (lf 1044926379994873894) (lf 927820697673220230)) (node (lf 11216124826914660876304) (lf 116560312827956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226405969936) (lf 1022407285433204758) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449927759) (lf 7674728318260832927758) (lf 7449927759) (lf 7449927759))) (node (node (lf 819738705199775878) (lf 1026919680013271092) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638710399027) (lf 954865383100809274) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311441649815) (lf 1022439172344627238) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 1044916484390191124) (lf 1040507) (lf 1040507))) (node (node (lf 4228079631) (lf 126452897808486) (lf 4228079631) (lf 4228079631)) (node (lf 97926681115943859833552900) (lf 117661971955796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 52232909938767) (lf 6493893502061884063756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 990874387568099350) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3440975) (lf 7674737335355692335136) (lf 598033)) (node (lf 3154468899) (lf 981886979388424238) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132676) (lf 124803965485068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 8117243010447808053262) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3539315) (lf 999895880608219184) (lf 11879456911)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1044959918186889238) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 8191029990041315360788) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1035930176393625658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 124807723647032) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980590812) (lf 6493947550754970746902) (lf 16980590812) (lf 16980590812))) (node (node (lf 87650737709102135901454371) (lf 1135001672419229740) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 119861129461846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139652943790294) (lf 5903633720499123699724) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227941) (lf 6493974574551758274586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1812045835) (lf 3178841) (lf 8191147092427720228900) (lf 1812045835)) (node (lf 59927477755949) (lf 14630469678) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 124804099670030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3473791) (lf 120952453562424) (lf 12013707411)) (node (lf 12148162708) (lf 102266795671606) (lf 12148162708) (lf 12148162708)) (node (lf 102762974726246480931749908) (lf 87967574491168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131109) (lf 7674566191972782178324) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868947) (lf 1035944471588290644) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 9371927886321861476428) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825607806998102042) (lf 118753900298300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 211114689233008) (lf 738672806019235862) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 139652607492186) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 8191075021639542636556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 7969786158045244817434) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3326265) (lf 7674584212968361459744) (lf 1597575)) (node (lf 127005875314855) (lf 116559775957036) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 139654889193596) (lf 14698504331) (lf 14698504331)) (node (lf 1071984270166999238) (lf 936825693676208140) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13758472331) (lf 3457381) (lf 8191147093527231856678) (lf 13758472331)) (node (lf 34637904994319) (lf 7600896326860307644468) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 124804502355988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 855761998687174670) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295441557) (lf 136348502523950) (lf 8191291221909447508030) (lf 14295441557)) (node (lf 104465887019174) (lf 9371981917422762115126) (lf 104465887019174) (lf 104465887019174)) (node (lf 48934106488855) (lf 1022439172210409508) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295481) (lf 7231916391796985692180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214813711) (lf 16644104312) (lf 2214813711) (lf 2214813711)) (node (lf 14161584323) (lf 9298122896727891165262) (lf 14161584323) (lf 14161584323)) (node (lf 121510733455565) (lf 1044959921408114758) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260685) (lf 8560081966206000955414) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3293509) (lf 1044923081459957792) (lf 122887)) (node (lf 7046832169) (lf 1144008871808729132) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 124808529403984) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487591464) (lf 7674512145478718750734) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973581) (lf 3391851) (lf 8117423167627042734118) (lf 1140973581)) (node (lf 1466419) (lf 9298113875234985246772) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 82470016352278) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449731119) (lf 8560289127390813863950) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870385950048390) (lf 98965107114036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999917878962176198) (lf 124806381404208) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2089211) (lf 972858889278554132) (lf 2089211) (lf 2089211))) (node (node (lf 6375858191) (lf 138546787516421) (lf 6375858191) (lf 6375858191)) (node (lf 125908377182403) (lf 8412697198885266473044) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087631) (lf 8190993956846249820172) (lf 6376087631) (lf 6376087631)) (node (lf 3473695) (lf 8117423158830949711894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 8191291205416773091360) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1144016568389681198) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 6493947546356924235790) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3219847) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 1482805) (lf 9150611980239078457396) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 84669039607834) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 6493947549655459119124) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 13691314252) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 9298276008120105762874) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311374647448) (lf 124809334456376) (lf 119311374647448) (lf 119311374647448)) (node (lf 115457101795695841518534718) (lf 7674539171474529533974) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476983971) (lf 7600869300864496861228) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 7010438364923710062604) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 8117288053041151606810) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10403029131) (lf 3293529) (lf 936838887815708708) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 16643981358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405666967751) (lf 1022425976594284558) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056395) (lf 738668408241160206) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3309953) (lf 972885277557686328) (lf 14161207443)) (node (lf 1499191) (lf 113261912113206) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1022431475360464928) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 6493992585651732906004) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797005) (lf 14630821978) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 136353133035596) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 124809334456380) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 6494001593950499291158) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 102266124582956) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 1135026961187209306) (lf 7047159881) (lf 7047159881)) (node (lf 128108474179749) (lf 8191093036038052151308) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 855768595756941338) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548871) (lf 3473717) (lf 999883785980313626) (lf 548871)) (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107553867) (lf 138553766936676) (lf 6107553867) (lf 6107553867)) (node (lf 1062975421309026468) (lf 7674638245168773726220) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13624270987) (lf 3473755) (lf 972867685371576356) (lf 13624270987)) (node (lf 130304007577765) (lf 1144040757645852718) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439695047) (lf 1022438071222370318) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 747675607495917582) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801122323) (lf 1035922481355735084) (lf 999920069864292408) (lf 46732801122323)) (node (lf 31339772698647) (lf 9298122883533751631926) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 1022408385884373028) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 8117306064141126238228) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747853) (lf 15301910628) (lf 10805747853) (lf 10805747853)) (node (lf 12752126112) (lf 9150611993433217990732) (lf 12752126112) (lf 12752126112)) (node (lf 9224371956933029675162) (lf 1022431477373730878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506491) (lf 7674593220167616217120) (lf 1597587)) (node (lf 1035927981128999046) (lf 8486484153190006341676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132458688525) (lf 9298276031209849946212) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454243941) (lf 8117504218126684389388) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 990883183661088806) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 112162266251316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 1022431474555158548) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413527748780) (lf 855761998687207438) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838675991) (lf 819754097288069172) (lf 8191345275000580702288) (lf 5838675991)) (node (lf 66524279136309) (lf 918836586081779770) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215052822) (lf 124805710315558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 8560081965106489327636) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612439) (lf 17046683653) (lf 6375612439) (lf 6375612439)) (node (lf 1613893) (lf 136353267253326) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 1022438076188426328) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 999881586957025302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3293511) (lf 7674701306558673305632) (lf 1237127)) (node (lf 11879653541) (lf 98963563118638) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 1022401787203895308) (lf 130306960662733) (lf 130306960662733)) (node (lf 136355080093924) (lf 6124994650483552600078) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 3285391) (lf 882802288551723056) (lf 3288473613)) (node (lf 3691405331) (lf 8486484157588052852788) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 1022424877619511318) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 6493929535256949604372) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972893719) (lf 1026920779524898870) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 12483166266) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 1022435874480783408) (lf 1777753) (lf 1777753)) (node (lf 8389566525) (lf 7674701299961603538964) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960982613441822734) (lf 1144052852743716988) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8412670172895966150788) (lf 136353669906516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604047) (lf 6493920523659648335884) (lf 8523604047) (lf 8523604047)) (node (lf 3244321) (lf 8191237156723686408214) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3424597) (lf 747687702123823140) (lf 1384581)) (node (lf 837764100167843978) (lf 113257214492718) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61029271347279) (lf 1022398488803180558) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958125) (lf 8117261024846317568014) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3473789) (lf 8191345257408394657840) (lf 1543675923)) (node (lf 31339638464533) (lf 9298194940028278063156) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 1022435873004388378) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 8559982885914686996500) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 13825515598) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 52233044189211) (lf 138001460478012) (lf 52233044189211) (lf 52233044189211)) (node (lf 1148555359906676926) (lf 720658407509721110) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528357437477) (lf 8412526040109193527340) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442438) (lf 1135024762163953750) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892579) (lf 7010456379322219577356) (lf 1892579) (lf 1892579)) (node (lf 3260715) (lf 6494001596149522546714) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 8191291202118238208026) (lf 286739)) (node (lf 56628003266595) (lf 9298077842039919706156) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980291) (lf 138553901154406) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 76969840934924) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3277149) (lf 8191210142822503530532) (lf 1155085)) (node (lf 1062946280693907620) (lf 1144050653250650158) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532684431) (lf 1022401787740766228) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501029) (lf 792711603769704462) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 98965106622510) (lf 990899676335603772) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 12214730806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972894631594852500) (lf 124805576097828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 7010510426915794632724) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 917509) (lf 87971266199692) (lf 87971266199692)) (node (lf 12752126112) (lf 1144026463994773580) (lf 12752126112) (lf 12752126112)) (node (lf 1810525) (lf 1022435875822960708) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 792716001547780118) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3350935) (lf 7674638256163890004000) (lf 172037)) (node (lf 3288670247) (lf 126455380754476) (lf 3288670247) (lf 3288670247)) (node (lf 51132458639373) (lf 1144040757645934694) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 5534689832924518449166) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3178857) (lf 891803990382575654) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 927840486801653812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 1044959918052671508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584211023) (lf 7674701296663068655630) (lf 7584211023) (lf 7584211023))) (node (node (lf 118207768879251) (lf 12080685108) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 8412643141396086767674) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712007896) (lf 936830091722686484) (lf 16712007896) (lf 16712007896))) (node (node (lf 1812127759) (lf 1035953267547095140) (lf 1812127759) (lf 1812127759)) (node (lf 97926090784102505085681668) (lf 9298194954321929224270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 1044959922884509788) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 891795194289553430) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598021) (lf 3457357) (lf 7674728328156437577760) (lf 598021)) (node (lf 3154485291) (lf 1144014369366392878) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1022413881831981068) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355080077480) (lf 7010438366023221690382) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 5436219409) (lf 3424627) (lf 999895880608186416) (lf 5436219409)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1022435872735952918) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 7231799298206673846292) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 12482723845) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 1026922977138868282) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12691900403601495359512) (lf 6644269112) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852565098911132447113276) (lf 8560226080294565445652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319057) (lf 954857684640055340) (lf 1319057) (lf 1319057)) (node (lf 56630687948871) (lf 1117009263874408532) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699579599) (lf 8117234002149041668108) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359011) (lf 8191327228716233981974) (lf 3359011) (lf 3359011)))) (node (node (node (lf 756688309946728580) (lf 3424599) (lf 792723698397610020) (lf 756688309946728580)) (node (lf 33538393350181) (lf 117655261069358) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1022407284896333838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 720654009463209998) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 3383707) (lf 108856349261880) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1144013269855240244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1022408385615937568) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 720657307998093332) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 1135020364855738446) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 963882477960216652) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961242) (lf 124807857881148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389599345) (lf 8117288050842128351254) (lf 8389599345) (lf 8389599345))) (node (node (lf 88255274378863047984037892) (lf 9371756731943835041836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 14630649946) (lf 5973286983) (lf 5973286983)) (node (lf 59930430971941) (lf 720652909951582220) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457325) (lf 792718200839471130) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 6493992592248802672672) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 8486430109994477797420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 17046683760) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 999876089398886412) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270128132100) (lf 3375461) (lf 7010555472807673069606) (lf 9887797121270128132100)) (node (lf 1062946280693858444) (lf 8412535051706494795828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781587041621250719886) (lf 1022413882368851988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 8117360104038119899150) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295408787) (lf 1105966) (lf 1044953867785797692) (lf 14295408787)) (node (lf 105015642841239) (lf 8486529194683838267446) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 1022431475628900388) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 8560036929110215540756) (lf 7986798647) (lf 7986798647))) (node (node (lf 120956615032972) (lf 16643981317) (lf 120956615032972) (lf 120956615032972)) (node (lf 97322144410151951708749891) (lf 116562057658446) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 68725718556749) (lf 1022431477910601798) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178765) (lf 7969786155846221561878) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3195205) (lf 936836688792453152) (lf 1220741)) (node (lf 3825541157) (lf 139649520484396) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 1144052852273938544) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500738601) (lf 666610813934665742) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113259362508934) (lf 3309929) (lf 7305766428382346068006) (lf 113259362508934)) (node (lf 11879686313) (lf 8412670159695316156468) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 1022408384944848918) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927727) (lf 8117504219226196017166) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 1026919680147488820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 117660227125306) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631447) (lf 1044959919260631078) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 855765297222090772) (lf 1007707) (lf 1007707))) (node (node (lf 6375563279) (lf 1135033558995271782) (lf 6375563279) (lf 6375563279)) (node (lf 97926681115943860034904068) (lf 8412679184486756958292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451415) (lf 639588116658765836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 999881586957058070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3457359) (lf 8191246169420499304480) (lf 335897)) (node (lf 3959808043) (lf 12482723886) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 1022421578413490188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 8191029986742780477454) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3252619) (lf 8117423173124600873008) (lf 14026940559)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1022405086678351898) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 8559964871516177481748) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 102262098051077) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 1116994970223247418) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 124807857881144) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105000063196) (lf 693636809745448982) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11208532131) (lf 6715425585324827770924) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 125358687682646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139652943790286) (lf 6493929530858903093260) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260709) (lf 720660606532976666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885787659) (lf 3211609) (lf 90163980468260) (lf 2885787659)) (node (lf 33538124849165) (lf 15301640238) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 78071969841166) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 8117288046444081840142) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3506559) (lf 122052099407928) (lf 14161191059)) (node (lf 99517749035156) (lf 9297996782744185028662) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510599237843) (lf 124805307662368) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131093) (lf 7969714097152671875092) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073868939) (lf 14362386518) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341879) (lf 125358016593996) (lf 8523341879) (lf 8523341879)) (node (lf 122610379350219) (lf 124809065988156) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 738672806287671318) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 9297978762848117375020) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 8486529214475047567450) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 6493992581253686394892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 8117360110635189665818) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 747685502832132128) (lf 1204363)) (node (lf 127005875298467) (lf 954857686519414828) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9150621013826612281444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071984270166999206) (lf 999876089398919180) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835723) (lf 3506533) (lf 8560081975002093977638) (lf 112711552835723)) (node (lf 34637770711055) (lf 7822257255745224917044) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 1022421578950361108) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 936826793187803150) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295670933) (lf 138547525812270) (lf 8117540274411494113342) (lf 14295670933)) (node (lf 104465887019158) (lf 1135007169977909302) (lf 104465887019158) (lf 104465887019158)) (node (lf 47834326425623) (lf 1044959919126413348) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 7305703368091958116372) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128795) (lf 16912449541) (lf 4228128795) (lf 4228128795)) (node (lf 13624729795) (lf 119860592590926) (lf 13624729795) (lf 13624729795)) (node (lf 139103053766869) (lf 1022435876628267088) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293453) (lf 82467399073814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3342661) (lf 855771894291857440) (lf 188423)) (node (lf 7046897705) (lf 9372080991117006307372) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 127558583541864) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835916005) (lf 8117234003248553295886) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731791) (lf 3441003) (lf 8560145025396877279270) (lf 2214731791)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 14027440272) (lf 124804636573718) (lf 14027440272) (lf 14027440272)) (node (lf 17114718439) (lf 5682272796012252938260) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 1135006071204577332) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 9298140900131284402234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917878962176150) (lf 1022421580829409328) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056411) (lf 990873288056471572) (lf 2056411) (lf 2056411))) (node (node (lf 10551816850932691550222) (lf 138546787516423) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 125908377247941) (lf 981901274516242516) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604059) (lf 8559928838321111941132) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 8191210135125922136086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3244369) (lf 8560226086891635212320) (lf 1187975)) (node (lf 12550774955) (lf 13690830894) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 693632411698937870) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3375485) (lf 8117504237917893689392) (lf 11879587985)) (node (lf 33538661834773) (lf 9298185932829023305780) (lf 33538661834773) (lf 33538661834773)) (node (lf 8043744303020015894674) (lf 124804905009178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 693635710233821204) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 1144026463994478597) (lf 14563942553) (lf 14563942553)) (node (lf 1423171021246464044) (lf 9372080998813587701818) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1117012018962530456) (lf 124809468690488) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140203773386943) (lf 8117261029244364079126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 138552827412566) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 7674521151578461880332) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 8191075029336124031002) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476770955) (lf 3342681) (lf 990882084149461028) (lf 11476770955)) (node (lf 97318390292645) (lf 16912449582) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 1022431474152505358) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 7674584203072756809742) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 810742499852582956) (lf 990899676335603768) (lf 12013756563)) (node (lf 31339772796967) (lf 9298086854736732602422) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 1022435873407041568) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 738671706776043540) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378011) (lf 14630838362) (lf 14832378011) (lf 14832378011)) (node (lf 17114325175) (lf 138552156323916) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 122052435230780) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 747680005273993238) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 837764096207568940) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 747674507984289804) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260721) (lf 999883785980280858) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p36807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc277874ea0cf41dc7bb830720cd499640387ef91921fba8abc0370072455a931c2112145451612b9144a4c30aa4150525f87fe46da92ec4c90b6e15ba42bc8c910ad496e01b8035002a004c0cc818f0af205e292cc2db0de1495e39c825706ce0cea92ac03700720bea44ec89d1192201a929c7f71049233e46c84c3119d45868b086e2a38b1adc38b8211238a0a92928c22d1a6d48fe02e923f0131493e1bd831ca49b154c29e524b919222723c7c8d70f1e017290ed21d00b9492644d88d911c948b6916854ea48f489c39647b591b61ed2466c8e3119a1b8a4aac35906b6240a49dc95506b224ea922c0cb0395490e43b87ab91ba1eaa8c0cbf50b2a2e023ccc79923020ad2920c35913f927be4f78359140548fe914878ca47b1f1c0e5523b9776165c5b852398b2a164c5b34b9b97362eac2da8be0973716dc2dd8b9aa46f2fd45cf85c117a948d65f98b7f0b222f22919c1590269467e8cf8798901b236440652318e0648be46c88cf919e1b8a43cc8d710f11e8e46d87a2a45b21e446b87c690e322a4412460f8e2a148c438860ea4572174914c8dd0f31489e0af80df00dd4896070806ea44707241c847b78f3223743db5221930e2624037521fa28e202a3c8c05d0f2221ea90ec78f11ae217a3eac8d70fa9486e06b806ea433094c1ad833ea42f05140a98524a42b13541d083e0a42747ec2c5868309ba136c130921184ba00aa907c2d905ae4722906c737058605948a8856f105320a4418888aa4171cf435f8762a3f31c648fc52098e7616b43a8486f91b221ba896c4cf2259214e35784a30cca214c2374859912a2162903c0e300dd48164188828a407203c454c8c9115146de33291b71049480639c82c306d20cea8ffd15d11bd47f63a08752a37b177c8de51fb8cf21bac2c551f982560c4a8fbc3cf0c1d47d61dc802a86ab1d04168837b06a947ce2068454a2671044267859d0b1544c63a0913106a644cc16b82d9239947c63a08754a3df1e4402e51318e821a041318265226147b63e3881791ae205a45ec2490c99214e45e88e310a547ae43e881b9126206a8e5c4c90a492306460866495771d0437782d705b2472c2c648e18dfa2aea3c0c78111c147a61df8454a3cf1bbc28651e38d4a478a8f2c25f23c70294149488191de22028f0c74104ca05dc1a951df8b5a1d523abc7410d4216bc3ab47598e821d628eec0f90279476e26884d30055476620c84150055475e2f386c107be188a8eac40d230d474e12282410c0522ee2f385eb04451e263c488bb0cc9450633282a1117a238c3f9513d8bca0b4489e9171048a180a89ad14122c92226444913522c91e163c28888a3a3029414a51cf91c6220a8e6c41d2397106c01551c98826103c015515ba2b6220a8e3c5e90bd600aa427c8c9109d461e3529186a377131c2c8856c9043179434d86028f07077c16882288c27179434f918688d7177c41088250f021e0c3f988a511820a9c309846b0cc91fee16891ba8f0f1e1c3fd51c58c22470e3fa88a791b2229a8e0c257054146fe12782ad054144fe89f8664a37b0f3c30948719152232443851bb8cee19cc1bd834ca373199444391b7919223028dac25705860d0a875c6cd0d8e43aa8d9c88111de237a3fbc8c90fed46c63fb88c911e946be05c80b7003e01a409b51ad81e20482110c049044146ae4f589ef0ed627b28d4c32f00ba20643c8c8c70f21469e1cc83e28c2f012430b8222a34b00ec040843d014d468e01c824103ae08128d0c049048608828cfc8dd0f8903de26a858681eb03dc07a86f0809b014c026807501254676165834ca3370b2418f51998dde14f28cbc52b0de1418636684b2a0bf040427c858109bd416682f906107f6416282fc3fd07f2417a30dc5e70c361a0a8cac1d70405464e124864aa323012c1cf840d07c146262f285e9078541568c386830e7e05e2829d18920a60fcc82f504da09a0fb41f5904ea09b41541f9904ca31f1a74324518d99f60fb467e518b890e0e7c1f0518987f60fdc82743e987d20f9c1f2847b073211521f4c48707d1461e3a0825f0d0546163609183881a1a0a8b9c23b0655000611a800b000209bc0f69173055d460646e87fca2ff11ec25f517d809601ba8bdc6c90d9a417a8bcc5e70e7a1bc28bbc17b05f145d60c382f8a2e71ff43e9c8dd0fa545c6120804903ae0892707cffb02fa383a8b7c0490486089a420c8db108145b61a181c722d7208447187b8a2d31ccc40f8571067a220436a878911be1d3a40fc733103e209c3c4878511be22242b785710da6194c3a741c386da02bc0e151678e761a6c3a951658e6a1c4c1bb875c8ca319443a788df0f12207c465833b0cc21b8a328c6510caa458e371833b22c3233c46c8822a2bf01a42ae515d91de207a8adc78111e144be897858ca2b31d0412f8350a287177438186932285455e16582f88c031794300475986a219bc3ac51558e7e10442c551538e761a843ac515182ca0d0a8a7c73f09aa172420b8584a29b1cfc26a85c9082e16328a5c5e5077e181a8a4c8f1228f238c410514585820cea8a1c1eb0bed450633288f1227f238c45e513d85a20b5c112513b8e6e131c2c9856ca2731cdc0b2833e91db23bc4765137823e0bd289ac78511ed44ce2c586ef06a544c62c5912f89b6137401543e9873e0fa2896c59f0b09) (ReplayFast.packedGroup 6 0x169c3aa52dd8e6a0dc4160875d25b7233447852d98f0a20ca906c3ad24194b5e04180b2a5ab097c1a952d3880e132445288ab239e2164439857508ea06bc29452d190021e32967c1eb225d4b3604180b8a59713341df85ab0a150ace3c6880105654b2631491bb8d2246ea906c591241a22d2963c8f1239e22d2962d1b30e9d4b0e34b874ea583133c2ce83bf0a154afe2ab872ca3d31a748f452bd810602d295dc59d2573133c2c252b785820d0a95ac5f3256713cc958c86b113d4abe34e83bf0c014ab606b80b6a4d7101c935913aa557215c44346a18d4216a43a852a98a621582953c6a1254b16bc3a8527989921654201856ca4d7221c42b8470a4bb08ec8d4524f848e082291fc24b0c91486626384070ad9484e15c82b700dd48362798867110947de07c8134a3a31e348e2c801056946fe26a8584a3770eb42f951b58d1e1d3a8d7c257068545b6125864ca2a31b0c3b0485590aa21bc291514581aa02da24ac675092944f61cc83e4825348bc442856e824f049c09487770ef922d620188b4a25f1c0c935446b8d7a11aa830c02d247d417e39f921290a7100442948fd8e7245b2328c7330ca1021e02280868c1f177c30748ef86d24832471c73f225d23762ef91c491b71c548fb43e980960fa246cc3f920c1235e39c915091ab1cfc93c48d38e724512468c2d1249d232e39a925c91931ce490c48c7809244f2462c6b1237d230e02391ae91831a948e848b986ce46d245ac737237522ce295905e867f1ce419f45f38bba17ca085c02f021507be01881ee83e300c40f841ed806207b21dac03307690ec601983b0875f00cc1d743b380660eca04bc02d012d024e0168092812b00b404a4099805a0262096c03f0259043e017810e816300f405842158082085210bc041042d084e0208212822700bc08943b780660eda10cc041043104460178110821b00bc08643d380860f4a1eac04307a90f4602183d087af010c1eb46118bbe184244cc8e311311f9e47787e683ab23bc0ea48a391de228a12dc8c704b5004646380109077231c41d47d7918e1f5a3cec8c70f39225646388b48fff231c3ff4861918e2182422c8c710891dee46b877a9073235c459483191ae20e23f0c8d70fc11eb646b87ac902320c44084809906220223f8c8310fe11f0641887c0872f22541cb4873912a21ca435c89510d5214644a88508f7f22543df489b91922302402c8d91009219e46c88669123236444d482f905e224241fc82f107d224e41788b890ff20bc43f4863905e218a424c82f10911e4e4498792916f224c45b482d912620b2400c89310011f8e44987e28fb3224c3ec48bf912623f23bcc8dd0ef1223646e888c906f237441b477791b61dda3eec8db0fb91b8e46a86e29067234c37147e991a21b8a3f3c8cb0dc5199646286648f9f230c3324795917e19921cbc833072d096e3f3825a8f271fa412d41d58f9e075202ec79500b91e363c9805c8f171e3402e477d8f160172008c77d00211dfe3bf80108ef71dec00847798ef20042951c3ad0d221c04219808f052a07942fb48838b7e0dc40b2833d0dc21cd419f86630db619743ae88f111c6220c2ba433b8e720cea1a1c73906850cf639c833c86831ce41a0474f8e661d3a3aec7350eb915c639b85708aeb1cdc2ba456d8e6e15b22b7c7370add15ce39b85728beb17742fa45f78bba17da948c04b25214a3e022928ea467011c91951e58d4a479290ac04b24291e0e02487828c2f090c30b52a1848208828efc73b23bd474e2f291d2a35b00dc8d651a78096469a8eec04723b903de39f80f6a33b1d048ce518b8096462a8cac2412329088e0248222844b01241124229809208a21f2c04b07c90f8e02583e287c3012c1f043e780960f9a3b2c73d0ec91d8e39e87628ec31cf43b047678e7a1d9a113c049044d080e01c82028b131cfc2c445878e7e161a2c6c73f0b19161639f85848b171cfc2c5512d8e7e44b22d1c5a322a51d5639d875483c717ac0f143a58bd20e9205cc0450171188e2f38622826f011c09b4139808e04e209ec047027904ee023813a816f011405b40b3808a02ca05ac0450169029e01a80a6824300dc0904135808e04d2301c5e50c0518162f286048c43179c310461f8bce187a30ec5e70c39080601c8200841300e4104420580720812103c039040d0f0e01d83c2878300ec1e043c780760f1a1e2c03b07890f2601d83c8869b1d041a6434f8e820d3a1a8c74106a10d4e3a083528c0f179430347538e761d4a3a8c73b0ea12cfe3998b3e97ff1ccc5ff51338e7e44ca93bc03924ed47ee39f91fa9177012445d5189807646223bbc7770021021e0598085010e1a0a94fc3e50bd20e84378529d8de2040c94b529b8cf6099413186f12533135c26c802aa52f19ec33c808d238d4a5684a90c5060e3e42949c199032601f40535291873e0f8a947c08701692cfe39b8739167d4a3634981eb04f14a2e2df8bf297ff1cdc39a8bfea51317742ef8c20a50f15643965285826249ea941c5530e594a0612f817d052549fe266850ea4fb0564396527b8aae150a93cc4cf0de149de031801b040949d6023804906493f767ee8f6f035e39da939c5df0d6e1c5c1088610a4e3052c8d4526f8a5e1cb2936d1c3054149ae2ee88970bea49a6312872aa4cf1bec34785dd0e66225c40188df0bee)) (q (ReplayFast.packedGroup 6 0xaec17d81f304452cc65cc8165166a48645984b55961e0dfc3b186c324162d52593c165164d2d563c282c926ee0af439b85650ba64d4c9b38165166a2d545ab84c70bbe1c24419536785924d9c5a38a7b15a20db41ac9002a6cf0b249669366a6ff29641ac8a46a6cf2d1c53d8ba515a20db405783591d4d4d4e169872b0e5a0e24299861706454d360f582eca6932c3c4acc38105a225643b1533d898e15ba984c3ad0bed4b6e0ff82f896df2dbc2b885cf26994b6620386bd08e949ae10582110c46302a5ccc56f0ae2131c2038b98a3970b0c1b492daa2770b1460a4aaf815e100415387870cc90b165f782c522762abc9b58b0f0b1e16ac1bb873316f62d1c20182c302ca4cf42b8874726da13249418bda955f44ec1628b0f0b1e1c4c3998b47178a1bf4557513ba2760b142d5936b22ae1ccc5878b7b15a20afc37f928317b613249b69278a38b4a6c1a95157859644da89dc2c502522c3c8ab87330b1e2b4489d8bc4a2af163c165915705ea0bcc0c4818307220d4c12386770d02097c15d805f01aa038c9b184991772299c47891cf0ada101c5d24feb8bce1bc2615c40d15131b049844a6f8cbe15b24abc6ff0d2e4d9a162cc1702522c3c4ab8a8914de0b125f1c69516f52abe26392d8858b0b141b28764858b4c142c7876122a21aa41628be3269e1ccc2d58a7b18162e945a38b7b04ae08440b2869508d60d0a537d30522a21ccc2c78b0f26924a0c9c18885111621bc9028aaf099229ba544c129150b0df43b249598cee0d324abc12923962a221e6c07b00550b165f18733150a0b142638b9914d62cd4203816526a50b1639992d912b2255c5aa8b3514b22cc41088407243202bc443888524d61fdc42b88a926ca0a9c152847524e60b141638259049e033c1e6823d238a1dfa5f1c7170e1a30aa544d37f260a163c5878feb17c64e049c287330b1e4e1c4459205168e059445c92d90de62a229c3c58f0ada15bc20181650b562c9a9c1d383270b13245ed53838b1e15b42d5934ca7031ccc5428bb925b22d1a9bfc37d0ece19dc8ce4feba60a1cf42c78b0f0ec24544338876506fa4d247f584cd0a7e1bc429e80fb026a05549bed1a70a1d3fae587858f269213dc2aa86f1059a0b3c11481350a8a0f8c01181791fd64dee0b28b469fd73fac7b083071ffd472e3998129161e1cb498291510eca0df49bd85470b1e2c3c9418be30b564d348e585710ada05942648b38a3972214445886f240a472c537537b8b1e4d229bcc6b326ca23cc8b253778dfe1bf455c4a67a2ca4dd435d8a66a6eb1ae48b2537383fe0bea9b8c12b0a9214929a7c2c3269d29be59c8a6f02ca22e2557c73326e21bfc557537197c64b645988b3926e22d52560c69525892abe5f18aaf15822b8c9b8c12b079e14a25f1c7170e322f8a9b7c155026904a60948c14a5b7222c3c2920511ee235c32e916491130594477856f0cba222289dc4c70e260afc382936d25b615b2094c12917dd2ffe0ff8602825304a42ea8bff182e4dac587913b25062f1289dc713132a26442c786fd098e4b645a3936315a20afc9b6913b25b7196c32f92db22c94db638988850f0a48bc47b865722c94dae3b48c12a6d31c5c10892732407480c187536786ba1d3a9b2c5df0e2e48ba9b1c74105964a6c17a818306a54d86165834ea6bf304c9aec769182d4d6e08f850ea6b309941a84b6f8ae215bc20184c916dd4d36203840316c54d2e129835b24014d1e05786bd05454b660b282c326952f3e66692ea950b1bcc37e8bce825304a45f7478380da158a094d34d2416163c58781290b561e0c53d81650e6e095c45c88ef182a2dec60588250dba1a5420186b711351e0e53d8b4706e6482c9ab8c0b174a1d8c10880af0cee0d441a692cd0f063a22094d34d2416163c58792d9268e2a2c9a3816505861cdc5358a850dfa131c2ef871702514b669a692d914f54d5e3618762a5b31cdc905858f161e1d8c33b86a90d864d5c8ce834d15a20af45e28c0b174a1c1426392190bbe1c5c96c535786e62cd45aa8b312432084405788870fee0a941548388a69b4d345f75355a5d614929a6c37d167e163c587934d0b562d1c53d8b7b02ca100c9a9c8b926a320a42b8534f857e2a8a8e5c12b23954d361be858f26922c3a9a5c8ef0ade198496c5349968e29ec9a3cbc504ae131c47753458d020a4a5dcc4c9098e2ee29a1c12b0e32472a9a0c407015e1af4238533f85860cf299ec81f06794cee0ac813aa67310342e953378cce1d8a99ac21121594cce044933183c200aa997c11f0a194cb603484c0a6570b2c17a532982ae04d2271c4e3245d148e2628522a64f1eac3c5532583fe4c8e34f8606a64301a42b1531f8d3a0f1298ec41126054c6e3518750a6331314279531782be158298ac25f06994c4e20885a50b15487616586f089634874258531184be4672987c263261b09948ed530b8c861caa984c3df09254c1e1ce83c0a60b1afc3b053038d4a029422d53018e0a48ba97fc6250e514bf601082daa5f7133c28552f98c7e1ca4298861d0c42199c8e992e4a5ef076c10052f582e644c2979c86b11d14bc631f872aa5df0f2c31152ed87320f828fac11f059a47d428852eb90e620ca974c6bf0c461874122864ea5cf091411052e583be0882971c3af107e0172291c5490a454b8634d8750a5bf) (q (ReplayFast.packedGroup 6 0x35c24e540f80b2016c19693fb021d503617381eca3230f941f091912719502e09c940981fa03ec378540781a602caa02c1590a6a04daa01c6670cea116222fc6230c91114e22f866d08ad10fe229843f0d05500616b826306a54ffe08593fd86564fee40d87b0a7b70fac1ca810d27b60eba9fcc69f0c054fde0018094a3070f141e0869d23054fd601680c90ef94fce2fc844307854f3e30a848f07c54ec69d8878a893719bc340845a892b125424d48018d7e1d9a158c78d10020ac23e8d3cf0fa14fc632693ef80da15829f6c4f70de14fae07184c0a7d301a42b053e7889213029f2c0dd097d4f8e21c84c0a7c34f6c08652bb88224aea9efc6670cea116a9eec5ab0a194f6e41f87b2a7b301ac25f53d787e21e3a9eac2c906394f4e3368681051d10e621c844b0d054f4627c86f0a79f1f7410a526b81a249aa9e6c5fd07894f2e07f86f0a793035c9e3c47f01694f16073810ca787076c10253c18bfa193a9ddc05500b64eea9dfc05900aa016c0f687d90f621e7c9dec10b0012024a9dcc05900aa002c00793b8a7770f141e085ed084207bc3ea879b01314ee604993b796d204329dac0e902194ece23d853b07c14ec63d5810ca75f016402d81f1275b4eac08953a5a74a156a9d5c7d90f614ea618381d3042d4e9e2908bdb17be1dac5f053a5873244f431f83c4a74748a43d253a1814e1a7c34182830c054e7e03980b0a73b01ec06880b4a7371bb41905399848e08129cbc03b00dd4be62fe83c8a4d701ec05351d19786164c5f64b07a3b6143a533c70d0e162c1a292c4e90219129612b82a284eb074c0f64129850a080a092c2750b4e30542d08bc50252305c2bc82c5161e29ec389938b11e64dac437812517b6131409584a18a4a11c62a3872c854b302c9788c02824b09d40948c170af20b14587871314f64e2c479880d11ea215c3fb884f2496169c60a858f0b4a2dec2d08bc506ee4dac35d898f132626544c885c926c62e945338ad1080202bc134825f25aa0afc2388475094212941e591d10626049415251d1842249ac605866725f24a8c60142a5854a0c3c11d91d094cf30545d28ad114621ae44ab88e711be1fdc4768a67161e0d541268a7b06f202bc153820b11a14e560ab813aa727034c05b53918d824e3e10f8622a71b1b04341538b86f24e2635d875c825304a42d38274a70f0b2c3a9866f06a54d9615f936484eb09d45f74a6794ce305a162c2d106f60d3a094c27512b204a41628579270b0df49c241298b9604a2162cbfd0ba60b143618888a6e313149b852c38dfa4b0a9c2c35126f719dc3b151cb8d224c2289fc09316d31e743d74b55880610ca5a7cad1180607ac5184b3581f204da593c2bf0621287e127934691130e043b148838a8e4bfa13ac275110616b450f858f111216bc5e284c7116a2c9c2b748898aca175450f858f1116481460b888915a22d1c160937714f522268b3873b0ea619a43518889166a472c58782c916a922262638b4f16aa22245874b558de20bd41798537006e4654190488991122d1a5a7c4c70e6e0af41648b0f26da22243808b4e94d70b441bd834c943f4dec2d68b55161e459c2c793850e2616bc9c3916511e21d4c39b866f0d0a1a8c9c486dd098e2da450f8403227e093c53553898e6e15bc2b681630cbe100c1a98b69170a0af438088cca70f196c35d856d098e29aa9c2cbd1116a16bc5c7537f8d820f7c30e537b96aa2c3c3c288f7182e459499bc6bb14f544ee0f587030be92cc615f922e910709d44418b3096df198c1a14b3196de15942ea8c150b1e2cc49bd856f098e2f12576c37b0715220e13a8b6f0f0a23dc445920511064d7c60a48838aca44ec576888316b230dc1b88a8b0d764ddc92dc6db0eb9220e2b285d524b60e2c1c8888305921cb42ab85330e560bcc190824b03ae012411192130c7e4652576c565227606245dc933716b22bb4160937715154cde99b872ca6930d6446953378aca1754299888307120c8c12180491322491a441c365182e4cdc52c937f11054cde35d875d0db64ddc5a34bb985920bd25b7c56522762d561bd82d1069e05fc1c54b31a5064d7a13ac27505fa15942c78129137e2d5459885cf168e05945b7856f0b522ee2598c58f0b5a2cc25aac2fd0aca04a439b888b240a2d541b482c302ca22e446b825313a630b6351875296ab0bf42b28129168e26fe1be89bda66e1d4a13acb5526922c3c1bf920b0ec6199c35486c3137a26fc0b282750b1e2dbc2b885a9080e2ec213ac88711161f049028274937f48245ac49bd961e0dfc3b186c30d52199c9058b552692163c598888711161f049028b4704eb1d4c13a42b58e1248ba13ac8570fee1cdc4df89bd151630b45d8836d04ae177c20380af056a44e444d827505454e0e1698222a7030b2489b537786da095c46b4b55a6922c3c5aa837f0ec61b0c338873d0aca174c26686f10b1e0af42d58b4702ca29ec5b7836d04ae222c90288d6a6cf19543a7535385920bca15ac36d05692d569a48b54a5a3031404c42b584ae059420386bd015e4d040e18475268e071c15380cd07da08bc15a814325a12d5e0b2834096ab163c587837f0ec61b0c598920b16aa163c598878511d2222c9028b5726ee2d1c0b28b990e9e19541a0913905820db45234b9986b22b425abc38b07120c740e781890486) (ReplayFast.packedGroup 6 0x10c22a1c54324de14f2ac0d5810781561635882a2ab07177c3558788ab03126c8c1557f8b12162c26a85d8aafb1db460a557b82562c4aabcc2d106f64c52ab7c1572ade04dc26e8584aaef4c7c22d445788ae116c34e9462aaeb0b441bd831eaae717a42f283c4aae3034c95e556f82ae4a3c59a858aaadb13542e58584aad7027c130808ca78b05049e2448f891e0f22ab4c87b0a9d559e1e0953f0736124aab2d2ed0732460a5dbc5f1176d558e22280a6aac3520c31d555f885a55760399558aab7191c8a5c69d2295556605e8094aaaf045c2b1555585061a0aa99c4632a65554e0e98212aaa300cc1f991eeaa9f1084a9b554d891a4e72aa5c84900b9552607c818ea7f74fec19853cb85ce0cc214bc15f0ac50a36146866f052d2c1e08093ca8033057c0709518802b007c00c8015004a2c1aaa3c01f003200540128027279a17f48ed8205059e1bc2aa2c15f0909550e16782f4aa831864112522da45a072aa9fc399078154f60af855caa7703242158094aa7310b4a9bc075012954d62e7923aaa670fb41e855318b4254be267858aaa5b034ca92552b8ba64d5c2ea552989064ab2a93d409026d549624184beaa47118425755218f8a072aa8fc24922f954762678586a7af010c9eb551b8596465aa8cc015003201baa8bc1db05b55456009801700dd4ef691493bcaa27052c171917327f6044aa88c42f0129543ea0494e8aa1b038425d550b87360f0aa84c47b0a620f82a83c44f0a060f02a82c043072a4b8a3eac05b04e24ee40f787d50fae1e6c3d7809300120432a81cb7717d6165460355018d82187a4b6c96f12da489aa7fc1492769020603f80810d0553f629994f2a9f70564299855ca3d700bc0e587c50f8e1eac3c78005021915462a891eb066153e62fe83c28b371d342cd5461848251829d8c02f276153de017814d07f24ec2a7ac3950c1a0f4aa79c1591669121601a80d900dd11e623c84850d0553c61f5839507a20ebca77c837108548ee3618766a473173c8a843c7873a0f1a91ad239247648d291cd2392469123e8b385b0891312242478682a9db03a4173810aa9d7186494854e982b214cc09b54e7808253963c6881b0655538e02083f10c1a1e343f18216a9c300a41e254df81d205342749243821a490c2a5528f8a6e03f409b448b89164a3aa6ec0f92465536e1bf85d50bb2105c2c554d9845a074c0f854d7891a4af2a6ac4cd0aa6143aa69c48d25d9534664a860d1949533e28e8cd4913317d444c88a4a99b020c8e354cb875a3652a62c67b2989532602380492735342ea578d0b1aa20bac64c54c7817e31faa62c295296a0a4aa56c2e30296042a5c5c79d10552b763138b8a95b717942f38ad915ba18b456d54aba95636541f98da4a4a352b49288d1ea9870bac13a54c18f5e0432a5fc0d1297b01ec05954bb807200d414a54b9818a52de03a8092a96b17942f59398a9670574282856295d7033c0608c7e95cb2bac57254b185d62adaa57d4af193a0b8464954af85c60b9c68754ad847208cc68354ab87f60fdc6c654a7a94e1e2aa54c0c5019a31729dec7ab2779529e3d5811285631b2c15854a5994a147464654a3913620941a054a18536322a575c62715d5527ea4f8c010c5e302aa4fc6290c5a300aa4ed15d1005526e2f88cf8a933010c01f8cc8a92f1bac2f385e90a8214fc23d83e2a92b13bc55b5493a9261c843918d5aa92735843928daaa923198c2b9548f8bca17aca46c2490409522e1248290a56b1a441d692b4a913120c9ce54878bca17a41e286a1231152162f285e90a060f12a41c8b70f1952062f385e90a620f92158c29b056151fe22083c2a8db00dca36547d8c4e51ee68f8caf05ce3582a3cc0dd088a1302a3bc5e50bce018c324498b8bca179c03380350c92262aa3acd0b0be235524c5c6790bca179c01d898b130e264422e862712b636bc632842f1b294f9e06e93e6a8e736943668d4ca8e333cc67682e7192151be1218222a8db03cc03e91c6a8d717942f3806d0c910cf64459205067951a607184bea8cf05c40b6802a8f231e442a554658d3e1802a31c399078914e629c86f0a35b05548d6546183ae0802a2fc24304961882131c2d704c60d32a2ec62325ce1872a2dc60704921802a2cc69d0776181aa2bc6a50529509637a9424a8ab387c845827121a9514e0b985a52261514606992d695771bbc55d48e38d02098c13288e2a8630eb4a18544f88221612a26c50f089e1432a25c4cd0de12b0693c85951581236e2ef88daa893055c09b5447a36615caa22c37d0ec551061ef937f288215143119233048a009411054438b961d9a55dc58d083a2aeaa20c3df0a7948f63c7923ca87f1a7c14951858bce4612a1ec1ff05e550ee111831c8ffb031c157809324521ff2a1cc2d1069950de44d87e8a86b1ab48b25433a496221aa18c5f3086250be428889e8da7092410446cf857e1f9a250c6cf0da621bc250460f879e183aa16c73d28570b24378542984a60cea986c6ef28024c341a954278822106c1e154258c5e17caa11c2cf022a0bd2a10c69d08aa117430080dd0c8a01baa0fc2cd05e5507626785a1265d506e1df851097ff1a7c5ff4811a4e60844456881106254b9632192e50c455066a048159026e48cc2979417862e1bc2a0ac3172465504e50e8a250b2628d2a08c4b90982)))) (q (q (ReplayFast.packedGroup 6 0x92c15d533181c213022bec07f073210d423b808b2a7e4bb4ace841f099a15f428646158c2a11f41f15247998632fc58347d58faa3e428c8c07f01ba11140be8f69097a11ec23f82979f6e02160d58e4c80ff06f47bb8399009600ec6618cbf1f620fe47d9807f2a7e0f0c270850727a217b4765808501fe46446ed807d052e00aa8c8ccc31f620fe47d9839907f63ee465f807f2a7e4f4404280ff0a0e3b2c1e185f90bda13840de8f77009600ec02c8055052e1f540158f910116020c044824b244e39343418f69035618547db8531227902167d883f91f6601fca9f85031f6a141c76584e100b201547ac80e9021a1ebc3ce80852a72376a042c1bd1eee3ec41fc8fb307f63ee403f953f09c2330c1cc8cbf27a20f0c2f685071d963d6414b85f9009600ec042802b010201ec30a8e4d227a14c40db8fb6852f074422b93ae810b01647658f5901d204343d787d71eee009400f82d5232255047cf8f8105ce536203fc3991f620fe47d983fb1f7206f47bb804b0076330c65f82972a0e10f4228808509c2141c9e883bf00fe007c0728b07232255140c951919eb23b2c02c806b048a092c7c08f9f1f22074c173810f0f521e8c3ee82150166393210ac05500b60a6c03c82150162182423083e280ff012c8c8807f2661464634191910c2a11362a98646810b0a5c1cc8fb107f23ecc0de804b0076330c65f80851d96057407a8121013a507c0154085a8c60a5c7d883f91f660fec7dc804b010a3da40af95450c8a158a042d4631f620fe47d98399052e114421e81bd1eee00ec6618cbf089a14b429886f1010a115e1738f9e810b3edc2f68fb107f63ee402c805b08ae0214a6c81f11f02074489fd1d30445021602c8cc3197e1f5c3d7810b035603940428e4c88af012c6618cbf0c3218547c080810d0653640f087d700561ebc072810a889b518c2f683fb1f7206f47bb805900aa44f47cf861905ce3e04a6c87d32a410a5e1cc8fb107f23ecc1fd8fb9037a00ec22b850308761134a31913f274a0fe47d983fb1f72012c6618cbf0a5a14c43788fb7052e3da40d58e4d010a2c1c0d08f58852f3b2c7bb82970c8a491c7cf82fb1f224a4617386cd15a1021602593cf0d060784042802aa27f0fe47d9815d0312060c7b48f590aba14c40d08fb688af0e647d883f91f660fec7dc81bd1eee012c01d8cc3197e4f7c24d913f08ae518cac0956508264a44a75852d0c823e0437881d32ab2057407a81212b2b0b34015555987f23ecc6ed81bd1eee0e64025803b277609c47c89227033144fe0de8ddb1f620fe47d98f770076141c1df913f1d95551e7cf8f9105ce4e8613893bea27f138421083fb1f720fe47d9805900aa3e7c17381130f5e1e74aae80991c9a09c47c880d5049645f42ac864e837b0e64025803b198632fc9d081bd1f620fe41fd8fb31f7253e42fe8249279a4f4428181db2a8e4f7c24d820323921a9434141bda7420e64025803b198632fcad39595088206f421a93cd1f720ff47d9913f25da469c29686f103b6556401580f5160e065aaacd5592ad74ab4726555980e232fc6618fb907fa3ecc29686f103b618242108ddb015255ac044861b1f024f64aac9469052555660ed805900b6080416e82f11d9655643cd87ad0fc2042c007821505363e4407182baaad755ac04686770c3e5184120942b044144fe1cc81bd279a3ee41fe8fb32a123edc025803b198632fc23e847f230639340ec913f2b3e00aa89fccc3197e2c1cacd41bdab2a0e64ad393a11bb6012c01d8cc3197e1384ad1959708fa11ec23f84770d063edc7268073077e56847dc83fd1f66141c765913f0379568612495a50c9156561cc94f92b425652acbd3a125da1334ad495972b3a14faad4d1a72b460e64ad3804b0076330c65f8435077e56947dc83fd1f664f440ed802b059e4f649e155a58732012c01d82490c2a1a0c0ec95470055568e1cc95a72742330c65f80212b464bb48d395a5099a098414980e3048e54542aa8fb30a7e0ff4acb8fb9086a185434155a7888617fc1e155a5a5da1334ad2853f2b420efc9ec8202ab4b569497684cd0732565ca8484410a19569697684cd198632fc2838fb30a7e1bc41fe959705e23ee41df86d2ab47330c65f847d08f611fc23b86831f6e567c72655a1873254247db93a11bb6012c01d8cc3197e54fc1e184e10a0e17fc765959d08fa11fc23b8e4d0d0601cc89f81bd2b3f0224acdc1b71eb144fe02c805504d2097489f959aab3b54fc2838503097603840cc41bd998632fc23e847f08ee1a0c72681d9037a06dc1338fab06923d629d0c399198632fcace8fb101ba11141e194f90bfe12ec23e847701024e82acec3992b3a012c01d8cc3197e0fe41fd8fb31f7253e42fe82492a8e4f440ed8203013e00aaacec3c1279a11147dc83fb1f61566e9da810d1eb20394a86c0890055013e3e2922908420154039809304d209c47bb804f2a1a3da2027c421035606747db8f59009e3eb421783eb07ea3ed47d78fb30af214c42e9404f80b20154027805b2b2e3ebc9eb8fb929f217f412495998052080aacbc3992a1253e4acacfb307fa3ee2ac9c0e30975564624180d70975563e34a84030b2a10c2912c1572449487e1618313243e0cea90ec7412439563616682cf23b1562e0b7816b238d562606a8086a633165c98c55878802) (ReplayFast.packedGroup 6 0x57c7b4806902023d641f58faf07e63ec4a0f917f1f6d491e270919f1bb6013c03f8fad07ee3ee41f98fb11eee491c0368f9f05ce4be47c8827127724efa97cd3eb2296193a923c04f00fe3eb41fa8fb307d63ebc1fb8fb907e63ec42b092471f224ba6a3483df22d9491e8cf8ddb04e24ee49e7519f82023d6403f8fad07d63ebc1f98fb101ba45fc7db817d283e3da2447c2e70225013e447807f1f5a0fcc7d8956b02023d648cf81851bb601fc7d683f31f62223ca34817f1ed23e4402c805503961f143e3804f245255728cfc07f1f5a0fcc7d8888f00b201547da93e51bb610bc25f80e101ae3da4726955d2323467c0e5488f80fe3eb41f58faf07e63ec423d847f1f6e393444781ab1ed1223e0808f59111e05fc7da488f80fe3eb41f98fb107d63ebc0808f5902f63b2c23d8fb722a213bc44785bf0b722f2ca6a8be0911f01fc7d683f31f620fac7d781011eb205ec76584ef08fe39340be8ddb085e1664aae879d111d330e03f8fad07e63ec407080e307210406080807f1f5a0fcc7d880e101ae10d621a8f688fab1eaca90457d884212ea080c07f1f5a0fac7d783f31f6215f425f407f80fe3ebc1f68fb11986038402c87d509c204047ac83ef1f66141c76580e9021a1ebc3ce805528f21304aa78ddaa3074ba43234cc382021f5403f8faf07de3ecc281950c8fab01fc7d783ed1f6204047ac83ef1f66016402a805b198632fc3ea8f6902be03842b1871b1f3e51e42608ddb0842110403a80950f36205c0cb80f502420b7419847d580fe3ebc1f68fb102023d640d0819d1f6e54a47264435833a39320dec6670cee0a3a080c07f1f5e0fc47dc83ed1f620fbc7d9805900b60404270850709f23b2c0de8f77086a09141258f9f1f023e4417381d32742376c03e919104d24eb413a44358202138403f8faf07de3ecc27c85071d9606f47bb84350bda0efc03f8faf07da3ec402c805528f24fac3ea8dda886b0404270807f1f5e0fbc7d984f90a0e3b2c0de8f7700b2016c21a871b1f3e0b9c8bbd3fb0225123e40d833088af00741e1443580fe3ebc1f8864f1f71107e3ff87c8842b078413341bd80fe3ebc1f88fb907da3ec4a3c85fd0492376c9e083f11f72092402c805500b6330c65f871b0de23e7c0ed93c304060b7413493bd102a0cc2080c07f1f5e0fc47dc83ed1f620fbc7d98055020251e42fe8249279a4be46ed801d004e00a42108441040609a410a80990f36205c0de421582be03849cb410180fe3ebc1f68fb107de3ecc08083c9083e3ed497082152469107e983848f0af24cb42a2855c842b13048af914f097104067bb807f1f5e0fb47d88421088a110408083c5004e376c03f8faf07e23ee41f68fb107de3ecc02c805500b608543cd8817037a057c0bd85631d961c6c9e58f9e837b0fbc7d9805900b606640ae81210ac60b7438d83311f3d040603f8faf07da3ec4220844507e23ee41f78fb3037a1bbc0808435083e066221ac15d05e6048220fcf7702be03840bd91770ac63b2c3228f9f272e0b9c49941bd80fe3ebc1f68fb1088211141f78fb3198632fc58386f1037a0eec03f8faf07da3ec422083ef1f6600ec6618cbf083e10d4a3484812306453c04481e10aba01840154435877601fc7d783ed1f6211146ed8f7700763e4413893bb03a2074c7c0804928cd107e1dd807f1f5e0fb47d8844125c23ed42228ddb1eee107ca348f91051a09c4a09441f80fe3ebc1f68fb1198632fc240918301120d2c0bc421588ae02620dec5450aba05749d2407f998632fc1cc81bd00fe085427083c128c6111422084350886376c7da841f1eb2541c76584e91f66491c9998602a74b057c0cc53338732012c01d86150d061bc45839332a48f518c29693a50c05107e03f8399042a13841e08441088a058c0cb807f0732085427083c1088a376c2be91a7037a3ddc20f8fb307fa3ee430c8f8103a6491c22bc26904e24ebc7c8441f87320f04221946302ba180c31f8562842b01fc1cc8055083e3d6410a8fb907fa3ecca848fb728f2376c03a8457084211047da8567012a1e844178598aa1b141c0c9519181ba558a10ac07f083e3d6410a8ddb01ba11142be84bc842b0e6403f93f30c2a107c7ac81bd1eee01546618cbf00ea115c21080950f361e5c3f087a30afa469c30c8f8103a651a47c882151c9a035c0434457883e3d6403f84570afb11ec23f8fb7036e3932280c24b240d115e25c807e883f01fc0de8399009600ec6618cbf2322376c22b8ecb01e615f47d983fd1f7218549f995072a7e140420f802b08ef022c0448682883f0e6403f8fb307fa3ee49f98615198632fc01086f103c21a0c23b92ed083e160c29f5507873201fc65f8cc3037a15f47d983fd1f724fcc30a80f31eee012c01d84350d06022401581d103c209749d78f9104e2491c9e3c5010de1491e1cc81bd27763dda2bec0f30732012c01d850702ba0f04a31855d024210d4221852d0c061bc430a82cd2a1a1a0a22bd1911bb615f47dc83fd1f66491c03f81bd1eee016402a84c108424f1c3cd87ad08ae044a9e3d55d012a393403893c6a9d73edca0fc1ab1c9a11fc95e5247873201fca8480859f6e038406b80851ed115f68c881050afa376c03f81bd1eee0e64025803b198632fc30a924727e61a0c044802b03a209749d79546a79f115c9df53af81c6)) (q (ReplayFast.packedGroup 6 0x591e164811b05e9187635f861cabcb00ec01c8606ab87570caf256458dee0eb49599424ac87034c0435641851a063417d520d898e4832b1fcb250b222cf2b1ec41108b558ee2ef86b5080e226a15ac5df056914e602592990a72040a42fc7ad10bd2dd62cb859316e947368e686790de1588616186fd2c4158a6165929b2c51473616691ccac731b0430e5637a83e1bc2b1ac11b2b4558ce37e8733098a57fab18c6610dbe0ceab10c4c52c4158be0f29308864b048c1058324ac5b17c41d8562b8b264cf2adbc5932b6d58a61658352ac4f0fec3c75625835e3aeab11c6bd1135588638c8650ac3f01240258622ac3b164cb0dc5bd2431586610888c4ac2f48ac25756158d5618b43848610ac2703a40855611805e00cc27a55d182ca5742affc5df2bfd583e013802924b1561e25195868d8b0eb438085dd08061644345924b109e226c8dd86c5086158360f982f28937029424d91e2a85f50bc5aa560b89aa1bc25aac59116a9582601483bb2b550b5616a802aac0f198c19f55af8dee56baa12c3ad28495816036864ea5634ac427a53ada75a43fab01c8230ae6580632f922eabff1c5491755fd8542470c30855fb91221e52ad7c5df0e1256baab5c2cd2ad557e626386b104ae1ce434590ff23721b5c36f95ccabef1afc30f55f5849a226aaf9c0f3024157c69299346ab9b1ce4442888b245e48143308342a5a707d414750ff8b2257327b7c3cf25a6236a796cf6f1e5a43fa8dcc591080646e2af7d0651cf606ec7b9556b84ba55aaaf6c66d0d020a52af5d39d032956c6ad88178abd300e401a828cabcf05e40798198abcb0f0430355e387824c925c4c68b0d0e2e22af0c02702f1577e5838178ab931644ae44b318e1a2cc2aeec0db014d46e68dc95ccabb74d1cae895d9a39e1fcaaebc699113543f67388f69037641127b7d0ff09d213bc87e4e779cee3dbc0dd9062852f0a5c0d381a31d5953aea7595d69e5b3cb42738f30abaf40ec7b381bb1cdd53aea758fa70356392aaeac1f90519574e7608ef9037638caae8c4c70b7a101c2ba4abb8b7a22d2471c8e315760d4a618c62f1861572638083ad2b92573626395ccab9f492c42792a2ab9b100c2b955c58b225712ae5c7e7112d5726a1985f6ab8f199c33a8454ab8b1c04343862f098e0eb420185f3286615ca821ceab2086068c7da55c383ee00aa1cdc39b07815706301860507321a741e0556187f65582adfc1992b7b057409055bb80960f7401555b9a37215ca882c159026d308e3168c22a1ff441479984eb21fd56de263857287470e8c26f55b5a33248cc2a255b3a8b6193430055b18046137aad7c737098e2332ad6c64d0c0556ae303945b040156a612b82c30422569e18782a12b4b1fdc40755a381e204da99fc13b02aa0bd290ec2c302ca13248b0933e8beb1a3c37d85f4a39b1bbc16791cd0b19478616591e102ea13548e3921cab435674a3385870b121374acfc41d0055567626d841b0b09566e20880a52b2f1a9422e55958056012ca86558180520e84a86556b83e6078aab2c2cb25a9558e20d841d28ce00ac08a8192aab30bec9e9828d0302162a936c21124da5502aa7c2570d6e528e39c94a2a407084490195478c5249ca9ccc6a528ae4e6414951fd8d4647f244cc6870c4e2264aa0c62724e54bbe42b87f70d6202bc9a382a70d9a082c9778472a8530b041ab9428aa731c0c4128823249620142fa872305d92abe35e8aae824f00fc09351eb829247aa2a8c1530aa14f8e06e93e2a38b1d048e2408b8cfa022aa82c3eb2a09538e11994e2a7ff052c9ff52d38b7a4b4a9b6c73526d94de639a9378a5371d0494d529f80964a7a429c68b10a5330e1fe8cc2a6331bf498c551b8e82546a408c71710214dc638c9370a41b1c04906550d8d7e5172447c14b111d48960239224a9db052ca7654f587ee53d2a61c22d2985262e334898aa81b0524086536b846e5032092c5b302494a963b5936a83ab178c0ea43978bc20e5a46cc0cf11b13eb634e92a4823309247d64015823200529e0c2492781541e122954084eb08b413a54258d0e5092a62c6692989236e35a88daa82b03eca0a539f817a4e7a094c24702514dd62e3937491731ce445c48b3873a22ca950c1d72541465601c919481172c1c0458178a9d7068c0d38ea2a8b30e04a1c541f859e5652907d1c9241e05ac1a953cf8d0a2f143458b670d124a945e451b1a3624d1a921c14d2485484605285e50822417c22e868302da05c41dd9210a68316f49a053bb83fe2304a2c826104ba00ac167811505f14ee620885a50b114eb64148340a74b456c3ae53a383ae088a9d0c2c928794cce1e18023014d4be61238200a5d3092c3275247919a202c187519f807e051c3c74fb38c02080a7d7c0d709064af27d6c5fd04091496074814d0a49330e11f810182a61e3a042c03310621e3c00383ae80ff035496b404f82023d6403f8fad07d63ebc02583f51f660fdc7dc83f31f620154027919f1bb6491c0428ecb006e060c0ae8fb50ac210bc9748f91198601bc25f824508c211fc7c08e4d053601ccaae93a30161491e02781011eb201fc7d683f51f660fac7d783f31f62158c2ad806902be14c4a758f68810b013c03f8fad07d63ebc1fa8fb307ee3ee41f98fb1248e00e412492f90ac245f42988084a5f301fc7d683f51f66) (q (ReplayFast.packedGroup 6 0x29ea8b1c3671501447ea04813c9b131c3410892730e460c3a3c0d1470f024d9c19d4871917221c49394a67ad36362488f8a6726b9447e533912097b308440578e8894cf56bc39c82b30dee482cb2c8bd9223e2c4c6078bdf14ce1314466969ea23f1c6c27096590ab6482c5ec87390dee596c386876f18162f6c26285490fce225c4329163146244241ac874d15a2447c27985a5074e2dec99292c91805458e39c825306b6458ab2dc2b32cb55a860b19312ad3b095c88d569984222abaad7c2b305862c4c15982c32cb53626b4d96992d3a2cfc6c48bf326ba482c60795af2d3f229460a862d24e629fa6c4c76f0ed2305c37b920b17de131c2c98c0b056a208c442816529212f6638d84e10ab6177c6c4854917b15a76b4c82c32d372d2c3b78b46ad330accb3ecb132cb71dbc5875491a9220d0aaebc73904a61004aeb52c98dee4b22b1ac5bf2c5d58c68e182a6ac5f0da41618739098e0594a4e85750cbf198c32f916111ad588e36788dea93b0da416181652b9950de3b68b46a66f2a844df8ad6a56346748adc66f0ea536a61b688d2931f4654190489d83d644ec44e82ee8fd30b0412981eb06825274177460f86e2183ca14865722c1183e1b885c52c6223c43ae42b39b521db41598da90e0e1cd430786f70fd2131c4c785dd0bda4cdc2c785af2562456c1d68691286e2d1aafdc5bf258e4e2a8adcb25058a058c52f85bf2716456c2b7543794d60b14abc824d02c643fc8dc88870d76492cb2d53378c1e0acc8f88b46931f263c2d7916716862ddc162816314ee43fc2df878511ee4e2a958cb4715a20b1416892a383060bd24c7d2e118051fa61598bef2d062d1a159cda90eda588ca1b84c70c1e36a438387350dee58bc2c785af256257ec60185dd1326263c5bd8ad10566100c1608a310fd21a8c99b92a2a563183cb1785af0b1e588ca1b84c70dee0b2417a82f316f604140f295fb2562300ab17d623286e131c3078da90dee4b846018993131e58bc56882b3263628c2159c357056558be9708c03098e0b24953962f16f60bd444f83ad0b22041443584f4ac5f4b8460182c9254e1d445bd86852c5e0bca31bc6930c6d588e96f860eabf7459c30755d1a45e54e6442856ca86f36a4404c76d17dd18de1608357285207aca9c43298e6a177c359943685670b0412987070e6a177434981eb0fd21b8c92587ef1012481489d928d04fa0bb419d86370c6a031c194836f0565454e8b38c089b5357443078da906ca0dec5a68a8122a64b7c5fa51538dee0594b118c169b5357444d489ad0c1e1c6c2709153169a0b44abc9683058a29ac51b8bf51502058c126866f0e6e4a6c3a88c170ab62f842ea85af0d1a1ac42a485b9170236a48dc5153aba2183c37b8739182e59f42d392e118121774afd8be1098a1c2cb1a8ad705821f9c44b942522a62e02b1ac5a725c20b24b3582f505e658d48ca8322abf757443078c172cfa169c9708c090d0e177439c914f17561abc54082570b462e0420095fb28495a5e8ae8896acfb57445fa81650c1e305c37b8a8106da588eafc9601a54e2e02ae8c60f06fe26f2a21c1650e724ddcae688232c0215d23fdd4430cea55b2307c7fb0c1e4d76abe8c1c8c1f1fec1bf87630eca482c60a86a90d8616cc607862d17524d74b2c8bdf098a1524307535d8ff64d744ac8b4aa6bb1fec5f9837f0ec61b0c905935d066659f29aec7fb06fe1d8c3618ba92416303c60a82c9063a082cb0a88a5239e57423fdd6230ff544863b7935ca2371af420087888ff744843b7876922361fecb418b4ca23744843b7911b26b9458e6c49162accb0d6cb3292c2a2371c6c27096592cae482c53d855b17b62e94605836d0a920f3c1f3911aa2434484b11c76f0e360dfc9af55dbaa6a221a475c1650b2644e441392050f0a23acaed5535880e588a890d1210ede1c6c9af87fb8ec61fec5a351218e361384a9a855b0ed25a4c5fa8be10baa15242dc91212d2b0db454056938ec61d9436185d2aa6b1dbca9a836d14f554d63b78a7b0e3654d2aedc74f0ca656daa9ad35f04ae54d45f78ba502ca0e2415495daad23453c0bf914cad1f00443e4568d8cee0a4aa27c5a5289d5a2e1dd83a4ab3f5674acf8584ad1305c420e858cad0f19dc8f15685815e38d2b41c17305895a06208956cacff1694acd567d967e1bdc5f98b4b15aa2ea460784c705825744b3dc2b5110959e6343889aacef0d6c5125675a2ba2d5ab39c193033201f40bc55ad840256b2b38d5e500dd553e20385df2a9d59be06980b4acdb2dfc5d484a31829599eb338aa685ab0b4c16a54bb8d02106c20e94bb005559ae2d3931aacd319d4b31566795a2128c5565665a3fe2322796c03b006e3cb2ae1d5e52b85262e2f485eb23f6262ca33566389aa172c2c65661aada19d4b2855f58e7e1354a1555a382aa568a8a0c5df0d6e08448a052a3909e492c2ee86912bea4a8ab2fc5c517a94c262ee86912b964c22958c3ad0d224ac4984565d8b764862537d1cf14dd58c639c91472c61596e4e88a7703d61a4c2fb55edabda171c2df8b9eabdb2fd42de8baa82ef55ac0eb95ec82eb05dc0ba91c6acb3172c3b256578b9a4542b2ac5b32609594e56a8b31162559462e58760ac6358c446655d9abb24d1ab27c3a107c159362068458ac97059487f5649ab765172367c70d0d9d) (ReplayFast.packedGroup 6 0xbeab18c6972ca557961ab8a3eab830aec1c85211a54257025fbc24707212b1e161836903360d0a513c69b2bc9260eaf4873f0b4a48424c0cbf71302260c56393bb144d551e10896312a8d466639e86f10a8a46640ac963fa81204d2461c3691185495e1619256ac5f095c19d5373823e4dcab11c39907852dbe8a391cf16dd580e3d693c4941f1a2c50755d7823e0efc28895c58dde0bd2ad7c5a12a392a0e1568a8296df2dbc2ba55ad83ae0462aacc67508b9524639c86bb04ae226a37ac6f505860c9c0f5942906ae2d3c411459f8b3e1d52a1bd43726cd4b1e963875ca87f0e9c28854378eda477c15a8bc4a84b4fa48d25371a40a23e44138785099216dc3ae865b0ae94cde3b48bc88fa3074c3e881f0a633575c412530987be1512964c6b90b761d728f8c6b90b821d728a9c27f050e1a0a6c4d1a10721333607995bc990322a49394a1f855a287a5eac09d0826116a243c69d2392121c0154bcf84be50fa593c1550271233605785c71d61121e1dd845485670acc15a848706ca1bdc4668bd516124a9c57c8bcf162a26fc57a8a4b02ca2c9a5ead2df11992f3e15982b52b5d2c9eafc8b0e919b0acc15a967c90670c9c5934809acd259423abc25723fd1b3e2f3960a856b121c15a837d101220cc8a98487056a0df441989ad101226a48fe8bf5182e1d5c5c084c70e6e0ccc37b85dd284a571444b81630d9e4e1c99b48338e1a20cc4668bcf0eda57ec5bd4bcf8eda29ea466c8090eae0ad2419c80923e20ad2404c2b5090e0df489045498ed62fba15ac809098e152415a870d090e0d9437b87550b1e230a404c54905861ce415a92a722ce1c3437b880910662fac5b88bef14ea1774348942504ae225c3f3911b2cb62f52404c2b50eaa169c4048bf48a930ad4953916716862c944198b3d2c7e131c5a3876d284a59145a688970a92220459b961b24722cb2419d2df056b20ccb4d9121119a0b0c26387370e1a1bdc53f93772c5e208c2d982b5260a303a466c487098e1c341b286f70b26230e161873702ca5274b01949090671c3424383650dee1c6c270969b0e720b0c8908bcf10662fcc53f8b7f04ae36242ad8bdf098a15240959657175202bc2e1937110da233464088c3199936262e59239260a2ea460a8c0f0d1650da419d3090ede121c16187390e1a0d9415986f70e3613849648d8914622dec5ed8597098a1524b10835915a2556460185dd075a20cc4359318ab370d645224d898586121c1b286f70d2e0d6c129833b23fe20944118597115220344378a5f16da36249b8965516f14b263b787390b9648e498292c916f62e9460582572b592f3e890969b05861ce438682b30dee1c6c270959b17e629fc20885a52ada156c5ef84c50a9204acb119313277213742d9813d179e4dc2acdd59b2611596e91c8b9eab371dbc890969b0e721c3415986f70e36138420885a52ada156c964959b17b628c49a5812b098a1524411962310de4ee42d99370a3ff47fc19d565386b64d2c8ffd1ff0e9d59064d68769134958d62dc962eaab32ffc0ff95e3264a00a426d83992a1a45b4b209558ab371c6c27084110b4a55b42ad959b00761a94386848705661bdc53d899517b613142a4812b2c464ee43af905ea4235a1c90856238586058c8ee88b9199a4582addc25d02312d3e40282ec914756ec31144878566228c2438b4f162626fcad78b14a3fb169c97a4b4facb6121e45191fd26222d3c4df848715aa0c9cb118bf3098e1cdc98a82bd0e1a1bdc9058c0f14fe177c1088373248d121e5a78765114647f48ac816f0e66588c5a7931502c60b6437682bd2622098c4df86f70b66121c3b793091816131cb3d962a9e5b12fc9ef448784be0acc35f950d1e5a174c24383db0c26461caca898712b625f4ae289909e5b0acc27096490a6200e449788c1064e16c479655ad8d2a50daabec373286f177cb4c51fd91462d3c4df82b30dee1384abe962323fa48d4984938524161d9439b84c702c616cc2b795ad110a303c2ef9652a3fb55f44518263169e1c6cb1a91fd02d605bc9059436a3fb1a741318351069e19dc13282d923f958d6b11957d11462d3c4df86f726124b2490587652b5a28d46038c1515aa303c0f58898ab5b131c39b86f70ede164c5688a31024a56b2b11c8a3169e58060b99384aafb228c8ce86770ec62d3a964d2c914fd4c265f9876f17dd2d3e5a788a32242305c9538b812612456c1a85309969e228c890816302e62fd4ae29152a56301a415d51fdabca5824abe4b4f8e6a228c890870d0dee4ac4b0084c70eda47f48b3875715a2300c5a78b7b057e4c22b00c8a3224247c63b691f10b4e2fba958c8a325624482ad6c35d12ae35ecb11557da86e587c01543d987b20e92a1bc69d2bca56b4b048063005544869b3912118394d9e3b4957c94cf0dcc99a48a391460acc5339635137a2c52451ca6722ce228c386963526ce1bdca1b8c090eca16ccb1754379146131c9b382c30dee1ce438685dd0fce225cb1a8a67137a305ca129600914758d4533969f286e2fd45f5920b0eaa2fb42d78b71284a225c451954714e95a7e96f8beeac6b0accad7876d0dee4d9c38394372c6a2fbaad7c76d161d50de96f8a6697ab131c2628bd4a6cf299c4de935c86eb2bd41ba8a56a6bb50dc5a64a6794ce5a6c159967d06ce29fc1b392c98ede))))) (q (q (q (ReplayFast.packedGroup 6 0x47f42e8425988660b1412a899d133209641a782cb28710966b798258a87350041a7835105b219bc33b82652b5651741cc802aa6f710cc1628a7d0d760954519824f280222241058221054e090c3fb88f507124c6e219837b16224dd48b28ba70b8a16fc5ee914d17e146760f58c04a217067474d4433886605cc5f850d79d96068c71c508d8b9a2e9a711ce9b03463e7a70dc407174d132e6068229266910ce2658b7d04aa10cc60d89bf18320df44ce899902d605bc131802b23924c6c70d908d03064cac711508d811e098c44482551466442c1ae827704e62b4c84690d7233a091c101866f0776117298dc26304aa26744cc858f2da2476c1dc8511023e388eb0485a89c3726fc60c837d111209545198e1b06ba2b4c165931b1c46060417a531b85964a8a70dd10b030a386a265c433183626fc60c837d0aca09544ce8999084216540b5816f238e132c98d95dd02fa0e1a265c43318360df44df8c190b2a222412a8a330996442c1ae8ad3207f4dec8ce44cb84aa28cc048843318360df42b289bf183216541318999133a05ac0b791c70806108439b8163111205fc0c185b109c2476ca1c903f1e6e05240e587c50f56044c08689570996511aa1cc25514661a5c444835d04da09cc56982cb285a45e453e8b112282303298dc37d04c626fc60c888904aa28cc4ce89991c46386c2d8835d23b62b4c165942d22f229f41148b11181a084470044338b7e10ca34cc3bd0a2110ce21996fa8b533014131888904aa28cc569820706ba07ac840443382c61d5439b888904aa28cc4cd89970b1e16bc2d485ad26362df44438bc710961a648b38c050e020eb4b60826b0d8a10ca847c2dd111209545198c05040e423a98dc88111da15c42b7865b248f1b643ae50238d6a46f2463c5b30ec922264448c1b06f229f2444c365111250e4588837314f9222633b8a7d06e622245884393848a0c8a12ad31b180a095412cd16718310956abc95412dee2b4c58882bf0dfe1ccc98d8c050d3e097c4ce89991336265c1be931522b2098c16c816f02e600ac5f88c130726516460688c70bbe1c5c3558a7d06e6084485696f5030a05fc0c182931c02408c78782a9018a0b8c0a495a7248e072c12c825509965a3ab7ad15902e62fc498d8c05133a266485e85952da25a945be526386e6498aa2cc37d04c61afc309839f2a194c6ea2c8c1926362fc44cc899d23f95166a2c9541aa82306a98dd5791622516460d87132dea2df453e95fb178e4c6cb7dcc192a831dac6095459adea2df412f945916220df44df83511832058c609817317e2100c2ca96fb0ae2221c90588a92a815bee2d985bd2df348ec5d356f58bda0294b7b825f2732098c95396f4aa8329f4aa08c0cadef4c4461696f598325bce952837d18354cf603e802a8b53163c99e8571178e100c2d48b7cac171cfcb05456986e2171c3ae451f94fa147c35e8ba724725b342648bdc8a3f29f412b96eb0b1e215c3fb86e10dba130c39c889b07fe15a45f896cd0b1655b42c28ba702c62f742d99347015e23f428f84730d9a304ab78c35927022b4ab77c5b3271629f2b76c2c30e661b8c902833b2dd70db453e56e9807200dc17b56e78d3a193ab72c41d0822570a908c6bf0c3a484430f56e386fe1d92b6ac37f23352c7e1bf8b1e8c6b1ce4b6a45f3875618d42f956e1899205942ba47c18f8215d2b6ac5bd02ca101cb6a8825110e586e9bb86e10ae91ee60b2840703861ee48e791470aea1b848d747c191161f040e355db8e66576a96cc0af2c3616f496c56df82fe0e42b4ec7392d395b763fb91c08a471c2c29156db85662f2ab6cc27d018e09e2b6bc14f039647b4195426b8cc609aa9c8d30907be2a249c8813323b10c961928528adab095ca9a56d3a4722e9ab68c593178d5b0e2dc8bdcab9b57342ba563590360cb292dc7192c69219e26383ad0b2213d2359c7350d72100444d882511ea496c19d4433880616442638691075a1cd42ee96c1116a483444388852496213c44d8867237610cc21886b309ea08e41fd80c9029a5b0aa17c3ad285e472ab67c7d7103157661be837f169229f4aec8b10ad9b595c5f856cb82562f72aedd5db2c394d5639c82c302561c649aa52ab825623f27b7c7151edd2aee9558abaa4f316e493c56c982ca43fc443924b109e563ab63c597237649243a756c587b65172ac7c3ad23761b1cac755d982ca22e2a20c6c128814e96aec961ca5b3221c42b92d8a5574aac9a048cb8b6e4e944654c278c5a189c613426b84d610cab61d4830c795b0645a943323955afe2d2914ea5a7097496956bd882e17342c256bb877259fab5cc4810d055ade28581890a1d5ad61bf9692abbf11dcaef56b396d24f12b58c08302f15abe08e85128a7f13342a9853ead5b090cb55c1dd04415aa642b8474a11f07ac84756a7a3760eb4a1756a58d4a097c46080a5077e07d4907845c969f255c1ae81eb169e2392b51c17322995a7e06494f6ad370e9c0828510ad33039c9d856878806226a410c82128c2187a3e8c22d0fa158b61fb962cac131a74b0451f18e2247c2b3ec73f0d9d4c762d2931ca3971c048e551bb8e0246ea5c4c689171144ee349913aa9cf00c4a7354a38dba528a98dc5ad263559ee12b91b724ad59a62cb9620acb7062c1c85655898e164c461565384ae57c492b56458492) (ReplayFast.packedGroup 6 0x304cb1892c303c60cd458888df043e132cac18c0c9003136c26e84cf0cda5b923fcc1c117e247ec12a8b4904a626744cc93130b0e162c5be8417083610745d385d9283e50b48bc8b11181a48042ef86b526311a6e0e08bf123f61cfc4ce89990dfe1bf45698bc7283a133c08f951d0b16144420d841d283e465c9f491a5262e06420e0c7f9178e070460c81f30f0a09545a4964b0d351fe60e091df18311f3e26393008dc31774b3c457584ae4d1c92991388a3f027422e41c184aa2d240e087cf15a629f41b692a50542306a0e0c2551692059412a8b490a3e2c441618a331826550434b835b04a607048a89305174e3034aa78a7c838309545a482c30682208c40681f310e61efc3c2899b132e16cc2ba8ba70b9e2f741b484c90e324d0c09591f9062214a40e081c70462485c1f780bf247915d620386af294615d228fca332a821a5c12a8b4906b6094c0f9878506fe1b84b68938115a60b043fc8341104a147c3b287630b661b0c70d85748ff309540b28b488dc355041bf825516920d6c129816503e61e1412a8b490ff20d0437085730ade101c2d996f88ff3231c40f46518dba1b4436b86df0ca11f3e0f9878504aa2d24235816516fa100c2ca87cf0ae216fc60d47cf8b2a100c0f9878504aa2d240b285710b6616f48a88ba688d74a9c60c8999133a4eec052954114fa1f3c5f8967f08221694ab687f9178e0f14235839d2d411fe608f941d262e06623e7d2a7183226644ce93bb180a1a3c2ee8255169218d40b28ba7081a4a9c60c80a50d4a26744cc87cf178e16ac08f845b033212dc0e692132baa01ba3e7d541133226749dd8c050d1e177412a8b4914fa095c0f9878508d659fc5f884c70b2615bcaed96d32d8511ae4cc899d27761384a318c050df61a3c12a8b4914fa0db412b8739078a55cc014839d285a2c44a8682c31172303441196330e2e08445ee965508d646648468bf08f7b5a7453e464b8bce179432542a184aa2d2437f9349104a22a41ed8b110fee095c1608c130542303435f93050b664bbc5d392392d9a2f7438c84c928850f6e16e83db2a811b6e38896ee87b70dfc1ed4177933a26641d39325180a0eb45be86a5014a11740bb91c88dab0e9c1d69325180917d68f681ca8ad717145d3914f17b90ce6473924b22750cd63b58c1a83e709545a4833918320cd41ac8ad306b628cc9528c1b0ad62c44164935306fe0c740f981f90b53482c111456b84aa2d2453e8257067230649528c1b2dd6304c45587f9104e0a8460686bf24164c142d995d917e25b342e58ba717ba02bc977934702561ef4154922303890a86358927304221b24150433594fa0cd4413825516925bacb17433984aa2d2419c8253185a28ca19ccc130672306c356825516921ce4953916716fa301434585dd0f9e100c96f8bf08673304c12a8b490e724a9c8b38b7d180a1a2c2ee84cb14fa095c35887ce866b09545a482bd05820b0c5698b110ad60cd42d48c1b067230641bf8c2d11110ce612a8b4905862c442b583350b52306c19c86db05822b4c15e86d51826209c44f899d13322324b788a33178e0dfc9a993a12336508c0f281f3180a472c2fa86270bee2df43128c0d074e1a9405291c922f2187440084590a6e11ecb27456b84aa2d24b75856a91134f54179916723291b6e609868d0d1228cc6168c188ad709545a482c3162216a460d82c115a61b6c36f86d5182622ac41388e90e7229f412b86b1067e222460c86890e9e1f3c2b5837f17e25b3490593d52cb22e9c606820b237a2f72444cc1304aa2d2453e86b104ae1b7c39c8c2d14661a343e784cb0d374a9c5be44cb8806100426545a984aa2d241608ad30db60af460988f7113e1ab43ae92a50b6630643a992a70b5219b434d8b7d05e62fc460281e5225a472c5e345c18d221bec2ca874e8b531b6c2df875c89975b345d3439f8c460e7c1f0443386ce495c108925305410f6e12a8b4914fa095c56987630d862e9c1c482a9137a3064af8934884b31fdc9a34255933a266412a8a33111210cca0082c514fa2c4412c8c1b06fa26fc1a78c19059616a4569943906ba132a12cc255146610cc53e82c51622222435d8259181a08442e082cb07b60d3a2e0c433058a2c4456982bf14fa096460682110e261aec12a8a3311121704406830f118a0f6e98d88f50fee0f6a462cad3086629f41628b11181a0844a0082291112095451990ad05c20d74171906918323c3c97c875903120e1a2e0c43314fa0b145888259181a0844444825514661fd41edc8c51825096621982c52802096456982cb06a619dc1ed945c8aa34a8417945278492080a1edc3db08660b14588825915a60b2c4cc899d238a2f7409585c5267e29f435d931b11e621bc40687130eb622241e585270a521b8426484c523f20c445f88bc7041a238c89885512656176423d83f507f214247e1425994fa1aec1ed931b11ea1fdc925825514660964602913b0c4a170453e888904aa28cc30f8c130d82287c5d345c184b23014381825514661a4c2198a7d0d760f6c98d88f5249607ac2fb913b07ee0b1458882bf11e620343fb86090e265004444899b132e082c110937b118a0c4c187822b015618f40a2948287b709643ad8433058a50044ce8999069e0d4416c82cb0cee0994a2e802b15a616a4b2483db18322f745d385c1211e)) (q (ReplayFast.packedGroup 6 0xab454849bd8cd21d4a4d9c75315e5250660b82fd0bca17ac2f494c9137a2abc5d3894113663584657814b155251ec68f8ae1046e0cac9ff881501ca03a491487ab238e33ac089946702de01f40418acb154a319464596c92ab92aa633d85e50bd617a4a5a82071a9a360c8f1951305c60f0c55494cb15c126ce60b8ba7118925062f285e7007225044d9947d13712e9e4de8aaf291e342c56b4b7d818e539a557c6ed05e926f64de8aaf1693266c2f385e50c8e2c4694195a2955f26f43a18a7d155e1972569c031046e48f2557c0372992045c8e3872f0a0a141c4638daf2302147e33c86690a3d29f660b88c58e5623124dec9bd0e8646b44cd8a338e5619724dec9bd0e8619724dec6ed05e6046c33885e50e561fe43df899d849211d422f48c78bd617a4463499b8ff24e6a4cccc9709d635024cbc66903161d424c7c18b08a92326078802a918b179c46248c7a8ce47ea462c8c50c5e189c61948c58bca179c6118c289157091c101488983d628f2439c009281921662f385e5247e0e42428c72f292602e2400c0f929990e3e121838e8ff317942f382450c911efe2f285e70f7b01ac32446dba94234da36ac2e305ce4222367d6db017119768908c1a8ca3448405c460385664cda2b5c2b3017113d690492a7078111ae26a846a89bb1afcb0f44758072547a087c10f001e07c2239cbdb0b6e2fba235c047009615121edc46b07b62d1c60b85c72d462e92235c3db182e17145ed44338c7e48421edc3db168d102626a873f0de21b3c202c5e907c50f6e1be965907b6170c5ed43db8b6648ec5d243c7860e085a1a1c0f126dd0a9e8fc95a5054d0a8616192aa84ab581c8b4420f8b5606620fbc6b7086507cea7783d4838f02cc96b9358838b133c2d096bc838316dc264937116de0d0c478865d0eb905de38a9022824f1cfc33c841d2c6d03de39f84d50b964734b3140b983822fc405c92df183102e60e08bf1017216945be85a1178e163c36d8255169203dc5d3817706b2049c56941778d2a1bf412a8b490e9e19443de88de824f1a540f9885104aa2d241ad8a330daa561c60940f7aa820704b6640b9aa8229f405c81630db607045f881f30f7e5b345d380af2cc22f742e181c703822fc4b668ba704aa2d2453e81f30f7e02e40b1966117ba170c0e186bd015e03dc58882570db6048c0bb88250fee22a409382a682ef09545a493492daa2b4a093c6bd015e09545a482570db607cc42c8997268e08bc0658603181a0f3c46d820f08ea11cc204840507f6049a07bc2551692095c36d81c117e207cc3df88b9104a48143fb88f901ee306cb668ba7015e1af41538211181a4c142d985cb2d96071a07bc1c117e21aec9ba856b22c902e636d81c117e207cc3df8255169226744cc81770822105c5be8ba703ee2b4c07b8a7d08361074a0f8695082e1ce412b80af01720a84557820b2ad65684ab1802b0b6615fc0e481150206048c0e242a1990a1d3463b41f78db655041508a7c82ef1b6c0e08bf103e621cc12a8b49133a26642c4858b0b66130c26784dd09aa2f1c5ee81f714660f6c588813d02561c64294817715a60d64aa096212cae165c5d38b7d079e1a9460686bf20bd05de0e08bf1099e2f1c26d84dd08d6578c5be8177078e165c7e243db83ee28cc0e08bf10b16133c5e386fd09ba1bbc26181f310d60f6c569846b16fa05dc2cb84f50d37041417a43db8db60f6a0fbc1c117e2162c2678bc70dfa135426185890db609a407b81f715a61a6c58846db84aa5bac5a4469b97ba09545a482c103822fc439c942910464814aff88f9181a1a6cb2b86db18351a6e0e08bf12afe180e35f84cb86fe1d8a19ac2d50de107de5ee8255169203dc569869b14660d6c12981c117e20da4900812b2c621c644128823243e22a4402820b03ee4c4c2c58b7d0b2e2f1c19a850d262e132a19ac25516920b040828335233a0bba265c50d0a2250940c8433583822fc420b8ba70cea19b45ee825516920b0408282ef03ca180c31288db073e30320fbc25516920d6c5ee812b05fa07045f884c309ba132c09e8cbc81ef1a6c519869704aa2d241ad825303822fc44ce80f717ba1fe426181f7066a2004ab78889162204ac65e84ca91135b54aa0433583ee28cc12a8b4906b6094c34b80f70ff21bbc2618bdd0d3607045f88c05066a1774208956f09962c44359c98f05e5132e12a8b4906b6094c35941f7946609545a4835b04a61a5c07b87f909862f7434d81f7180a17742658b110d671c64b7644cb946609545a4835b04a61a5c07b87f903ee1bbc0c982f32b46263a19acc0503822fc42678bc704aa2d241ad8b7d078e0eb42cb910e81ef07045f88255169226744cc84d5229e03dc989858b174e16cc2e58b7d0836107460d941f06e259f435985df181907de34d8255169228cc1ad81c117e21fe42678bc703ee2df42cb8193032a568c935904283ef09545a4835b0ff207045f8899d100216242d981f7013a06520fbc1c117e2136c26e84c317ba09545a4835b04a626744cc802b03ee0cd434e95410c0e595c97684cb162204f40958719197a5bb2265c1c117e2595c5d381f310e629f405c80af0996303438a83cf0a52398c0cd8e7289971afc9c74335933a26640e08bf109ba136c01581f7099e2f1c377869704aa2d241ad82530e722df4ae185970cde) (q (ReplayFast.packedGroup 6 0x3c0c48cf8801f364c00781a119c117ce13482b184ee09cc68988ab1a8109d62a582b30a9d003e0028183194500160028d55020a08ec11b8d411ce6344a002c2751b1a35540a58005198e039c480810b0f5e003c3eb80cf131e350469581ed93360892007c0e7007e36346aa814b005e179c2f487a90f5e1ed48f794ab07da362c1f28515025a0bf418389b91a55001613a8d8d1aaa052c01780470be61a6c3d78931000a31ec01e878b0fa60ac468982e729da042c67080e5001e07b447f8c5904ee35aa47fc5eb0bd200d499e42b184ea363449885f3000a31ec08286ed05ea04147398d41007a35540a5802f0bca17ac8d1948f040e34ac6ca82690561001634d87af008e35540a580051a2600e44008ce101d223fc08540058d361ebc4f38d4104ea363449885f3008e35540a5802f05ce53b40858ce1000a003c400878b006a1f4c62c827103d9279e6aa81051ce6344ca76807f19c124c605d80c3019231eca5e8c588d3709d46c687d70d36033c4c78d4117ba34aa34dc02f04ea36342f98d55029647bc0208d2b000a35542f2869b2346344c17389308d37041437685e705ba0bdc9ff82fd22e117ce1fc83ed20be363a13ac69b0be6338413a8cf9034206746c9952918f509d66aa85e70bd609d45d3946f1a551ffe13889de84eb350461d8d130be633840748d550296240408587b110361ebc3eb87ff225e09d41378d6a84eb35540a585e50bce279c4f48275225a34ac6ca917305fa26e2897cc3b0cf619a4147512d9aaa052c3148330987717cc67080e91aaa052c480810b0f62206c3ff948f1b2a1c8c19849df80ea031c049490191fe35522f9cd550be623fe1718d6a8be717cc67c81050cf21bac37686690bd617a44808c591876344c17b8d6b298a09dc48188ff02fe519c6c8851108ba278c4ef859113b530ee48081050cf6179433485eb1ce61a6c14982068d371bb434d49018be605f467c45f38be6031405f8c5918f600d40228faf1002364c0d38cc68fff17942f3822b047e19246ca45f39aaa052c2f981ca8def00bc1388093277a240400593bf0f1517ce6aa814b020a30ec2ed85e50bce1f1c3e488170ffe03ac6898e731a8208ec2f982dd06621c6c39191931b2917ce6aa81051ce6350411d814b005e17942f385eb0bd2523c10391a31b2a09a469593d7055e362c14d83e308fe31ea075c7c7102e1f143e987ab029600bc11b82e7111e042c198832b000a003c07680eb0e1a1bdc3c781ed03e21f9c34988970be5448623083d0a21f08f49eb508f885a02624c7cd8d0bca17ac06780c3019203346a08c7b18b233e4094898f1ad6344c13494c2a11b1d8c4624d85819a072a694c04104661e2a5d3cba706020e146c24ba79a52082c3768a8f0e562e9c6ca85e50bce2c6c58ccb051631417e5198d8a9ce71bb417a94b49a5334a438d8c84931f19e4334898f24d534a63918d949a4f09dc13a4c33817e032c63948c9806e23225afc7f90e552c1631480b895e72bcc0cd819d18d123164628e73160a0da41b98a5c960b23141b2867b0dda0d32462c8c51ce508962f385eb04860892579ccb3035e31b253ec0370bd617a404180f3005527be16189c584a647fa4e1d15d225d26e62f385eb048a0892491c9ef16be579457948c5918a2a02485ccb719aa183466448c58bce17ac46282290cf61bb453e89c31246349c1c883531a4219a4940817d121609cc626492394fa08442f389b9118a248c5e349c394fa23142f389c3124608444dc8bc69387179c2f588c50452348c6948b05070a21644e289c3178d216642c872a94fb29f45a64b058e361c8c6428d3694fb0ccc462902314fa2ba63958a8f8bce179491f4a7d94fa231433485e71866084454782b5160a417c3a9908d186a179c1ac8ae8a11b32146c1505f918a0ccc811c383071130ce53e85e70bd6231411485e50c8e34da53ec62514f92ba6574811f155d2c8e38b86b706ce56a2547cc33164608445474fc5a9a232ba4ddc9bb19f53f0e1f883ef1b5530962f285e928fd26ee677860d1a0925366c585f11a29248e4a689bb0422248a60cc9411a092f363808c18933326646a34889984a22245774bc78cf61bb45e34b05979a08445824e73918a2c52731c5e70bca191a70dc7f104f932c689d969728513216125864a915717942f588aa9853345c625842b1a25308e62c842d1b192a96678826f19ed27be4f7835d06b62a9260dcc551ad610ac6b94c198d1e5b1a609d181183924366248cf104e233b2485c90d1216562a606ccb118d6068c66b4c05848a088a5f8cced19e60b8467b4bdd848622ea5e3d58b06a52e9e1c2831c9693343c69e827118a92b2e6a48d1b04e23182554cd230c1a355a51fc445078528ce2f385e90a6a0f924e3cd070be234aa4d9c5072ae5266e2f385eb28de4e6a4a0d49b19d923260c3817b252d231660b88c90c4a2312464c5e50bd626cc16e899b1ac223246168207128123264cd8d6113660b7437685e511920c748d189419a3e0b846c148c992820dec5af8941138e266c6b089b305ba532437685e50bd617a46c182e305c20d5c6578d1f147e468ca628321013623224cdc9b305ba266ca478d0b169246b24d9c5e50bce28cc4d9923f29921bb4b74867b0bca19a42f582f32846149c8e3809b052526ce4a08669136528ce4de8a329523) (ReplayFast.packedGroup 6 0x2c60c381891875000600080b10f4e3692058c5e50bd255cc1e184e1084202c4aae879b0f2e1eb43d1939f053a040427a86db070a35343d3c72b1a251b6e69f8c9f1aa639cc4478d1089eb19c427a4101816217942f483c3084255743cb87a3273e19c408084f586ca0de48464101853a040469c83851aa504064d98fc3016217942f483c308425574914879b017a00b4ab9803d007617ac27a92251176047c10292510f1604040a28cce89eb00f4054806304561e2c0808145199e03c4464429d816217942f483c3084255743cb87a3273e1e6c3d69229017a00b4ab984e1007a02a42f385eb053a0a6c27a86db044609041158d611a3e04044478dab136632ba27ac2a92ae6138451f8c25079600ec375867b0dda19a42f483f1047a1e2c3d3810515e2052c28684f5032e0a4c89b8cbb0bd6179410386710cf2011c5e394fd093a342c54e8d508f4f28fc01d85e70bd61e9c62b8047252e03c464a8c9f063608a262bd573147e00ec62b89b3022e4a5c0248d31028e32da3d3c13f0f4e05ec62bcc8d028a32623d3c0f9026a05ec64a831b193d02c6ab98a3f007a31941f880b1189e030411e87a718ae337c0bd8c4299bf055c07c813505fa138462a951318a1315eab984e1147e31140bd8c4315e30504b4c47a7aae6138451f803b188e1e9c0d78c448f4f08f406083f1007a02a4023929701ca03c462193b102963142058ca3f01621e9662381b5070a315a058ca3f18ca309463085e92ae61bb4334817b09ea39cc62a91370e563144685874d0e462bc2000c3cb000202f40608cdf147e2a3c62740018bca17a41e18421079619ec33485eb0f4a1e6c3d3955d19be28fc5478c4f19c202c403c8c4702f60a4c62a85271a1600046254ce185361fe46264cdf8bca17a41e180a919c11e963d685e90bca0f1427083cb015219ec33485eb151e1e94004807300f233e451f8c4702f6310c14981110a4e342a3d2c0a90796337c2f285e90786108401e80b10f4a48a404a8cf9147e1eb42f485e5078a13842f38649045609246288c4b0062223c0808c431366317a67cc5e50bd20f0c670c6710cf2125c62e844f0cf219ec37685e50bd64c0c0be8997030e149c1a982f91ae6329c62c8d1699bf1fe466f8d2f05360a7c6a283851b0d337e3fc8a3f151e337c0168c4d0536313a66fccdf0ff21eb42f485e5078a138401e8d211a4608ec0808d31136632544478aaf291e341a66fc7ad0536337a080c3ef0201337e2f485e5078a13842f386490c8e48fc1248d391a12223c64b89b30e59330e2f285e70bd233f451f83c3189210840168073017a02543cd87970f4602c466187f919de0a6c91f8cf0998700f468283f1111a33fc4d98c9119e6052c11f878e911b00f46618cf28b3300142cc888d1a0233662f285e9078a331e2d583c2911b1664446800499470d6c3a7488d8cf20f2c33880a9093e125c2f285e9111a31ee1e18c3b0b5655ca446c6790cf61bb40be818b132e061c1a98d7d1956462498182f50bca17ac1038c591a35166633c83cb0ce202a424f8497000a19ec37685e50bd6163c2cc888d187605f44cb818706a6337c6479189260655cc89b820719b231661758a9d953a2ac41ad89dc987719e42f286690bd2116c1e14c23822e2322446c58f0cf219c4054849f092e19a43a88ba90e9a33da42ec5330ba516662f285e90b3210841e1459987960fb406184af10ba223433c86710152127c24b81632ae613842cc81650cf61bb41a98b2c974f1c9405c4b73815219c433c85e7234e44f424c853b15e528fe2f285e9147d29f66d184651b3523fe0ab8b348be7011c07c88fe88d311a42368d9685632dcc0b28b28801f1c8405c4005800a328c0078a7d0a2a0ac46c78ba70a76362c1f78c23030606240c68ce11ad633e462c81510be652e43cd887904e9308e0028ca3174e03c453e82b1131e00dc3758d910a16231c6a04ba794fa0ac44c786790dd619a46638c3b18f636442858751246a525c22a498f8dd6011c025854085630ac40248d2b14fa003c2998cc70dda3554190830712890ac653e800f0a66331c61d8d91000a328c01b8ba7023e045c8e3851f131e33e40c388c918b253146b595910562308c505498f94fa003c299898e974f29f40078533198e31ec61d8d91000a328c5d38d8d8cf219a46c64d41806e19a48e3851f1a81364e8e88c0e9a2724c405c4a7d800a328cad18a7d1a2605749cd8d929a27001465195a3198e30ec6ca8d129b27001465195a3198e30ec6c98d95a3f605ec5d34d93801e52046c58a7d1a56179c2ae8d93131a1834a3b8d949b27001465195a3198e30ec01b8117238e147c00785d3290229f46958d911aaa0c1c6c989e70e56417e3df84c09b2719c433c849700f6308c57c4a7d800a328cad18cc7009231ec689815d14f9344e0028ca32b46331c61d8d910cf21bac334850b1a2633e46c6c18708ba35063a892349a27001465195a3131f263c6634c3b800a30ec6514c7b800a328c01b88c7187706245d3c98f19f129f645d82450e5615821e6c0450799279e0ae8560931f0014651819b034633843da8c7a926317942f3949e920319a43a8400f9b26003c6c8890119c2159c33c86eb0b0a19a46b587510e9a2fca480c00519461ed463d8d9302f606ac67c47b5808a29f234dc5e70bd20f92007c0051946)))) (q (q (ReplayFast.packedGroup 6 0x1922157c8510dd617a400285e5078a4cbca47850d022e04741e180010cf219a422d87a7151e232415787f91a8e34240a888bb1372107c1168d20883f2a3c6a385e90bca0f1427085e7137204d469094971972010489e841f1a8522ee00285e50bd20f0c547800111920f1408b8421007617aca64802b00e2464404a47f9855e000442880050bca17a41e18a8f11921bac1e2850d022e108401d85eb1176011c0158071012a48a43e287f9039522ee00288510bca17a41e186eb078a4cbca4786690cf2116c48682af00022a3c46487a7084213842f39497118e44f445d8ccf0346066c3df8c8325ae339a486c5e50bce08ac32448bba93222ec1388cb5083e345245dd19101310abe42880050cd217942f483c30cf2116c37583c5265e0abc62f441f87de22ea157ca8f189e523c62582350002054446487a7121a31046708c5504de072c20f82ae921b00040a88005151e23242f384b118b6010c1f7923c9193032c0628c4e918f05440a18cce917714743c8488d80860104696485d8baa124a417cbc50ede2f222cdc0630b351fe60a8814f1ab51e9e018802d18951e8e06694c68f4300bc0188c928def2f0c3148bc08db736aca678d9c8b3700ec37585e50cd217a4ab983c30a1a2f5408b91c68a1333541f88cc8820301ec04181968163179c56d8509160a18bc5714001800200140808c6d0162166451f8c490bca17a41e184212ae613846128d010dd62a3c67880c70db61bdc28687b519ae52dc3d0882f0b3633da37bca3f151e1b6c6248cf1018e17942f483c3084255cc27089b3192233cc0a580990f361eb408982dd291e51c236dc5e50bd609a4293890c8163011401d86790bca19a42f385eb0bd233f42cc83c51cc602c41e184e10aa615644d99485227a33cc648845b19f646340a580d100f6010c037802b247e08ac0728cf1019e4ec22cccd0519e61cac239c72301710a763639472820300142a681010e5611cc51f80e1020252144d9803b0dd64c5c25f829d08fe120c02285451002065a258c47f234d11ce08094851366462401d86790cd2116c39580d90ce219e437586ed0bd617a498b829d008a01ec01580b502fa040c519853309250406a4291892ae619c433c86690bce11cc731810108b6154c06c913d297a125a239c5e50bce191ca4289b3151e28fcab984e1290e00ec33d86ed0bca19a42f3871b0aa644f4a3b864916be231c115824905ee0a44258952d08e653cc0cb44738cf619a414886ed05ee11cc65d8cb519723234622827105ce2792239c6ed064219c43b0859908e6355c9d38d5e88e719c43b088c5060e11cc1838145195a318c6a58d1d05ce039ca078b7c88e711cc315c76b1625166633887611a5a4e9c69a454d81622142284c5e715ca2b6a258cc67188231d46398c6f0296223c17380c716d21bda14ecd131915040633494851366462433c845b0bca179c91f864904924e7437682f718fe319c63a8c73252231ba058c72d1cc5003e6458729001e320a000c005000204040029573000a12c405886eb0bca17a414e8cc70a1913d633883850ec511a6117827305361ff214ec5e708c2469c2348a7d007619e42f286690bd252141e1845b02fa1bac37684610cf2162c42e81030cd217ac2f48bd5005644dc2f580630bca081414e44b188c2113607084be853b342c499423981ce064618393fe8203179c23091a719f611942368cfd1a0617942f483c3084228fc624955d0f361eb4ab984e1184a1bac0808c910a1a06449e294fd1965040643c8a3f189202f4016957309c200ec2f285eb1366047c67f83ef020232cc28e919f028e08ac2a682050e3633b432582391a09040608f8117023a1f8462480bd005a02a42f285eb008e4a5ca6291f7040e223417e8ced1a0a2a3c3fc8cf119de08d414d95528003001401d86eb0bca179c2f585e90002040467d804b234e518c1e18421053a309451f847b096e3124681955d03761e6c6598817146633fc9ee932f023a0d0ca62820719e601bc17e8bf102a608ac195429d8bca17a41e194630bce44f48d3804b015219c433c86eb0932520429d8cb3053a5134a368b7319ad0a7621084e10cf219a4624845b2aba14243cd96031921040600285e50bd2040451f95730786108414e8c5b2aba1e6c3d684e1015211346648047184632946ab8d6f02960b8c089444daaba1e6c3d681af278a338c0bd8ca4853b1794ab98a3f184a02a401d86eb0bce469c89e847b096205ec14e844d0a1912c602586eb0dda1b9494b81170a1a28cc94e429d8dd605ec2868a330aa6344c6d881bb19a9040605480050ce219e437585e50bce17a41e283c30202469c058829d093104060028101015219e433884970bca17a41e1867b0dda17ac66c80b1260630ec652852702fa265c68a91751ade0d4c62c41018162040405486710cf21bac33d86ed0bca179c27a84971b3a32942cc818b231210840be80a5132e162c6718d6f06a618ac2588baf168a0d6c50b462b975a28541ad8b2e896300bc1fd80c3007a189c31584b1028205346648d99036e21746cd45998bca17a463d44f58ce219e437585e50bce17a48d3946309320f0c14ed48127b9040605486710cf21bac2f285e70bd2365c8d3913d28c612641e184e1290214ec2108ccb0162329ca2693c518ba1ebc3ce955c800300142cc80011985) (ReplayFast.packedGroup 6 0x4f12258c00518920304627817f0f49003e00083a70cf219a4007845918ba033c6278bdd189a00146248c4500020624630842918a2266c1838af8801f0014624800f18820304627817b0f49003e62280bb0f6a311c0d98566800b031405f800f295231040028c450962066c6234567aa4a318a258cfaf034e318a002c0c5001e0014a548a8f18ca02fc6208bdd189a1f3462d860d0ace011440084b08acf00042f285e7007226bc2f88c4a896303140078c47001e031405f8c41295254a40d08c62801f003c25887a2801f17ac00285e728de02fc258800f1906159c63e8001000a2a3c64585eb0bca04a463785f10bce31c4306857d0e52307a2beca8f0e42322a007c0bf0962159c63e8001000a2a3c64585eb0bca04a463785f10bce003c63481ed18e218344cd8c75060e2c5a007c00f000202fc258856718fa0e540028a8f191617ac2f2812918de17c401a80bb008e05640378c75048631c430685f3107a15f4b1645f383a6015402987e30fb222dc10b94d9064e18ea007c001017e12c42b38c7d072a00145478c8b0bd617940948c6f0be200d402a80bb0ce219e4230849d0be6011c00794fb02b2138403783b3048620d4638884129e9003e05f84b1000a2a3c00745f388c202fc63e80bf000a2a3c64580bf18d20004002805303da31c4a7a860d108e1f8c9d48c748acf02fc258840508f61fe405f8005096200045478c8b0bd617940948c6f0be21a6c202847b0ace0e9c3758a330be6063428745f3990600042f984eb031a319a2f9c5e51781159e6448001074e1bac2f28c87229e1fe42f98a3318d6320c285856709ce2ef23fccc89034e31a23e6c47f0809166e00083a7129a18344e345098e260b0c0e044058bce1012258c07b017602ca157c00d075d001606588c9186603346a28005034e4e742418d4a800b32e42f9948919b606846a54001800214240a4802f096200148c484212ae613842cd8a3f11921f3415787f90f8a1f1c3d08c4f221e316a3fcc001000a166c51f84b111921fe2157c7cd000a0abcab985e711751f3600080050b3628fc25888c90a1205243e695210002001425888c90a1205248c484212ae613843d587a10226314416e82e7291e312a3e6c001000a166c51f84b1119214240a49189084255cc2708c652a421e8691487ab10e602522cdc4b1000a0abca4291890cf219a422d87cd12621e846d28d4d0b3608ec6b047a189621e844d9823f047a34e23d0c0050bce0fec1f8890d1b2e1f1c02587a1234d26ce3e680050a1255cc27091eb0001166e4d9804307da00042848149000a55cc270859b15e233ac2f98cd493670abc0008d9d290228cc4dc49318f9a001415795730bca179c32386490aa608ac124913d136600042848149000a55cc27081cb23d61f141f687ab126126ce3e685090bb630f46ac8d1701d62432498c509000a55cc2708d15111e355a486c7cd00021fe6284814903951f362588001019a032c6a247a18f5a19a400282af290a462433c845b000214240a4957309c200ec3389481093201ec8e380e50219142600282af2ae617942f38509227a154c3238005055e55cc2f38509227a154c4d980b9126232ba284c005055e52144d99189084200042588c97019632942848ca707da1e8425a88630f9a19a433c845b0396050c64685f3191e0674a5f8c668f4312c400282af13661b3464b4509800212c400282af1366325c0659189084217942f58a3f188614246578c99029e072c3e29229013209a413885271925142600282af136632641f884b1000a0abc4d98c97047a28fc621802d0002010c06587f88963001415789b3151e142465784b1194a285411f8c9889631e8400282af136614243349485231219e422d80010bce12c448681a318cd28560008509000a0abc4d98c99029e1e8462180c5005a2a3c657804307e248f2284c005055e19a4a4289b3231219e43d0845b151e000437685e70a12031405f8c65188212c45ee8c5b189a39cc17b8c510c1a312c1738ace8a13142400081492321243600282af151e55cc2f3913d1466154c463cd1319a9142600282af0f4255cc2f38a15121a142462d88bba27a154c6894509942a24344638001029200141578669290a462433c87a108b62a3c210957309c200ec45d955d012a01c400180092762285c0d38509008e28cc8e380f919c514262f38509096231a250bc2af000a179c53e84b1142e338a53ecc7d2902322250bc5e709623ebc6cd4a15800a0abc3349485231219e43d0845b151e1084ab984e1000200ec63288bb2aba33ac64580451f5e20044dccdb1034e3352486c04300020524017800523121e84210957309c20fc4463878b27621eac0048113012a0b74a5a8c4b111e3142463c7a1047e31440029189151e108400092d104d222ac5ee925091770314a7f8b692a6d22761f691ee8fab0fc48f747a1800a000406d8a3f0f4252f43d147a1800a0abcab984e10f4200040a485eb0bca04a44d98d0b0f4f1f5408947a1800a0abc4d985eb0bca04a43d080db147e000401d8ca7019a1e9c0238159146601bc6528c990456010c1f687f9829e48f23d3c001000a0abc4d98a3f194e03342f585e50252324c646899b1a1632641128237192a0c1cb6b42af800a3364157459b81d24ec220fc70311390abe00285e50bce21441578a3f0b36)) (q (ReplayFast.packedGroup 6 0x109444d4423884610bc70d8664884f0d7434a8897114222443c487f111ca09f42138956884b109413e499786de4d224a6c2bf1255252e1d68597126925262ae872c928f094c65886c9251924e61b5835b13dd24d64ab92492285102620489a0926300fc57847cd8f9a1172495c5dd2461249626492eb268524361399074921706dc0d78f70919339e40d98e4491774064175903290e71bbc288433d867a15ba428c4df24b1200692d812b09411fe61818ed28f9b103425f47a5897e500a3d1c14f1e611a6e91f872a8c1b1a5c4e245998e024ad22bec69103d65722287c5972cc912c61d6914288131dac4c84405aaba1194b0b43cda6d608969d594ec83db090c1c28322832346b427d86f081231a44a18400f800a00041d386eb0dda17942f5800f012232cc0c5818702fa33446468511020632fc27783cd18d203040c88cb919aa04a465a91750be252c20c8c09101822a3c65c411588f61012048c00f000a02ec0488187022a33f406194bd18d90456002800f0122061c0c8818119ae2bcc2f585e5025200041d38187151e306437681810cf60d4c67b8669031a1d442f38bdd079a1f344dd8115168a2b641ac8c208323003c0488181000a061c3758679031a162c67880c118da0f3408b81150322523c2cc41918cd21d44680867b051e33b455294128123003c002805100aa00041d386eb012205f40c28c911a02144407384ef021a1ea4420819119e203040678c6d19fa1f347d78cfb1a064e741ca8521224106460028cf71922003c00083a70dda17942f5812919da0be42044091801e001437586ed02060f342be86eb0dda040c048800f006a014433c85e50bd6062c4cb858b032203041128129151e07b48ba84b1035e33a2258c001074e1bac28885e71b2648d4210851f238e012c7e2804b0002039c27793db125635bc1758d14844b06bc66d41918dd619e40c5858b00020e9c2888997079a01446338c8718d6039c277923508424f6c0d98a7c8123003c01a8001074e19e4375867b0dda17942f585e90a1e024409482250962040c306818b132e45d42c583530322320c6338c8718f231bc27582eb12562a7c5598abd00560d6c2ca809b013a281a0c8c6ed001e024411284b10c1a1bac0c585eb0bca04a48ba899700020e9c28780c30d362a3c0c88dab195234646bb8da70be20baca4a469b8dd619e42c58001074e19a422a92351b4106462f5800f0bca04a43758001074e143ca4b869b151e06446558c93294a32bc2738bb6832300041d385e509d606446ce8d6f1a2a2534a58419181ce0642306c0050afb2bcc66b44b18bd6179409486eb00020e9c28780050dda05f467f8c9119da33dc17c84eb08130bac55b8a8f1831089600780bb0dd61bb41e692d702050246002809119e233fc64880c1019e039c6368cfd0f9a33ec0c8c51d0449024600786eb0dda05f408183cd01221024641851d0321102628a80c11a8e1a6c28e8d42832331cc63e819115d5024602a80910182319c073822519050f3601a85eb0bd20f32112c055000213ac921409180020e9c6a38c971332039c921400f800a014400083a70dd619ec334800f018e089425894970d3615f46a18cf11972351c28e96b70812062464b89990526039c9ed80911435102600083a70cf219a422e84091a91166e43f82748afb08942b3ca8f10a112c6112800f019235646cf83d18e5a2e9a112c00f019208940638d4517ba34bc66585e51ab2266c1838a8f1b4a0f44395872316310f4600780c9018e35145ee8d2f199600041d386790cd211642f285e71ab2266c1838b1715f617c41d68c29160652d408f8e72844b02ec25f8001044a003c06380bd18e61f346a18395197212c40af80550dd6118424185451a96157429084e107a253c4421842f0f5635249e28505192d0896258815f001e02f405d80010bca2a3c2be87cd18d2322c4cd8c75044a31c4183856722fa091c63785f11619159e00085e50072159c4a3457d8afa2a3c4cd82251216166c3d18c8b18fa1834638459b844a1bb42f28039006e5ba43d2859b155252bc49a47a58dda5ba401b80391a6e51ec6b08307124915f654786ed0bca179c5ee899b0afa1e8c01c8037135e5ba44a4893928f600041d385f1138e51d41838cb48f47011454786eb244e1cac98b854509064f622bec99b000217942f38c69191631c463a830712962c5c4a485f1244e091c63745678be231ba258c00f018e02f40028c6d19e21f345478bdd19de26ec6828cb30bce33cc4cd872b060e1c8c58d4409885e139c5b24191a92e1a6a007c00f18b631140028c4900020e9c33c86eb032206240bd8c610b16311c6c6850b290206cc6314191801e316c34d86eb00020e9c0078c5b0322318ca40850f188a00146248001074e19e437686690962311c0bf845d18c21d4491a914f081112c605d81af1882123405b41919886003c62d8c45000a312400085e70bd216cc34d83e322a25a4446284b109de31840bf8190896300041d386eb036616fc6238bbb02fe1442007cc45001e064425881bb188112c60029451189106460d98c46801f003c62284b118ba033c6278bdd189a310c07380531ce6314468581908963318c2588c4101765492258c00f188600041ca8c4500aa03046278a8f18ca12c463085670be239cc6254567800213bc1d9883f0f66) (q (ReplayFast.packedGroup 6 0x4e0456b86ff06b216e456042c7841a02ac64085ab0b1e2e0458a8b4d0d2a322456b8c8d1501083664085ad183902ae64a8c931906320427b84fd099a13fc37784c30b5616b42d084e1183a26ac4d389ad17022fd458a8bf10806175456d8bd5069a49e42dc812b02c605fc0c2816f06ca2a044428ed51f9e1f047b88de31f8e2c0c406886f02a20fd403980ab23d6074429481cb041a0e543e18313058e1dda64acc81135a2fc45354c93990213345f04c8f87ea0eca641cc81099a320c5f04c8d86ce00da641c70b1905322637784ff05e932066408c8389ee320a495c2c11255320e39680b8990316b49b34c7f8aa602e21cec39d078931f69a982f3059a088263dc0e7295931e601680c723dd051e0a383ef0a3a09d263ac6cd019e12d2429c5df079e214a32dc65b0cae57424e6c9cd015e28122b7c5bf0add31ce2f286f098e30b445b28a6a98df0f34441920c98db0574283855c98d70dbc9c44c4d8712091c179449d8e561cb430c838a85bf177417582df2b9617da20cc2412745020604080a6843f504424941338d82587c8eb83df26fe087c12280130dce2df420c8a89093a035c037808709824a14b734013a6fe475c122821f07be1b04b0f8c4d0a7a4c2409981591632004c24e4c69aaca097c16592db0d3e07fc0c0829498cf1cdcb434c63804a08024a7c37d207d24b64968359129d314637e859318a24bcc9614c5f81b60aea62dc37d0715316607a95bc98af00c401987030bed3146263961090ab0bbc932827c89cb03b4272810c8faf530c17587d70f5e00d235ac22f060e0b8c9ff446f8e2a0f3c35a85b5080e132442a846e8027004c90d4bc780262f1a07bc01301ed049e0098126866b004c19a4c4d80264e42625c01323f9311e00996a49147004c45148e38026238a16ac01305a93116009959e8a73004c29c4c43802658a2620c0132b2930f600991e09877004c9124c338026483a614c0132b193096009941e9847004c97a4c1f8026514a60cc01328cd1406009850097e3004c9874bd580264c325dec01328412ede00991c4975b004c9b14b7d80264a625b9c01323e92d96009929a969f004c9494b318026484a597c013244d2c6e00991309633004c8ec4b1780264722581c01323b5261600991c692f7004c8be402b802600aa037c01300dd10964bd842521be10ac86d4425885e10924bdce091c0e10a4702496f930a25ec4b78a9f136d2bee117823b21492bc611889b895d709cc1378dfa95cb1baca1f800095c71bec8da4adb8dd61b9c88f42238d7e088a56cc013240d0a861b482a092731adcaa3489d808622723e7c7370f9d1e8606287a08d2f1a5c49c44238e66108a01bc2c1006d20be159882e83831c440e0457586da15d255ec6ef2b691ee61b687b89567053c0e5426b8caa09aa465c71111952aa637f8b4e893f1bf4b2a441f8d26107a14ec49f05392a9634b8ca2873f19d41cf45698d7215a2433c70110cd2a7e35a8f6e94fb1a44b534a3f8d2250ba513c5b926851fa61ab87e894371a44ae44035828200d250bc0e92959135e06a80b287b3135c1ec497d899a25f2235c5cb08d5285639c921c940f0db4a2149838d3a260a194c70f065123ae37e88ea93df1cdc8dc49df8d5649b24e3c717240523361bc88cc8fd31c0c3f449c58cda52ea4e1c7372a691be637c8b308d8b1cdc362408b8cf2022a4dcc0332a0926ce34595868c33004c1259226806b039c0854003885602143cd80950006003401a44878c324a7a094c013050a04a403e95dd030a121a44ec0cd1139027e00983bf09a6476c8e4809f08b9198633186610e6e131c3e7953882eb004c0ba91fa935f1dac4d249a9833a39524d0c76d0171266e26685530a192666333866d092d25de4bb89ac932306a40dc8f6c930f13bc073814127b525f602580470aa615024bbc755134a1dac4ca43cd916a50cc8dd41d383a60f324b3c533267512468a284912b11256e13989de8657052c173832a92a30e541f583b2928700b4064878c925f1334926491586464e0c18f48e18de61bfc47047a5805e00b46e142798d1a093c15682788eaf420c36991128ccb128c59644bd851a0a4c0ec82048813004c037824b0e55019e00985010e55019637e8593258a56da01cc2fb05ea091c0ed8202806b00cc21583f325c5004e92a80350026256a01ac0350cca102401c403b815e0db47594035922a004c4ad8065081212fc49784bd057e19941be83651322019c01a803b08a6163c4d0892f0d12254401bc6ff006d1a8e1ac934903ee20943648c80897b19941bf89428073019401a803b0f4a1d8a01bc3590ead004e009840912cd004e48a80650812108425e8013016a24bc01b80390d4602bc73f8e3d05ce3a7a351c4a31321102620489a926ae0d9449786a30dfe1b0c48a92390ec2595c4bb85b312fa13241bf837d1286254415f8719288524163b780b88943510c250882291430b9c80b46a380ce2682213d42903d6270a033c06724aa24ba033c2dd00ca019c3a986a3057624544c88427120907de12b81f691371c0c9a64665935210264c889150812226c92a86649137019403387f1985a0aea332c4272bd22412213ca2700ca00d401c803b055a261c49781eb1bee41c495384c112b610ac8394425885a4362211c35d0d2a17740f584272286108c4ab88e70fde) (ReplayFast.packedGroup 6 0x2fbc39a81eb0e062f542ee86850cda199c5848a751776093c44c82ad075a472c5f69071112e517430f824b0576446c9d7872d22be2e7c2988a88865307ac1ab8253285232c4412924b0fde472c94686c9177d09b610f8c2d1449087e10f85290b7e30b410f852904b209b413587530cde0d4c15e84ff0afa2baa136c26d0bba1d4c10f852915d6127434287550b1e0ca4637847123be29a2238c4030d76093c633888711ea491c2b64329843e16fc294426d843e13fc2948aeb093a459c8ef85bf18e1087e8b3826d168611c424e826b2852209c3c2826d043e2bac3a986670eaa163c8b38c0908061d842d981650ae109b6238826b093a1d4c342842704da477c599426d88e209ac0f5821f15d61d4c33396c10b661d845a6421f88e22bac201873704d614b43a986850eaa163c8b392a7185a087c8ef83290bba1c0c0f58b470d5a2ccc26383ad23962b0451f88970a8e1e2497f826d07921d5a194c471043e459c5a1421fa3be12741359429104e1e14412825305822bac3a986850cda199c3aa858f22ce4a9c92584030e6e1b1438284c7116a597419485b7096216cc5eb8ba118020f7c10f46c597822f1435686e088e32bac8b38c2d08e216fc396854723be2d4a2bed1df22ce28b42ee857d0e261b1445a8a1c8d8b22143e78a1c8afb31bc4f94471985a459c5168aeb0ea6199c2388a030ec216cc63791df13f511c6575840304d61d4c33387550b1e30b41608471147a1d844e985b326ee05949a84471985a28dc6169167145a2bac201826b0ea6199c3b085b318de11c435891df139d11c61608c2d22ce28b42ee87530d0a477c39b89cf04ae46dc9bb426b8a5a30b44f2852d158a2bac296849d0ea61a148b387370806477c238852909fe15f435686c5156e2a4c1358a408d8b16fc63792c70e262a5a2becab91532291c38995fa88e314b456891df15d614b48b3857d159a14b455a82530eaa163c2638701075a1b14434847109e515f62968aa084d7177412785bf2269096612c872d02c614b424e87530d0a1d542c79167254e30b42be89e5154e2b44566826b0a521cec56b426b8bba1ab44658abf0aa62ad487f83ad143627bc443884f04d51cee396852d0ea619a4333873b23be21422beccd904b31d54396818322ce4a9c65d81630a5a12743a98667185a2fe42d9876123be2d0412c857d0b7e2eec6718a2497f31d54396818322ce4a9c65d854702c614b424e8c2d23be09645a08b5317f22eec671cbeb03d60eb48418f0305c641ea5fcc49d254e09643aa858f080615c44458785240a23dca148ce3241a2ccc27f8bf899c712748b38b430a5213fc6384bf9978a2c0459994350a512d4e5168a25241a28720edc1db040d2d0610482472dbd21463b1837f0ec2214458385d302f24bf48cb457d8a521274953825922ce2f2c671857d06ae094ca14882524960b049d684b117f115f65a9857d1681214691c8b0702f2008c010885099b314b45624c71961a2f0466c8c0295d714b424e92a704b22a9a532caeb18e11aae35886af0d562992671cc2d146d3386380870515c1337e2df965e921b2434a2a4cd98d5a1c4c963490d921a09bc13b8e0a921b24346fe48a394f6128c531452da3be1d4c337866d0cce459c3aa94230a5a0bcc9a982fb059a1cb43958183023606240c6855d07223624125923f08be228c4bd80d5011914b63959167185a1d5466c82f5031232540148391048e4654a1192df0ea619a4333873b0e5a1bc426f852d08bd336e161825311ad336616685270e55284e2518a1299af09dc667c5f1145933265a386658cca2c92663ccc70d9a1b248084cc79fe61b1c7fc4c71a10a09c470e4c4b8d92438224ec3650ea6199c8b38c4b0e561274125961f0c910dd61ba8b4d22c62c521bac37506de0dac5254c4b86ca0e224a3c6d30e5509666168a0b18962de412c894711ea492c64f8cc8928f23d49259167128d312e9788c4a928f251c5c24c4b96ee09644768c70928f49a489d48218c4e32c212cc9470a5209646638c2d16f62c945c0868d06ae50a4361915d14be1d8c41082ad06fe2de40fb8af8928f331c6258357285220943f78b7b128e3322410c2dd0d824b3c4108b7698e31a4c9674c4b96f62c9435687530cde29ac57c87130eba312c2df8b70989725746254259998e2d844ae825923e22db46678b2518e24dd457c4ccf998e2dec346942922ba4b3c664d16716ed09665bd8529164a094ca148a5f104a0ab412c48218c7e2082663cc2d1415236e5028a0d11b62822661c0e901ce3d6a65fc01b05b52e6e5cd92369977140c1e44cb9804e00a416d4cb79ec2068c7344cb580da1572659d08121da0b9c79b4cad859a080a654c1e10d052aee2518aba994b08ec91e41278836049a285c6f10a16328e1d38000993f189c89d4c9597ee080a649cdd7034636d2294c5290eaa26fc56b82cb25464e1a294d1670a5132267a082e72115320e88a8f4d05d64242640cf371e520c047864529a5be26fc5fa91df0a512f565ea8220893b12741c44529937e2f2c29487530d0a4a9c61689bf146e1cdc2ee81eb1702100c8e58c171502225c1278bf18d621e225eac2450e552b061d692b32395269e39b95b88a5326fc60444ffa2b629aa163d20b0c921caa106c24905ed02ae64085a117ea0b1c10680ab192632042d58b81169a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381674986c71d3137f63ce802f017a37f47ca81410fa937f6363955f21d137ee70686c71c0d37de6da8e0d1c0e375c0618de6895312b42548b609bdf02f40648e649a971ff426880d9039a352c08f82fb226e0b341019515255e029a6a5c11f00c644dc6a586ef05f614440fe93329bd74abc1014db39b6603140668e069b6737b4064902e8ffb047c3fe8198969f2d3c6d98dea9323264473a4db38192030c6d94deb9be602f473a4b4f818a033405f8dba8ffb1ff40358063023e44dc6a58b4e8ffb047c3fe81988fab438c3ea90dc9bcf0fec4984dc39eda06ec82e49919322411a6dbcef50d8e3bea6d3cd2b1c5e069c7204da3829e050c7644d9f9dba38d40db8f248ffb134408f819300fa1ff26cdcd5b0f4e363681786c72061356e79386c71e411ff608f82fb226e1bbc166851104064abc1de87fd169d16167b2819d1c91134608f8d5b133636342688199032e36642ac915726e60bec89b942304921bbc2888649039e545412c897b00de05e422f84dd284e161436085d89b33047cae2932e89a3047c05280a109a215649b982fb226e0924377845780de115c28844d1823e4cbc28986ef09a253e417c4a158e3228526cbc4c926a936563d883072c6936467f68ff51fce3b747f98f551bca010411880e72d3d363608f82f505f61bbc16685110bfa149a6adc11f226e0bec3778d5a9aef0e64b11863f07c5355e041818e8017345c00547cd8f9a1302106c20d22f2193257dcef51da2068c71e47fd80be3092005d1370592002c4e98d772506508c6ab855902721c6c08f82fb0492455c15482dd09c20e446b58d6f008a19242fe85110b56062c0bf93311b221b3457d8d8d1aaa3c4471e829b0ff9364615480530afa363e6aa80c09b1b43c4709827316a51ff679d8dcd04e61ff25a9cf2f1c263a7c5a98fa29b173b2477781a31c6d361e11d8d549aef002c08f82fb0492355c1549157226e0b243268d6f9ad613748114d6b8722057c6afc1cf00dd356e9e085109aaf1cb468b800b023e4d6c9e082fa98831cf435f8477188135560a591769aa738c476c81a31d7d1ff67978ee31b9a08ec03a87fc9147228c52f4d4b859e1bbc04e8b729a8f193426e806e9a870c1c67e4d41888a53e2040c6a7010134fe7328ca383463d7200ac0151946502269cc271013134d601e8e50999f09c4667412d81ce04b2698d2ed07c20e861d0851096a701cc5a94d2d8356068c7e94d2b8356068c76a4d218346378a0d4c1a303523f0268ec5eb0cd21bb47d982f68fab010c3ea4d1981c2455c89b86ef05920e24395932f262e12fc91c8382818303040638db69a2f1bbc89b463987ee24c2247c0f90271001e16e814b09c2044c3d8881b066218e4393862f0f5e20ec3d5802f091e47bc694800707660e4468382131f12140c7c2400b8d92002a247c11312621ec431c848e9a2b037426047a782921e9a005c00b1a030aa41c8453b8a7604f267fc6cd1c55002e0058213823e2ee495082fa801734041548cdf023e13845dc9137057a33fc79a90ab21f2002c8ef872b0cba57dc05c876f181e29fc9b48b1280174f143d487dd06160a6410981b1001640040be8e1904e6031c5a94cff9a020aa466f82dd09c2051468a93c519fa1ec4183881b105a42d419891df19fd345608f8bb91a023c5c18391df0e56268605c876f162519764d0865c9a03047c6808d071dad34463668f4e9a0f055c08f8bb91a07508c09a4d018552337c08f82dd09c22ee40e69423026a477c7d48fb90296044c3d8881b105a0cc467fc76f06c60ab453f4cfd82964ff40894cfb88421384a9f4cf98e7a1cfc2ea4cf38cd219e422c4cf182ae14cc94794db12cd33be17886f099cf0a14aee4ce3808200f47354cdf99b2337c11e822f2155337e66c90930466434266cc231047e08ec84f4cbb846608fc80f4cb9a05608c481e4c71a07608c48144c6f9bd608c46f74c6785c60bac83c4c0185c60d7a5fcc6830b06577a569c14f15a52fc611f962697db08dc9e54447888e4cb25f5d613066e1ec4416835e97af15ac5e24bbf9ce23f640d78f6892172324485819b0342395a464cbbf121623225dfce5b1ea606ec7ef4b9b845e08ec7bf4b53ad66024a5a1c1890ea92d061f9800295d7095c5f843b9877200aa523c2110b860f3c5234ac18e5619140374a99874a00aa54bcb17230d14260b285089527179434f86829513164cb1591b32585291e05786bd23f20a9c40786632d5128fe1418a2583b20802510c14d02a2054c77746738ce619f424b49fb8cf219c424b410f82960b9c087461783ae185c02485fd232a454c58b950a93e75024a2449ef899e105c2d0858493a74a841228c7c939f2c3c19380b89217067448548cb80da4ac245ace5d1faa068c7aa4899848a078a136c02104d922164fa812b144121460918fdd0336068c7334757a53e32e41f2473b9ffe3b941738fe48ba317445cd911c84d70b0413546e1a012402c2158de68d8b0ab40fb45b781aa01ba2bec57d1b9a031c790457d8192033c6e3452d99be2f842dc8bf489ff17f436944b19ba2385c1738dfc893b0e9c1e180012c1d11c69298a1e86530784133826d803e0b6a135c2bf15e90966024824500dd087e96f821f22ce2fac136821f04d62bac12c852d093a1d4c8b392a7185a477c1948b3d0a5213fca0082070792) (ReplayFast.packedGroup 6 0x3e5407494f6850736d46eb81af1bc909fe45a819b0b09084e0da839083fb241453f41018202354a0dac051003216842d6811f036a037c70591370dde07341c28d0712f61cb42a096930cb906d68ab8051003216ac2d0811f1c1644dca1182fb0dde4d6c614818f036a4dcc0bc8023078506d608f8051226e1bbc9ad82fb0e5a4f0400c85ab27d613842d0915717722abc37482cd1c1630a40c794232d622d3c0da8db707160d940b182bd001632541de85ff0576232c02f8c2508ee0e0c09a86a90d8607f457d8cc9114646bc41287f71a5612920dacd8905ba1e9c0da41fd8ebe0e0a0dac1fd19c6324c82c81b483fb28840a59038836b00bca53411194421e8a028c0190b560444260805f00d601446b5411180a20064005811104fe06d4703811f008a140c2d0915728460bec0fe81cd039e0a0c270811f1e420b74864814b02261ec440d8d0704263364196845684ff06d408880450032168408f915728460bec0fe81cd039e09fc141c24900dd09fe08f80190b42014408881b522ae508c0fe8d0702fe16ac2d6800b0426337c6fd8d5b0e56331c064890504fe12ac158427f80a2006400584e112623e740038f8e83fb5ac40c741b58222006428184f70b5649ac03d8045023e2abc89b82fb184a0a2c141939d0dd20114244411180a2006400581111d26047c5dc9423036a05fc6838bf11fe506d6817923303463e52088c051023e2ee400c85030b5a002c16e84e1226e0bec166965b022207340e7817f1a0e06d4124825908ea01bc4d789ad2a1a351c324871b0bda07f413f8dc71e323c747638f091e3e10ac0a28af084ff38243d7883b076e35541188fe71d0606bc7be41fd80a638743d641b58222341c00c817f001601446638e050d8e06bc7ce41118722014600c85ab27d6047c00c850309ee16b455791370dd201440228111070a1864395865d0eca1d8c33384908223035417d8aaf1c1601fc13f82bb0136063a028d157023e382c00c85030b420a1c0e681cf02fe0e144bd811100a2186412c895305764c943278649058e117c2a986c12a5614b42e8900f066e4452028c111050e341c1c2801902fe062c0e7811f1c160b7427082bb04d20abc02881fd1e8e06d471e405180a22d4c0a581130f5e1e74a5b809300e63992028c0511bde02f47578beb1d510abe6f48e21036a36ea088c287039a047c70581cf12f60e1400c85030b5616842d681110c32096415d93250c9e1924163845f0aa626b4360952b114623343b5896c82230a1c08f8e0b039e341c1c2801902fe062c8ab85030b5616b416e84e10e560aec13482af0222126c0fe94b70f3e20b4363890506c63d0a088c2dd055e1cac088865d0ec61b0c451836d1991044666181110f5e1e7431c94b70dc2026231cc6c71c490abe06480c30d8e36fa143d137059a0af437480190b4216b48ab811f05f6508c5578e0b1772140c2d5800b05ba13846c4838b1852063c9198287055e1e945dc923305f6382c5dc81790706008c00b8639250e2cc401c85fb2bbe1d7c6d347a589c20b745dc8d892466345c15746398c9e19342fd8c40855f2d3c3d28ce3055e3b0477a8eef1de63bac0a2830707e608c4a7242af9972044c3d78639055e409c7b690370462350a31ccf6b206a4094073830704624ffa157c83b0f3a0fccaa882af18dd0a1e9198163169e362417d8e0b05ba1cac65d8d1709363464143865d02c60e2c1b295f72bbe1b0c31c8afa9a33362415d8fb327d2199c30f8afb0cba0e2c1b292390c731aac6d188a3199246bc41287f72382362c31c82311681345e5a787a699772d3c3d28db71972044c3d58cba98530a1462f427f808a309406a86e9057602d4143827f091330a424483a49977414c6718c930f1532e60a5814902823d9a649ccbb197125de6498dec8ffb0fcc1d944579e42438c86c90c908ae3e523eaccaf0d8e329a31ccecf034638ea2dbc0450b6d0abe21582af2a750ede70190c707e610ac1db44d1805e0fec4988d291ef9126e6e686c71ba5115e11f863883fb3b8c3638ee6820304040ce819b1c5d040676081af1c6502868c5861c8033366408f81010faa134457281fd014207340e780190982545425f80a5081a065c68c811f22ae44dc17d81790dd2454c24089ee814307f408f81010332029405084c083fb047c08087d509a22ffc3fe81cd039e07f424d8d1708ad07f60e781cd023e1f541c281fd22ae508c0cb872b0ac2545459781790ff625da3fec101023e06640fe83908fab07e417d41fd823e0a1417d41018ffa07f4069811f020202ca3d6cdc71aaa380a196c0510192438c8648f9521321c8c183832c83fb1ff426881fd1a32047c705913705f60b346f5933083fb1ff46a58e2b1b32047c0cb81cf039a2ee426894dd03fa25ec709811f001613446ad8e1d05ba13841098e0919be1ebc6fe8de683fb1344005811f05ba138411591371bee0bec3778e1d03fa14447068e1d005a38243d7879d1bce1eb421096231c6243240a587d49c63557c25589311f31379e7498e991bce3922715c1cf023e382c15d4e1d817a03247494e1b8d8e3e72706cf211e46383471a4e19a78a044c0a68f969c27002c6fd4e0d885a1eb25f8c1af1f291eb6016803d2aba1e6c3d68e091d8e3c847938f19028a2fc2705c24705f538269e2811302963e3a6fbcdf71b8d)) (q (ReplayFast.packedGroup 6 0x191426091df0b6627ec71d808181024f4c24b4e45a3be01bc721c95d134a16544bf4e3b80a2477c39e81970a0e13ec21286f1057a381a71ac6cd1a9138ce7d88ea9035e401270dc4c9140d37ee0d78eb69b1b036c20442879b1a331c0cd828713531b3470d42879b1a0a1c36489a899ff37ec3648cfe9c631b247e6431d8b520c72715c0610ac138964828b7f09462ea270cd32d0ac1356e3b196930cea54ba688cd5b0d9234426d0cda10de138260ae855c884b1b342124e07954e2c945bf8b7116da297c57c86ff09921c645034d3f9c12381a45acd490d9a36822c2c27f1c32161445a8d3e9c131b347044e21895a1a0a4d4c9a9198d0a762f385e50c920a7270cc6cd04fd384e74986c91d7138360ac855c9c131b1c8744e07a1be1b248944c6383b609246314e0584924bda45ac19d03361b3472945858d9a369a13fc8b504fe16140d78e6c9c073e647fb81af1d2d37f606a840884f7228c332966704ae234c41287ef1152236c156827a91b7284c46d4da79eda39d40d78fda9353066c7e643158de20c5416a872b00c6117a428cda710a226a47ee4df780de5464324801b05b631ca6f9c64300dd0a76a39829d0d9235126c6d17b1b1937be01483e49bdb346427b850319e61bc26f5c5a52bbd37a620691e89b6f10b46ed4d2d9a5a36dc72c4de780fa029a011c4530046104cabb4de58af216c26ebc1730ba5374e209808c9b9b188ca8681df22f11156334867908a9372e334867908b932b665682f49b8f29944ee4d1995ca3462656ccad05f512b637686eb095937167b9906503663f82593c0f1164d12669e984989b87342417582e320d9186e14082890c351ad607486b49b7f01842ae4c4f807e313a6dbc1a71d7936ce326806d0abd369e4288f5e9b4756744b6448f82b2123a111c1d7044534d60ac8d349b371a7cad94d99849616da4fdd48113f5364620695969b17438474981bb1f29354e01082049a9b19a433d82949a970a04144868297432e842518b769a8719a433d82929a6b1cf4a934d298cda4d125f5c6672d191a665818698970718bc3168b82877b0ef45f54d19a7a2114a4f1c6a508b527764f089e913c611bc4ee46998d3200aa68bd5192a2a05e2684d06f218a0b9c78d4bf19fe62fc474941db83b6545c6394b0d84ae277a4f8cf9f21da0c2c850442393e22c34589842315f10a2e14595549a0f43547f781b71d1d337e0cb828d298a13ec08b83b699b313e424e4cc39e42434c86482e319f932ee8678fed036e3a3265cc02b16060e92637c1df0451005600a8ee91dde0b847784c31986231bc79d82e72109325664a8ef491433bb4450902c986331bc17182e11e09309e79090c905ce41ca507c6890d1a283a541ca83145930866138c311841325681b82e72039324e2d5845d08aa028c25f4ac995622b9c564846f158531be83e8f2f05d643c22ffc0210bfd2a660178033005a372a006d04f20b637cc81b8f6d001a40dc11b901c89171cf405d8b4f09165af495e448b8176003c5a786f1160e011404194d72d620b5c2458a98989f010c69a4c418a624fa48bf4beb99723b040a28eee93e3284c4f8464f8c9e460c03692a8801b0514217800c95e300bc018802d1b8925b601195e0919b0d1c37848bb83be0c5416d483b9076066c0d08fd290773d8c0d390148f4b00041468c4f1a7a353466b8d088f472c1c10946e99cf63dcc0dc904a8dc314c431141a983523ae2302c3030616429a042c0db0c72008404d92f9119602143024639abba339c99145ff804a05e22e8c1a303563f2a269cdc31ce9134626984cf2ce512b60818984895717a4b0744a59196158224dc30729c51246a309465234506d601f81b4891306ac72144579ef6068c73f420d807e0832194c3290de10ef60a48da2876f545c37840858496351a006c085076e00cc3c7879b085e544400692e2876f1e6c9fb41db83b6081c2f586f0871b0cb46aa82e320dd0cb611b82e71aa90ac611d82af85c63552109c26d02f1083602180411f0d06d6020803d1c8d0066024824300dd002e0058f7505d63e7a00ac8bb05c60b9c80d400b85c60b9c7bb4007803216b4028800b000e014408f873d036a055c5dc8015026906d61098019065a0832003c051003216b4003800b8e5a1972003c213023e0064028832d055e034c0bf818b008a06d42d585a10b5a002c39681cd270a001c6ad8f211b8e3b74b229397120a0ac42158f1c800f00640288213065a0abc27082dd001616b40da817f0e5a168470c87b1105a001c8698ff3120a0d840b28bf286c713244614007801600642d685a10b5606d408f805104260cb4157818b02fe1cb49c28363177244dc17d86ef26b64a849e0800686c703242568de5120a0ac2196c5ab01ae1302157c051003216b4396865d041b06d41c6811f00a21cb410980190b42002c16e84e106fa52fc6d9818f010605e416784d3041a366a003c1b519be014400582dd09c238643d5800707f2053449884d11f39001e0da80510032002c865800721c90a1e8178ff303363e52109c2131a0e006410985ab2662084c08f8019177205fc0da80510b5a002c270872d120a0a1c71a8e951d26392472e80e907f255ec9214287807a002c0da80190426062c0bf84e1023e014439682831c3a2ee489b82fb0dde4a849ad8d91278206bc6ad8cdf1f2e) (q (ReplayFast.packedGroup 6 0x591412282490eae15f44108c311b1e1e52410c0c9019e030c6da4757848a08ac312875704d61e567ca909921920c1c66147578492091411587570d9a129e20f8a9d094e2814b428a448eaf1b3424e46b5868e16160288212893b3c6c8628d091f2242548378237111e052c6ca43938ab21cac1c984dd0c86357a237c46f0ba50e4e040873d065205fc572875f28a20e4c2e9944508df25b4aef83e513310e4e39e8ae5160e15642c088d50a220d1c1bf8051039e0b6c24e801b15810ca61c5872b0ab25a4c040873d0b0253f418a85cd2416375c02881cf0712092c6fb4315a4160e4c48a429d86e6291a143c28920a9077659e8b37168a11bc59641059b661934124955a818322843668c9481031cf4082855b196a457c04084bf2a7a1b0c060839115d20aec14093e2818304142ae815d2a7a063a040c10522be32d40ee8081014a0aeca5f828701821612143ccb51b7e551213fc41126710776082915f196a02040ee85d32d26103413f838505761a940c78c6d08b109fe040810503ba174c36196b5196a03048af873d04fe0a742c28287091a02cc043802128ba463a13fc1052a7907762d281dc81d703ac0e541dda2aa114cb1e84db263d0416040873d2266174c361840d0b560144082809d014a028c18a93ef270a5ad499d832913ce4c5c620848308962b94341969304ce28fc1b282bb03ba452c311827f0d0b1b241354329862a020489985d30b5637a432796b526764fbc08280a3014a0aec98b8286862b020408280a3014a01442d591330ba61034361873d0ab25a4c9c296b5297e4cec18a84970d0a064c35a84fb06524f8a342d479270a0d9405180a5013a16ac350873d030e0e14572872b27c6189412c824d04ce188c00d81d9177a09ac701841d0e9a107c56f8a9b1492277c573441f9b863c641708efc84d7208413589e5055a291218ac97b26161d5a082c0810b5604144f38196820b014404085ab2266174c20686c30d4216cc39e85470ab25a4c1b28795020a141c27d81172b46114c22e8d911b961bc423d84830cde1a1434e82bd074a374c18a938505b622ec00d862300ce1cac312841e904322141568a7914ae29144108a76883f2cfc20f9289124a27dc5008ac3153629244f68ae69403109c1ab8a83083927de5a28a5b15ee2cec4f6c12b1021249651689f713da28045148a230e06365a20fc885083e2b3454a8acf158a2afc2ee86fb0e2e249220fc35d083e10741568a76910b22144fa89d1102228ba3cac5ab032d1ad65798c0c895b1a944f1850308b10a0e352829284db199caac40859a620f8427b84aa810302042ad821f01021cf46df8cb522be09b414182bb018215741c5815d0ebe021222fcda708be0674651445f9cca066c72944259ca63a7c1838e8a863b08c485a4085831e0a040424283872209b6040953c83b70dfc48a40c1a9d24cec01280fb06fe0c72042c193031e16c404d82890aee3882040c73d0a8e477c02880810a0a140c2d080c127d24fbc7159385167e174cb5a86c32676076c0c7839107160aa415d83650502026c1448085095a1a0c3278b8907fe02840fe890513421ac45a5928904ae1e548a0886f17ca289c5fd41dba62e030604085a10a0613dc28280510e7a1564060818f27ce4e14a5f85d32d6a1b0c4fd86f104da0e4406d80191b1a18e439580630096117a060c5590e3602042d0850309ee141402891df09c21cf40c59331270a073cb5a952b272a1d7c1c2872b04b21aac115864504920a343538003010e03046b98ccb1a5e33946ac8ca70d6a3512060c00f00021b341f98a05192d000e0018bf1084a30c45328d5501822d4a001c6cd0506076c70e83f30006281478c81451d8d28161c689311f1d1aae6b78df6884b38f476881af1dc510767478fef035e3e420edce911fe206bc7c9408183b6064c0ae80810ac1076e98b808180a215646ad808123f6235420e81950326045c9c2837f03b51076212808123f6235415e8d352a5e462c20e85cd0972133c6ad875f06ca156402891df0e7a0e1469f938506fe073c9c992e51bee19141248cd927a6029c2118cbe884b02048fd8d3511aa17346ad855900a210940ca8193273a045c9c2837f05b6006c6c684b90b09109604091fb11aa0af469a952f231610742e684b9099e356c3af83650ab201448ef873d070a4e141bf81cf27261cac9728df70c8a092466c93d3014e108c5f88e3314ca1d3451a442397121aac25c86651146599c2128ba104ae109c2118a051412291c50640818ab2014439e85d3010206540c98d1509f6045c9c296b5297e27ec37881db85b6006c6c68390810302046ad80510e7a0e149c296b519e2073c26081db297e02cc0cb826d09f61bc471a8da083b7076c65fd00d1bf63f220edc6cd1c0502062e9855900a21cf404081950326345427d95a3022e4e14b5a94bf0b0a27ec06d86f1197e1022040d1df0ba6356c3af80510e7a0e149c296b519e2073c2608e07010252fc059819704da13ec3788d451ae61d340ed408189821cac8ef89fb1c662fc43a681db1c8635ac321864504921d5c04041db832e337c27d811703b6299451a4e079ab615641c281cf09821cacb5a938523be01442d9873d1c8a191466c8e3b297e1094553826b1c0d38ee39e8d5b0ebe174c2ac8385270a5ad4028872b039e391432187570492) (ReplayFast.packedGroup 6 0x30c46e3879481031994b3382c10845000e028818f032e00343b086711a6a19d427b858d0a06454425c855909c219dc33393050eca1c6c39e93932d6a0df40e783850e5637dc1498c630456000a006c081010a0604042815d0aba1cf40408085001a060c28384fb1b9609b43788763068e022c2e696b505b5022e00680850a0e02040c1845302f651a41c8400d810a279c0408085030202147048081010a03cc39e84fb001a1ed4378808b0d8617343b183472d61022e04092cd001b021427d873d01020b4c045872b058e00343af86a702ea173405387bf098227ea0bac08b0e7a020404282d3001a1a9c163875f09f6060c2e9827b0b06179c26e917908ee1a0c0ba821485a7060c3aa427b810a141c04082c70ba6160c27d83e7074a1cac006864900c61d7c04581830e7a1a9c4c58c1919521bc20bac17511990036042811f0e560214283808b0e7a13ec63982910bf619b404082c7068e0af40c192e1141e1794322863f0ebe0d9431284e101e653f40b1817b062a4fac15d846f0916017c2e6817107ce32e4169827b001a0ca41c9888504ee115a13dc6652cce228c8d788251152236c1ab904304f610b426843939d52068c7d8400da09a003218ac085010205ec1c842c78e56022c04284fb0a0e1cf490587630cce19c43788291247e0e22148c6450c0e0bc497b40a78de20d1caef408b810a0574040872b01161d7c05382c70cd219ec3df8ae916be267414842c781020214395808b014e13ec0ae873d0de20a1c146923f09ba2cc2143c2f1035309249e140a78102021427d850701e61cf4639932526460d1c1bf951681171cac27d94fd0e7a482c18a87630cce19dc33886c30de2022c163923f2915022e28380f3264a4c8c6eb9516810b06a4a5f808103520614042808b0ab5028620f8d088117021405081a915ca022c0528051020a1afc39e93ef0c9e09fc34e914b144a1a0a045cae50102021405081a900fa1cf405395dd22da0a04974920b0d7e2a4c2c1808b0c720d1c9e840a7810a02040d4807d050e4fa40534287810a028404081a900fa2b9439e8e2b0c9e1a7c58392d30d31028604081a9030a0282135c6cd18610286050808527de4fa40d48081014a05f4ae040a1810a156c57293e9010206a46f3817d04d61d7c050858302da0e4403e8281050d02860d48081010a4fa40be8de70e7a0e4c050861d2bee186c1c843938ba602040d4808527d2156c8ef873d00fa38ac6f3826b07262e243af8e1902c62414944837d06fe2cfc4b68b4b03fa26841f288b904ae1ac492f849687272b94583839284d706a4135808087274fe40fa8698835302140d48393088f16ac2ad43299bbe068c6dd41e19c623e520d4c0850ab6477c04293e90ab60ca470c80810e7a06a41bf92d703c217344fd82db27da0e4e1c9819883c30e4c04085d30af206620d4c1a90b9a5a4a0d4c393010a482c9f893e91c320204a7e92bd120a078471281a9017218b46074393810a4c5a194c085262e316a0f0c6e90d8e2642060ca231472286454f8a28810b020404280c127ca173436187631a2a112ca3c84490e7a0ca4395860703c2179c5728cb50c910ca69f286c30ec6345439e872b014a07842f585e50a4d078668a844b27c60d24aef40858102030439e808522be157425f86c30b9a0e4ca2281e106510e8e027832f03460c1c7434329810a0ca21c9d46b0e55078622395de810b0304040873d0e560e4c3af837d06fe01440f085810b9a15e428884b927b2021457283bf0de24b9432441e18102030439583930ebe0df4028837f06ca07849d784e129fa1cf42e982db08f60e8c5728b0702f20084a2e8bd509be1b4c324822b0e361a1424e841f0f5a15f413b8efd071a41b22beca2d13b2275c4e58b0d13d1137e00b86451ad5134652f8b2516f21b1457c44ad94fe29d42ca8a5e874713dc2d5905f0de10e4e90596930ec617342bc84b9097e09b41df87bc83c30304040873d0e5607849f59469151e1a9436185cd288a577a0f0c5590e7a0e243af837d06fe01441468d430722092407081e10b021aaa0f0cb072bbe05e4028869f1aa503061c98cb522be54f4ae0872b01021cf41c9855d28d654f4060838b0ebe07841c885831a9507863af873d160e01f42e98179068e0784a5f86f1253e0e8c24b4393810203042ac817d0e561cf4135818506fa0dfc1c880db0496363402884d109ba37da135c17d0715030639580810e7a0304a9e855d28d62c1c10f838b0ebe0df41bf826b0de20e4c2bc85b10afa577c10983910d4a00e21c9c0c1065354f40cc426b8b0256c20f0c73d160e0d1c1c086f12b02137a060c72b0c4a1c6c04094fd0e7a1384194875f07260df41bf81e1084209fc6f684ad05b617342bc8d31259a47a49728649247e08ac1248051169e0d942c28afb01821e9c1358c26818340bc0608d87206d16165788b4f077a1b344bb858503961f143e487a1113a3c7a2c2c0c1205a355477642db81fe16120f0c32906fe0df41c9875f0e56020439e80510eae16042bc8ae50a222c1c3788cd905b617e40f08bf88eaf15f40cc84f7072248fc57487a31fd515f62f2863f160e5ac4237445b96ee32c4592439386521d7c1b284e10e561c6c04094fd0e7a087c1c2817f15ca2c1c1c9827f1a32116c8f484ad068e0dfca2886b50b9a34c4972918f0456)))) (q (q (ReplayFast.packedGroup 6 0x6c0528267087125de3448be292df06740cd8e4c92db34ac720495d85c6441a499cdf51a4236f2495ceb11f7e068c82445498a922fd2492ccc92cce0d64b3649158eaa2322485c0b90d9e1db45eb48db9416284c518444388865ae2464c72d0ca122ee1bc837114ad12962528bee91472b5456b876b15a1228645188a106ba4902451cad515420d6c4f248a1946a0d5c5a54603817215ac301488586de46ba1dcc6a51a52478c22e826104ba0ee241dc9ff06ba2a8a410c6fd0df61bfc55b47b98f4648d23dac7391255148e1e585228d670b24359476984ba00aa2c3c4cf05b6161a369c7690da630721c7c37f241624541c783228f5b0b9c13889da8f4f0004217842918b91e8e00083a7014a372a3d0c8f3100a23d492581eb22865a6c17747959fa2589480947579eae397c0d18fd68c07180c5e546e980020fdc1f58d9c8da750dc58946c58ad62f2235ac97313120eb44ae41f783ee2632355c16315111a9e37f8ab48d47452463544278d26109a34fc21f183919f65d5876b175119ae335867d08b11a6e05c82b316cd1a661ca83eb07a91a3642083d4891314244648cb7034e1222342c7c9248907864d481e08d030ab450146658a625432327c82f017118e626a91548c5703245a0440587da101230dc3670d4517e62d58c46852f0a5c87e4013802651022fac0c9211d04460a481108b0b031c69c450982c6242a1b5c36b0a11160639b963a8afb052c5f6453986d2336a195c237065508b611693a889ef16f43dc4415920a4d7a096c14102590906207968a81ef11ac07b42238482088a1ecc41507b1137e0128538854f0dcc15344d18dde2dca202c0c9080912a63408c32894f09c48d544a597ea1dac5f9449d8f8e2aca24bc76b1791122e3158b14858f0b1c73b81a703563952242c5d72bda36b210dc21b064111de53f876b150111be40b832e88af19ac33e845c8897191439544498492078a211c72b0c8a0e74211444792e626942c9897e8847518c2a2441f96fe1dac5c044098c8a0f221f3c3b714d10f0618183011f150ede53a859314fd0e3612c872a865326bc4d64315a1d6312c89542db8baa176420b952e85ab3744aae8e4085a7012c0158b0307321442040cb8301010b1e75d906303463f4205fc0bf018a36e214ac35d06ae2ca2006c24700190a4679f8f3305c23c1a143c1fb27f10826017927083bb1a1c3468a2c801b32b41044003801a454400140c181ae4b5a040cadd170d000e00189e7001a000c06081dd260a1d843338e090a0e020439541dd800607742828e0883bb030400687610ce219d43b280030e7a0c541bf837d1c1213ec95c86f105b60652060c0030182061c1c840c180060304082c189072103061c8800302f654f400687610cea1d949c98677011a1624333873d000619c414987512b460d9498283e70a8e141c27d826d0de20e9425c82bd0e5618941488649050e018c16a8c2506fa108c6c58e3314ca07744ee8359018101460228dfc8007000c0ac800d0e7a1d8409b86712811000e08280510006111a040c0db049648fc15d82850c0d000e00180510652036c05282bb00c632d42ac840880a300348a88003020a0b4c0068329228a036c0c28051260a1cf43b287610cce0204125923f05760a14542837f05f6181c28182c6820b00348a88051071a003498283b7020a0ca48a282950ab50ede1c6800306520144006915101b6003498291452b26156c9f8808100fa379c67391df27f20eda1c6c329001a4544a34800d0ec20e3433a930500060ca406d83c1196a029415d43c1a3d21a6a1c6c00d0ec2199c3a886710cea4c148a88003273a1d9419480510e7a0e3403e837d1b461cac91f8b070c7259cc95c83c0871b21442c492350ab2390c6c6432980a20e42169c449097101460068315262e000c00694bf260a151c38d876522a21d8410f837d27ca19d4169817d031602949dc953d09c201448f4872b0c921b4c115841f0d9a367c1c68cba85a700343b08675000645449f2876506fe0df410f871b297e057c982854702fa062c2c4953d09c20144395862505a612141158249037a0ca420fcc3103ba38cc564835b13b90ca625486cd094e341a169c95312de1a247218933128a323448b4295a55e1a841db4003801a000cb71933a800700348a8800305a60a54194800d228a4c142ad93f1094a140c6169465076f2414610821486530a540cc4315870a1d92169c391052b000c98b42159a5a57ba0bac83b1b89022e33b8760810b031c70e4003801a022c001930505f61cac124864903fe02141c888cb0ab9022e001800d0ec219dc8a88765011654f40ba821506fa063c0cc85a5196a457c4b682bb28ae4f3439541758cea199c22c915f097d022e00687650ec2199c33b808b042a05d4001821f06fa0dfc39e8671196a457c2d882bb02da15ec1db8294858f4c1c25583c084f70e140cc4215810a0e420bac0850331029e2fa832e8117063c042c0032a790206464845f0d8e20ea001c00d260a45443b080030cea199c2d58c931e5a0efc3de872a80070144006876500061d84338873d01020df41bf819909ee168416d86f0810300343b0866700061d94a7992090ce21cf458391510972156427086750cee0d94982854702fe4ae4b5a837d039e0e1435a872b02f2545412c829327a208ac32282490102) (ReplayFast.packedGroup 6 0x34146d5800507ea139c0a88bc112e2262c5dd89bd179248d43dc8595282602c43c889b90b7214546ce83e91b6102c62f285eb0456079c1018d1e801f02c403081d3001e03ac2d68562801f02c40e9806101d652cc2b085630b56074c02f800f097648e4507400f89c2074c541804b0dd2011c00780490bca26543ea800724ee494449888c681d702c40e98a830096011c2f285e7131e25e44c486da816302c4334875303a619c43b086508163041405886690ea613d430640b1820a074c05894b30acd02c60828e7301d62a3c08a86e9111a179c2f5946f046602c454a8149051d02c65478e731a162abc08a86e9111a074c0c280b1052503ae08281d30dda19a40758189031639cc17a8d0b09ea1d4c4628a8f0162129a075c6690ea6041407585db296a22ac08d8b308bb704145e380eb031a116c37682f31a9a228404040eb88b639cc5578d0b01d50be600f95dc8527360c6828d611a3e32bc6758005029208dc4d740eb83a6176c0588c3f1a0a358468f8caf000a05240754105820a26f41c88bc70cf619a40c5829303a61bb42f285e70c8e1ad417c87a511422aca35ac6ed0bca17ac17a82068c1b074c32844a79352074c0008da518ca10ac952876c88b7074c731428f800200cc002923c810326a40e98001074e17942f38c1b159a360c0408b8483a70a3c0e9885900020e9c33c86690ea2116c22e84a702f647ec721845b094e183408f94c50bca074c93b867b0dda21640bd835312a60a3c33487511afa318468d895504ee2422306c28f0cf2074c00083a708b619a422e8ac4894f19e40e98001074e19a4147845b08ba179457286b488b7216414786690ea2074c0228047030e05f457291fb088e33a466881af190d0a3e42c81d30312163c33d86ed0bca19a43a9817f03160d4c4a994c905ea49dca628d0b126e249c49f8903121e0b0c1b386fb04df0d6c30641d3894e2f1c42c872d02be116c070806f0cd21d4433d86ed00ce1cac12482f3051e228425388590e5a057c22d806701c201bc3958245049200041d386690f9a061c0be81d31a1608ac38d8d51159232720e9cd7d1a9235746998d1b195633a413781d2894f216422d872d02be019c42c81890bd61bb417a85e5031653141038d0b178e1cb422d80e10cd21d4c39584bf0f7e48e445086690ea617ac2f294c5040e34f468784a718a9116e42c872d15ba1eb44c58bc700020e9c22a86690ea2216433d86ed0bca1cac55f862505e60a3c1c4836515be061c45a87a7154e116c50548b58cf619a414786ed05e635f46ae88b51a362b2c17089ea95bf19ec334828f0dda0bcc00083a708aa2b9468592351afa352445a8d1b04de27aa3d6cbc710b21cb43d68add8c321caa3d6c8590312062c2f5867b0cd20a4c2f286ed05ea081c3d6875311411eb637682f5298a26a400083a71a7a32746878c5518361eb46a84acd8002343c2f88d8284672b3411f82331a452b366b082311a6d2b262778d54958b00042f286b4957f17942f38ab9953e1caa3dfc5e50bce19243df84c10b5632d20a4c149029e3262446cbdd11192a566a680010bca2a52559c0010bca31546878ccf1b052a8e4809234953f09243244a9b84920bca54acced19ee312466b8d049513017c26046f781720acc37b498981722624314898c9507018c3254a79a85614dc8cd4a7793422c3a537cb030a19299606f82ba8c272fac1468d290c2608123abc75714ca39bc0d78f6694cb06740cd8e4a94c71c8439290f88e431c8c39090f294bb388c8194a479eb2068c7304a1982ae286225ec0b9056612f41b68b32947f12042264a39870630141904235847608d483b4a2f8bce1cfc20b938c94530ad455c4a21851a56ec1494a19826e04ec01280fb287524bea6a8d77125d218e4318c748e131c343844a138e4a153a4f8c4452a7d181630289f11f560c1c8564329865226522a1c97b0a851a063408a5c941f590405c431d847e0c72302c9f106060c047c04511899a14421e0c60507823e922ddca6314ea16ec540430b9d923c2c1858f2a8e131c2458e4a0d82960514765410389b20b640814a0985662f12365c6cb096904460888a21141112660de8498941340e40a5814f1ded28166f9861e8267179c0994a038aae01ba31fc63f0c01280601f803d1c991c5605c8ad7286e2a5229ecc671e020b84795431f863e43ca261c249040112f605c82b314d10c8e266937d0a790c7e79e82e7210d077e191831f03be16a21e7c6a5097905de37784c3079e1c5443788a702ed1e8638187a093ff1c644a6476d971a1db45c8421d8c8608724fdcb3107210c9643c854e813f1a9404f4177864a05da17bc22305ed27de4828b4685171a9414584588f9f23cc4788a6f0f9d27a6317913a9217087c48541c185820702353c6fd0d4d279637f86fb1599277e950862291a71c64161922e8d470dbc35188d293bb1dac5a349db877e2ef2442cc6b229222122dac5b51749276664490f687cb25dc01b421d843a54021d0c3e5227a0e824ebcfd903663da2234c07308d126be0179327142d26a600083a719e50996132808c9333350c677828c8dd700bc0168dc88a171bb4375850a93230e64a7c4287ac460a1c4bd495ba1c2403c88a8e291e9a2644881427384e61e644ad4991942e2da44ad421b8dde086a00dd0d51d5a0a6c8594017802e)) (q (ReplayFast.packedGroup 6 0x2f2a17bcbc9071e0bdc55a438f81fe2ccc0e1894f17950bde07f8b3303862f2c1be826314d20d749058959178608a45338b0083871d6c17b40ff978a070c53484bd071e2c041b482c3178a16045da80ff247246bc2388b968b030a8c05c838f16022f141b484bd0f4a2f0c98285b30d7e1ac412982c30a2a16045dd9657172e02bc50f82a1054e1fcc0b1820b228e188c1cf934b242a162c2d38bc88b034c142d984bd04a60a8c1c78b01178a132447789050b1e1d545e444bd854602e450e8c2d105d03fe07f8ab502c6059407b8bba85470e3c580836905862f1407f8ab50e5a000c91c8a690e56155c5cb82570d6218944e980af097a0cec41287f711520a8c9398a1d178655ac3329304897b087c5e480ff156a25cc1ad8a1d13f62cc46b596450492061c146449780061cb21c7c2f72dc603fc55a873d06fe5b54000830fab462ee207fc0ff05ef070c5e240ff81fe2f120bbc6e5017103fe16e82f7043e2f2453486a706b2095c1879349104a05dc5e186bf260a132c2d98b0108662f0497785dd172e48e4b2b8bb501fe2eea0bbc2f7043e2f24534830f269220949e780370b1e095c30d8b0109965b8c1bf86c30b662e5c2c08bbb0ff605da187c36d14d10bde19984bd279e29a417b8b0109965b8c1bf86c30d7e16cc5cb8bc302ee177cb2c863517750bde05c8a6905820c9c17b8bc30c5a4da217bc0b914d2095c16093050b660bdc9a4942911ae2f2450e966b17750bde35f83270e1a2094411880d0dca0c3c977812b04162e5c8eb8bb483872f2c485849682ef2f141bf8bb52d6a132c17b920b2cae19dc5348ab517862e5c0e1816306aa2ccc39c825706da214c96f8b6717924c4c9a481771045070e5cb8a69015e2ad40e189591666095c1b682c111fa048c1c741c3972e29a426586770392070c5358b328387095c1b681c322d64ada3e7c0b9137e20ba1d7cb330b262cf2082c105075d1efe05c8c7f0e591ee639c967a85ef5b541bf84cb27aa0b24ad182f68f5b0ddc8d893748def04f407d86f68f4f06540c994bf068621423d2c2112c2a470cb0c47a3859a58323c8d2a118f91da6899816d2d7609843b4476d80d64b5a390c07f07211c261f08622822b3ab470f9115222201cc08a46f786860bd2378c64112f51bb60b2836d2bf11ba605787f710ae4d0436695848dcb1c3441946db82ca1bf416083590e9e019446f86632ce91b2e15f936c8d6b4afc8fb469b81ae4af2000c00114f11a3600096428517000414540178002005a341c001282d19ee0008cee8887000422146798002352a338c001285519a60008dea8cb70004a05465980022a5a325c00113e5185e00086168c1b000462c45eb8002454a0c8c001032117a600095f4866b000419a45e78002582a2f2c0012c7d176e00091d489bf000426f45ad800256222b3c001278d1536000951a88f3000423c45418002543a28fc001160d142e000944a89eb00049f144d18002502225ac001283110fe000843e8873000421c40878002021a253c00111a903d600080f488bf00048cb445b8002415222ac0010d05108e00086f087d302bc12b82a085470ab415143af8f9e45921cac8952ad10b7e6bb8540859f0004a9342959d3a3a241838e4e8527000439e88cc851f1c84531911684e737547b6842b1ed508ce4b695d28427451422f420393ae06840d38f58822b0fcc08a41e787f61b2a0e9d287071903ae2d580ea82a31c1c38441498e060b7a087c53f0845041632c865a81ff0da450a40eb859e1342040c0ff0425003e11b810e800b1afc56740018cd219e400083a703a6003c002808100c215342b18ae5020a05ec0c3875123f611747214081801e03ac480808081d700142a6815f001e074c00083a70cd203843e68563030e2b92040c00f131603ac082800500020e9c2f285eb08aa48d4572811f030e53145e387a71416081c5538295010103ae002854d02be041400781d3000219a42b18ae5023e061ca628751178e03ac21788a118a903ae0078001074e19e433481d30a9a00140af856315ca061c22e8bc70ea2047ca6280eb049232145538a0b052a2d2208dc0c704e5045621580c92a7648ac25a400583a6179c002804900962a0c08a89bb1319045600281d30bca179c4c4800503a62a0c0238cd5008a068c64540b18d1a1df2002c00f03a600041d385e50cd217ac0588105000a1e8c28f898502362b9408a8783192203ac7d984ef1a0a34744a09471156d046e0ae9556822b003c00280b1084204140e985e50bce2b9437b800f03a6000457287830ac603ac0ac8caf19aa069c4c38db129023672002c149020a001408a800f15ca047c4c58625178e531408d41498bd617a40078105000a045457281170056047c4c5862501362f1c08dc5eb0bca081c00786690ea222845669502822b074c2f285e70ded001608280b1001e00042f585e902361384572845b1a0a001408b811f005601c408a8c65085e02543cd922910621f140a4800503950526000805902860ebc66a83951466367208ac5eb0bd200ac007866901361d4408a8d8282370414058800f03a6156c990878301d6046c6d284bb229e2a8a08dc1d3000210a434d4115978e2282082c45b001e36bc0e98d1281d7074c32540b1801e074c2f386e50a16179437b845b0dca003c28580010066179433485e71b5e) (q (ReplayFast.packedGroup 6 0x4ddc4128823104e1fdc3c293470a1e0594151849f2c561c5c2d9930522a22e8a287c2a3175248e48a88bdf0b66200225ac0f7043e29fc011821506ca007401c80f7043e0b0c15183e70dfa496c1378a6d13a20ae415b8a030e59085653a80f7043e2fcc1b2801d004600e407b8215086a000c5f7443f86b6594a21ac72d01ed085691c82150e590f2e1ac9652842b0aa42ab8b9f166259dcb2940f7815203dc1b28023007208541e58a7f055248e45f9825705864ddc41287f7268e2ea21e5c21501ee02a45f980a901ee008c01c836517be05941618719025616e42648b6f101621b41888a27017213242dc871f140e29fa10ac0f70072008c10a85b30b96173416181f70b3e29fc5d48bdf04ae1af405782a7053a0a841058c0f075f058c1cf953086474ceca6e8808842b05dc1bf80f7070a085217cc0af0849085698280b9042a0be42d385a10d8905deb2b914481ef241407b837f070a0ebc17c838506fe008c01c80f706460ebc21a83650b1e048c16185a111c21e044058177079510d61ac82f90b420f2e51480b885f30d0cb3082f8875f03dc1c283cb075e07140fb43afa28a0a5c3a683af058d0f2e19180f70072008c1bf838505520d942e69145173229744e78aad2ca6291217bc74306b20d6c17b8a9d07d227821b1c4351eb10c8e1c280f72cae45141bf873d06c61d7c35f80b9042a0d0c37b82f5064607da10ad4eb0e4645b410a4363803a03dc1bf8362875f16840fb4363aca20d8c4658561283a2f5a1b1d4230b461cf4ab589c50bd60bec08f81f681ef03dc4828bee81ef008c01c8363075e0b0c05c89050e1a1bcc5ed80f714f50ebe1549239120a2e942ba8a7a86c700e4011874d0e8e1d2c1b19239017224145d2870d14f618d436e88c286c7008c01c874d0e8e0c4c4828bda86271c641b142f786b20d6c4e540f78b72386a01cc0f700710bd6268923281ef0bd407b8023003a0dfc58782a91612292c17b835b13ea1cb415c82b71406000a17bc57515fa48e424b42f581ee008c00e837f06ca0bd498280390ec24544587872d0006155c94196611012135435a8b3128d2058c2a28185234e500c3a182f713ea143c57c403981ee1d0c01c42f581ee1d0c1bf85cb161e000c3968a7681ef0dfc07b821f162505e60b285bd080e586a07bc37f162602a68ef81f680730dfc53b402386fe0df457a837f06fa0e141b280a9043e008c07b8179055200e48a28b47092e4a0c4fe8a57114203fc596824f274a2cf42e588090d6a0a5a01cd239007105e6054821f062503de054801d06fe0df41b282b70572087c01c8a0325061cc45a3862524720aa417b8b4b14ae2cb405788dd168a4c1435f85cb075e2cf455d93a525b22c9412683cb13be230201cc497168d008e054801d06fa1cb4395824b00460ae45018003168d008e054872b0e5a232c6cc824b18be0aec9d786250e7a12d41bf85a306fa0e14154836500460bd401c82bd25e22d1407b800314b227b459c40f7a47203dc9398a5681ef22b43c38a57042218a2011c72b0c4a1cb410f873d01ea10fc94192390046060c07b8611168a05e4244845f057a204452b4611a60a1afc370417982f2184445288ad239e1e1c3148a5b14a22954b0e8a528c531adc46e862d049e02bc4fc46118e2e49cc3088a590d5e29420bcc3070ead008e91c81952cc205e40118cc9246a440486083071f9110fe08f915e84cf477409e818f0326009400f95dd04ce10fa304c2c70e9a0a5a054c0a906fa27da2d1c2430f2105d60ba8721042907de24680b881530e141bf80a906264a9c6168343119647dc0fb813485f347740c941f785f2063a054c0b9070a0df40548b4506fe2d2c98281f70b46595c66484b9042615e43aa448d856603fa0fbd3050d7e07dc8b392e92bee090c6c492a10bfe31f43ab832715410c4e1be8b4a83ef451406a80b3091a0084a2e40a986fa295c1bf860922de0df41c282a906ca02a45ae916716a218243238b0503ed02a6108837f0c1245bc1c282a906ca0c4c054807f11ba18a43918f7f03363fa2314c723203d0c4e108860905520c4c391916d03ed0c4e80f8e8503463dfa0fbc21103ed00761be801d12a507de46e902b03463e3200ec37f06fa0e141b281f7128a1374154801d06260d6435380b90626017c03182bb22da18a43b7893c8c53095c0248bff0ede26d44d882110c5224e4815819d10e11a9e48e890f056a2444003891a8627017c03186a706261fc448f46a780be018c3f889b68627095c161871704221adc31687f50fe620348a38313235e012402286a6803b0b0c26e8049008a087c00e89b7123e1c5c10886b704ae18b43fa87f3101a451c18991af0d4f2b1c0d78e6a803b13741ac801d1232243c38b872d1236001c001891108d6127c489401d86b60d6412b801d0e2e084435b862d0fea229c9348610803b137400e80631276241c396872b136a192400380030bda578c4ba923908d626049d2896a83ef137415486a703ee245a353c37f1289199693e82ce8c5b0e2c1c8836524c1186e497872e8b031cac54f9352897b134409e447181fe0acc1c7c21f017103fe0e18bcb01fe2ccc4df82f785ee287407f8b33071e55e4580826322b2070c5e58a6906e611c4a22920b17aa1b0c5e18b97259a2f62238c0ff1666070c3e78bca871f03fc59981c306fa) (ReplayFast.packedGroup 6 0xc8e05285ab077e3642189d31d014a4f64a348983079d0bde0b284c905860da4189874706790bc60658ca485ab3ff47d081af1d39041638284c70e260afc08242cd9f6e066c82242a389a24ca2149c553000509fe2e5800284f70b2c1794277a3be11c2139c0f92651096e2fe82f10cf6159c1ce424184ee1f5a10ac3f902a61e32106c2e327f631ea0e8d5a3068646b42978670836b13ec2114175885a12bc42f810c82c34edcaaf413f88f64bb2056c12b0229026612f80a523ca2304123820d04c602642d582b9070a066408e806e81330834010825f2802099c352813f08b6176c1318c1f013202b42eb827f0a6e0a4a08ac2bf102102b6106802104be500413386a5027e116c0528c1f0bb6058413191e501320e140cc843b086e0ffc03f88c103ae07440ba876123ca0e140528b4f033216bc2c7812306ca058c21095ed01fe129426387c1015a2ea45d5876b174902b605680af150215c43c288f704be09a419992c90d72459436b811514d62c4a08ac4c7022a1d2c4d3825b0f261f24415879f03960d7c08482d4822b1dac08a4175a3ca0e140528b4f0bb6307c210826919c605d43b095ec82eb41748288c7120763be46fa83f30296418204cc20d027e176c010825f2802099c352845b02c2098c8f280a5013210dc13d4099841a04fc2ed816104c64794052827b01321a9410694010042479403f825f1182075c0da8c1f027e176c133845b02c2098c052842104d205fc21d8b4f077a0df42eb95ed20ba37d48288c7107e6418204ccc1f041a04fc2ed802104be500413386a508b605840e480a50332479403f843704c61084134809906fa175a04cc1c9169e1d840e483bd2bda072c3e292290f56026416a8de31c2e31ec70f4161a802479412f88c103ea02940c194e128d2114a09fc675041a50048f2807f04c6097c46081d703ea074401480a5027e4c0ca0185ab078904fe8f280e306fa0e1425f91e501c6097c4608247014a1a943a09185090211f4324806f027e36440cc811d078904fe12f88c123ca091c9538a6b183e029421082690306110409f91dd0d6a194209fca9901c601bc09f833302c253ac14b81750ca2280c2968933054639e48148f7120ae02f424d420da3ca307c05286a504ce097c9cc84a90cb208541398a6b02de01fc8d0802b0776116422e8241030605fc98a837d07762a6435284590842097c134874106661804a348501230a0f64240847d027e366c29691dd041a1c6ca75829712660a8c6388e792052415c82880bd07d646a41838f70854703144b6809917163002120c6ef28d211f41204273a3ca099c052825f27323eb48ac837d070a063cade88c884cf0b640b592d4842b097c05285f92731084e36091d708aa474cb5541ff8b42308a0bbc5ab16620ee2094c69510421d3a093c717004503deb22806e80733ec46db8fb480471adc10895fc803b00e4011801d06ca03dc10f812725064a1c3968b310a8e000c09491512cae16cc0bb8a3117b64d2c411886f144e2fba0bbc2c314762f9c5458bfd0a721c6409584c9094104a610f82a9182a29ec5d2843f1461049e09480f7042a595c0bb821f0072008c00e837f070a0aa41b2812703fe4c143b086a90e5a0c8c2848297042629245458357000627542ab8b308427084c45c8baf104a0844b6e41ff81ee085439e85cb0cca03dc3968215025203dcb2b821f0072008c154836503fe058c53f8ba90427095caf888b883ff08542e580030b66049c09480f72cae05dc10f871b0072008c1c2873d0eb60aa41b287570ee223ec3d5860d020207fc1718a17156229241f48ac283ff0d8c0958a712ca62e72093c21502ee03dc00e837f070a1cf439682f503fe2024244875f0a1e15fc09341ff8e7a0dfc07b872d05ea168c094821502ee00e41c281ff0ebe172c2c1850e83ff595c39594690496087c3b081ff0426029462f42138b4a4f7a0ffc21303fe099cb3684d284cf06acb368fca842753ac18383cb03ff59b4212412981ee0854b2b81770072008c00e837f070a1cf415182130b461cb439582f528d2099c2bc857b0a3e060c982876129d60a5c21182fb247e0d6c166812903fe17f4a018273060e0bdc1e5c1a3037640a2139c2f7139a09cc0d58fc71f9610ac6f142f791b61092133c0f704261cb410a82a305ee0e141bf817710120f2c3af850e842703dc10a82a3070a0df41bf801d02ee099c2d2821284cf087c40485cb0d6a4afc14b8b311141084e151838506fa0dfc10a82f70b1e595c0bb803900461cf41b284350ebe15e4109834304ce19e40c742138552084c1b1812b16da1a5425a8c8d14d912d652196531555084e1ac84b92cce084a21ac38506fe595c0bb803900464c148b784b90796477414b83592cce10942e884d28797122456d858c85ef19d42bb876085470e141bf801d01ee0854b2b81770072008c15483652cc212d417b827f0b0615fc09384350546165c5538b610796297a21ac38506fe1e9a17bc38506fe03dc10a8177096a1d7c2d9966106fa595c01c80230e7a10d4396832310a2410c0b1850f05ee05b433c95be8a1f1cf42ae815d05f617ac4654435886a008c01c836501ee08543a696572cc2000c65a915f097e0aec9818b7b054659a45ed44b5acc21d8433a858923ba182210ac0f7043e008c01c82c305520d9410a84b504ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb040948a3d11122704349835704a611c461b85930e9e094449a8aa904de086447388e5075608fc3f387ef100a1c7418296d904120bba094c2c101220ccc5e584c70bda338403b84210bba1cdc2388923183a28dc4d58593029a04a43f3414d84a607ac34382c1112e1fac401926718ae44ecb6c82ef139218c4319810902d102460488bca8293164c36d4091985a30746168593012104a6343874f11ca201447387ef24960b040f5825304a22aa413789e92db20bbc31886330815024656b8c17183a1a1c36d407797961b3c0b3807702522b5c26385910e060eb40488149110613ca0a4c25f185a16441d686910806131c13486250e06177439b886910ca492c42795cf1102472c5aa84310cce43fc0f281e9011e01d40648163051a024c96a94010f360af416888390fce468430f81510292189c38b8b2082931a442018591075a10c41fd8c352b1e18f203bc077169904a60b38149171d01de0b3809115ae1c0c2b281d50bde09f446f807716d630b45ca8b7506b21d3a03bc27d11be2194425809103aa17c456b81e90bde00c4160816704d21c0c2f6840302522f2c263859116aa219c0a684f30862032417583fd05321e2c91494b7012601dc9d64299985a272213ecbcb17022204b254011802253020eac1d502ce2b5c44b827d23962f2a094c59506b204a213ecb6b043230b45ca421985820d6493341d595ae059c0ea88812c962f2a0eac56516d630b45ca868f16ea1b6a0b3c09115ae1c0c2ee8737064a2f2c263833912c2257c5088b2b0d2607ac160835704a60e5c176928d2db209f411e8169071e0254084879b05de1fa43f088071006059c925915d0fce17dca1483a90ef60754186829904310bb61ab82c103d6131c31287030fda20143da82ed0e3a1cac5c9416984a60d5c16081eb0d26131c381878f0f3605a41e6827d0fda1fac40287b522ba0bb4a14871d08170c1410442198c1608621e6c38f012905a61298357058207ac34987030fd221540b48094872f18c45c7438f86ae01d420584d286732f2c56b8a3706725b6c1c7432595ae17b42b28b810a5212d42d88a3703d60ce45e9835d06490ce64a58c1c864b4224103940102c612920a4cc2d083d02460488b80820f16e4b70409197960f342dc8ad7020e2f2c1598737098e29f41e685910b321c0c201809101920fe48dd8897110243fc44f886b10ce05340a4854f10fa22fc3b94149875a1a1c4a5876f179a52dc0a4879b0a320c920c9c193235a12fa083cbcb020e2e02128c33912ad041e2638ad70e06177439b8403075a16443488a7d079a46ec2cc8091112e227c1fc888110d643fc433814d00ea041c4d5825110f616e413a4251819200b4430879d0966024c23384630f120e5c1288010829b131c2c883ad10ce053427944d3898e094c16087e906822094413924b0f0a450c2778572820b16fc08244d18b7e2fba1a2c34500dd005e26a9689002d12feaf58850896b164407f41338b6604cc29644a98d825b12252c0ff1812286c5c044a1abce065224dc0eb0ce112560fc935287bf03d4090401387be004a043c6770cde035c0434493aaea2bb40ab88d106f6073c00c838886bf05642234017802e0d7a19ec01706790c4e00b831281ef005c07b4099802e02620ffc01703fd05de00b81768913005c5374481802e281223ec0171be511ae00b8a0288b7005c4ed43b9802e0ee222cc0171581115600b8d6a813f005c04f4447802e2b62221c0170c31019e00b8066866b005c19a443f802e17e221dc017130510de00b88e2886b005cb384425802e27121ffc01718890fa600b8c4287b3005c61e43cb802e55121cec01718450e0600b850086c7005c9cb4329802e2eda0edc017175903ae00b8b7c8153005c075406f802e2d92031c0171661018600b8b2e80bf005c58d404b802e2c62024c017162d011600b8b028057005c015402380de005e00b875b0089005e02489ad00462a2426e80630d42269400b85ed009614544ca864900061ca448240178046017c2d584bf0d86018434e83bf002e1f32030c06100be018c910404b809625f44bc404b920a2652024c04903ed005e39e8023288a005a024c9ad0046017c25f92391b7e1cb2023c54726a9008e011804584ee0ca2011c04b008a01241e5899512d21b0c2e685cf00c6008c030805f1a2e132c1ec804712a625e44bf894502ca04ac7ad8f5d003a1b347aa4049922e265401189530152269410f8048815313744c685df008e018c344863503b625fc4a2846b05860a744bc404981522692011c91709ba26344ca837d07020f6426e806100be01240318717042242e41b186c70d9a42fc84b80231a8e192415d876518d2087cb0087632a564c542d986c312fa0af44b2892912c6111c3304381928a0e041ce43d9922e0f641b2839d06e625121ecc91712a60d9c26e804700c6076c4a24363809601240228362879712544b443bb8b2e03fa1cec2d124e90d8e74490b708ca42e2122c4d50e7e31ca109c195199a0662009c01326fe475c12286c12c3e1b9c26682130ac601bc1b18493092a19b4028868d07210d8e07184b726620e42109c52f099a13649bf91d70d82587c099927b0426124c61595670cda2c640eb86072c09084e93d86e726fe5814996840d0d3a084a1afcc2508450cf620b89ef0e7e59fc98e87690885) (ReplayFast.packedGroup 6 0x24593800f027a023e04795488063003c67a8d4f1ae2002461c8159006236046cc8c770cb614cc06dc1ab1afd00c60ac80cd0012015c2f185e1047e0fec0188d0d048e008c2db80db18ee314c01e802d27ea01cc0cf877701ca04e2018c23f001200c40cf848f164e337464d822502a1003e6a78009001e35d42218061035a360418e82471a4a343499d80458062177c2ee8169033e17cc423400f81be055c6a78d7100ae0fe400c80231a4a08ac12582470082360468681910062224c45b805d1286030c62994bd18ed00260078d2501fa35d417e85e30bbe353c11882170fbe20dc0228c9b001235a404bc3f502cd00266a7800f1a4a08c417e85e30bbe085c3ef87d3008a326c0a88d0d177203f46ba87e5112606446c087ab2452015c27f85fd023209a401483c529f2138421080a5021a314c004809682a3178c2ee82e703e1011607e8d751a9e0bf42f185df001e349411882170fca224c0c88d810fba1f0c3ef922902aa01146b4815119ea05ec0c38cdd18a600b40ea824b049234ec3ff8d0c83ab0bf42f185df001e349411882170fc6010407e8d75004630ec05d82151ae1054602b9245039634ec05d824b06c5011617e85e30bbe003c69282170fbe20dc3ee804101fa35d402b85e10bba00cc1fa877d0766139c6bd8189031a33d40628c52801f30e418c8151001e055421184cd059d003e0a88d4f063203f46ba82fd19362ee402288151162003c6b481911b0256b41958d0c8323177c2ee8727047e0ff431d400f81fa0c640a88bb9008a210c64d84e11a9e35d461c85e10bbe17741d383f5076620f441f87d90f66003c6868491084649fc26784871ada0f541e9851708c2174c6bf4045993613846a78d75187217842ee87ab0fa620dc0078d0d03ae108c0228191191e35a20c8c4cd193635d427e8d7b0a4a337447f807d0331059e2f085dd09d60eca0a8c1f70e5a03f661c815902a2059c0c881d91a4a353c5dc81d5047e08dc11d80fd0a5e36046868d3b2346075c30b855f0bf618fc89f41d9832208c46a741918322059c706419183b20bf42f185df0322349410b87e5109205442f085150a6614d46bf8d6d2a660f5c6b8846108da31dc9ce869b031d076617e85e30bbe064469282170fca21242f081d90a2a14cc29a8d7f1ada54cc1eb8d7108c211b49568c7683b30bf42f185df0322349410b87df0082054464d802f0bc223fc66e80e90ef201c403c940718ed06460c88cf503b230e432541d9863214bc61c8422835b090c030419f8a6a35b4021805702d20fc4aa5419182b20c6c6b18191033e2cd466e41918a6606b20b3c15119360bf461c85e30bbe13840b38cf5032213e43418d4f1772358c0ea8cfd05ce34340ec821703d23494ad68d8083b31f7c3d594ff19ba53f40d6c1ad1afd06466a78d690322075427082fd1872178c2ef81d902b2015c2ee87df0fba20dc4098951065e35b438d85350ac1075661c823103a9064607e852f2209059e0a88bb909c2054464d82fd00ae178c2ee81911b02110c69d81f3107e054c6b481671a1a08d46a782e703e25b3c8b941f3832236042708151193617743d987db040e33740f98d6902ce34340078d4e83e703e4a028d6d11fe14542f085df02a60fac0f94191832213840a88c9b03d235a40a98835107e1ecc103884119ba05a447f420780ae4ed20f4c2fd1872178c2ef84f91a9e08fc0ecc21703ab349418c8422832313840a88c9b00ae17743ef87e50f561f4c41b884902a635a46a7800f1a1a059c6c0816911fe4ed466e41698bc2177c28a85351ada0fc41ea41678886046427f8249005207641e5828329f1054e2f085dd076a1ff421093311ae105460a88d4f02b230e41158231046e349468681530cf6008c27d852f22bd054607882fd1872178c2ef85dd02a246b427085071ad2054c69282170fbe20dc4a894051ad9054e18c819082a3056461c8671023e14bc2ae405780ae33d40a78d4e80af015c6a7814b028a326c1a18cbc80af015c6ba81531a9d015e02b8cbd028a353a099c18718a501660bd8cdc80af015c0788c9b0296353a02bc2fd00b2015c61c85e30bc2177ca2494050a2a14bc6b6867107aa211c3f182171a4a0c646a781910296326a094c3071495042627493c48123145409591dd00163b241708ec280ef0db420385bd02ca18d436e86d10dae1b7cae6406582a228dc099821f00ca01dc5488c3680ef28dc56b835d012201940ea816712ae239c3f7924b11ca2f2c49a83ab04a208f43128c51026607ac38d84c70bda338403b84210e6e05a48448d0102fe06240c58fe3058a3bfc6fc8129021201d406380950f3620e43c7863d04f224820b4c35d098e17b46708737234623440948169182107563408b5a82d315948d182072a025004af686aa80cb059c56b8a370d2602445e584c70e6e15940b4835d04a2255c31288e711ca237c3f78881251a0934331824f00ca15b452b8a8d02c6189c1aa8a87149e27fc539937f0b7505a634f813282cf04cc10f8bcb0b2630720a8c09100ee02645a6413388e219742388ad701222f2c26380770bba1cdc2b28b5b186e02e454680990d1e164c51e8251049e255c3128b0511ce239461789c310de1be45d98b2126fe58e45f481330a4505361ae8a368253327c9b28b2081232b5c0488bcb098e17b467085dd0e6e)) (q (ReplayFast.packedGroup 6 0xfe402b803110ea284c6a7408f805e00b40998c9a8087014c67a8d71001232f40218c77035e33740bf8d7b00ae05ec64d84e902c201760be8c528087002465e851b008635fa029cd7107f2002465e8053193601740d38d7e80bb002465e802f00ba068c63b804300ae166a029cd7107f2002465e819b0346337463b818300fe35ec69d818118a600b4216886300b9010e0078d69001232f428a851d29a635b2007c5e10bba010c0078d7507ea025c1d88c9b0186003c6ba85dd0bc2010c1fa83b309ce35ec04b8c9b031200ce0368cf4801f010c2f085dd006635c40478cf5001e0ec42109330801f00cc6b8808f19ea057c07080230456003c64d83f707d6014c6c08d6d0fbe11d43e98d4f02a23432047c03300da35c2019c00f1936010c2f085dd07e61ff41d884ef085635ec629818b19ea002465e819b030a3372007cd4f001e33d42f085dd0086023c6c083f7076205740198009197a177c11f80cb1a7602ec6b880e3088e00641238d251a1a1c8c116863b11261f92007c5dd0bc2010c0478d8107ee0ec40c38c53085e003a047c15d008600cc2f085dd011e0ec421080c51ae20e0469d8d4f01964cc467a40cb801232f401f805705e103162ee85e10086023c05d83b0818735c405dc42b0852314c0c68d7a811f05742f185dd00b60fcc1f58d711ada0e0469d806d19ea014c07087df08ea1f4c68681ef04e204ca036c009197a066c0d181a719ba31dc7d78d7e808700cc0048cbd107a20d43f1804319ea01b402d83f507e60fdc1f58d751ae236046b6808f193601ec06b80b1834631da047c009197a00fc2f185e101ce1ddc0d18071279231da03dc009197a178c2ef815d04b2353c1e38d2480db010c67a883f006601760048cbd007e015c0cd81a319ba31dc03f8d3b019601b402e40458012066c65e4043906a00cc02180451aea13ac0188c9a808b20f43f18053107e00cc0048cbd007e015c02280bb01be01740368d3a808b01146b8815f107a1f8c0298835108200cc2f085df00f635b41e9846108ca4e4c63b407b907e20f40048cbd007e015c2ef85dd12f608ac02e80c3019e31dc69d8d990032091c6c08d251a9e17cc686404582be20f43f180530086138441a8841116e002465e85df0bba038401185632a7a08ac38d85150c761a646c080451ad9014e0048cbd0bbe0fd41f983f707d635d46b88d811ada057c070804584b211d46928d4f045a3432021c83f0f66002465e8043278a326a021c835006600c60048cbd007e178c2f0818702f6314c66e807501de1dda007c1891af500260048053001200c41398cdd01d2003c6b480570bbe4e5428a804310861a646b685351aea13ac9f0809680870024018827319ba03a40078d690066178c2f08837012e35d429a81531ada13bc0218d7b0ef200f603a818b18a500c667a8009006235d4a6e896719ba06846bf403180120d0c64d800f1ad2015c1fa84eb02ce20dc41f88770f66152ca7f851523ba3372007c009001e4ca407d939518721364211400f801e34ec02b8cf50d0a00c46b880090bc2211401e933b12ce145429a8d7f2a6635b201ec0090686326c67a802f001e34ec02b8d75007a35b40478d4e807b00c46b88d7507f2218401e80090686003c69d80450a2a4bb423088d8808b35d464d8cdd01d2537c9218d7b09c254fc227818e807b00241a18c9b005e003c69d80311ae2033c02b827329ba477467a8d4f1aea145411d83f900aa21f443d87d9116e22748f78151032235b40208d0d1b0234940eb9506806300c46ba800918720bd2018c00f1a76002402b804519ea032c018807b0686326c6a7823b007a11140478d6d13e2138406291eb1a1a0ff44c88d80811f032c02183ef194900f60078d3b008a00c403d8d4f047633d40658057007a31dc0478d6d008602c428b95291afd023e01e8c77008a00241a18d57279100f6629800f1a760114018807b1a9e08ec67a80090686032c02b803d011e04f428a80b11ada0e649d980da816317842ef83ef016101ee017802d1936314c0aa80dd004501b611d8d4e806301b4035800f1a7600248fb8135006204ea022c00f1a7600240ab8c3b04e603849ca932900630d0c07d8d4f1936007c2ef85dd0062360412482591a1a349417387d1053602cc63b4031803e145461c85e10bbe0ff40c888af10820f5426f8d6c801f00240078d4f006233d40ab8c3b070208ac1238d811a1a01146ba819111621f4c0a880538686326a022cc3b048e34340048045164e4c5ca9e8c9b0e3613841964031801e002401881c900a601ea062c23702a24eac447407b964e51e40cc405388824faa018c00f1a9e01140188d74808b038c0ac835f0702006411582471b0234940228d0c8063003c28a803100aa0ff46c08381025e014a02ac05704e9014e007800918720fbc6b6853b073218546bf93f3035616b463b40318a8e003c018851500ae21f443a88790fb222dc42087c70322360402980550395014e64d81c9001e17842ef80fd07aa014c0628d6d02a2314c1cc8d411a1900c628a80e300ae05541c080230032353c6c0822b048e349468680451aea1c9c1fe83950321003e6a7800f006201ec28a8cf51ae235d41fc80cd01fb35d467a805704ea21e424e407b801e33d403d8c7701fa03e40ce8cdc81fb002409e407b81fa314c03d84d681fb) (q (ReplayFast.packedGroup 6 0xaec1348285009a380205dc6a90d761ac43b18aee816b0b0c39c82e3029633147c18231061202c47e08723066220543d58a170216044c8d78f5b01da48140bf86e309e23ef2058c23105c6052c2218fbb0e4a0cc440a87ab0fa6285c7ad94511c9e02c47bc8d2702fa3772058c24b14ca09a41428ddd017a4ef204bc07100c20bf41c285a300ae01e404784731f82110c5d38fba811f0b8c0a580e7060e021c04790bf047e0cc440a87ab2959023e2218ba72175021e3918725217e110c85d400d810e01c41c29167043e025c03d8c2d23be003402e808e812f01c40308385185a459c10f91df001a0bec633808f81720ad4520407180e20ddc1b98529010f01e4041c1fd14f501ee17e838500ae168c30240798e5a110c395407186d2020a030c087070a0bf40308273265203ec1a7801f00f201c464080df06023b7c19b80b300f6295a043c38505fa0184139932901f60d3c03c807119023b6c19b808386e6295a03dc301053e38da03cc06105fa0e1465082a280eb11f439885350c4101c617e8061265200948d0406185fa0e14038806100ea01e43fc8f3080f306b403840758a8e0bf41c2807100c201d41e88ec880eb0c0c0d881b91dbe514471b40618486037c1c28f2b1d9a0514950805d1e0208dc03a8331103a21fc0308f49028e07344bd8f4480eb1c8c3928f4b08863d22038c30b00e23c3c1838ecc80e30c0c1808ec4806b0f0401a406d869e0b64994405d8a7a32ca02cc97b1579015e1a19543265101561bf876680a70294031828c808b02940bb4043946e1dac51a403d810e11e201ad0bd07823ef418390fa806752fc0c7403189c254f2017cbf705e500b625b802280231a741df945b255e10342d5845d23e6037432680230ab25aba007c2490bfa56649e64009806200cc64d80351aea00bc0368cf5001e35ec274800918a605f402a8cdc801300d46ba80331936003c6bd84e9006201b467a80e1005e002465e80e7005a00fc02b85e30bc2177c08480110f5201c4039884118ee4f2402980b4801f00c40078d6900da33d422080e10976118401a8d75005e002465e80331936039c016803f0bc617842ef818b18a600f46b683d710861de403a817f19b900f6018847b008a35fa01ac035007a31dc9568030806b00c401e8c77008635b401a8c53001232f40198c9b01ce00b401f85e30bc2177c23084831afe14841eb88430ef201d40608cdc807b010c6b6803518a6002465e80331936039c0168031007e178c2f085df00e61dfc3bc87e31086016423083d7007a0f4c036812b1b02016c67a821702be038412c8d2480b300c403680588087002465e8031001e35a41cc95091afe010c0078d69073200c4a848d7f008a002465e81b30d36337202cc44d19e901160048cbd006211fc021c1bb18ed00f62f085df07e20f4a01ac031001e51e46b44033806200cc02c8031001232f40d981af1afe54a463b402f8a2a00c40078d69001200d465e402d806200bc0168c9b18a6061c01940358a3614746bf813f1ad900c60228043007a33d40188d751ae2003c6b48009197a1b5c32b86d10dba06940d3807f1a7600d46bd85030d9a07dc07f805d0e3613cc3e58865117e23b43ae877480bb00f467a8057248900d60228043007a33d40048cbd00fe34ec0188d75001e35a40d38d7f116601746298d7100ae10b401a8c9b0a0e03ccade924518721f1491485850cf6343201ac03d19ea314c6b8842d019a003c6b48009197a015c6c287c50f9248a43d588610bea161401a81e704d2343416e84ff1b0101760218045010603440594045807a33d400480b11979010e66e803d008a33d201ec00f1ad200c46ba8d71001232f401f80570bc617840af803d19ba03bc0218c53005a032403a87790eee1ea43cb807918ee034c011822b00ba1e2c64d83ed2a6e4ed467d8d6c80f300240d78cbc80bb17842f18009197a00f466e80ef0086314c016803f00ea1de43ef8d71019200c46ba805700d608ac3c5807b07f63602021c043030e326a021c009197a00f466e80ef007e015c2f185e1005e010c270801100e201e463b80d9016501560048cbd007e015c2f180ef005e1784008807918ee04343d4884100e2177c0d98d7f2cde5534029c46107ae35b2021c00f1ad2062c6bd803d00860e6c1e4930725c2162c91a4043805e003c6b480311aea062c6bd83cb0456036401e8cdd02be35c40048cbd007e015c2ef85dd08a210f402180532a7a158c31c85310e361d446c9930308fa517ca0983b71b0234ec155956080a7002465e81b31afd010e06c8009197a00fc02b85e301de00bc2f0801100f231dc03880b2807b01740188d75001e35a401e85031af613840048cbd02f6326c0738d7100ae0584021403d806235d401e85152a7900f60bf8d7b007a002465e8d7f0376010ea288c76807b00c46ba8d710bc2177ca9e817d0a62314c6b680c9085a0fb420283d518ee2104ab8885b2a4500c60048cbd00a633d401880e701de016464d403180a633d40478d7107f2002465e803f0bc61784021803d19ba00c463b805510ea1ddc039805c806335c40298cf5008600f466e80311936015c0be957118a6118404b817f1af5025e06483f909d205d201ec0311936023c1fc803d29be35ea01ec3f9001232f401f80570bc617846a78a1310ea00f43bb4031811e) (ReplayFast.packedGroup 6 0xee13b876f180e19745a5808709960dfc33a86c30d7e191c3b78277175207f431786870c9e01dc01d8bf3259a54c2043c2770ede301c56a8b4b058219744d0870d064e07f41b389c7181e4c14905801d02720c440958bdf2472172c1c881c9010d04e698285b30d7e095c407880b25de451c5d493772cae2fca083c5b90e321ccc17b8745020d04ce0998825110e05e2099c2570dd1014e616865d2bee4c1435f861d099600140e681cf25424aa41468187031602940fb82870a25009e35280a5032a065c0e68005039e014c694845d004607e40fd802700e20482013c027022e0f12097c0632bb903860708022820f0b0c1b484c90cbe041c264949c824f0f7405a4119836606dc72a4113ab462ee437b410d82fe368a085ca2d00ca28aa084cea31c820b9c740402d805a47a2035c06b01fb2a6c01140ef849e049a073c2490045038e0c1891481bb047c2d840db9cce06ec7af40d9a60a1ef204dce8f0d9a3aa2036c6d520fe0bac87a405980b21cb402c80ab04be05f40c5818706a6479c0fb4059815601b40af957901b2097c133817d0136062c0c3940106a6036c3c180590ab5036e1698abd262d034e12483ca80db02ac12f806d02fa0d4a060cfd121860c1c883406d8dde0b6416b80d307fe02ac1658187150a087c38d957904be05f41a894bf282a1cac5ea80990796345412484992bda1e5491a84ad09c2006c06d80c1014201b2060c29b0181036e8358f15065a42a2060c0c11c81034e0c580aa81830ac475140ab851a2f3c5f580db01ba03bc07391a301f60304055815f039e120455c40ab84be0a0c61680ab070e0d1c2d88505031d02ae12f87410155030607d828d179e039c8d1957901de037406d825f050630b43a080fd04ce06640ca8213246613ec27085530a0e14b40718c13095a0de4060892b068e108a060cd2917d62f3c146874101a64b5c96680c1068e01ac42e8feb1bde0812071d0c321ce38b488c8469045e3aec06080e281fb0a345e780ef02be039c8d18beb01fa073c4ce40fd8e56037207dc173086d03be39680dc8157108c055835281db25747a840ab8af602ac2d840e9982e0f6c26840e787224cac0bd956481cb08ec118909c81c73f44716912520c6449c0a1862a81bf06d4ade40dd81b630b432840db97d61d8206bd5d31a5638bc0d3823281a74c44131876d0c2503467d886cd1f21033e1df869d23d24f9422e40cda8c21c22065c41108b6156496040c99fee1b3480640c589b60e92061c73911a5005e39f801681771ce457540b58d7e3732038c0a500e102c63ad86d2812f00a4254408f86fe4f52041c389000a0e2a03dc73d090901e6235854280e316ac1dc4061a0663da4183902080bb05ac1c140358ab2008a006c18f1bca0662002c00d000a0e140e482a900ba482c03c806112b2132c01a86670d861d4c04180711432596403d8905010f2ea45f984f7169501ee03d89f7174a2b445f783590ae901ee5fe8b5909ee2ec2038c07900ba001400680612dc600d426586670ea6256439e82b70496150405c88a1051d00d61c2800500ba01e401a806184ee29da02ec079003101362458b0e803309dc328400d800a00645878079001a268200cc019070a466a00cd423039a037c1c2813528922ee4164935327aa2d0c62681d70b520064328403583da077a006cb4300190066235872c801b382c0064005806a00141c2818902f600643ac804c803309dc1c2800505fa0d0c02e80190c0a056c03188a08033037c002815b00310176002811f00f2180a01ac005006a047c03c81f6806b0e14002818905fa0d0c02e80350eaa0e1490582fd000a0d0c302874d14fe303c56a9263064e01e405c405d870a482c17e916e801b459c6168cac800b0e14002826305fa4684002838500c201c49958079011e01ec1a882fd001a098c06f8087012e0174123820522ce071c0418651052a498c057920b0ec61b0c5d14097870a0bf40068605010e3e840738141066605fc08580350f621d344168360810f02e43918725010e0c1c7dd84431f8101ee17e800d0e8219bc33b834b2d5a1a3416a807b0171023e03c838505fa00140068263265601c4030834f069a4c540be96ad25f2181405c807b1c223e8483c8241214501ee3028723010e0c1c0588fc080db1d3456a400d84e601b2002c277001a01c417e8385000a0134905916f214608441c2920b181e302c03c890480af30443b58c0e809b01e43284005801a01c403082fd070a0aa4002807b009a0b0cb17882510461fdc02b808f04164a848e0805d0d762b5a047c2fd01be1814856815704e64e5499483092006007c0598ea7011e442429981b72219023e6b280090e4a023c27684e2811f0cb484082470045015e6b382fd241645bc1518604809b0bf4026920b22de4cd45a2404d85fa037c550805d048e4a8430290ad02ae4e541088651168a11ac23e8730800b0034038806105fa0e14002804d0b46015c03c808f1f0608445a2920b0ca101361718aa0800b003404b82c300c20b8c0a5807105fa037c1c2804d0246055c99480e502161ec440d80b5017219443918811000a1d8a05ac14b0e360cc41158022809b013412180df039a008a026c00d012e0184171814b00e2037c1c282a9016a0c1c0438c7b0f5e1ec43ce881b066215f41159069017647043f991471172)))) (q (q (ReplayFast.packedGroup 6 0x10c037871b01da23fc506803f212a4a5478d8231065e20543d58108807f010c47f80ed141a057c0be817f00de1c6c0e7823b007e0cbc1838f0d1bfe15f40639067006224c42ae8023049205c485a83a107e242ba01fc04302fa05fc07688150f5600fc6e4810980624f1201fc8150f5648a440c803f039e010c0af8c790aba008c27093c502e20e8479c83ed07e23cec7a1824909823bfc07dc4210b0903b602181cf01ee1c6c03788ff02fe057c0be801b000a03b407d8109028a046c1068f231e26373c23492d71c7d046e118823b213504268538e15219a11a496b8ea081f71d3407d809d051a0e0c190872b08b206a207dc00303c604ac0ba40ed80de23fc0be81cf000a03b47bf8f8f1bb211a496b8e4a81db010c0e7806f11fe05f400280ed1d8e3b146e0846925ae38ba076c71b039e54f4270803504560aba072c90d051a059a037c1cf02be0964395801b039e057c12c806f06fe0062037c38301ca00a42ff965707c2187403782268037073c021800502be4cac1be837b01f6006c12c92a101ca50040be817f04720a34950890d03a227644fa81d101da02443a6816881cb0884037c72b27dd006e1be80fb06f64e540218005003654f40ff85d501ca073c96b8043297e065c1be80fb06f64e54995800502be0064395804d0aba008c12481ff0b56140c115828d0baa13040b0890d12b6074436684b102361cea00dc37d01f60dec9ca8005047201bc00d90f7216604a47db406f80860dec9ca837d01f608e400280e500b201bc0bf804d047a0302037c04306f64e541be80fb047200140728059265607e4084806f01b608f63a68177021e0ab40dc406f86fa0064002823900b203ec021932b039e062c0374109839e057c011406fa80208ac65a85ab09821cac4ad84c30d9a2434084806f096108e61be85d503fe54f2072d0cf1e4a3e6c86a909d01ca0b8c11c40fb8b6603ec29640f782be03dc39542358baa14b418a423397c21dac0cd41619f6e44548888e1f02560582116c04d024a07c436682f903e5028605081f8844b1cc41c88643039a073c01141558b965b8c35a8808811f1cb401d4055a92223d4635400186fe1cf4047800102aa0152073c0e70e61088e5df896f148d08466018a7b174a2fbc1088b46843f16842c3421b84b61cba10bc17302d504660cc8669031d036e3ca811901b50856164830f0641030e2ee80c284231a3c03b417188fa1caa054d13302e202a2102c59514c22c9403b8b6283a713440ad9239182d056e5f785bd1749010e0e78043010502ae5f785b517b5010e0ad8005030e06240bd81d300be4e1429685d513ce02ac011872b049224340218a3083a708141bf81d300062c3c0018209968e06e45f7810717b5074e102837f02b61584b2b800302f62c3ca9e811f2a62074c9a7839f040f2e946058a7b053a2f6a102c38302f606240c3800502b6081410189e70a5a0bf4ad18c6d0e36008c2ae822b023e1cac124828d013a387c803911921ee43548888fb7018e10bca9b814508de1e6a102c2db2a79080ead7953c83fb31b407141fb84060b34803405784ee015a06ec27701b9010e13b8042801b09dc006404d84ee01320fcc277114507ce13b867c816309dc05841f184ee11da0f7c27707cd07b613b848a83d309dc60941e784ee364a0f1c277163d077e13b923483b309dca0941d584ee4a2a0e8c2772355071e13b8c06838309dc57b41bd84ee2c2a0dcc277182906de13b8bf2836b09dc4d141b384ee267a0d8c27715a906b613b8c0e834f09dc60e41a584ee29320d0c27715fd067e13b8b4a833709dc5ef419184ee2dfa0bcc277175105de13b8a7e82eb09dc5f3416b84ee16c20b4c2771445043e13b8a34812709dc492408d8e7e136c255408bab46154c0e8406f80e602f43cc809280db01b4148406b831205ec2c540138aae008c009806b071a14bc10d852b0dde1cac124808303c6022c1c1406b8dde155c011806f0e560964224401384ee004c297852b09aa1bbc2ab80050046154c075872b0106043c12c824900d60c84046817d02fe05bc14683830ec209b491a809d02d2446204ec2771141023613b832106520e0c3b086770cea06f4046818b013a48d43ca88a102d33aac0dd8fb4802714bc29586ef28a24e4c05983290026454401086ef0e5628e4041416784ee22844ec91aa826b0c6c09a416188562db2032c06515c100f601e92ac81eb03d4a8b84228187131438080c281971674065415584464d4a0a8c1511961054e13b8b1282a307ac349870304a60d5c16088251046492c3f7880522864a34b6c889b05de0fdc11d8208819b452cb0480cc828f177447988cf0f41050e38884c5028500ee01d80b882871c1496e413f86e204f60b281c08273445436690d480a745845ab403b84ee193c003876f04ee2b5432e803b064e020c1bf89a0807704f436482a90ede09dc09f8a3503fa2b5409c8b4b058200ec32e808307220d941bf81cd039e26849b48c0f00a61904011413d8ede09dc09f8a3503fa04e45a582570d622b54160803b0cba04f404183650ebe0dfc00e89a107221c3459195a7039a073c607820b00a61bc4311413f84ee07f43b7813916962b5432e8357055a020c00e90c4827b1dbc13b813916962b5432e96e3260a26846078327164500ee01d813984ee1974043c37d0105) (q (ReplayFast.packedGroup 6 0x1afc06640218042009608b914b03ea00ca010c02122964abc124804304020094702874101be1cb2024c83b06b20d6c4f54021a2964abc12480430402008406583bf0b56047401180a308a6038425040438b56575a00ec01d0e82010c165850a808700743a084cd255e452c965843f0aa622f47028fea803b133400e4033809200be2d58323019d007634e914b255e0efc2d592cb049214442aa811f0046028c22e84570826103c19a80f4801f1ce42648052801b007400c8033001a232c00f802f06f64d4c396872b0592010c07d806700a24a0c2f3800f009e03c404594050cd619cc06e81df00f5013e16486b300e60c82017c01d001a007c01988cb003200141c18d03059609ec01780fb0b6e111c39680190e5609ec1658741084613ec12d855d03b60ca41ec854d08a6077c16340438706044c9a9821500e61aca019c01d00321cb400e800d0212007e5dc932b0705005601c81a6801b002c00e801880170014021801f031e002c01986b5000a00cc006800b003e007402181f9002a063c1bd8131062e016a019c043000a007c0c7800b01f249f409b400d8086001400f818f001603e40cc801d2506003418d81350706232c04c8216801b0014021801f031e002c00681ab00660bf435a4033803a0014021801f03f2002c0c7803300f201f42a38061009d01f6002801d0086007c005807903f21454019818f00fe02fc38d873102220e0403e8c310122013a03ec00b0086001400f818f23ee0c5c1bd805b80c6016a03cc13100990186123800b000a010c00f8199031e00cc00e91f706f60c5c02d82b908d601e46bc85790235016e92792f9048a17fa027c31f29fa2762006c043000a007c0c7807f0066002c05f871b1c723a6c743814b04621ad417e80a68017010c002801f031e01fc0cc80330e3600741de8a5d052e15e42eb81f90baa118400585152506091c05e800d08424afc2238b4f009e0e4c6c287c70f92205c43084af00b60e8a027cef11be239c47b480612aba1edc096401f808600cc00e800500fa02ac027822303f6065406a80b30baa007c2d095bd0e59013e002801d015601fc019807d052e013c06b80ed0212038a076c24701e64bdc0718cf901bd02f68d18073a5e21062027c005006601f403f8a5d046e280405580430e36007403980bf029e072c56987c7017a013a039c005006601f403f8a5d046e060c82180ab00861c6c00e8df11ce23da40a280730f3602f640b832f025603b2039c073017a54440fe904081af406c73e81a31eed02ae941807d0066001495f81212be6007c26b8222808700cc00294bf00860604111807d962246b2021c72d003a07e401980fb297e001400a800b00fa010c05582e71c72067477040ab9cfa06747f1400b802a297486b82e70016068c73e407d830a01f400294dd29fa53cc937815901f20dec097944f2ce502461fc922c8087442c7fd4033803a001405582b7057200cc1bd8043050a52fc13381f9009a1cb401a846b267656f407680910256002c08040438e5a02ac01982b9056e001401a82670132084cade8217031d00ce05580d70e5a0adc15c803508d60074076873f03f200140848063006616cc2ec841702760a241408679145e1aa407f81330086050c1ac85df035904ee10985a5001904ce5a68359034d035e396801d03f202ac15c82b7000a11ac2ea8063006705640ae80d700fe00ca06bd4eb05c6035a055c09d027a04cc00e8333029a04ec39a81f90162075438982bf037205dc07f81b727161c1426388f326f22534055413b829a232c1bd813d02660074941813b0a5a07e407685d503721cd43568153036e1c4c15f9165099204ac7d388f319a60b94917414d83fe04cc092814d021d04961ce8173024a10da0a6c01d03e2093c465837b027a04cc154815302e61eb40bc914d129104f6099801d034d04ce00e8133029a00740fc41338ed607e4094c35d1461046e2ea8537084504260ae806281f7091c61440ed84662f6a072c627038d034e5cf8b2d02922ab2063c17906da04cc0db40b18eb6013424980428157015c97881c6812b1dac4c980b90d46265c389870f02a20a92046c6a314f501be5a6804393ba067a01cc0b10171006e00d8082801300243dc401b80724c5c001837f161e010c0e780f70062006c0af855d0046112c10484a7011a168489983c310e5010601c8003006216cc8a88203015500e6018815f0aba087c29685d5039e008c98b804301ee006c1b2800500de062c2d584c101ca092401c804080df010c0e7931701ee07e4018815f0aba087c29685d502e2006c0cb806f1a2a4f940528011013a251c4ec406f82be073c98b855d008600c40cb80f7043e006c1b280410086073c98b80f703f214b42ea8005046a034c05086cd190501065ed81f9182e2d1c09e8bee807f070c5e84039800608d42d080030b0e08d2018d31700de23fc0bf817d02c60d940e78043000a072438d80ed00121bac0188f911f3e3ed47c08ecb1bb633040278b9b141a0104063878b18f249743d5881905fe0c24272833105d248bc3dd803900e606fa01ccddb018e0104027878f0f36025421084c1007100c6076806f02fe057c0b181cf0086001401f90c51e52383c85080c7045e00c49e289310f5e1e742ae802302e20e8487783ed07e243c487c8249098203ec83b403f800a) (ReplayFast.packedGroup 6 0x5bc01a817d039e05fc0b9849304e60d1c006874100fe1cb40208013084501ee2eb95ed00b201ec26192e700ff24344fa81d9018101ee2268314805305ec0148083010e007c006817302fe05f4146803100f601b603681f880f707bc0ec800b055a0282014c083010e514424982730e3600340eb817f02fa002c04a802900634a0c01b402982fa07340e7817f02e6075c014849304e6020c1a48347001a022c04381ef03be479407381d900620ab4235802f078a01fc13681ed0c3e4a5402b874d00f603ba04ac0990122025470a8ea1214e11a487a40919bc202447da40958476051404a8f13041a42c204ccf99219a426c04ac30703d9024672a84691f15023602b81ed03f208cc05681f08117002c04381f106e6124c0f6408983aa069a03fc249113101f6204836280f703940d640798112579a039c0130a8901c651f84f480d705dc0578178808b01142d580a5000a0a0c013825d04c200d2022c5ab014a066408e811700890146267931302da0142033cd11001501865f5828d1526523202dc41d0d9a38ca029c0070015014698e8071067a51a2027c0a5023100d60bf817b1336006c2444033a34e09b49f295c6802300ec005c00b010e00cc01a856500160044b5a8b0f0372041c5a3403780361cb2019cbdb002300dc0dc801100664a0c4fb4033837200cc3a5800b247200d45d2807714f5004601b800b247200d42b281b90e9208140088210806700d42b281d3037200cc024c365010500ce0b28032807f24b40d9403d88360312019c81f067e195412a400b982e1d6c005803f03724a9401982fd006a4e0494180b117b604fc5684033807a1d6c019403d807a1d6c027403d961e00f401a85650eb617542df81b917b604ac1b58b470e82455c25e8ad1013204a47db403d806a16fc0dc8bdb16f613241b59279168e455c56886ff0d9500d6028805317de00dc0248035038a2f6c5a38ba5007a0b0c53d8207015e1af412b82a70542082c1d7405180a2016a029c03703fe2fba028c083001a0124396801b072101265f78051001600fc0ff803500a6172426a82fd00ce154c39480490b42143497d834305bd012601a859d00a6172400884a7057a01440dc873300c20c4c0248c17174a2b445188c0313ca1c4c0a3937480cf014402d40618b3a135439f932f0152117a029c0510372105417e8053229a1ad429f405b882a06e2029c0510372014c2a9841480a701440dc80530a7e1052029c2fd00a206e41a184152576186a028c037008f1684b304035806a2fbc01b8b0f0b42011c027c0430371011e1bf87fa80874a0c20a4035806a2fba01ec5c3174900de00580fe806b2c3c39f800b03722f6c07f84cf0ce22b44b418b4706b2008460b85c50e220232019c00b007d00b60168082805f020c396844b001a1152016c00d07210096041837d2cae00340aa84d50b962024982854507c604341c8401782ca05241ac82c10caa194c1a088292b6d002e00b800b00430dfc0414017802e00b40058025168e008427081f703721bf458782c3005e172c2e68bdb040e13142198c030bba011c396402f968e29ec587836703720b0c1378a310e7a595c5d280af005e169498e86a5007a3aea017c25703721ccc5bd89772afa4c146054017805a00940058021005e2d1c53d8b0f06ce16cc12b81b90e66595c5d285c317b61354a278b7b12ee00dcabe8ad11816049c00b402f804a2d1c0058a7b005a16cc010836d005e2f6c2e19657174900be0dc85e909aa2b44a2783e4805b002c01685b322a2056a016cbef004a2d1c0dc86fd005a2f6c017925b161d00be01696b5001500b65f78a7b001600945a3802103721bf4041923906ca2e9490c888b0f0a48144749349154a2b44518802d161e0b24a1e8210805b131c0128b4714f6095c01088ee8017305c0168025168e2b4416081b906b2008427081f70dfa020c1b2800b04de29ec518803704ae1a3c4bb88eb180610ec5f7402d89c207dc041800d0722073c0e6802d161e1cac16480fc805b13840fb8083001a0e440e681cf02e2302c3879423004a2d1c01081b90dfa1a5c24f8a3117de1e8c212872d01ee006c26a806a804b00841998087182e02c40928bef098e0414568932b059604945f78c170e260ccc074849314f64e2c47891cf0ade058c1f49361022617542a8800d0722062406040218372164c5f7859716f6163c010968117b6595c3a6808309c207dc1ce837f14f62d1c58792570586081c41184330186300a010c0830372164c5f7859716f6163c27081f7001a00841c881cf0e5a03dc00d817b0c7100860dc859317de020c006859716f613840fb802114621a94052967f14420c4c1c8872f2d7e54f2010c1b90e9a2b442c7859317de0e745a38c1701060d942cb8b7b0822138450486fd0e6650a490288f9004a00845ed91bf0b66025453d40258b1e06e42c98bef073a2d1c60b859716f61b64262856917b65afc5d240218e220b04307401d889a278a008c021002216ac8a581f5013e506a008d2af0022452c1248021077e00742d58513117a00d40518453089a083a00ec011003a010c1df869d0c7e00ca008c0210086452c9578249077e1a7420685ab002200bc8f4845d28361b0451286e708710086010840d22964abc12485ab023a00b2010c025003a0084021914b255e092432680338032))) (q (ReplayFast.packedGroup 6 0xc2a440078002000c00b8548800b05dc00081a7000606dc2df800f0ad6002c00381b10d5a131c00f85dd0e024b7438781ad0bda1bb400980c700420294016821d000a0f3a003c003036e059400f856b00161a1c5dc93532c8e079450d802102ee01dc0bc8007092a1a94052802300c612dc8f1964d0cfe00c4636821a800f4d4c00f85ed000e46548eb85808027000412b81a706de0b0416e800f05660ccc00a400f81fe003c0098152802b0274014833a802700040bb938103620b0400181b7034e04fc00e819b0e0e1efa007c0ff001e00d40008ad727022c52007c0350002003c07f804317c1003e00083590582007c37d80ff0006177401a8bf5002628dc129800f003e1c2c05c8049084d004e000800317ea13241ac801f0d1e1774009870b0172002c02280211502100c2e080bb11bd004e0008359003e000c3da88e515c607a40228018800f08548ca93528007000c005801b011d000e00180ff091a005417e85e9001600940008013066602740fc8027000e50a46d489d0800f004c014876b000d00a600f81b502a2043a012c003002a002c2f48029229e0c4c25c8021005e128c01680ff003e00841d685ed27260f2489180251d6900a600180ff002a17a4014802b001600bcb48802c805f00040f9402b803e169401083ad0b1e002c34380130bba11844d984a30972213442588912d3a472c0f2828d031a30c45224029801a020a013c001066622ecb4a401580260ccc00a4025877601aa00ac00100130e0c04140078002007c56b8a3703d6001ca144003a50600040258013003e02e400485e90006005456b8a372d2a18da00ac0b9254a0dc400f81b10c6e043a001c0b90026007c2ee805100421a4400a8707004a05e4001840100aa05da012d2a5002b000400f869100261ce42ee81a717562b5c20083591502095c6d486bd236d002600080b90096004c199801f06ea00543478039162a2eac02987150dea0d6451b80510042100454086bd0011004e000801303ee02e40ff935c80270094009802c804b0004037401f803e002c3b58001004a00bc60440258002105400fc1c7001600bc01d401d800202240b28884802b000400a4007a2ba0862001c0010b6602242e380568003002c01680870e7a073c003808306fe00ec000817b011e000c13f852b01ee02042114001810600041bf8005039a1cf400e9393089a179402d401d800e00ec2e78036800f0014000873d01060dfc8a89393089a026c15180d1037604e2000c02b003a001c012801d000e007c000873d00761cb48a88761257e1cac01685e5260a00bc06c939301ee01cc0c4817b0066077c06d401f8106007c2e7802a803f003400f844d0721007e00f85d306fe00341b2801d000e021c39e808f0a6614c422f852b016a31bc01d83910e56073c9c980f7005e18940c4817b030e26640ee802703b201040f781e701de1d3401e40279c0603243668dfb0121007e2e5802a803b007c015803b00520164041837f001a011c14692a117d648e4043873d003a01a40e7802703be05ac02e92cd0325009e1ef804e803b016401d808306fe0034023828d25422fac3b08d29010e00fc91c871b0e7a02dc02e842123c60074016802f031205fc1e7822b27b209241458731198e33fc03383c5073214cc0429537189e07843cd81af02821e3c709820d07f63a9200ec087004e007403c405d8972024c0ef816b1c4e437c86084691d6d011e02c803b2472021c052939d0042011c25c80930d164a0c07f81df02d6034c75b80af2b36295a02cc0870139006e00d802c80af27bc0bc404f8d4a013a025c5c913dd011e023802a804b00940fb403d837a00f40d040478096009402381f6809748e4010868b033e05e40bb8077036d00f60e08077034900860c88021007a2e02010c04b164a015c02c8b6d0042041c57c4059964a015c00586892472297c03b8b6080af007c5b8402b805600ea025c03d010e2e0201ec191006b1dac00540318cfe098412e849a8057125c005401f8016007c01d402985261cb200fc00b004a125a008c01100271cac0e781cd00260b2c07e4013803e004c01481cf039a11f4041800b001a016421b86252802124c0458087098600ac046874125060f7a015c03101420104036401f802600a40e781cd08fa020c005800d00b210dc31294010926022c0438189003e130c050802b25060232015c16b0096191434e84348053015c0418013006a017c02e9283031200a408181cf229a4e4c2bb849328024b9c0068087039a062c2d28265097201f4015803d08ea08b405040298026015c02e800b039e124ca0092e70c4a022c043812302ae01d4014405d8016015c00d8493010e0174312808b01190176041800d0449015e01a801300be062499540358026021c2ea83e90106021c2ea928300265004006803502d60624005802f23ca149c050804b83e20ab4085876b021d00d604180870baa4a0c00987410e5a057c1a283df0016073c2358197049201c40418087001a00d4050404183de0ab40ec403584d607e2014c1ed03f207c408a80568027124c1398083001a021c014816f02e605fc0bd817d006a007c009807b0015004e39584930052020c043805d02de00ac04b8229009605ec00f817d02e60d241a3800d0e82018400985d501d6108a009c0290106021c0bd801f0986) (q (ReplayFast.packedGroup 1 0xc17e83330011000e000804d001e001400080030b26001c00f800b09c217b40b2876b00ca591c540836d2cca28dc24a802300c6073c1c840038002) (ReplayFast.packedGroup 0 0x2000c0378083001a00441c840038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36807 : (runProg 6 (evenMask 217) (s36807,get4 s36807 0) p36807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h94 h96 h100 h112 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36807 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7351 u92 92),(R u1 Z4 1)⟩,⟨Z911,Z5113,Z911,Z911⟩,⟨(R u53 Z1874 53),(R (R Z5838 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2607 u122 122),Z6809,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R Z7522 u94 94),(R u65 Z208 65)⟩,⟨Z1105,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1105,Z1105⟩,⟨Z2011,Z6081,Z2011,Z2011⟩,⟨(R u117 Z2751 117),Z6956,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4127,(R Z7719 u92 92),(R u65 Z431 65)⟩,⟨Z1346,(R (R Z5466 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2171,Z6334,Z2171,Z2171⟩,⟨(R u57 Z2954 57),Z7086,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4630,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,(R (R Z5692 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2334,(R Z6561 u94 94),Z2334,Z2334⟩,⟨Z3331,(R Z7217 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7413 u94 94),(R u65 Z29 65)⟩,⟨(R Z964 u87 87),(R (R Z5158 u48 48) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R Z2663 u123 123),Z6850,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z268 78),Z3783,(R (R Z7578 u92 92) u94 94),(R u78 Z268 78)⟩,⟨Z1151,(R (R Z5333 u48 48) u112 112),Z1151,Z1151⟩,⟨Z2031,Z6136,Z2031,Z2031⟩,⟨(R u117 Z2787 117),(R Z6988 u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z490,(R Z4251 u87 87),Z7788,Z490⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5505 u120 120),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u64 Z3069 64),Z7112,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4666 u48 48) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),(R (R Z5732 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2381 78),Z6658,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3380,(R Z7239 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,(R Z7445 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z5198 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨Z2696,Z6898,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z3806,Z7619,(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5386 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6195 u94 94),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2844 117),Z7038,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z5565,Z1472,Z1472⟩,⟨(R Z2239 u123 123),Z6462,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7134 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4719 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u100 100),(R (R Z5768 u48 48) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2418,Z6731,Z2418,Z2418⟩,⟨Z3467,Z7263,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,Z7481,(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5254 u87 87) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z6014,Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R Z6922 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,Z7675,(R u68 Z378 68)⟩,⟨Z1299,Z5407,Z1299,Z1299⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,⟨(R u57 Z2928 57),(R Z7058 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4511,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5656 u48 48) u112 112),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6526 u92 92),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7185,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z5079,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),(R (R Z5801 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6760,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3501,Z7305,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7362,(R u1 Z12 1)⟩,⟨Z916,Z5129,Z916,Z916⟩,⟨(R u53 Z1887 53),(R (R Z5842 u48 48) u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2613,Z6825,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3739,(R Z7527 u94 94),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5307 u87 87) u120 120),Z1118,Z1118⟩,⟨Z2016,Z6090,Z2016,Z2016⟩,⟨(R u53 Z2755 53),Z6962,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z456,Z4184,(R Z7736 u94 94),Z456⟩,⟨Z1350,(R (R Z5481 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2180,Z6354,Z2180,Z2180⟩,⟨(R u57 Z3001 57),Z7095,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4652 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5696,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2345,Z6581,Z2345,Z2345⟩,⟨Z3341,Z7222,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7420,(R u65 Z33 65)⟩,⟨(R Z969 u87 87),Z5170,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1935,Z5861,Z1935,Z1935⟩,⟨Z2668,Z6871,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3789,(R Z7585 u92 92),Z281⟩,⟨Z1182,Z5362,Z1182,Z1182⟩,⟨Z2040,Z6150,Z2040,Z2040⟩,⟨Z2806,(R Z6995 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z506 15),Z4272,Z7838,(R u15 Z506 15)⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨Z2215,Z6414,Z2215,Z2215⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z7118 u92 92) u94 94),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4670 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1720,(R (R Z5736 u48 48) u112 112),Z1720,Z1720⟩,⟨Z2391,Z6677,Z2391,Z2391⟩,⟨Z3412,(R Z7246 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,Z7458,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5206 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z5970,Z1965,Z1965⟩,⟨(R (R Z2715 u100 100) u120 120),Z6905,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3830,(R Z7637 u92 92),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),Z5395,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2877 64),(R Z7042 u92 92),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4350,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z5569 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2245,Z6478,Z2245,Z2245⟩,⟨(R u64 Z3172 64),Z7140,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z758,Z4731,Z758,Z758⟩,⟨(R Z1764 u100 100),(R (R Z5772 u48 48) u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2438,(R Z6738 u94 94),Z2438,Z2438⟩,⟨Z3472,Z7279,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3712,Z7492,(R u68 Z168 68)⟩,⟨Z1076,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1076,Z1076⟩,⟨Z1986,Z6034,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z6929,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,Z7683,(R u1 Z392 1)⟩,⟨Z1304,Z5411,Z1304,Z1304⟩,⟨Z2149,Z6278,Z2149,Z2149⟩,⟨(R u121 Z2941 121),Z7068,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R (R Z4528 u48 48) u112 112),Z619,Z619⟩,⟨(R u15 Z1565 15),(R Z5668 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2300,(R Z6537 u94 94),Z2300,Z2300⟩,⟨(R u64 Z3265 64),(R Z7192 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z879,Z5083,Z879,Z879⟩,⟨Z1817,(R Z5813 u120 120),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6773,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3524,(R Z7321 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7386,(R u1 Z18 1)⟩,⟨Z935,Z5137,Z935,Z935⟩,⟨(R u117 Z1905 117),(R (R Z5846 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2635,(R Z6830 u92 92),Z2635,Z2635⟩⟩,⟨⟨Z244,Z3749,Z7554,Z244⟩,⟨Z1125,(R Z5312 u87 87),Z1125,Z1125⟩,⟨Z2023,Z6110,Z2023,Z2023⟩,⟨(R u53 Z2759 53),Z6974,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4216 u87 87),(R Z7745 u94 94),(R Z465 u14 14)⟩,⟨Z1364,(R (R Z5491 u48 48) u112 112),Z1364,Z1364⟩,⟨(R Z2187 u122 122),Z6366,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3011 57),Z7101,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5705,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2353,Z6614,Z2353,Z2353⟩,⟨Z3355,(R Z7228 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,Z7432,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1945,Z5866,Z1945,Z1945⟩,⟨Z2678,Z6885,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3794,(R Z7593 u94 94),Z304⟩,⟨Z1205,Z5371,Z1205,Z1205⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u53 Z2810 53),Z7006,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z529,(R (R Z4287 u48 48) u112 112),Z529,Z529⟩,⟨(R Z1420 u32 32),(R Z5538 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z7123 u92 92),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4680 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1735,(R Z5748 u120 120),Z1735,Z1735⟩,⟨(R Z2395 u112 112),Z6702,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3418,(R Z7251 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3677,Z7465,(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R Z5224 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1969,(R Z5986 u92 92),Z1969,Z1969⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R Z7641 u92 92),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2916 57),Z7047,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4394 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z5574,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2268 u48 48),(R (R Z6494 u92 92) u94 94),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7167,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z811,(R (R (R Z5066 u48 48) u87 87) u112 112),Z811,Z811⟩,⟨Z1787,(R Z5785 u120 120),Z1787,Z1787⟩,⟨(R Z2448 u112 112),Z6745,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3721,Z7504,Z175⟩,⟨Z1088,(R Z5283 u87 87),Z1088,Z1088⟩,⟨Z2001,Z6050,Z2001,Z2001⟩,⟨(R u117 Z2742 117),(R Z6936 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R (R Z7691 u92 92) u94 94),(R u65 Z415 65)⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7072 u94 94),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4563 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1569 15),(R (R Z5680 u48 48) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2319,(R Z6545 u94 94),Z2319,Z2319⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7199,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z888,Z5090,Z888,Z888⟩,⟨(R u4 Z1828 4),(R (R Z5820 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,(R Z6783 u94 94),Z2576,Z2576⟩,⟨Z3534,Z7335,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z7400 u92 92),(R u65 Z25 65)⟩,⟨Z942,Z5146,Z942,Z942⟩,⟨(R u117 Z1913 117),(R (R Z5850 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2649,(R Z6837 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R Z254 u14 14),Z3776,Z7572,(R Z254 u14 14)⟩,⟨Z1134,(R Z5323 u120 120),Z1134,Z1134⟩,⟨Z2027,(R Z6126 u92 92),Z2027,Z2027⟩,⟨(R u53 Z2763 53),Z6980,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z476,(R Z4236 u87 87),(R Z7763 u94 94),Z476⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨Z2195,Z6382,Z2195,Z2195⟩,⟨(R u57 Z3015 57),(R Z7107 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4662 u48 48) u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5713 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6634,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3373,Z7234,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R Z7439 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z5185,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R Z5914 u94 94),Z1954,Z1954⟩,⟨Z2683,(R Z6891 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3800,Z7599,(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 Z1222 96),(R Z5378 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6186,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2820 53),Z7025,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z543,Z4294,Z543,Z543⟩,⟨Z1453,(R Z5555 u120 120),Z1453,Z1453⟩,⟨Z2230,(R Z6450 u92 92),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7130 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4706,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1743,(R Z5757 u120 120),Z1743,Z1743⟩,⟨(R u15 Z2414 15),(R Z6721 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3462,(R Z7255 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3686,Z7474,(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),(R (R Z5231 u87 87) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z6915,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,Z7661,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6238,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4407 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R Z5582 u120 120),Z1507,Z1507⟩,⟨Z2284,(R Z6510 u92 92),Z2284,Z2284⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z7178 u94 94),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z5074,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R (R Z5797 u48 48) u112 112),Z1802,Z1802⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6753 u92 92),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3495,(R Z7297 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3727,(R Z7513 u92 92),(R u1 Z186 1)⟩,⟨Z1098,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1098,Z1098⟩,⟨Z2007,(R Z6062 u94 94),Z2007,Z2007⟩,⟨(R u117 Z2747 117),Z6943,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R (R Z7695 u92 92) u94 94),(R u65 Z424 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5447 u48 48) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2164,Z6318,Z2164,Z2164⟩,⟨(R u57 Z2950 57),Z7079,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4596 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1573 15),(R (R Z5688 u48 48) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2325,(R Z6552 u94 94),Z2325,Z2325⟩,⟨Z3319,Z7206,Z3319,Z3319⟩⟩,⟨⟨Z901,Z5104,Z901,Z901⟩,⟨(R u4 Z1836 4),Z5827,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2598,(R Z6796 u94 94),Z2598,Z2598⟩,⟨Z3542,Z7341,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R Z7353 u94 94),(R u1 Z8 1)⟩,⟨Z913,Z5114,Z913,Z913⟩,⟨(R u53 Z1879 53),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2608 u122 122),(R Z6818 u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R Z7523 u94 94),(R u65 Z212 65)⟩,⟨Z1108,(R Z5301 u87 87),Z1108,Z1108⟩,⟨Z2012,Z6082,Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z6959,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z4128,(R Z7720 u92 92),Z436⟩,⟨Z1347,Z5468,Z1347,Z1347⟩,⟨Z2173,Z6338,Z2173,Z2173⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4632,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5693,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2336,(R Z6562 u94 94),Z2336,Z2336⟩,⟨Z3335,Z7218,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7414,(R u65 Z30 65)⟩,⟨(R Z966 u87 87),Z5163,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1929,Z5856,Z1929,Z1929⟩,⟨(R Z2665 u123 123),Z6852,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z269 78),Z3784,(R Z7579 u92 92),(R u78 Z269 78)⟩,⟨Z1153,(R Z5336 u120 120),Z1153,Z1153⟩,⟨Z2033,Z6138,Z2033,Z2033⟩,⟨(R u117 Z2788 117),(R Z6989 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z493,(R Z4252 u87 87),Z7804,Z493⟩,⟨(R (R Z1392 u92 92) u123 123),Z5507,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2210,(R Z6406 u92 92),Z2210,Z2210⟩,⟨(R u64 Z3070 64),Z7114,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4667 u48 48) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),(R (R Z5733 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2382,Z6662,Z2382,Z2382⟩,⟨Z3382,(R Z7242 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,(R Z7449 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5199 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨Z2701,Z6901,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z341 4),Z3808,Z7627,(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6196 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z7039,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4342 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5566 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2240 u123 123),Z6466,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3158,(R Z7135 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z729 15),Z4726,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1761 u100 100),(R (R Z5769 u48 48) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u15 Z2419 15),Z6733,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3469,Z7266,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,Z7483,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z6018,Z1982,Z1982⟩,⟨(R u53 Z2735 53),Z6925,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,Z7676,(R u68 Z379 68)⟩,⟨Z1300,(R Z5408 u120 120),Z1300,Z1300⟩,⟨Z2140,Z6266,Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z7062,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5659 u120 120),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6533 u94 94),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7186,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z859,Z5080,Z859,Z859⟩,⟨(R Z1814 u100 100),(R Z5807 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6761,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3505,(R Z7310 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7364,(R u1 Z13 1)⟩,⟨Z917,(R (R Z5131 u48 48) u112 112),Z917,Z917⟩,⟨(R u53 Z1891 53),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2622,Z6826,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R Z7528 u94 94),(R u65 Z219 65)⟩,⟨Z1121,(R (R Z5308 u87 87) u120 120),Z1121,Z1121⟩,⟨Z2018,Z6094,Z2018,Z2018⟩,⟨(R u53 Z2756 53),Z6965,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4186,(R Z7737 u94 94),(R Z461 u14 14)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨(R Z2183 u122 122),(R Z6358 u92 92),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3002 57),(R Z7096 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4654 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5699,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2346,Z6602,Z2346,Z2346⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,Z7421,(R u65 Z34 65)⟩,⟨Z970,Z5171,Z970,Z970⟩,⟨Z1937,(R Z5863 u120 120),Z1937,Z1937⟩,⟨Z2670,Z6872,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z289 15),Z3791,(R Z7586 u92 92),(R u15 Z289 15)⟩,⟨Z1185,Z5364,Z1185,Z1185⟩,⟨Z2042,Z6154,Z2042,Z2042⟩,⟨(R u53 Z2807 53),(R Z6997 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4276,Z7840,(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),Z5531,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z7119 u92 92),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4671 u48 48) u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1726,(R (R Z5737 u48 48) u112 112),Z1726,Z1726⟩,⟨(R u78 Z2392 78),Z6682,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3413,(R Z7248 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,Z7459,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R Z2716 u100 100),(R Z6906 u92 92),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R Z7638 u92 92),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5396,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6210,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z7043 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z560 4),Z4352,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1490,(R (R Z5570 u48 48) u112 112),Z1490,Z1490⟩,⟨(R Z2264 u48 48),Z6482,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u64 Z3173 64),Z7143,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5057 u87 87),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1765,(R (R Z5773 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2439,Z6740,Z2439,Z2439⟩,⟨Z3473,Z7280,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,Z7498,(R u68 Z169 68)⟩,⟨Z1082,(R (R Z5273 u87 87) u120 120),Z1082,Z1082⟩,⟨Z1990,Z6038,Z1990,Z1990⟩,⟨(R u117 Z2739 117),Z6933,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3879,Z7685,(R u1 Z395 1)⟩,⟨Z1305,(R Z5412 u120 120),Z1305,Z1305⟩,⟨Z2151,Z6286,Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z7069,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4536,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,Z5671,Z1566,Z1566⟩,⟨Z2304,(R Z6538 u94 94),Z2304,Z2304⟩,⟨(R u64 Z3266 64),Z7194,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z882,(R Z5084 u120 120),Z882,Z882⟩,⟨(R u4 Z1822 4),(R (R Z5817 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6780,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,Z7329,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7392,(R u65 Z20 65)⟩,⟨Z938,(R (R Z5141 u48 48) u112 112),Z938,Z938⟩,⟨(R u117 Z1907 117),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2639,(R Z6833 u92 92),Z2639,Z2639⟩⟩,⟨⟨(R Z249 u14 14),Z3756,(R Z7567 u92 92),(R Z249 u14 14)⟩,⟨(R Z1126 u94 94),Z5317,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u53 Z2760 53),Z6976,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4224 u87 87),(R Z7746 u94 94),(R Z466 u14 14)⟩,⟨Z1367,(R (R Z5492 u48 48) u112 112),Z1367,Z1367⟩,⟨(R Z2188 u122 122),Z6370,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3012 57),Z7103,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z4659 u48 48) u112 112) u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1659,Z5706,Z1659,Z1659⟩,⟨Z2354,Z6618,Z2354,Z2354⟩,⟨Z3357,Z7230,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3629,(R (R Z7434 u92 92) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5175 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,Z5867,Z1949,Z1949⟩,⟨Z2679,Z6886,Z2679,Z2679⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3795,(R Z7594 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1207 u32 32),Z5374,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2055 u48 48),Z6174,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2817 53),Z7007,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z535,(R (R Z4288 u48 48) u112 112),Z535,Z535⟩,⟨Z1447,(R (R Z5544 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7124 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4690,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1736,(R Z5749 u120 120),Z1736,Z1736⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3420,(R Z7252 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3682,Z7466,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5225 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R Z5989 u94 94),Z1970,Z1970⟩,⟨(R u53 Z2724 53),Z6911,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,(R Z7646 u94 94),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R (R Z5400 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6221,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2917 57),Z7048,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4396 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5576,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2271,(R Z6498 u92 92),Z2271,Z2271⟩,⟨(R (R (R Z3206 u94 94) u122 122) u128 128),Z7173,(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5069 u87 87) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5788,Z1788,Z1788⟩,⟨(R (R Z2449 u79 79) u112 112),Z6746,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3489,Z7290,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3722,Z7506,(R u1 Z176 1)⟩,⟨Z1090,(R Z5284 u87 87),Z1090,Z1090⟩,⟨Z2002,Z6054,Z2002,Z2002⟩,⟨(R u117 Z2743 117),Z6939,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R (R Z7692 u92 92) u94 94),(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5417,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2157,(R Z6306 u92 92),Z2157,Z2157⟩,⟨(R u57 Z2947 57),Z7074,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4564 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1570 15),Z5685,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2320,(R Z6546 u94 94),Z2320,Z2320⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z7200,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨Z895,Z5092,Z895,Z895⟩,⟨(R u4 Z1831 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z6787,Z2581,Z2581⟩,⟨Z3538,Z7337,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R Z7401 u94 94),(R u65 Z26 65)⟩,⟨Z945,Z5148,Z945,Z945⟩,⟨(R u117 Z1914 117),(R (R Z5851 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,(R Z6839 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z262 78),Z3778,Z7574,(R u78 Z262 78)⟩,⟨Z1135,Z5325,Z1135,Z1135⟩,⟨Z2028,(R Z6129 u94 94),Z2028,Z2028⟩,⟨(R u117 Z2784 117),(R (R Z6982 u92 92) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4240 u87 87) u120 120),Z7777,(R u78 Z478 78)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨Z2196,Z6386,Z2196,Z2196⟩,⟨Z3052,(R Z7108 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4663 u48 48) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1692 65),(R (R Z5718 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6642,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R Z7441 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z5188 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z5923,Z1955,Z1955⟩,⟨Z2690,Z6893,Z2690,Z2690⟩⟩,⟨⟨Z334,Z3801,Z7600,Z334⟩,⟨(R (R Z1231 u87 87) u120 120),Z5379,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6190 u92 92),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u53 Z2821 53),Z7031,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4296,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1469,Z5557,Z1469,Z1469⟩,⟨Z2233,(R Z6453 u94 94),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7131 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4708,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1744,(R (R Z5761 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2415,Z6725,Z2415,Z2415⟩,⟨Z3463,Z7260,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,Z7475,(R u4 Z157 4)⟩,⟨Z1044,(R Z5233 u87 87),Z1044,Z1044⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6917,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,Z7663,(R u68 Z372 68)⟩,⟨Z1282,(R Z5404 u120 120),Z1282,Z1282⟩,⟨(R u121 Z2126 121),Z6246,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z7055,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4486 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R Z5583 u120 120),Z1509,Z1509⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6514 u92 92),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),Z5076,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1803,Z1803⟩,⟨Z2507,(R Z6754 u94 94),Z2507,Z2507⟩,⟨Z3496,Z7301,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3729,(R Z7514 u92 92),(R u65 Z202 65)⟩,⟨Z1100,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1100,Z1100⟩,⟨Z2008,Z6070,Z2008,Z2008⟩,⟨(R u117 Z2748 117),Z6944,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3888,(R Z7701 u92 92),(R u65 Z427 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5449,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2166,Z6322,Z2166,Z2166⟩,⟨(R u57 Z2951 57),Z7080,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4616,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1580 96),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2328,(R Z6553 u94 94),Z2328,Z2328⟩,⟨Z3321,Z7209,Z3321,Z3321⟩⟩,⟨⟨Z903,Z5105,Z903,Z903⟩,⟨(R u4 Z1837 4),Z5830,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2599,Z6800,Z2599,Z2599⟩,⟨Z3543,(R (R Z7343 u92 92) u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R Z7356 u94 94),(R u1 Z9 1)⟩,⟨Z914,Z5127,Z914,Z914⟩,⟨(R u53 Z1883 53),(R (R Z5840 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2610 u122 122),Z6821,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R Z7525 u94 94),(R u65 Z213 65)⟩,⟨Z1114,(R (R Z5303 u87 87) u120 120),Z1114,Z1114⟩,⟨Z2013,Z6085,Z2013,Z2013⟩,⟨Z2753,(R Z6960 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z440,(R (R Z4162 u48 48) u112 112),(R Z7723 u92 92),Z440⟩,⟨Z1348,Z5472,Z1348,Z1348⟩,⟨Z2175,Z6342,Z2175,Z2175⟩,⟨(R u57 Z2956 57),Z7089,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4644,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1640 96),(R Z5694 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2342,Z6570,Z2342,Z2342⟩,⟨Z3337,Z7219,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7415,(R u65 Z31 65)⟩,⟨Z967,(R (R Z5165 u48 48) u112 112),Z967,Z967⟩,⟨Z1931,(R Z5859 u120 120),Z1931,Z1931⟩,⟨Z2666,Z6854,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z274 78),Z3786,(R Z7582 u92 92),(R u78 Z274 78)⟩,⟨Z1154,Z5339,Z1154,Z1154⟩,⟨Z2034,Z6142,Z2034,Z2034⟩,⟨(R u117 Z2789 117),(R Z6990 u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4254,Z7812,(R u15 Z499 15)⟩,⟨(R Z1393 u123 123),(R (R Z5525 u48 48) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2212,(R Z6409 u94 94),Z2212,Z2212⟩,⟨(R u64 Z3071 64),Z7115,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4668 u48 48) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1706,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1706,Z1706⟩,⟨(R u78 Z2383 78),Z6666,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3384,(R Z7244 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,(R Z7450 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨Z2707,Z6902,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z345 4),Z3809,(R (R Z7633 u92 92) u94 94),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R (R Z5390 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z6197,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,Z7040,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4344 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,(R (R Z5567 u48 48) u112 112),Z1484,Z1484⟩,⟨(R Z2241 u123 123),Z6470,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u64 Z3170 64),Z7138,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4728,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5770 u48 48) u112 112) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u15 Z2420 15),Z6734,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3470,Z7268,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3707,Z7486,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5263 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨(R u53 Z2736 53),Z6926,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3876,Z7680,Z387⟩,⟨Z1301,Z5409,Z1301,Z1301⟩,⟨Z2143,Z6270,Z2143,Z2143⟩,⟨(R u121 Z2939 121),Z7065,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4524,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨Z2295,(R Z6535 u94 94),Z2295,Z2295⟩,⟨(R (R Z3260 u123 123) u128 128),Z7190,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z864,(R (R Z5081 u48 48) u112 112),Z864,Z864⟩,⟨(R Z1815 u100 100),Z5809,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6767,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3506,Z7317,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,Z7384,(R u1 Z14 1)⟩,⟨Z922,Z5133,Z922,Z922⟩,⟨(R u117 Z1900 117),(R (R Z5844 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,Z6827,Z2623,Z2623⟩⟩,⟨⟨Z225,Z3743,Z7535,Z225⟩,⟨(R Z1123 u94 94),(R (R Z5309 u87 87) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2021,Z6102,Z2021,Z2021⟩,⟨(R u53 Z2757 53),(R Z6971 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4188,(R Z7738 u94 94),(R Z462 u14 14)⟩,⟨Z1359,(R (R Z5488 u48 48) u112 112),Z1359,Z1359⟩,⟨(R Z2185 u122 122),(R Z6361 u94 94),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3003 57),(R Z7097 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4656 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5703 u120 120),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2347,Z6606,Z2347,Z2347⟩,⟨Z3352,Z7225,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,(R Z7423 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5172 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,(R Z5864 u120 120),Z1939,Z1939⟩,⟨Z2671,Z6878,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z296 15),Z3792,(R Z7588 u94 94),(R u15 Z296 15)⟩,⟨Z1186,(R (R Z5366 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2046,Z6158,Z2046,Z2046⟩,⟨(R u53 Z2808 53),(R Z6998 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z517,(R (R Z4285 u48 48) u112 112),Z517,Z517⟩,⟨Z1418,(R (R Z5535 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z7120 u92 92),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4672 u48 48) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R u78 Z2393 78),Z6692,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3415,(R Z7249 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3674,Z7461,(R u4 Z150 4)⟩,⟨Z1023,(R Z5220 u87 87),Z1023,Z1023⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z6907 u94 94),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R Z7639 u92 92),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R (R Z5397 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6213,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2879 64),Z7044,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4368,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),(R (R Z5571 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2266,Z6486,Z2266,Z2266⟩,⟨(R u64 Z3174 64),Z7160,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5061 u87 87),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1777,Z5782,Z1777,Z1777⟩,⟨Z2441,Z6742,Z2441,Z2441⟩,⟨Z3475,Z7281,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3718,(R Z7501 u92 92),(R u68 Z171 68)⟩,⟨Z1084,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1084,Z1084⟩,⟨Z1995,Z6042,Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6934,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,(R (R Z7688 u92 92) u94 94),(R u1 Z396 1)⟩,⟨Z1310,(R Z5413 u120 120),Z1310,Z1310⟩,⟨Z2152,Z6294,Z2152,Z2152⟩,⟨(R u121 Z2943 121),Z7070,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4546,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1567 15),(R (R Z5673 u48 48) u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2316,(R Z6541 u94 94),Z2316,Z2316⟩,⟨(R u64 Z3269 64),Z7196,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z885,Z5086,Z885,Z885⟩,⟨(R u4 Z1825 4),(R (R Z5818 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,Z6781,Z2560,Z2560⟩,⟨Z3530,(R Z7332 u92 92),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7395,(R u65 Z21 65)⟩,⟨Z940,Z5142,Z940,Z940⟩,⟨(R u117 Z1909 117),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R Z6835 u92 92),Z2645,Z2645⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7568 u94 94),(R Z250 u14 14)⟩,⟨(R Z1127 u94 94),(R (R Z5320 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u53 Z2761 53),Z6977,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4226 u48 48) u87 87) u112 112),(R Z7756 u94 94),(R u78 Z472 78)⟩,⟨Z1378,(R (R Z5493 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7104,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z4660 u48 48) u112 112) u120 120),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2356,Z6622,Z2356,Z2356⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R Z7436 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5176 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,⟨Z2680,Z6889,Z2680,Z2680⟩⟩,⟨⟨(R Z329 u79 79),Z3797,(R Z7595 u94 94),(R Z329 u79 79)⟩,⟨(R Z1208 u32 32),(R (R Z5375 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2056 u48 48),Z6178,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2818 53),Z7010,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4290,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1448,(R Z5547 u120 120),Z1448,Z1448⟩,⟨Z2224,Z6438,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7126 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4696 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1737,(R (R Z5754 u48 48) u112 112),Z1737,Z1737⟩,⟨Z2412,Z6719,Z2412,Z2412⟩,⟨Z3422,(R Z7253 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,Z7468,(R u4 Z154 4)⟩,⟨(R u53 Z1036 53),(R Z5227 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1971,(R Z5990 u94 94),Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z6913,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R Z7649 u94 94),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),(R (R Z5401 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z6226,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7050,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4404,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R Z5577 u120 120),Z1499,Z1499⟩,⟨Z2272,(R Z6502 u92 92),Z2272,Z2272⟩,⟨(R (R (R Z3207 u94 94) u122 122) u128 128),Z7176,(R (R (R Z3207 u94 94) u122 122) u128 128),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨Z833,(R Z5071 u87 87),Z833,Z833⟩,⟨Z1789,(R (R Z5789 u48 48) u112 112),Z1789,Z1789⟩,⟨(R (R Z2450 u79 79) u112 112),Z6749,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3725,Z7509,(R u1 Z180 1)⟩,⟨Z1091,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1091,Z1091⟩,⟨Z2003,(R Z6058 u92 92),Z2003,Z2003⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R (R Z7693 u92 92) u94 94),(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5424 u48 48) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2161,(R Z6309 u94 94),Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z7076,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4572,Z644,Z644⟩,⟨Z1571,Z5686,Z1571,Z1571⟩,⟨Z2321,(R Z6549 u94 94),Z2321,Z2321⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z7204 u92 92),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z897,(R (R Z5095 u48 48) u112 112),Z897,Z897⟩,⟨(R u4 Z1833 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z6790,Z2582,Z2582⟩,⟨Z3539,Z7338,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3587,Z7405,(R u65 Z27 65)⟩,⟨Z952,(R (R Z5150 u48 48) u112 112),Z952,Z952⟩,⟨(R u117 Z1917 117),(R (R Z5852 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2660 u123 123),(R Z6842 u94 94),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z263 78),Z3780,Z7575,(R u78 Z263 78)⟩,⟨Z1137,Z5329,Z1137,Z1137⟩,⟨Z2029,(R Z6130 u94 94),Z2029,Z2029⟩,⟨(R u117 Z2785 117),(R Z6983 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4244 u87 87),Z7784,(R u78 Z479 78)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5502,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2198,Z6390,Z2198,Z2198⟩,⟨Z3061,Z7110,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4664 u48 48) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1694 65),Z5723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2379,Z6646,Z2379,Z2379⟩,⟨Z3376,Z7236,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3639,(R Z7442 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5189 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z5931,Z1957,Z1957⟩,⟨Z2691,Z6895,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z335 4),Z3803,Z7601,(R u4 Z335 4)⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6193 u94 94),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u53 Z2822 53),Z7034,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4300 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1470,(R (R Z5559 u48 48) u112 112),Z1470,Z1470⟩,⟨(R Z2236 u123 123),(R Z6454 u94 94),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7132 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4713 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1746,Z5762,Z1746,Z1746⟩,⟨(R u15 Z2416 15),Z6728,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3464,Z7261,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,Z7476,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z5234 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z6920,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,Z7667,(R u68 Z373 68)⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z6253 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z7056,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4488 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,Z5584,Z1518,Z1518⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6518 u92 92),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3237,Z7182,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z849 65),Z5077,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z5799 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6755,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,Z7303,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3730,(R Z7516 u92 92),(R u65 Z206 65)⟩,⟨Z1101,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1101,Z1101⟩,⟨Z2009,Z6074,Z2009,Z2009⟩,⟨(R u117 Z2749 117),(R Z6949 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3891,(R Z7707 u92 92),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z5457 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2167,Z6326,Z2167,Z2167⟩,⟨(R u57 Z2952 57),Z7083,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4622 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1583 96),(R (R Z5690 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2330,(R Z6554 u94 94),Z2330,Z2330⟩,⟨Z3323,Z7215,Z3323,Z3323⟩⟩,⟨⟨Z905,(R (R Z5108 u48 48) u112 112),Z905,Z905⟩,⟨(R u4 Z1838 4),(R Z5833 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2602,Z6803,Z2602,Z2602⟩,⟨Z3546,(R Z7344 u92 92),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R Z7359 u94 94),(R u1 Z11 1)⟩,⟨Z915,Z5128,Z915,Z915⟩,⟨(R u53 Z1885 53),(R (R Z5841 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2611 u122 122),Z6823,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R Z7526 u94 94),(R u65 Z214 65)⟩,⟨Z1115,(R Z5306 u87 87),Z1115,Z1115⟩,⟨Z2014,Z6086,Z2014,Z2014⟩,⟨(R u53 Z2754 53),(R Z6961 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z450,Z4172,(R Z7727 u92 92),Z450⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R u57 Z3000 57),Z7091,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4650 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5695,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2344,Z6578,Z2344,Z2344⟩,⟨Z3339,Z7220,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7417,(R u65 Z32 65)⟩,⟨(R Z968 u87 87),Z5167,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1933,Z5860,Z1933,Z1933⟩,⟨Z2667,Z6870,Z2667,Z2667⟩⟩,⟨⟨Z277,Z3787,(R Z7584 u92 92),Z277⟩,⟨Z1155,(R (R Z5356 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2036,Z6146,Z2036,Z2036⟩,⟨(R Z2805 u120 120),(R Z6992 u94 94),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u15 Z500 15),Z4256,Z7837,(R u15 Z500 15)⟩,⟨Z1398,(R Z5528 u120 120),Z1398,Z1398⟩,⟨Z2214,(R Z6410 u94 94),Z2214,Z2214⟩,⟨Z3072,Z7116,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4669 u48 48) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1712,(R (R Z5735 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u78 Z2384 78),Z6674,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3385,(R Z7245 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,Z7455,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5204 u87 87) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z5966,Z1964,Z1964⟩,⟨(R (R Z2713 u100 100) u120 120),Z6904,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R Z7635 u92 92),(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),Z5392,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z6202,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2876 64),Z7041,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4346,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1485,Z1485⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨(R u64 Z3171 64),Z7139,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4730,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1763,(R (R Z5771 u48 48) u112 112),Z1763,Z1763⟩,⟨(R u15 Z2421 15),Z6736,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3471,Z7269,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,(R Z7491 u94 94),(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),(R (R Z5264 u87 87) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1985,Z6030,Z1985,Z1985⟩,⟨(R u117 Z2737 117),Z6928,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,Z7682,(R u1 Z389 1)⟩,⟨Z1302,Z5410,Z1302,Z1302⟩,⟨Z2147,Z6274,Z2147,Z2147⟩,⟨(R u121 Z2940 121),Z7066,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R (R Z4526 u48 48) u112 112),Z618,Z618⟩,⟨Z1564,(R (R Z5665 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2299,(R Z6536 u94 94),Z2299,Z2299⟩,⟨(R Z3263 u123 123),(R Z7191 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z877,Z5082,Z877,Z877⟩,⟨(R Z1816 u100 100),(R Z5812 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6770,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3522,Z7320,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,Z7385,(R u1 Z15 1)⟩,⟨Z930,Z5136,Z930,Z930⟩,⟨(R u117 Z1903 117),(R (R Z5845 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,(R (R Z6829 u92 92) u94 94),Z2634,Z2634⟩⟩,⟨⟨Z228,Z3746,Z7536,Z228⟩,⟨(R Z1124 u94 94),(R Z5311 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2022,Z6106,Z2022,Z2022⟩,⟨(R u53 Z2758 53),(R Z6972 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z464,(R Z4192 u87 87),(R Z7744 u94 94),Z464⟩,⟨Z1363,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1363,Z1363⟩,⟨(R Z2186 u122 122),(R Z6362 u94 94),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3010 57),Z7098,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4657 u48 48) u112 112) u120 120),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5704 u120 120),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨Z3353,(R Z7227 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7428,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5173 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1942,(R Z5865 u120 120),Z1942,Z1942⟩,⟨Z2677,Z6884,Z2677,Z2677⟩⟩,⟨⟨(R u15 Z301 15),Z3793,(R Z7590 u94 94),(R u15 Z301 15)⟩,⟨(R Z1203 u32 32),(R Z5369 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u48 48),Z6162,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2809 53),Z7003,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z523,(R (R Z4286 u48 48) u112 112),Z523,Z523⟩,⟨(R Z1419 u32 32),Z5536,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z7122 u92 92),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨(R u15 Z716 15),Z4674,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨(R u78 Z2394 78),Z6694,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3417,(R Z7250 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3675,Z7462,(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),(R Z5221 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R (R Z2718 u100 100) u120 120),Z6908,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R Z7640 u92 92),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R (R Z5398 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6214,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2914 57),Z7045,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4393 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),(R Z5573 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2267 u48 48),(R (R Z6493 u92 92) u94 94),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3183,Z7161,Z3183,Z3183⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5063 u87 87),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1782,(R Z5783 u120 120),Z1782,Z1782⟩,⟨Z2444,Z6744,Z2444,Z2444⟩,⟨Z3477,Z7284,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3719,(R Z7502 u94 94),(R (R u68 Z174 68) u100 100)⟩,⟨Z1087,(R (R Z5281 u87 87) u120 120),Z1087,Z1087⟩,⟨Z1998,Z6046,Z1998,Z1998⟩,⟨(R u117 Z2741 117),(R Z6935 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R (R Z7690 u92 92) u94 94),(R u1 Z398 1)⟩,⟨Z1313,(R Z5414 u120 120),Z1313,Z1313⟩,⟨Z2154,Z6298,Z2154,Z2154⟩,⟨(R u121 Z2944 121),(R Z7071 u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4548,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1568,(R Z5676 u120 120),Z1568,Z1568⟩,⟨Z2318,(R Z6542 u94 94),Z2318,Z2318⟩,⟨(R u64 Z3275 64),Z7198,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z887,Z5087,Z887,Z887⟩,⟨(R u4 Z1827 4),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2573,(R Z6782 u92 92),Z2573,Z2573⟩,⟨Z3531,(R Z7333 u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,Z7399,(R u65 Z24 65)⟩,⟨Z941,Z5143,Z941,Z941⟩,⟨(R u117 Z1911 117),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2646,(R Z6836 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R Z253 u14 14),Z3775,Z7569,(R Z253 u14 14)⟩,⟨(R Z1128 u94 94),Z5321,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2026,Z6122,Z2026,Z2026⟩,⟨(R u53 Z2762 53),Z6978,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z7761 u94 94),(R u78 Z473 78)⟩,⟨Z1379,Z5494,Z1379,Z1379⟩,⟨Z2194,Z6378,Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z7105,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4661 u48 48) u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1680,(R (R Z5710 u48 48) u112 112),Z1680,Z1680⟩,⟨Z2365,Z6630,Z2365,Z2365⟩,⟨Z3372,Z7233,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,(R Z7438 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5177 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,(R Z5871 u120 120),Z1952,Z1952⟩,⟨Z2681,(R Z6890 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3799,Z7598,(R (R Z332 u79 79) u87 87)⟩,⟨(R u96 Z1219 96),Z5376,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,Z6182,Z2060,Z2060⟩,⟨(R u53 Z2819 53),Z7023,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4292,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,(R (R Z5552 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2228,Z6442,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7128 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4704,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1738,Z5755,Z1738,Z1738⟩,⟨Z2413,(R Z6720 u92 92),Z2413,Z2413⟩,⟨Z3424,(R Z7254 u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3684,Z7471,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,Z5994,Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6914,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,Z7656,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z5402 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6234,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7051,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4405 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R Z5581 u120 120),Z1505,Z1505⟩,⟨Z2278,(R Z6506 u92 92),Z2278,Z2278⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7177 u92 92),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5073,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z5796 u48 48) u112 112),Z1791,Z1791⟩,⟨(R (R Z2451 u79 79) u112 112),Z6752,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3493,(R Z7296 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3726,(R (R Z7512 u92 92) u94 94),(R u1 Z181 1)⟩,⟨Z1093,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1093,Z1093⟩,⟨Z2004,(R Z6061 u94 94),Z2004,Z2004⟩,⟨(R u117 Z2745 117),Z6942,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R (R Z7694 u92 92) u94 94),(R u65 Z422 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5429,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2163,(R Z6310 u94 94),Z2163,Z2163⟩,⟨(R u57 Z2949 57),Z7077,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z645,(R (R Z4594 u48 48) u112 112),Z645,Z645⟩,⟨(R u15 Z1572 15),(R (R Z5687 u48 48) u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2323,(R Z6550 u94 94),Z2323,Z2323⟩,⟨Z3317,(R Z7205 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z899,Z5100,Z899,Z899⟩,⟨(R u4 Z1834 4),Z5823,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,Z6794,Z2585,Z2585⟩,⟨Z3540,Z7339,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7412 u92 92),(R u65 Z28 65)⟩,⟨Z958,(R Z5153 u120 120),Z958,Z958⟩,⟨Z1919,Z5854,Z1919,Z1919⟩,⟨(R Z2661 u123 123),(R Z6845 u94 94),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z264,Z3782,Z7576,Z264⟩,⟨Z1146,Z5330,Z1146,Z1146⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R Z6986 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4248 u87 87),Z7787,(R u78 Z485 78)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5504 u120 120),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨Z3068,Z7111,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4665 u48 48) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1698 65),(R (R Z5725 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2380,Z6654,Z2380,Z2380⟩,⟨Z3378,(R (R Z7238 u92 92) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,(R Z7444 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z5192,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5947,Z1959,Z1959⟩,⟨Z2694,Z6897,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z339 4),Z3805,Z7603,(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5383 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6194 u94 94),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2843 117),Z7037,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4308,Z546,Z546⟩,⟨Z1471,Z5564,Z1471,Z1471⟩,⟨(R Z2238 u123 123),Z6458,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7133 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4715 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1755,(R Z5764 u120 120),Z1755,Z1755⟩,⟨(R u15 Z2417 15),Z6729,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3465,Z7262,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,Z7477,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z6921 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3873,Z7674,(R u68 Z377 68)⟩,⟨Z1294,Z5406,Z1294,Z1294⟩,⟨Z2131,(R Z6254 u94 94),Z2131,Z2131⟩,⟨(R u57 Z2927 57),(R Z7057 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4509,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5586,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2292 u100 100),(R Z6522 u92 92),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3257,Z7184,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),Z5078,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5800 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6758,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,Z7304,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3732,(R Z7518 u92 92),(R u65 Z207 65)⟩,⟨Z1103,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1103,Z1103⟩,⟨Z2010,Z6078,Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z6953,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4126,(R Z7708 u92 92),(R u65 Z430 65)⟩,⟨Z1343,Z5462,Z1343,Z1343⟩,⟨Z2169,Z6330,Z2169,Z2169⟩,⟨(R u57 Z2953 57),(R Z7085 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4624 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1586 96),(R (R Z5691 u48 48) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2332,(R Z6557 u94 94),Z2332,Z2332⟩,⟨Z3325,(R Z7216 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z908,(R Z5111 u120 120),Z908,Z908⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨Z2605,(R Z6808 u94 94),Z2605,Z2605⟩,⟨Z3548,(R Z7350 u92 92),Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36807 ok36807)
