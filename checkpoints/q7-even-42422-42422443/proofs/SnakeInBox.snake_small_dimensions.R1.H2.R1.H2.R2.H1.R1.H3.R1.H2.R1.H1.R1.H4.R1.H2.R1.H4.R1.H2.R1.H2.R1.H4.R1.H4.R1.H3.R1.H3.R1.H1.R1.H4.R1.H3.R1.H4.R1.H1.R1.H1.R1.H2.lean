import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s22334 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126450683084807) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8456732768) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 846754799432466446) (lf 13893197963) (lf 13893197963)) (lf 8389599349)) (node (node (lf 1384601) (lf 117656200593436) (lf 1384601) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1130491477466808342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728707) (lf 738678303980027936) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 11879456909) (lf 837764097012875308) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 1044959919126413348) (lf 33538661720085) (lf 33538661720085)) (lf 8523620431) (lf 3375461)) (node (node (lf 18143888236557) (lf 102262903668794) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685025441) (lf 1044959922079203408) (lf 12685025441) (lf 12685025441)) (lf 1941707) (lf 783720902088310828))) (node (node (node (lf 1204359) (lf 126452897906790) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 1022420478901846028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301381) (lf 1044923081459761172) (lf 121510062301381) (lf 121510062301381)) (lf 66527500640313)) (node (node (lf 13624369291) (lf 774706003366477854) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 1022408385213284378) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401683) (lf 882793492458749984) (lf 5973401683) (lf 5973401683)) (lf 3211559)) (node (node (lf 83417800140907063963435012) (lf 94566456688684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135252279705766) (lf 1130517867491098672) (lf 135252279705766) (lf 135252279705766)) (lf 6510288929) (lf 3408249)) (node (node (lf 51129237020685) (lf 112158642765900) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953832472922519257092) (lf 76969974857740) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389500973) (lf 1035923580733145134))) (node (node (node (lf 1351813) (lf 94564442800156) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 1022413881966198798) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300615) (lf 882808885621522452) (lf 114912858300615) (lf 114912858300615)) (lf 3260675)) (node (node (lf 81604190059559036492267526) (lf 837756400565698590) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071953480082866318) (lf 1022407286104293408) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1108004270018969750) (lf 8560118002699601379364) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3391803)) (node (node (lf 1677910037) (lf 837768493180338228) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 1130511271226540092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 57731273252903) (lf 3441023)) (node (node (lf 17044242358287) (lf 1035941172449427534) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486173379) (lf 7674566187574735667212) (lf 127007486173379) (lf 127007486173379)) (lf 16040714415) (lf 102263507845178))) (node (node (node (lf 598033) (lf 98964368424988) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 124805575901204) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502292552) (lf 846759197478977558) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3162383)) (node (node (lf 1187857) (lf 1035914782559698974) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 1130522264463933472) (lf 1450129) (lf 1450129)) (node (lf 53332555816989) (lf 8117540273311982485564) (lf 53332555816989) (lf 53332555816989)) (lf 3178833)) (node (node (lf 972878685320454294) (lf 98964368785460) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 33538661785629) (lf 127558583386174) (lf 33538661785629) (lf 33538661785629)) (lf 66527500754985) (lf 9060728860)) (node (node (lf 87971601793166) (lf 6711672922) (lf 87971601793166) (lf 87971601793166)) (node (lf 14027399367) (lf 8117504218126684389388) (lf 14027399367) (lf 14027399367)) (lf 2056437) (lf 117656804687958)))) (node (node (node (node (lf 548871) (lf 9060712544) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 126452293894246) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 846759197344448532) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517)) (node (node (lf 1138699) (lf 8456454172) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 1022420479572934678) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832836819) (lf 747685503234785312) (lf 14832836819) (lf 14832836819)) (lf 3178785)) (node (node (lf 14027202705) (lf 963864886579478572) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 1022425978204897318) (lf 103916265447589) (lf 103916265447589)) (lf 8523571287) (lf 3506533)) (node (node (lf 33537051025429) (lf 102263038115898) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 1044959922884509788) (lf 1515697) (lf 1515697)) (lf 1958091) (lf 94566926254124))) (node (node (node (lf 1335435) (lf 8926494840) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1022425976460066828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629957) (lf 882795691481792532) (lf 130306960629957) (lf 130306960629957)) (lf 1024123)) (node (node (lf 80999653353768227677749252) (lf 6862972508620426952734) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1130506870898262042) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 990879885126254624) (lf 48934106488855) (lf 48934106488855)) (lf 3522861)) (node (node (lf 1237015) (lf 927837189206294574) (lf 1237015) (lf 1237015)) (node (lf 135251876954262) (lf 1044959919931719728) (lf 135251876954262) (lf 135251876954262)) (lf 12986944727638820388896) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 8486466157483194499150) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758963909) (lf 5903633720499123699724) (lf 13758963909) (lf 13758963909)) (lf 15906480301) (lf 95666572329006))) (node (node (node (lf 188423) (lf 810743593928343580) (lf 188423) (lf 188423)) (node (lf 3825541157) (lf 1022424877082640398) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 5903651740395191353366) (lf 131405666967695) (lf 131405666967695)) (lf 3383707)) (node (node (lf 96217938927759) (lf 927828391100006430) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215841098488869093392) (lf 1022418281220735008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 6789194543922755797030) (lf 66526426882121) (lf 66526426882121)) (lf 3277119)) (node (node (lf 2214797333) (lf 927840487741177908) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450858) (lf 1130517868296405052) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 108203214782563297027211302) (lf 94566925828124)) (node (node (lf 2080595983) (lf 117655797973078) (lf 2080595983) (lf 2080595983)) (node (lf 8486430125394151096454) (lf 738667308863750156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941713) (lf 112159112249420))) (node (node (node (lf 79791760605869320014184452) (lf 102263037575196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 124807186710548) (lf 3154485291) (lf 3154485291)) (node (lf 12396644407632502259728) (lf 8117288053041151606810) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293455)) (node (node (lf 5435957263) (lf 1035914782559731742) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 1022408385884373028) (lf 12148170915) (lf 12148170915)) (lf 68725987057741) (lf 3342673)) (node (node (lf 50031738724379) (lf 98964503199796) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1022435875822960708) (lf 12685107381) (lf 12685107381)) (lf 15638257833) (lf 927828393717252126)) (node (node (lf 53328528793629) (lf 8456503386) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564270277) (lf 5682272792713718054926) (lf 14564270277) (lf 14564270277)) (lf 2056439) (lf 117656804884566)))) (node (node (node (node (lf 286739) (lf 126452897726564) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 124803965157388) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140365) (lf 846761396367736852) (lf 51132727140365) (lf 51132727140365)) (lf 8121147495)) (node (node (lf 9597722763) (lf 8322285596) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1130517865746268182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443449541) (lf 828750296527601696) (lf 16443449541) (lf 16443449541)) (lf 3326241)) (node (node (lf 1812111379) (lf 94566456442924) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 1044959919260631078) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8523571231) (lf 3457387)) (node (node (lf 51131384569883) (lf 112156629221452) (lf 51131384569883) (lf 51131384569883)) (node (lf 4765294659) (lf 6936615359831718608908) (lf 4765294659) (lf 4765294659)) (lf 2056395) (lf 94567060701228))) (node (node (node (lf 1597603) (lf 8926511228) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 1022438071088152588) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 846773490995822612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056379)) (node (node (lf 81000834017453136398098436) (lf 6862999530218191224862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 1022425977399590938) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 7969930276531855818784) (lf 119311441748119) (lf 119311441748119)) (lf 3260721)) (node (node (lf 10671562903) (lf 95663954804782) (lf 10671562903) (lf 10671562903)) (node (lf 1405189058262794264) (lf 1022431476971077688) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1892579) (lf 3416479)) (node (node (lf 34636831121435) (lf 113256140849230) (lf 34636831121435) (lf 34636831121435)) (node (lf 98530627489893313900199942) (lf 6936669403027247153164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735119) (lf 98964972716084))) (node (node (node (lf 1237127) (lf 95665967710236) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 1022435872199081998) (lf 7046897705) (lf 7046897705)) (node (lf 936862535504150670) (lf 6125039690877872898070) (lf 936862535504150670) (lf 936862535504150670)) (lf 3260681)) (node (node (lf 113810124955787) (lf 963857190132301854) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369121227708629008) (lf 137999447212064) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564384969) (lf 8560118009296671146032) (lf 14564384969) (lf 14564384969)) (lf 3342661)) (node (node (lf 5972959257) (lf 963869284625989684) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 1130524465366270012) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9076870068535266394310) (lf 98965106622492)) (node (node (lf 4228112407) (lf 1035945568885276758) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 8117360102938608271372) (lf 5436416071) (lf 5436416071)) (lf 1712305) (lf 113258623877198))) (node (node (node (lf 1646727) (lf 113255738097692) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 124808529051668) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 6936804518712649908250) (lf 14027448521) (lf 14027448521)) (lf 3227925)) (node (node (lf 3288604689) (lf 86869875327006) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1130506871569350692) (lf 1466515) (lf 1466515)) (lf 1810636) (lf 3342681)) (node (node (lf 102815008776331) (lf 963872581281824826) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576082975) (lf 1130517868967493702) (lf 34638576082975) (lf 34638576082975)) (lf 892971) (lf 86870344859678)) (node (node (lf 10625756950164884652056) (lf 8456732762) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15638143177) (lf 5903651735997144842254) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 8926298202)))) (node (node (node (node (lf 1204357) (lf 8456536069) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1022407284762116108) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939107644646129676) (lf 828750296124751892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986798679)) (node (node (lf 10403045515) (lf 8456699932) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 1044959918186889238) (lf 103915728511117) (lf 103915728511117)) (node (lf 134154915823812) (lf 7674692299359418548256) (lf 134154915823812) (lf 134154915823812)) (lf 3260709)) (node (node (lf 12013756563) (lf 94566322274348) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 124806381420592) (lf 12416606359) (lf 12416606359)) (lf 6510321753) (lf 3359091)) (node (node (lf 33537319477261) (lf 112158642536524) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161600707) (lf 738667307118788620) (lf 14161600707) (lf 14161600707)) (lf 8389501029) (lf 927837189676056622))) (node (node (node (lf 172037) (lf 86867861291036) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 1022399588314824718) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 101159230963732) (lf 5436465223) (lf 5436465223)) (lf 14020088513050138345532)) (node (node (lf 918813498284261508) (lf 810734802801426462) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 1130522264061280282) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108004270019068102) (lf 6789194542823244169252) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227961)) (node (node (lf 14429642899) (lf 95665833902126) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1130524465097834552) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280644) (lf 3539325)) (node (node (lf 2214846487) (lf 113257751511118) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 6789122472035066576908) (lf 118210990497987) (lf 118210990497987)) (lf 1958095) (lf 98964972994612))) (node (node (node (lf 139271) (lf 98962489376796) (lf 139271) (lf 139271)) (node (lf 15637749927) (lf 124804636262420) (lf 15637749927) (lf 15637749927)) (node (lf 1071970524325265550) (lf 8117288050842128351254) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3195149)) (node (node (lf 7600770206283894702214) (lf 86869472395294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702673) (lf 1130512368859136032) (lf 11879702673) (lf 11879702673)) (node (lf 104576584816600607743361050) (lf 990895278289043516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260743)) (node (node (lf 14563877015) (lf 98964502954036) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 138002668585022) (lf 68723570860085) (lf 68723570860085)) (lf 66527500755045) (lf 6442680327)) (node (node (lf 88521357582479) (lf 117656200708182) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973352521) (lf 7231970430594467725324) (lf 5973352521) (lf 5973352521)) (lf 974899) (lf 113258758389838))) (node (node (node (lf 1646725) (lf 113257751363612) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 138003473989652) (lf 12550791339) (lf 12550791339)) (node (lf 941365585509941392) (lf 8560136011600552755226) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162391)) (node (node (lf 10805715087) (lf 810742497369554988) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579221) (lf 1022431475628900388) (lf 31339638579221) (lf 31339638579221)) (lf 6510305311) (lf 3539291)) (node (node (lf 102265185853578) (lf 102262903619642) (lf 102265185853578) (lf 102265185853578)) (node (lf 1432213954964602910) (lf 1022435876628267088) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 109412288176133264657432618) (lf 86870345089054)) (node (node (lf 10805829785) (lf 126451891093600) (lf 10805829785) (lf 10805829785)) (node (lf 13893214411) (lf 6936696425724523053070) (lf 13893214411) (lf 13893214411)) (lf 1859763) (lf 8926511194))))) (node (node (node (node (node (lf 90119) (lf 8926462048) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 126452293746788) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 8117414147233648443406) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121131109)) (node (node (lf 1646745) (lf 6443188252) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 1022407285433204758) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 7969732118148251156512) (lf 1728659) (lf 1728659)) (lf 3326231)) (node (node (lf 14026940557) (lf 837764097147093036) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1022413883576811558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510207007) (lf 3391845)) (node (node (lf 33537319477275) (lf 102263037886522) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548465) (lf 1130531063778312272) (lf 1548465) (lf 1548465)) (lf 1941675) (lf 810742499852582956))) (node (node (node (lf 1335431) (lf 126452293746693) (lf 1335431) (lf 1335431)) (node (lf 810742502202318980) (lf 1130506869958737932) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724033677) (lf 792723697592205332) (lf 114912724033677) (lf 114912724033677)) (lf 13872496543863466164312)) (node (node (lf 7453250302387237781643) (lf 774706003769131038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1022413882771505178) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973401671) (lf 891800691847708704) (lf 5973401671) (lf 5973401671)) (lf 3227943)) (node (node (lf 10182728842672787832836) (lf 94566456721452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135252279705750) (lf 1022435874480783408) (lf 135252279705750) (lf 135252279705750)) (lf 6510223393) (lf 3424633)) (node (node (lf 51131384569877) (lf 963883575995449422) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681079912863791333380) (lf 882782497342128140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 1035923580867362862))) (node (node (node (lf 1613957) (lf 1035922479140667420) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 1022418280012775438) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300559) (lf 990895278289027092) (lf 114912858300559) (lf 114912858300559)) (lf 3326211)) (node (node (lf 81605370651179753903570950) (lf 918821191845249054) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071953480082833550) (lf 1022408385615937568) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108003719927611542) (lf 846766894060372004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473723)) (node (node (lf 2214797335) (lf 837768495059386420) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 1022425979681292348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108203214782563847118798918) (lf 95666437472263)) (node (node (lf 34636696870935) (lf 113258154393678) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023044291) (lf 8117288045344570212364) (lf 127008023044291) (lf 127008023044291)) (lf 1958121) (lf 102263507877946))) (node (node (node (lf 335897) (lf 98964502642716) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 124805710135316) (lf 15637815465) (lf 15637815465)) (node (lf 101553310987325458780586000) (lf 8560136009401529499670) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211535)) (node (node (lf 1140973581) (lf 86869472444446) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1022438072430329888) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605901) (lf 990899676335603774) (lf 68725718605901) (lf 68725718605901)) (lf 3244369)) (node (node (lf 1269787) (lf 98964503003188) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1022425980218163268) (lf 68723570810925) (lf 68723570810925)) (lf 66527500738633) (lf 774706006252159006)) (node (node (lf 87971601760398) (lf 126450683084890) (lf 87971601760398) (lf 87971601760398)) (node (lf 14564270279) (lf 8117540246923703418892) (lf 14564270279) (lf 14564270279)) (lf 2007267) (lf 1035945571099918422)))) (node (node (node (node (lf 155659) (lf 8926511200) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 126452293927014) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688525) (lf 82467533013012) (lf 51132458688525) (lf 51132458688525)) (lf 7852564533)) (node (node (lf 1006739467) (lf 6711672860) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 1022424877619511318) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564352197) (lf 6936768493214165762080) (lf 14564352197) (lf 14564352197)) (lf 3211553)) (node (node (lf 7674638256168252850316) (lf 963864886713696300) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 846777897163571364) (lf 1022431475763118118) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107619359) (lf 3539301)) (node (node (lf 51129237069845) (lf 963882476483821644) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 639588114242846732) (lf 1515681) (lf 1515681)) (lf 1958059) (lf 94566926286892))) (node (node (node (lf 1597579) (lf 9060712568) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1022431474018287628) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 972867685371379732) (lf 121509793800333) (lf 121509793800333)) (lf 1040507)) (node (node (lf 81000833945388945089052676) (lf 783713202621235230) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994347) (lf 124804905025562) (lf 34637904994347) (lf 34637904994347)) (node (lf 5839151175) (lf 1044923081460006944) (lf 5839151175) (lf 5839151175)) (lf 3178801)) (node (node (lf 10256524826167014998022) (lf 963865983809404974) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515577) (lf 1022420481854636088) (lf 1515577) (lf 1515577)) (lf 1859683) (lf 3219847)) (node (node (lf 1302559) (lf 963883578008715342) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 675616914080448524) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523735143) (lf 95666438127662))) (node (node (node (lf 319495) (lf 927837185984806940) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 1022425976594284558) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 6936669408524805292054) (lf 113813078204559) (lf 113813078204559)) (lf 3178761)) (node (node (lf 113810124972175) (lf 927828393113272350) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 1022420480244023328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 8560081975002093977638) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 3825410069) (lf 963869282344288308) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486450842) (lf 1022435875286089788) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407277777095) (lf 95666437472284)) (node (node (lf 4228112411) (lf 117656066408534) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 7969732107153134878732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908945) (lf 112159112298572))) (node (node (node (lf 1187975) (lf 112156226453532) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 138001326243860) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632368042000) (lf 6936714446720102334490) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3326223)) (node (node (lf 2214731789) (lf 86869875130398) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1022413883442593828) (lf 12148170899) (lf 12148170899)) (lf 53332555702301) (lf 3178841)) (node (node (lf 50031738740763) (lf 98964503232564) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 1022438074846249028) (lf 12685107373) (lf 12685107373)) (lf 128108541313192) (lf 963857190736281630)) (node (node (lf 53328528793625) (lf 8456536154) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012101) (lf 5903633721598635327502) (lf 15638012101) (lf 15638012101)) (lf 2023651) (lf 6443188229)))) (node (node (node (node (lf 548883) (lf 8926462052) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1022399588180606988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 84666556301332) (lf 51132458639373) (lf 51132458639373)) (lf 8121147479)) (node (node (lf 10403029131) (lf 8456503324) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 1022435872735952918) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269854691524) (lf 8117396142730743578656) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3178789)) (node (node (lf 1812127763) (lf 94564711661612) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574692) (lf 1022418282294476848) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 8523538511) (lf 3539307)) (node (node (lf 18143888187405) (lf 112158508269644) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8117206980551277395980) (lf 13356277955) (lf 13356277955)) (lf 2056363) (lf 94566926499884))) (node (node (node (lf 7158066364012550996100) (lf 9060728956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 1130524462145044492) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132620) (lf 96761184387092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020088513050675347548)) (node (node (lf 112711552835723) (lf 810734800385507358) (lf 112711552835723) (lf 112711552835723)) (node (lf 61027123601455) (lf 1022431474957811738) (lf 61027123601455) (lf 61027123601455)) (node (lf 135804250415303) (lf 8117504229121800667168) (lf 135804250415303) (lf 135804250415303)) (lf 3309873)) (node (node (lf 14429659287) (lf 95665968070702) (lf 14429659287) (lf 14429659287)) (node (lf 1515701) (lf 1130517868027969592) (lf 1515701) (lf 1515701)) (lf 1859779) (lf 3441021)) (node (node (lf 2214846491) (lf 113258154115150) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 693631312589963276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735087) (lf 98964972798004))) (node (node (node (lf 1368199) (lf 837768490630152220) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 1022438071222370318) (lf 11342766245) (lf 11342766245)) (node (lf 8781587041621250719886) (lf 6493974572352735019030) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3293449)) (node (node (lf 113811198697611) (lf 86867861782558) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702701) (lf 1022424878290599968) (lf 11879702701) (lf 11879702701)) (node (lf 14564384921) (lf 8560136023695180660784) (lf 14564384921) (lf 14564384921)) (lf 3162439)) (node (node (lf 5973155865) (lf 963869284760207412) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1044959920737026108) (lf 1548349) (lf 1548349)) (lf 9076870068535266394278) (lf 102263507337244)) (node (node (lf 4228112399) (lf 117655798022230) (lf 4228112399) (lf 4228112399)) (node (lf 7047028807) (lf 6936804511016068513804) (lf 7047028807) (lf 7047028807)) (lf 1071986469257216176) (lf 113258623926350))) (node (node (node (lf 1187973) (lf 113256140750876) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 138002668584980) (lf 12550774955) (lf 12550774955)) (node (lf 14027448465) (lf 8117396139432208695322) (lf 14027448465) (lf 14027448465)) (lf 3277077)) (node (node (lf 5436088337) (lf 6862999537914772619308) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 124805576114212) (lf 12550824099) (lf 12550824099)) (lf 6510305367) (lf 3359067)) (node (node (lf 837756402512576650) (lf 963872583295090746) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 1022435875957178438) (lf 69823216705583) (lf 69823216705583)) (lf 909355) (lf 86870479077406)) (node (node (lf 10625756950164884652048) (lf 126450683117664) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 6936669404126758780942) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 126452763508826)))) (node (node (node (node (lf 1335429) (lf 8926511204) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1022408384273760268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301387) (lf 846764694902669332) (lf 121510062301387) (lf 121510062301387)) (lf 16577781975)) (node (node (lf 11476787339) (lf 8456732700) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 1022405086678351898) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184259268) (lf 7969840204539308245024) (lf 134155184259268) (lf 134155184259268)) (lf 3309861)) (node (node (lf 14161240211) (lf 94566456492076) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 1022424879364341808) (lf 12416508055) (lf 12416508055)) (lf 6510321745) (lf 3424627)) (node (node (lf 51129505521677) (lf 112158642569292) (lf 51129505521677) (lf 51129505521677)) (node (lf 8338874188302428700867) (lf 792710503452540940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693645) (lf 963865986695086126))) (node (node (node (lf 303109) (lf 86869874556956) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1022401787338113038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 990893079265738772) (lf 44535523106831) (lf 44535523106831)) (lf 114852565098911132447113276)) (node (node (lf 918828891447050372) (lf 837756398149779486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792729753094504590) (lf 1022438072027676698) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 972895731106496662) (lf 6936768495413189017636) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277113)) (node (node (lf 14429708439) (lf 95665968119854) (lf 14429708439) (lf 14429708439)) (node (lf 34638710399003) (lf 1044959920468590648) (lf 34638710399003) (lf 34638710399003)) (lf 107598678076773038304280612) (lf 3359103)) (node (node (lf 34636831121423) (lf 113258019946574) (lf 34636831121423) (lf 34636831121423)) (node (lf 118211393167559) (lf 6936696424625011425292) (lf 118211393167559) (lf 118211393167559)) (lf 1958063) (lf 98964973010996))) (node (node (node (lf 204807) (lf 98962757812252) (lf 204807) (lf 204807)) (node (lf 11879653541) (lf 124804904730644) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 7305658333195195957270) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 7600842263877932630150) (lf 86869740830750) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450159) (lf 1022431475360464928) (lf 1450159) (lf 1450159)) (node (lf 1810525) (lf 1044938474622795836) (lf 1810525) (lf 1810525)) (lf 3342663)) (node (node (lf 12416458905) (lf 98962758172724) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 124809065988158) (lf 33539064438813) (lf 33539064438813)) (lf 57731273498697) (lf 9060483100)) (node (node (lf 87421577519247) (lf 1035945570495938646) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 8117414146134136815628) (lf 7047094345) (lf 7047094345)) (lf 679987) (lf 117656670388310))) (node (node (node (lf 1253521) (lf 113258154016796) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 127558583386132) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 6125057710773940551712) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 11879456911) (lf 810742499248603180) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 1130517866685792292) (lf 33538930286629) (lf 33538930286629)) (lf 6510272591) (lf 3318163)) (node (node (lf 102264984453258) (lf 102263037837370) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685090993) (lf 1130522267685158992) (lf 12685090993) (lf 12685090993)) (lf 1958125) (lf 86870479306782)) (node (node (lf 10805829777) (lf 126452293746784) (lf 10805829777) (lf 10805829777)) (node (lf 13758980291) (lf 720654009865863182) (lf 13758980291) (lf 13758980291)) (lf 1728691) (lf 8456454151))))) (node (node (node (node (node (lf 155655) (lf 9060679776) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 8456700004) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 720658405899026452) (lf 1679437) (lf 1679437)) (lf 8121131061)) (node (node (lf 1646761) (lf 8053800988) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 1022408384944848918) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 6494001599448057430048) (lf 14430134467) (lf 14430134467)) (lf 3277083)) (node (node (lf 11879587985) (lf 963864884297777196) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 124805710331942) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8523620383) (lf 3424613)) (node (node (lf 51129505521691) (lf 102263037919290) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548449) (lf 1022438076188426328) (lf 1548449) (lf 1548449)) (lf 1958115) (lf 837764097616855084))) (node (node (node (lf 1597575) (lf 126452293746695) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 124803965501452) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 846766893925957652) (lf 130306960662733) (lf 130306960662733)) (lf 13872496543863466164280)) (node (node (lf 1155085) (lf 774706005648179230) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1022418280818081818) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7986683991) (lf 936836688792502304) (lf 7986683991) (lf 7986683991)) (lf 3309863)) (node (node (lf 10182836929063844724740) (lf 810743598894448686) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675349635222) (lf 1022438073504071728) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 53332555735073) (lf 3449251)) (node (node (lf 51131384569869) (lf 963883576398102606) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940561512800755716) (lf 990868890009632780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1941709) (lf 95666438078510))) (node (node (node (lf 1105927) (lf 94566053412892) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 1022420479036063758) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967751) (lf 1044938474622779412) (lf 131405666967751) (lf 131405666967751)) (lf 3416479)) (node (node (lf 81605370723237347941498886) (lf 918821193858514974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 1022413883174158368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 7969840206738331500580) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 3825410071) (lf 837768495193604148) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1130512370738184252) (lf 103916399648923) (lf 103916399648923)) (lf 108203214782563847118798886) (lf 9060515845)) (node (node (lf 2080595991) (lf 117654187360342) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 8560009903114404757516) (lf 127008023109831) (lf 127008023109831)) (lf 1958097) (lf 102263642095674))) (node (node (node (lf 598041) (lf 102260621656092) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 124806381305876) (lf 15637881001) (lf 15637881001)) (node (lf 12396576851988690042896) (lf 6936696432321592819738) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244303)) (node (node (lf 2214731791) (lf 86869740879902) (lf 2214731791) (lf 2214731791)) (node (lf 1482931) (lf 1130524463487221792) (lf 1482931) (lf 1482931)) (node (lf 51133398229021) (lf 990906273405468734) (lf 51133398229021) (lf 51133398229021)) (lf 3260753)) (node (node (lf 32437673631771) (lf 98964503035956) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810909) (lf 1022431477776384068) (lf 68723570810909) (lf 68723570810909)) (lf 66527500738601) (lf 783713205641134110)) (node (node (lf 87421510402190) (lf 8053850202) (lf 87421510402190) (lf 87421510402190)) (node (lf 15638012103) (lf 720654007852498958) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 117656804851798)))) (node (node (node (node (lf 286731) (lf 9060728928) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 8456732792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 990874387567788052) (lf 51132727140421) (lf 51132727140421)) (lf 2007221)) (node (node (lf 1812045835) (lf 126450683084828) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 1022425977131155478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836805) (lf 792721499508572192) (lf 14832836805) (lf 14832836805)) (lf 3244321)) (node (node (lf 1204243) (lf 94564443177004) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1022435873809694758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523571279) (lf 3457383)) (node (node (lf 33537051025421) (lf 963882476886474828) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 5903597691702104670220) (lf 1450145) (lf 1450145)) (lf 1859787) (lf 94566926450732))) (node (node (node (lf 1335443) (lf 8456699909) (lf 1335443) (lf 1335443)) (node (lf 10847144907794660253702) (lf 1022435872064864268) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306960629901) (lf 990882084149297172) (lf 130306960629901) (lf 130306960629901)) (lf 1007707)) (node (node (lf 81000834017446539126980612) (lf 783713203023888414) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 137999044558874) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839052823) (lf 7674728328156437577760) (lf 5839052823) (lf 5839052823)) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 963865984212058158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423310975000) (lf 1022424879901212728) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 827491) (lf 3375485)) (node (node (lf 18144022454295) (lf 963883578277150798) (lf 18144022454295) (lf 18144022454295)) (node (lf 1630279) (lf 8117243009348296425484) (lf 1630279) (lf 1630279)) (lf 7449927759) (lf 837768495663366196))) (node (node (node (lf 581639) (lf 95663551791132) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 1022431474152505358) (lf 3825606697) (lf 3825606697)) (node (lf 131405532684431) (lf 693636810148102166) (lf 131405532684431) (lf 131405532684431)) (lf 3211529)) (node (node (lf 113811198713999) (lf 963857187716382750) (lf 113811198713999) (lf 113811198713999)) (node (lf 1369121227842879504) (lf 1130506871300915232) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691792317210438467608) (lf 8560118003799113007142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 5972893717) (lf 963869282746941492) (lf 5972893717) (lf 5972893717)) (node (lf 1126003273486385306) (lf 1130522266342981692) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 135805324288199) (lf 98964972404764)) (node (node (lf 34636696838159) (lf 117656200626262) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 6936768482219049484300) (lf 1646665) (lf 1646665)) (lf 1908913) (lf 112159112544332))) (node (node (node (lf 1253511) (lf 112156629106716) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 124807723646996) (lf 3959808043) (lf 3959808043)) (node (lf 14027448525) (lf 8560036932408750424090) (lf 14027448525) (lf 14027448525)) (lf 3178773)) (node (node (lf 3288473613) (lf 1035914784170360862) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 1022418281489170468) (lf 1532083) (lf 1532083)) (lf 68725987057693) (lf 3227993)) (node (node (lf 85232590831888008332066826) (lf 927843786276061242) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 1044959921273897028) (lf 12685058221) (lf 12685058221)) (lf 909421) (lf 86870344810526)) (node (node (lf 10625473221738958618640) (lf 126452293746778) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564335817) (lf 675618013592076302) (lf 14564335817) (lf 14564335817)) (lf 2023635) (lf 8926265434)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926494820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1022401787203895308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 990876586591076372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800679)) (node (node (lf 11476770955) (lf 8456536092) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 1022438071759241238) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960776290500) (lf 846764695037116448) (lf 120960776290500) (lf 120960776290500)) (lf 3195173)) (node (node (lf 10403111059) (lf 1035922479141093420) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 1022420481317765168) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8523538463) (lf 3285391)) (node (node (lf 33537319477269) (lf 112158642487372) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 693631310173995020) (lf 13624713411) (lf 13624713411)) (lf 1663147) (lf 810743599364210734))) (node (node (node (lf 1089541) (lf 837756396002066460) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 1044959917515800588) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 990888681219162132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14020088513050675347516)) (node (node (lf 112711552868493) (lf 810734800788160542) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 1130517866014703642) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441649815) (lf 8560226086891635212320) (lf 119311441649815) (lf 119311441649815)) (lf 3424565)) (node (node (lf 10671546515) (lf 1035923578652721198) (lf 10671546515) (lf 10671546515)) (node (lf 1515689) (lf 1022435875017654328) (lf 1515689) (lf 1515689)) (lf 1859747) (lf 3473789)) (node (node (lf 18144022421519) (lf 113256409333838) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217821732469624815622) (lf 8117261023746805940236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449731119) (lf 1035926879402246196))) (node (node (node (lf 1630343) (lf 927840484519739420) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 1130524462279262222) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416656526) (lf 6789122477532624715798) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3326217)) (node (node (lf 113811198828687) (lf 86868130218014) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 1130511269347491872) (lf 11879702701) (lf 11879702701)) (node (lf 119311374549144) (lf 846777889176649784) (lf 119311374549144) (lf 119311374549144)) (lf 3211591)) (node (node (lf 10805780631) (lf 98962489688116) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 124807723647038) (lf 33539064504365) (lf 33539064504365)) (lf 9076870067985174806694) (lf 113258757996572)) (node (node (lf 88521357615255) (lf 117656066457686) (lf 88521357615255) (lf 88521357615255)) (node (lf 5436416069) (lf 8117396131735627300876) (lf 5436416069) (lf 5436416069)) (lf 974965) (lf 113258758144078))) (node (node (node (lf 1253509) (lf 113256409186332) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 124809065988116) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 846761396502233114) (lf 14027432137) (lf 14027432137)) (lf 3293461)) (node (node (lf 5436219409) (lf 7896017206044386557996) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1022424878559035428) (lf 12550824083) (lf 12550824083)) (lf 6510305359) (lf 3440987)) (node (node (lf 86871821664394) (lf 102261024571450) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705567) (lf 1022438074980466758) (lf 69823216705567) (lf 69823216705567)) (lf 811083) (lf 86870344892446)) (node (node (lf 10625756950164884619280) (lf 8053882976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107537483) (lf 693632412101591054) (lf 6107537483) (lf 6107537483)) (lf 2056371) (lf 8926462042)))) (node (node (node (node (lf 1597573) (lf 8456536071) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 1022413881831981068) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121509793849541) (lf 87965091233812) (lf 121509793849541) (lf 121509793849541)) (lf 2023655)) (node (node (lf 13624270987) (lf 6641602572536254922782) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1130491477735243802) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134155184308420) (lf 8117414157129253093408) (lf 134155184308420) (lf 134155184308420)) (lf 3326245)) (node (node (lf 945853788618670227) (lf 94566456524844) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16577405079) (lf 1022425978875985968) (lf 16577405079) (lf 16577405079)) (lf 6510321697) (lf 3473779)) (node (node (lf 51131384602653) (lf 1035940072937799756) (lf 51131384602653) (lf 51131384602653)) (node (lf 1613893) (lf 828739301008375820) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 95666437832750))) (node (node (node (lf 565253) (lf 810742494416699420) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 1022405085873045518) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 1044936275599491092) (lf 5436465167) (lf 5436465167)) (lf 14093884496544902529086)) (node (node (lf 918828891648401540) (lf 837756398552432670) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082866342) (lf 1130524463084568602) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1108004270019068054) (lf 8560081973902582349860) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309881)) (node (node (lf 7895918115861830975622) (lf 1035923580263383086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 138001326260284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 107598678076771388835266596) (lf 3383707)) (node (node (lf 2214846479) (lf 113258154164302) (lf 2214846479) (lf 2214846479)) (node (lf 127007486189767) (lf 720652910354235404) (lf 127007486189767) (lf 127007486189767)) (lf 16040911055) (lf 102263507599418))) (node (node (node (lf 204817) (lf 1035926877187244060) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 124805307432980) (lf 12416524453) (lf 12416524453)) (node (lf 44535523156041) (lf 6936768487716607623190) (lf 44535523156041) (lf 44535523156041)) (lf 3260685)) (node (node (lf 7600842271574581174406) (lf 86869875048478) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450157) (lf 1130517866417356832) (lf 1450157) (lf 1450157)) (node (lf 53332555817037) (lf 7969930291925018607676) (lf 53332555817037) (lf 53332555817037)) (lf 3457357)) (node (node (lf 14563942553) (lf 1035926877187604532) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 124809334456382) (lf 68723570860077) (lf 68723570860077)) (lf 57731273498665) (lf 8926494748)) (node (node (lf 720663361889681550) (lf 117656200872022) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047159881) (lf 8560136003903971360780) (lf 7047159881) (lf 7047159881)) (lf 111830139851395718072385586) (lf 117656804655190))) (node (node (node (lf 1384593) (lf 117653784674332) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 1022401787874983958) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 6493992592248802672672) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 14026940559) (lf 810742499382820908) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 1022435873675477028) (lf 33538930286613) (lf 33538930286613)) (lf 8523620439) (lf 3490145)) (node (node (lf 837756402512576650) (lf 1035930175722487866) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685090977) (lf 1022438075651555408) (lf 12685090977) (lf 12685090977)) (lf 1941731) (lf 86870345105438)) (node (node (lf 88521290481808) (lf 8322482272) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980235) (lf 8117288046444081840142) (lf 13758980235) (lf 13758980235)) (lf 9224480056518695862450) (lf 9060728922))))) (node (node (node (node (node (lf 286727) (lf 8926494816) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 8456732772) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 828744798566531092) (lf 51132458688581) (lf 51132458688581)) (lf 8389566565)) (node (node (lf 7379454317793767374980) (lf 8322236444) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1022418280549646358) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 6936723457217891975200) (lf 14430134419) (lf 14430134419)) (lf 3490077)) (node (node (lf 14027071633) (lf 963864884700430380) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 1022424878693253158) (lf 103915996995749) (lf 103915996995749)) (lf 6107619407) (lf 3457381)) (node (node (lf 15944730714125) (lf 1035930177333149754) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416589985) (lf 1044959922616074328) (lf 12416589985) (lf 12416589985)) (lf 2056431) (lf 963864887183458348))) (node (node (node (lf 1204363) (lf 126452897923174) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1022424876948422668) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301325) (lf 90164114522132) (lf 121510062301325) (lf 121510062301325)) (lf 13872496543863466033208)) (node (node (lf 42334217805837) (lf 774706005782396958) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1022420479841370138) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401623) (lf 972865486348337184) (lf 5973401623) (lf 5973401623)) (lf 3457325)) (node (node (lf 10182836931263069331460) (lf 7896134300734210031662) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135252279607446) (lf 1130524464560963632) (lf 135252279607446) (lf 135252279607446)) (lf 53332287299617) (lf 3473785)) (node (node (lf 85837127663781805736280076) (lf 963883576666538062) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758931139) (lf 1044912086343385100) (lf 13758931139) (lf 13758931139)) (lf 1941677) (lf 95666438111278))) (node (node (node (lf 122887) (lf 94566456066076) (lf 122887) (lf 122887)) (node (lf 3288670245) (lf 1130506870092955662) (lf 3288670245) (lf 3288670245)) (node (lf 114912858267791) (lf 120952453578772) (lf 114912858267791) (lf 114912858267791)) (lf 3514795)) (node (node (lf 81605370723245044590043142) (lf 927828390697353246) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1450033) (lf 1130500274231050272) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8560136017098110894116) (lf 66526963769431) (lf 66526963769431)) (lf 3522875)) (node (node (lf 5972893719) (lf 8486430114392524308532) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 1022431477239513148) (lf 103916399583387) (lf 103916399583387)) (lf 108203214755541699262988326) (lf 126452897726469)) (node (node (lf 34636696870927) (lf 117654455795798) (lf 34636696870927) (lf 34636696870927)) (node (lf 7896134315035445444742) (lf 6936714439023520940044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906709713) (lf 102263507894330))) (node (node (node (lf 598057) (lf 102261024309276) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 124806918242324) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 720660606935629850) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260687)) (node (node (lf 3288473615) (lf 86869875097630) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1044959918857977888) (lf 12550840499) (lf 12550840499)) (node (lf 68725718605853) (lf 8117540284307098763344) (lf 68725718605853) (lf 68725718605853)) (lf 3293521)) (node (node (lf 50029859676187) (lf 1035926878798266420) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570745373) (lf 1130517868833275972) (lf 68723570745373) (lf 68723570745373)) (lf 15638257865) (lf 837756401169678366)) (node (node (lf 1318945) (lf 8322285658) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 990869989521260558) (lf 14027399365) (lf 14027399365)) (lf 2007219) (lf 117656670666838)))) (node (node (node (node (lf 548875) (lf 126452763508836) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1022395190134030348) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 720660604922314772) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079)) (node (node (lf 1812062219) (lf 8053850140) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 1022431474689376278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443482329) (lf 8117360113933724549152) (lf 16443482329) (lf 16443482329)) (lf 3277089)) (node (node (lf 1543675923) (lf 94564711612460) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925874) (lf 1022438072832983078) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 6107553823) (lf 3359083)) (node (node (lf 51129237069837) (lf 963882478899740748) (lf 51129237069837) (lf 51129237069837)) (node (lf 103366442483872) (lf 6051171644292049518604) (lf 103366442483872) (lf 103366442483872)) (lf 1859755) (lf 94566926483500))) (node (node (node (lf 1597587) (lf 8456699911) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 990868890479984652) (lf 11745435815) (lf 11745435815)) (node (lf 8707854109071898132676) (lf 828759092217905172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007675)) (node (node (lf 81000834017453136196747268) (lf 783713205037154334) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 1022424877887946778) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 8117450185926272122912) (lf 119311441748167) (lf 119311441748167)) (lf 3244337)) (node (node (lf 10256777027746147745798) (lf 963865986225324078) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 1022425979412856888) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 843875) (lf 3391869)) (node (node (lf 18144022454287) (lf 963883578411368526) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630687948871) (lf 5903651734897633214476) (lf 56630687948871) (lf 56630687948871)) (lf 7449927727) (lf 927840488345157684))) (node (node (node (lf 1171591) (lf 95663954444316) (lf 1171591) (lf 1171591)) (node (lf 7046832169) (lf 1130517865209397262) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416656582) (lf 6051252714582900473878) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3227913)) (node (node (lf 96217938911371) (lf 963857188119035934) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369121227842846736) (lf 124805307678752) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12691900407449987383320) (lf 6936804530807277813808) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195205)) (node (node (lf 3825475609) (lf 963869284357554228) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 1022438074309378108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 128108608413863) (lf 98959536390151)) (node (node (lf 2080563215) (lf 117654455844950) (lf 2080563215) (lf 2080563215)) (node (lf 4899528773) (lf 792710504392294412) (lf 4899528773) (lf 4899528773)) (lf 15638077617) (lf 963883579015348302))) (node (node (node (lf 1384583) (lf 112158508154908) (lf 1384583) (lf 1384583)) (node (lf 11745468587) (lf 124807857881108) (lf 11745468587) (lf 11745468587)) (node (lf 114912858316945) (lf 8560081968405024210970) (lf 114912858316945) (lf 114912858316945)) (lf 3195157)) (node (node (lf 5435957261) (lf 86869875294238) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1022420480512458788) (lf 1466531) (lf 1466531)) (lf 68725718491165) (lf 3277145)) (node (node (lf 102815008776339) (lf 963872580879171642) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916332548268) (lf 1022431477910601798) (lf 103916332548268) (lf 103916332548268)) (lf 893003) (lf 86870479028254)) (node (node (lf 87046200935750735069642768) (lf 8456699994) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638077641) (lf 7305586271203111387150) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 6443188231)))) (node (node (node (node (lf 1138821) (lf 9060712548) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1022405085738827788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947084) (lf 792721498568917012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523800663)) (node (node (lf 13624254603) (lf 126452293746716) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1130524462816133142) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184308434) (lf 7231970441589584003104) (lf 134155184308434) (lf 134155184308434)) (lf 3227941)) (node (node (lf 14161207443) (lf 94566053838892) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 1130506872374657072) (lf 12416606375) (lf 12416606375)) (lf 8523472927) (lf 3482023)) (node (node (lf 51129505521685) (lf 112158508318796) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 720652908340871180) (lf 13624729795) (lf 13624729795)) (lf 9224444023323630321834) (lf 837765197128482862))) (node (node (node (lf 106501) (lf 86867458637852) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 124804099375118) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 846777889042399252) (lf 1695823) (lf 1695823)) (lf 14020088513050675216444)) (node (node (lf 774698310208405636) (lf 810734802667208734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1022435873004388378) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 8117540257918819696672) (lf 135804250415255) (lf 135804250415255)) (lf 3178809)) (node (node (lf 118208171532435) (lf 95665565466670) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515673) (lf 1022438074040942648) (lf 1515673) (lf 1515673)) (lf 57731139018789) (lf 3506557)) (node (node (lf 34636831121431) (lf 1035941170838765646) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217821735768226848774) (lf 6493974566855176880140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958119) (lf 98964972961844))) (node (node (node (lf 57349) (lf 98962086723612) (lf 57349) (lf 57349)) (node (lf 12416524455) (lf 1044959917650018318) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416623758) (lf 720658407912374294) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178765)) (node (node (lf 6420178585566483398790) (lf 1035914782559649822) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 1022425977802244128) (lf 11879702697) (lf 11879702697)) (node (lf 51133398278171) (lf 8560136028093227171896) (lf 51133398278171) (lf 51133398278171)) (lf 3227975)) (node (node (lf 12416393367) (lf 98964368736308) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 124808529051710) (lf 33539064504349) (lf 33539064504349)) (lf 1908841) (lf 9060433948)) (node (node (lf 88521357615247) (lf 117656200675414) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028805) (lf 846753699920838668) (lf 7047028805) (lf 7047028805)) (lf 958515) (lf 113258624172110))) (node (node (node (lf 1384581) (lf 1035941170838618140) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 124809334456340) (lf 11745452195) (lf 11745452195)) (node (lf 14027432081) (lf 8117414153830718210074) (lf 14027432081) (lf 14027432081)) (lf 3326229)) (node (node (lf 9731956877) (lf 810742496966901804) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 1022425978070679588) (lf 1482805) (lf 1482805)) (lf 8523620443) (lf 3490139)) (node (node (lf 102265185853586) (lf 1035930175722438714) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216607263) (lf 1044959921408114758) (lf 69823216607263) (lf 69823216607263)) (lf 811051) (lf 86870479274014)) (node (node (lf 10625756950164750401552) (lf 8456536160) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107553867) (lf 8559982882616152113166) (lf 6107553867) (lf 6107553867)) (lf 1859795) (lf 8926494810)))) (node (node (node (node (lf 1138823) (lf 9060728932) (lf 1138823) (lf 1138823)) (node (lf 810740302977712260) (lf 1022418279878557708) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 990879885126008852) (lf 121509793849485) (lf 121509793849485)) (lf 2023639)) (node (node (lf 11476885643) (lf 6862963501421172195358) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1022407285701640218) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 8560136014899087638560) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 29139004497941) (lf 1035922480751755308) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167016493206) (lf 1022431476434206768) (lf 101167016493206) (lf 101167016493206)) (lf 6510288977) (lf 3252619)) (node (node (lf 33537050976269) (lf 112158642733132) (lf 33537050976269) (lf 33537050976269)) (node (lf 55530505183301) (lf 846753699786293260) (lf 55530505183301) (lf 55530505183301)) (lf 8389501005) (lf 95666437914670))) (node (node (node (lf 1155205) (lf 94564040146972) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 1022407284896333838) (lf 2751782949) (lf 2751782949)) (node (lf 5302181903) (lf 103358254252052) (lf 5302181903) (lf 5302181903)) (lf 3227907)) (node (node (lf 1171471) (lf 837756400431480862) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1044959918455324698) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 828752495550857252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359035)) (node (node (lf 1253401) (lf 837768492777685044) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1022424880169648188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892455) (lf 3408255)) (node (node (lf 4228128799) (lf 113258154197070) (lf 4228128799) (lf 4228128799)) (node (lf 118211393151171) (lf 7231844329804901122060) (lf 118211393151171) (lf 118211393151171)) (lf 16040911023) (lf 102263507681338))) (node (node (node (lf 335889) (lf 98964099989532) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 137999446966292) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 828744798969462806) (lf 53331750412365) (lf 53331750412365)) (lf 3293453)) (node (node (lf 7600842271574514024582) (lf 86868130267166) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450153) (lf 1022435873407041568) (lf 1450153) (lf 1450153)) (node (lf 68725987057755) (lf 8117504244514963456060) (lf 68725987057755) (lf 68725987057755)) (lf 3490125)) (node (node (lf 14564139161) (lf 98964100350004) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 138003473989694) (lf 68723570860061) (lf 68723570860061)) (lf 66527500755017) (lf 8926511132)) (node (node (lf 87971601793174) (lf 117656200904790) (lf 87971601793174) (lf 87971601793174)) (node (lf 13490512069) (lf 990868890009976844) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 117656670470230))) (node (node (node (lf 1646737) (lf 117654187327516) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1022405086409916438) (lf 12550758539) (lf 12550758539)) (node (lf 1761491) (lf 6936714450018637217824) (lf 1761491) (lf 1761491)) (lf 3277079)) (node (node (lf 10805715085) (lf 837764095133827116) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1022438072698765348) (lf 31339638464533) (lf 31339638464533)) (lf 6510272543) (lf 3514795)) (node (node (lf 18143888236565) (lf 102262635233338) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548473) (lf 1130524466708447312) (lf 1548473) (lf 1548473)) (lf 2056429) (lf 86870479323166)) (node (node (lf 1335331) (lf 8456700000) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 6936714440123032567822) (lf 13893198019) (lf 13893198019)) (lf 2007157) (lf 6711672837))))))
set_option maxRecDepth 524288 in
private def p22334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c36b46a98d9a1aa236fc6ff0dbd1a1e37f86868df71c5c38846f18e4a1c8a35ac7250d691b4639287048d971b2c36846e98d961bc236dc6cb0dd11b3e36586da8d671bec35946a58df61a9234dc6fb0d351a7e39586ce8cab1ca434f45dd8e3a1772329c7190bb915e6389857880d31954034464d8ca601a2325c64d00d1190e3258068802b190c00a46418c82005231fc63f00290cf6317833c867f18bc19f43438c5e0d0a319c6290c6518ee314863a8c7318a431c44d98c5a136229dc52d0a7514f6296853c872f01541cb4de18a6637826bfc04f1afd370e2988dc29bbb11b46ee4d8384de360a05bc101016d34e602a8d389a9b17046a64d318c6234c2696c2531a5908ee029823a879701541e543c980aa0f221e3c055078d0876020821c817700fc05d40b9807e02e2106c53504190e6e299839a81b7013c06d40df809e037a2aac5310aa904f6028813c81bb013c06e40d7809e035a06cc04f01b102f601f80bc8aa714c42a945518a62154210dc0410435088e0208222843f010410f4221808208821d5c04307550d263188348869718c41a5434d8c620d321a7c631069d33f63148cfc9bcb18a46f24ddb8082376a6acc0531ab1027606b809b013a165a6f9c5fd023a37b26f8c58f04fe09f42fe8def890a121c0194ded8b1e16340518d529bd716ac2a24397872e0f226f4c2ed1ac1379e6f3850509ee236a6f3c9e70a2223926f2c62d0c5627c26f1c47f0931311e5ef8c47032632a26f0c3e307d20e6a6efc17f03262ed26eec5b907f211526edc06f0046087a6eccbbd183a068465446498c5219226ebc26d1ba30dcc6e84dd5807e01041a98dd31b261eb41b187849ba70b741534dd18b66176631485d89b9f052c1984dcd8c0e166431ac6290c69372e16e827305411a9e38b86a69a77061c54d46378c5218da67ac26d19e92f2601f80411791176631a8d3b0bb1372635f8bbb030e319235fc17f03262ec2324c6490d7d2f266138c8103262f226e3c21115dd371611f8b109b5f01a46d780b09b8716dc2a947078e2e1c1a6e0c04701860ddc0624dbf86e62d626dec5ab0a8536ee23481f51b731b9438a868e8c9f1c7c32780689b6f1ba40f786cb0d2136262348d8900d1363e0348d8f042536d638287250e6536ce25a81e29b631bac33cc7290cf136560ad8d948cdf1cac337490391fa0d644814daf9b321932376c6ed0e3e36b634681f69b57053c1984da9821e04b26d2cda5135f36a427984f509ee26ba6d4cda9137a141c4eb4da98a1214344d24da59b4a27a46d3c9b10a2627126d2c9a3139a13ec4d949a389fa14044d14da38d721aba699ca0113ce14244ea46599a6619626d0c05100a60ca26cfc60b0e371c9438d85dc9b3b1c7c3764d9b8d12198639486609b331cac32c4d9782ba36560828086864b014402983249b270d741ac87829b23041c04349c789ee271a6c7c6950c993636267865180d219443774d899b12193a6c5c6ed1b131c7c37146978e3e1a5a40fc81b103e021a6c3c0fd010d05e60af808682ef05e401381769b0b0b8416f80869b070b542dd82c09a270ca4190811502ae04f224ec2470425125624a85e509391cee17a82f307f91c36317816909ca344a363c6cd0d8d18f638b870c8bb31cec35f862b0c7a176419e4d819a1a1cb26bfc0fb01b135f613c8d509af70ebc2a14d4185da35026bcc46d08a535de1f580869aeb1a3c6b9c65100d135c634686b98e3e1ae235ec6fb0d791cbe2a7856a8e231c442bc46458c8a1cba6b7c2ed1a911926324872d0c6935b613c85969ad70ff42cb4d6981aa11526b3c5e70bf6125a379c73d0de51bf61e28ce88c8f191c37e4cf38c6233ca6b2c27f02e23542676c63119d91206240848300650d4631883509ac704ec0ef4d618c3e04ec19444c1827612ee26085ed0975357e20083ff0065357631586150b5618f22a4c52f0a91356e29885bd078a186c2aa4d2387f2348a6acc5310a6a08ea387c6490e1e15e26abc5790e5a1cf438746f78c8e1bda1fec3fd07f600ca6aac02f02e9354e29985350065354631882ed06a11b7638b86dc9a4716a46914d4f8c5618f26a6c0d51a9709e41604d498c3e04ec1914d479a761cea6a2c3231a8717ec2614d418b16161c1a44d3f85ba0a7a69ec6f31a771cf43964331866201a435d86518e2a194208bc2f10bfa045c1914d3987260f2218ac04104a6080c10f430b8616179c18a40b7807e0a6405b4d378292044409081f11a6b19bc699c72b0d1534c617383489a5f0b941914ce98c3a33a265ac3dd07b232d2696c203043934ae306830e9a53328c1e98caa9a4f0954129829e9a4b2b5c1e88ada9a4718c4139859698f709041238c7a9a43093c1258c7c9a3f014c12b80869a3b09341964d1b80aa0f940434d198536345268bcd15017216a414f4d15807e02da34ac72b0d291b4e39486d29a270d0c2ed84d89a230fbc0434d0f8b821162686c73d0d7d342e11782d7058534260fc813103c5341e0ed83289a0b04ec0f24d038c6209cc1b5834c99ef168c67b4cf18a5a182c2ce8cf09a0319f438f866499ff187c2fe4cfd8c1216841b1863499f718c4176834899f31cfc360c7310d8133de053829099eb0b8c19e4cf385da09e41a44cf1842214f2677c6610e521b82676c2ed069533ae39e873a99d314c42df82390aa9) (ReplayFast.packedGroup 6 0x2947408ca700c20f346558d2907ae32841c9848d1bb23a4c32d80b1080a0eaa749c0a51d02329c1eb8ca1091a376460e80430416019403383cd0ce21a8c09181270016004417f8e931922156c68f822b19110c661438319195634a41ed83d7194a328407e8bfb01160e4c7408ca7079a3a4460e810f18ae0eac25a846f1bed0c6614383cd063232841e783d51946329407e8bfb1d323a7474b82af1d353a7665083cf1946019c1e6821504023a6e644854f1d293a6618c8ca107aa329407e8bfb079e328c14383cd073e3a5429f854f191208047424e9780c2019c34a86ad05953a5603e856a86330a1c18c800b01162fec07e8ca5063b02947408ca700ca01842468c1d1bb232a409184110ce619740584319850e02947408ca700ca01845678ad1091612342488e91183a376408780a918ae196c338812705fe324418e83190bf93a4e0528e81194e0184033848d1d22376400880a9042a1a6c32f4e91814a3a04653806500c2123460e8dd91d1f02a471d81229d1b17f408c8c669d1704440c381229d130f34743c39307553a160308067055e022c11480ad1d073664350420b8416329c740c3dd07b232ac73fc5cb194939f66ec84231cf7024c05c4e77813e05d2737c06500ce085c093854d8d3619d2105c15918ae134c73b8ca507aa32841e88ca30e560f6c655854f191239bc2de853f079a0f04248854d183a043c0368075010201940338acf15a20eac245848d07f216942fe8ca90866165c1058095006604641758c67043e062c6408123040219b432a822a9cf3022c06180ab1b32198a73bce6f02b2315c60e810f079a172c6558d2907ae111c6508bfb091a0e4c73ac3ab1ce730740328061080a108c5de8dd90116048c71d80aa9cdf134c7368ca51cde32841eb85cb195539c60908e45025939be2698e6d194a0f346fb85cb1a5139b61e683d107aa328c6fb8ca09cd70bc4019445d80c2019c14482c8845b019403083cd086e2b3c56883d108ba0f641ed8ca3194e32ac02a8d3907260f1c2a6849f095e12d462b843d17f612442fe822d1cd6319c0ef8113038a03640968bbd0cf63664055818f091a32a2735c04300ca01846d48099023206ac06d803301f603dc1038c8d177a320414380ad0cb619f4736422d95a22b3c1e88ca307b2329c1e68393078e12bc1ed8cab1a72153424885fd096a315c24f854b0a9e0154021806500ce0aa41168c670132046401981ff04ee39ac15e86a51afe1a040d58e6d8e263072116c3d119460f6465383cd07260f1c25a8c5707b632ac69c854f1912127c29f806500ce044c0e2812d0d021a941164e6b879a0f441ed8ca3195634e429f854f0452322206cc09101ee0362734cd4f19f333e419e4e6784b6087a6bbc25d043921b627184e710d933760218d76993733742918c9a9ccb13f428489e09cc7147c5a44e61811e030a230c46100c2119a72fc61d0aa939762d9826d0bb1396e1ec8b809cb3129c5484e579bde12f272ac5fb09791cae1ef872a9ca708041094e51852e0872727ca7b06022c024e3c9d9138e273a726c02b1a29392e2d086389c9318c41768cfe869b09cc1a641a9814e06a2723c5bd046e1552722c66f0cf5390e04981749c8302640ba4e3f81ee02f271ec6010c6d38ee32e867288330fd420c4e3984720ca271bc115027938d630685fc9c6716f430d83c50aa138c6108860b0a7538be1998e2d85ca34aa38ac3590e2938ae308871a9c530bbc11d4e2784de0a8a712c26f0581388e13785969c430e2c1914e1f868a17f26ffc5bd1bfd387630485a11c3937d63048df49c3b0d8c31d4e1b85ce0d2a70cc2791bf9385e1b28e158c1218da329c6530e5935d66ba81ec9c2701f404081fc9c23082c0194e0f80fe0eaa706c3ab0929382e1e080329c1319bc3254e0785c60d0a702c5990c0e18ca06fc09b01bd380e1398dfc9c03086414f4dff878a113a6fec3691a6137ee6a386349bf303f41604df787260f1a6fac3650c7537ae1d086cb00d1377e30185389ba7155c3114dcb8132035a6dec6450e4136be30185590c490cfe171833e9b53026406f4d958c9a1acc1674d7b8132036216cc2d905ae021a69bc4e91a2f167c3194d139b020d0267ac64d0d660b4239ec5990c751cc6263862281bb03ec06e44518b121142395c39307951ca601b8dae813b013c04e470d87ea1c32392cda11a251c8e0bf8d368e3f00fc68b471d8c3235ea38cc52f1bd51c5e0cb8dde8d7f065435f47158c5e33d2389c0491b511c462978dbc8e0b169c6e947038b4e372a37fc2611b29127601d849c8a8f14bc2a343418c5e0d0229cc52d0a71048601c81208a8714bc2a142158076085210bc03b042d084e01d8212874700f41d143a1807a0e82056c037015902be01b80ae815300dc05440ab806e02aa058c037016104be024812e825b0124096412b809204aa092c0390249030602380c0818b011c06240c3808e030a063c047018d08a602582288457012c11542278096089a093c039024d0e9601e83a4845b012c11641238072048a1d9c04d07650ed602683b4876301341d843b7809a0eda2a2c52f0a891b9639887028ca71cf432946418e2a190234cc7150d31197638a865c8d631c5435846678e2a199a36cc7150dc91b5e38a86d88c7f1c7c31f46a38e3e1a8a33ec71f0cf919c638f86708d9b)) (q (ReplayFast.packedGroup 6 0x39be4b784fd12e91cbe1f2872e8ca319442664e6d86d233b2397c2590e5d38d634681f49c47080c10d4e1182023452635c2ed0c3a0c8a179c2f304fa0d22612cc6b178e061c6124dbd8ba20e3a6dbc25d044536b623f8e489a87126421584969a7b11fc71a471d8a5e1c72694cd3d09b121466de8622909b2134428484f8a86188c1d684c509712136426884e9957193c6d64ca984e60dac67d4ca786da0c32384c2e50c3e0c8a36fc65b0151177637d85dc882b14e420a86df0e11329630e85fc99470a9c151821904ea00ca426c4f71099328630483590c690c9e17f821281b3024407b8d150172036406b83f90b820c9a644c5bf0579190e33b8642885b15ec2c48430883f10b420f85968ddb03cc6db84628d37048419686bd0ce90c7e1e7839102460c7c1d042298a8208a2341c0f30d1a1b8c0f78463035610dc06c46778cf21954095822703560aa406b45ef81d600dc024810f0c9619bc2a54553832602c22a5c193024512be088817f0245019e033806300be1bb4266448b87e215aa22bc6cf0d05114622884568597193435982ca8103020426a446780f613521a2c57b0b1210ca193c5a91c450c7e3658676863b057426a430787a6193a116c61f0276350c6b0422b8c3a16fc11c855284170c9c2f7831e840f080402e805f0d4a1af434d822b065e156410b41ff891612442fe410b80c201941058e81194e042c64681ff021203ec0808ca517f62ef41e883d50116328c650822d091a30746ec8ca9060e1044055865b0cae19c433081230186043408781ab027a315a0ffc10b191a07fc65083d707aa32ac2e78ca483ff042c646820b008607fc65283d107b6328c65582631a3507fe0858c8d0b9e34a47448405021632341e6804304160154043825b19020954644820104c232440ff8bbd1956081c032806100ce30741a282ff1cde049c2ad866d0ce6195432e822901560aa4044808b17f6111c06d42079d021234653410b840e328c1e88ca502162ef41e78ca108460f3418e83aa868b30746548e7d0316319a18ec20719460f3c65083d1194a042c5de8423020600ac05c42c78232024c1a2817a840f01540858bbd03fe00fc1638e81194e0f345678ad1040e32941ea8ca107261234245849119520c747368d39096612d42a5854f0bfa146c23380f701b2024406d81df057a046470844679912315c1638bfb0586078c15781cf11590c767408ca7040e32941ea8ca1091a32a428d8207194a10dc7408ca707aa32841c9820b079a135424f84b518ae0eac60e810f00ca018420284670dc60c6633e812e840f042c5de85cb03ff0f346558d2907b60f5c6528ca108463a1a085c31919020104163820b079a07fc0168021021a081c12f808702162fec07e8ca507aa328418e82830439042e01083cd0082082c12f8087021a00bc0528e81194e02fc08584af19460f3c650848d1ce912be2418c1d014a3a04653820b079a2b3c56884d509660c1c6ec8187091e3a32118c1190bf9081e0ff810d005e0c6464080411d02329c10583cd195634a41ed83d7194a328424682071cea2fea103c027004203f422380db010e37dc69c85bf046212cc2a941ff863232040528e81194e0f340ff8cab1a520f6c1eb8ca5194212346ec820704a612bc5fd84471bee34e42598dc2895f32ac1eb8ca11a5230741e683070e5637dc2de861d0aa512260878122840f34a465583d719420e4c1ed8ca500aa010410583cd010e081c1d543079d02329c032849f096a315c08781cf02463914389420781fa2fec60e8e81194e0f342378e731bee043c25a8c5683ff0c6464080411d02329c10583cd04be081c248848f0c1a15ac6508ca91bb6088c10f83150a7e0f542098087050607fc6448ca501fa3a62103c3191902097c60e80a51d02329c105806500c2019c1e68acf15a20c1c65183cf194212342458dd9091217f4103821f043a0bdc14181270ce61ac416844898ad6186c26a43079d02329c10583cd060e12cc26a43078632320473f82f71d220c1c650445d85ca17f2183c3191902097c10580411a360f5465280fd17f612bc60e80a51d02329c1e68acf15a23a5410e853f0a9e0a0c64482af060e17f42448ca91bb2104c7478e84860f0bdc60e8319190201941838c95033e117409386710d5d3a4602a825f183a01040528e81194e01940308acf15a2123424583931bb217f409382070ce60874019865d050602240544e7f8632320412f8e81194e2b3c5688e7f1942122c2fe8e83840e087a73fc3191902097c10580411a360f5465280fd17f6087c257c08b063232040528e81194e018403383cd159e2b4401881ff0406081c64485fd055e12242578ca91bb20f2c209853f01563a0c1144319983a02947408ca70632376473f848d194139fe74983d51cfd197e032806100ce084c34d86750cbe1536090800b01510c667498319050e082c2a68e8f1d2e328c1e78ca119ba01440278c5717f6043c0458e909d1f0194030800d00223a3a74bc3191d26082c02a82870a9a337465083cd010e006400e8e81194e019403080671d2e19cc09181270016043c08882ff0152315c6338c910cb612d434b813d07960c6c10a81db0a7e32241cf8e999d0a2fea74bc06100ce197434c80b1073e08522a6c06500ce09641328c891922080417f81270a9a084a749c319050e) (q (ReplayFast.packedGroup 6 0xbbc7b94f978b5a1c3a7cac09302f5325e64b8193188108c6118817a8aeb13642ba871a9f2705a446e46838c9e1a0a7c8c16502d6221a7c7c3f908653e3678281e09f17310c5ed819319393e260cf81a119392e9e0ca8199174d37661fa84d89aab00ac6aa4c47988e37640cb819b174131ce61d8c73030e2f527c3c055078600ca7c2c25704753e0e0818f38991308e46444e398c3a38e27c0c2a31e0e38927bfc051009e078a6bfc2bd1afe0b126b4c5c11ad13df61fc85a51bba3c142194f7b812602ea700c2711c013de60ab813c9eef08e430e822b0642155c19586249eeb032c2284f7384ee08d4106453b8b32181c29d46c38c5e1b0a7b8c5bb04de0b542d382bd062a0a7a7b4c72d0ae63da27b7c26f0b4e165a7b6c0a706c22f1a796c6a90e7137ee6fd8d4e9e1f05247874ef784923bf269ac1491a6937ae0a18ef6879f0f3c6f546d7809a1b5a34dc14b0d3537c63188df0994b35646524f1f8a3a3c7a739c1431e5939be7398e6e9de715f477945ef828617ba245c26509151c8e01c87229eb30f747ac4f5382963d4a012c3e7004936460288d90994f0ccc6534f0182963c02798c0e91e613c360748f0c9e130f5c7844e53847e394a2a5c1490a9539e60718e7884530914114432784920c9a436c4df10d936be3088dae9e2f097c7b14ed182ba3c5a756c57d1da11c762d6871c9c8f18747234e5184b6394238cc6150e311c4e0a087128e23185438846ab81ce0b3c75686aa9e0b02447824ebd81ee3af26fbc3df1bed34e61ef8d389a5b01046964f6b8b8203541624f4985d63d22713c2d51c4d3da6686833c8adb15b42b88e6882f309840bc4f6784b6086a7b2c10301793d8e1f5856a9ec3091429b820104293d7e2dc85d31ebb160422a4f5b8b4e174a7acc1530c42133a7abc1011e713d5607d8dca99df33bc2314e8f8b16165422c465f9d1e197a7a9c2ff024d196632c81f69ea3040c2138e7a9e9f15ec2c5829e804b010c0818423010e00941d54f4d81fa036a688c2631a213d2e050809f0b2d3cbe0818f2e9e930ba40194f478b720fe42d285969b2305546c84f4581f60272653c2e5194d119e1f083c8858701fc23342bb8586162c15d4f43927633a44fd4f4186ba219a79fc3331a5d3cf62f383229e770e342e94f3981263452766c10f1d9912260a084888463046c1184f378116038c0554f358402089a799c3e3010d3cc60478f0c9e5f108c05c4f2d82fe06b40f74f2b85fe3bea153c3f11e510a7614e8583054d115e22b83b49e53057436a4ca5805a08ec1788ca49e4f0f941e54f25885602e2791c0ff017111e621184789e4302340554f1f829206e477b4ef98d7a1a02766c1411df23b3278ec1d51c6d3c6e0af8d1e9e331a2c0fb4ef7821e3bda783c09101ee02e23bfc1db1e0d1df63bf877d010d3c5e1f684d49e2b024c38f4f13809a0c1a00cc0190042021a00bc017003e021a2a6cd990a990e561ca83aa9bd701341c88dea9e2309942b54ea383723a8a257c149095d025604a80970b2d3c3e01c81f70d161a34337864f000a048a711c2531c453c3621d80c2838307047304edd80723b72785c1d901b13c261c8854107653c1e0ac8e369e0b03dc68a4f0388fe130a36ac03f01fe021a224c4430892165a1d0c3cf07220ec41d0869f0da91136225844d0b2d3c0608882ff02413bfe121832c8c9b193477ec6bd06593bee124832c9df3391409146d78dae35cc00083b09c6b03c471a4ef7832e34d60f78d35024534460848d109deb023c06046bf8d7e2e540c18b9e9de7163c29a8ed1017201f4080821f053d3bc62548a988aa703ac2a94eef8a422e1a776c0991aa53ba655b852715653b462c78ee896573b445768b2b0602299a775c0e514993ba61528e6705453b9e2fb85e31dcb0e7424c49478a82251a771c2fd02960482770c1411d9b043c0954dc59d9a2db41ea8b8095d32ba46e28b009ca70c047294edf82a2052453a4edd9ae619cc0914edb81ee024406b4ed9861e399a76bc08d0151399e29a8e669dab17e42f583209da7178c2fb84989da33b4453482fb14c13b4617e82ff15dd2d2e5a3852716953b3e07e8091084e02e2574c24b048a2ba2766c3db07ae2d926c7c2011b1d3b2e76581950306296a765ca6902fe2a9a764c0eb01e628aa763c88b111d3b16327864b0cb61536337854c9d773aec510819314d13aee0ca8eba9d87007c03580b89d832e042938b869d7f0ccc7404ebd8122036a75dc19914212c4675d8b2904822c4275dc24f048a2c0a75cceb715be147c56d4eb78a4614845bc4eb594ea149c5384eb395a605fc5574eb195b605fc55946c38df61b0c1a14eaf832e2a526d8c1d5064504b60968db109993ab633080c09d0314d4740488b8a6222342ac888a9d572cdc3108b849d532a9454f82ff14b53a9e22383c89d4b14dc5694ea3828604b2750c0f119e93a7e026804915193a762f585f709793a6e06584548ea314d412f821e85970abc165474d8e9a1d440434e9988420f9c1d54e9784b20c8274ac15506450c962f585f906493a4e2f585f906453a465808a7b05fe2cea746ce8d1462064c53b4e8d832e066c5084e8983b20c8a71ac64f1c693a160af808704c209741504e8184ba087a73fc149048a17ba6d3c9af1b4d39f65648ac105fe297273ac255047539ce28484f712e1) (ReplayFast.packedGroup 6 0x3e1c8004f33806208dc1e44e078af63d726d6ce1d1b6a3f8a6bcc01b19e60dfc6b74d578eba0d843dc4d4f86c60d9c3a6401b9ade006c6f48257047604ec30f8d4f0bca355c39784c29aaf38cc039838b1f85353e6f48d6f04ae35646d64cff9cd633fa68bc61f08fe27f2685c5b900aa013c1fc8d7899f30f8c1f6844e93ff35a449b902093fb014402a84c2812b02e405e85a7012927e602a8f3283e716542c181f293eb27d446c850513dd27d627b84f911dd27961b48e2e93a734e425d49b986ba09ac1b985d58b6617524bfc4e31a2d257e0c98bd6926f0f841e54917846e397a471c5b113f9223e20080d108b120161ab81691c0d200e29685991aae3732324c64906851766298856a8baf167c2718f9c8b6316c42cc89f48b63274c4bf903513fe274c4bf85b106e624dc2eb89f9208a274c4bf8373126e16ec16d837511c61cd42ec82670582035482345d98b5614bc4e9897f06e624dc2dd837511c618bc40288030df627941f989b91ad2035423884731a15175e644861d045608e448b89f50aae3fdc6e6895f0e6a1c1c71845b193fe175c2d889b90b5627e42d989370dfa40fa2ebc9ff13a625fc2ea826d04d624dc48b888f0e5a33ac6ae8c8913f117562ec85d50bae33e22eacd4f0baa1762447c88f13a625fc1af8dcd13e9411e4dc89e58a1a2792822c639111e139c4f24df184be08724e9d04512be0b9c4f28dfd0c1a20144018df113a627fa822d04511c627fc28889e4a08b279444789fd09ce27fc822850d1371411665489171c3a1cd431e904513a714244e950458276187c6f4847f0986089431983ad1fc227e2821c4ef0b3e37d2820c093006540fe4e9850913c90b6615e82d902660cdc1054f6982720ca22b6c56d20163da431a503d83be02640f14d818c1a0104188446f88de3a6a4c3c2e5130d18fe6c0834280b719c431f805b024140961fc90248e3b156438e47318c261cc26d7c32b1b5d16be1f283c88a8716bc2a14e278b4e389a102c2050501213e308884e992f0da40bb45038a0626ca5eccc9717b11c462ac8710a07340e41964fff8b663ffa81dc29101da0a3281cc565049214ea77ecefd0d0117fe2ff85e71eed36ee0a880f31b7540de1df844e9ae335c4196503586be223a723c3c50c6637fc72381391abd40ce2ca844b058940c613685b49c1716f411b8455089e03447054ffb877e130a7dec5a51f793f962dd82db0ba5261e1998d4892fb0f8c1e54493873a124a4bbc2dd1fc91bfe6ca824d049e18920bec115013205f2228c97712f908b609883370645041609d861f0b82035468281e3020a08b411a822f08a2395c26084bd013e0eec2fd82c10dfe0c8a228c15d010e0f8c1f68450845b08b46b08f6b077e09ec735410581aa170408381051ff50d161a2848d085900a6014802d02f525de4c384f712ed363e11f8d8e8183022c060502f85323d5a816c3e90086013c07d81789ce706d40728e731b363bd25dccbb903423062217c3f908da10ba815c53b1b6a38120d3c4eb02d2105c29181a68833139420c5029821e3b72813c3f50df53f8e2ce8fe29f7b18c47de43a387ae0e8a7c4c1931f113f8630a8fe09f7316947dc4fab8b1e3eaa718c59d1c611be668d8087009e1142321c04b0c85105e1fa84dd082d1bd6782872b1f7115de37a86f90e361b1c2bb8342a04b11b4227502386aa248a810c0d51a1d403e28189be9ce3043c73846338c36403a0a3cdb50c6504b60a3812ca03f183424b501d8b4a11d41d485d307e2125280dc589086940661f4849aa02f035416990158b823892809c26f0b760b5415e501182d237662728dd88aeb05a42ba500f878a130a806c5b90b4a11b41c185d2a01715b46fd500982d2234a803c33d1b0218ea2aacf870aa9194e29686531c0940161df839a83e7010c01f843483e307c402e81f2a0073d2c0bd45518c3a1542791c0931e4540066f784be9fff0ddc6a74e6986e616cc1368e689ffb03542e08ffb9ad216541604ff99a5a082a7fbc2e506660c827fac27b058916d61fb85b49f4b3e941a14ff385b60aea7f8c0d503c53fbe2c582a29fdb169c1504feb846a0c827f4c2d305413f9e16e838e8e33156438c4fe58b4e0a8a7cbc52f1f2d3f8e2ac8e309fc316ac2a44d0b9a12342c0434dd186ba09ac2d08dd09fbf14244674fdd99e60bcc11d4fdb866a0c8a689cd130c6d3f6613683429faf0b8c3298ca0991309bc1698c889cd70bbc735439789860f8c1cb4fd580820c4a7e9c0bb1ef609fc6a84fd181aa0aea7e7c51513893f361398f469f9716e423685d29f9303546ee4fc78b66353a6e1c61d1b853ea62368fa91f1d3f16129823a9f7f3efc7e285170a2226c27e2c9e90a1e26f27e1c1e303be3f0604c80da9ad7014c31885a50b7635f413c823502de3eac6b54fbf91ce234c28688c89f7b16ec6b64f6f8b763dba7ddc3470b2d3df62368f7c9f1f16942368f8e9f7311b47dbc3f908613ed67a582309f67067c5d74fb181f202727d7c13b03c5121e09c8487023938ae2978e2a9f5b15644ce4fab8bd60bb46a881711b4205bc6a94df18c3e37c27d4cf0508a53e9e499823913d915462de85509f4b15dc38d4fa382d6059444443a38a6e0e8a7d0c187178516d62da86fa9f3f014c02a8554841b083c1064f9d87ea105a7cdc72b089d3e66101823a9ee7)))) (q (q (ReplayFast.packedGroup 6 0x24405b4a09a06a096c59f8283033202a24f6c0e501e229024cfc1b5147506b60d681af147126767d18f931075266e4cd836506ae26224cdc89b06b221a2411c8231312408c4b54985923e2dba481c90315ad259621b8d3887bb25941ee83db16f1259672d8b86924b14cc74c491f97021504585490395861504573482f87ae0f745b4482d9d4a2b9a412c16f02e2354a40cc6a9052113ee27d81930302296a29ec2630bb1096e29a825a82a72b141428aca804b054c01282650b1e14c4199856b07de3a041f8837f104a33ec29e88231d020dfc577882507162b2c5a589f712c6084448d453d82a60ccc4b58e810b1e209467d853c804b054c012882d06660dfc40c8b52905b054c012858f105a0ccc1bf8b5319f6208a416c1530b1e15f419982dd06fe3a0414f48239046240a412c58f0afa34fa411c36306ba251240cce811c9e25aa313c53104ca3d8a2d8cd430755158e50b8ac5050e2b022a3c21d06120a8a2a2c259047513ee69d8a5c876301fc03e85d882a7054c1c28627076213ec2c785f90afa178c1868cfb053e25ac29ed05113110ec60a984fb004a17ac2c785f90afa14c429a85e306460c840aa8385061a0a7c59588fd10c60d9c5a98259047615ac03f902082a713ec19280250bd6163c2fc85310a6a14f40a982830c4e0ec417b836f1aa20c8c19081151d22172c12c8563047601e403f8d4b1f56354c0698d7a876313ec2fc85e306220ec2265c249049a2baa1d8c153050614f419280250bd616142c785f90f760dbc6a88323064204546a9809907620b044928d5904b237a21d8c5310a6a20620a9c53d09f600942f185b110460d4c4128531123e24742f585f90642089430385991b9a248448d87350e661844383863d0de2188c31285390a8e151439884cb02a640e41c885ad0d6e1b4c1d8482586a617dc29885e3194e25944b385990c0e37344b487350e66184438386f10c4614e42628ee4904725ac6538922903b0b6c6a5481985be0b6c11d45b18bf217ac19084fb004a17dc2f18e9104b217641f583f10931158e2f585850bf215f42e9855f9d2e176229ec5f90bd616c41c744fb8bd617e482685f90bc60c3c2f585f906da34b4190443588460eaa1f0cb750a4a2dba09fc5310a6612d41e54025804a155c2f585850bf215f421a88230ba6209409f83ed13ee14f447583e1103e056419143e188e6403a09fc5570afa161441185d3086a17ac2fb813f07c211c44fb89bf09f612e44ec413f904a155c2be85851046174c21a8a05103600944fb813f0c42131c4ec8e9d1b221484564413f8aae15f42c285d3164604fc416881e827f14c450185610abe207440c85eb0bf204fc4178adf01e236541548562905f17ac2fc8e94905b2cd42988a030ac2157c40e881901c2041c081847715be28b44cd814f1d4220b40538d74904b208c21a8025104a414a416c1bf16b520960428a05104a14f447589f709f227aa412c5570afa16144fb80850ba614cc76983ab08423aac2768894904700943134435804a10d4313c5eb0bf216c616f82db0ac7356419044358a62009482985570b0a15f42e9845b130a13141f6843509b6381439b86470a7a189c2ac85b111de158c29446278a6227ec29488ed0ac707a46b2453d8bd617e46a4822d09a910d626285570afa16142e9845b0a6210d4052853d0ab215742ad882d105e16c44cf8e05166e2c9439b8647209e14a229ec45b0b3214c44fd8b851c0a1cd436e89ed082e13d44ce846d138110d626285570afa16142e9845b0c0e1634298853d086a189c50485590ac61594411882513f62e1469b8b3714622c9439b80ed0c8e14a40a78ea1014e27b427c8d749413181c2988a09105a20bc2d8855d0ab634dc2748737166e28c4592864701da36ac294453d8a620e7429e8a09105a20bc2d8855d0ab6267c59b8a3114ee2c940768dce8a7b181c2cc85310ab2158c2b28823104a2e147028b37146229dc592873501da052c3838cf5050e14f24c2c5570afa16142e985331da60f9c1d58421084626142ac8eab170b14c44cf89fa930b14c4504882d105e16c42ae855b130a267e2768d64930b2cdc5188b85164a054c07683308c4f3eb44cf4025a0a60e24012857d0b1e14c429a833506660dfc10f8d6f053e189c1b18dc68c4f24842ac891e804b0e2482985311406281430886010aae15f42c285d3065617dc2c785350bc60cd4199833706fe087c6b78cfb053e261448e835919fa2bbc58a8733050e1bc45108627004a131424c5053940e14c4505855914193a967528ac0a0a34144491835515dd408681081fca0a3281c1088922a09f053c0788330a09b0c541904147828e14e2825c36d0439124e26d8492a09303dc043430385c60d64181504784b235622d7c5310a6616ba822c4f313d540fe2f585f9056e0c8281ac535052a096e12d821ca04316142c78e9303b20b02800c5f70bc63f761f484969f3b002c2a54e759cea0c82776c1151dd93d7625a844e9c9303e41604de994ae2d841588b2887df0fbc2ec4d6f92d225942ac89669acb226444a8559112d352e2dd8d4a892335941768d6f09220dfc1a544919af23eac6f48f9d046e187c1768da11bde392409d8d6f02de3d747c3803309220e6c2ca837f19f513061dd84d10981361e1f68d869f3b35bc6f4825706fe3f727aec61f046e) (ReplayFast.packedGroup 6 0x4410b8a270326067c5698381167d085e1c681cd00222b4c7598195205e2cfa0e6c0c7165a09341248b1b16962bd2008c0c700223a4a046c0c7165a14d417b82ff05fa2bd459f829b044100461138b65018e2cb40a580390bf214c42f1805106f6073435d86730592023452480470c961a541658af506220bfc7808121155e04340088213042e156c51382871636217419785cd1a6d156e29a8533007e4102165c22716ca0b2401c837b018e2cb40a5808d1492011c3258d99039a19cc02885850afa14d4299804116960b2c17b8121021a002c0888033155e024c51380a9050637c42e942cb818e2d2c58d8047165a052c01c8535062a08845838283059502361138b6505920734339837b00a2031c596814b007214d42ad8b1b0b5e2bd40208eed155e044409082f705fa0c543a88221167e2c1c5b682830536352c5138d99011916be0e686730ab62c6c1138b6505920dec02880c7165a052c01c82ff1e020484557800500223bb4325803f0d2a289c14382128ab7031c5968b4b15ea3c0455781db207e3d52164c0f501e634ec58d41cd844e2d9434c82c901ea03a40e68b1b14922c1c1e6c255056f0adc6ac42c98072089c5b2837b018e2cb40a58d7300962c1c00280c7165a0b2418a8af505fe1d3a1bdc3cd07b20f445c28b6885930bdc34d4227844e2abc08880c7165a0b2417b837b0d350b261138aaf0222031c596814b0592048433a86bd06f60cb2046c08d01da02a2164c227155e031c596837b029600e42f585f70bf217c429885350a66178c17f82fd15ea2cfc0208b4b043e1d446ed8221062a0a6c58d808516da0a0c5838a2701da012c76b865b0c9e3c4c4178b631d4e37ca113c0c7165a089c56982c905fa0e1459f42c9818e17e42f182c9144e156c57a83110b5e2cfc756828b107916be06385f90bc6156c18882c9044e2b4c1c08af5144e163c2be8b1b05420a1c41e455b844e2b4c1648a270b5e031c596837b029600e429885350cfa1d44110831516da0a0c583854d0096192c42e855b10b519f61138ad3018e17ac2fc8db1018e17e42f18c97061d16be076838d16350b262fb85e30591089e0638b2d0296089c07880eb01ca2c6c5138a49169600fc817804f1dda2cac545897d037239c21bdc251049a2db42e78b1a844f031c596814b044e19f2164cf510935089e0638b2d0d1a1a3c358822715ea0b2417b837a8593031c5968b4b163609340a580390a6214d4299875104420c5410f8b6d05062c1c0428f1305922d8c15783c9088e29221bdc0c7165a089c57a8b4b1636093434686b902960cb2113c68d0d72052c79540c7818e089c58d838b15a605241bd86810d1a16bc2e58b6c8d0303c433ec1ed037e2d522d7c2271636093c1c58ad301e2052469f80390cfa193c417892688bf093c7894227844e2c941bdc37b018e064c0cb8a271ea22daa113c37b044e19bc29a845f144e00fc0498e51205e2bd459f8301070e2b4c0a48121021a043c6a980511515117e1138d990b5e117c524808b01520a0c12d86a115e9117e2d7845f044e1a0457a838715a605242a686a185161a822d7c0eb1649117e17b8e8115ea0c04350437b86f62b4c1138d99155e16bc513818708be0e1c58d445f81da117c76b45af955e28241c38b1b1b5616bc08882270cde062409082f706023a0457a4dab82b6031c081803f044e1a540a6814116d22a2c1f68d1f1b222c1c12e8af506fa2cfc1428e5294132b4c1bdcaaf044e04be33784ae818f089c34a8039025e031c58381cd06f62c6c1c58ad302922d54120804b055a36522d7c37d167d117e29a8283050e35dc57a437b964a16bc524837b144e022c1138695018e2c1c0e6804b025e2d946cc8039029228240c98af51e6e08fc327868d0cca117c0dd8b5488bf030c22f81ee86f70dec29a8e5115ea031c58382270d2a19bc59f83011ca60a0c7088093155e04440c4812102922c961c38ad28b5f089c34a80c7160e0734337804f0d022bd41c38ad3029216bc01f80911aa604345208b3f0602065409045af818e2c1c1138695039a1a0457a8a270b5e1a861bd8b3e8d03013c13082271b3214d40208e81043a394418482f70506289c59f819f0a9a3b5c0a08aaf1dda2a2a2d7c28b1ca507365b2853501ea03a40778b1b1492289c5208e51164a2cfc57a82831ca5031e0978b6504ae356406380f501d22c6c15b8a48825f0f3435040c7818e0c6c545814116aa34fc01c8d730cfe3b840db838b15a5031e12b8d5905522d5418d8a8b0a6a04bc340867f0d66199c6d58b1b056e29240e680c1018e289c21b843b1ca22d8c57a85af04962db26d5c2571ab20aa429a824715ea08746bac2830599089e33d8227025f0c6c0974927951614c429983cd0d420fbc5b683d316c60f241e58447093e29240e7871287df09941f746a18a623c446e24227960e1a844938b6d048a35d411382011d7e2bd26bacb55055a0e2458d4d6f83b6372a493cb550bd61614583858d0bee163c29885cb1e2217345b283e507e22c6c15e8b63089e12e45b482ad094610e4493412f95160504087812f12fb127c2988533094e12b45b4897d16c5352e02582450c9534fe0258049160e0c6c5454d3b871a2b4a69bc55916d920be1e6882f07a62e1609f8b62969717e42f190351db114f61e6853d1b892c960488e109483)) (q (ReplayFast.packedGroup 6 0xf4c026853307ce0eac2028435142e29745a5842302962b140768728801b297429983ab080a285c02186630ce6197434c80b1015e03b40068ac5064e40b4564466394ba013c2c7857d0a6212247a98a7f159204fc0ac8e851a3e240c42144e5886a0f9c2e7843f142e2b140768533075610141f78a5d1592108c0a580b10cb619c409382f70ea239f221fc535050637c42b141c18a6a14cc027809103810ad62238d38838300cc2fb85f903b2075c08e411f81f217ac2fb85310e5612f40ec80b782aa07f2047c011011e02dc2988011086e34e427280110bee24942f18497023e0f9c08381c100a60a662f585f9065107062fb85e3092e057402181c1010d022e04586aa838317ac2fc8fda823f0f9c083815d086a249433e811e81c710dc071411f80a202fc0218ded063a04dc35c40e38a023efa05bc531086e34e421f8ad6811f02dc008808f01c62b5c2d7853315ae0f7c1d58405086a285c73c81d3159d038e008853301c60f9c4928107086a0eac202811f14521b5473c411f8a660f9c1d580e98a62039e2368d3881c702fc00885850b1a14c408f858d0b0a02fc229801101c60fac298856b017e16142c7826304b22c7458482bf055e212a071c0bf0b0a163414c845316ee14c443b88750ab221e2047c0b700221a8435b80e3093a023c29983e70756101473c81ab0d75023e21a8047146a0f4c1c68a1d01ce093c04780e902aa041c33e40e9886a284c50880c5828240a2047c0e707ce10d40218a15011e284c0e086650ce2198a047ca15011e093c07383d3020e011c05f80511b2205546f6810d14223b740a58a1f1a3e097450d8a19055e080406282290d4a19a2071c3ad056a038c07380e9086a173c50e46d583561ae2074c53307d60eac05f85850b1a03a215ac53307d60eac20283ad017e16142c682b5035639e42e580e988a628ac215843d0eaa1b54131825901d22c7c1578b0a8cc7122450842b5875a02fc15a85cd0cc6022c07486bb924a041c35c4663817e0eb42e682b50a660fac1d58405018a198c6cc80ab0b9603a235cc43d03f903a629983eb075616142c6858f08a628ac2158755087a212c07486d4856b0aa482382b516160abc2e68b1e856b173c15a82a9208e2c0c1588b04856b0abc15a85cf16311ade2998adb07ce10d41d58a17080a00dc04580e30156196c32b8661018a0aa435b904715860abc2e78ac48d6f19c40238ae707a629742448a7f0d6e2b240a582510c9d1ade18d8ac3056a2b3a350c58d075a161405f845b08a602dc438887309ee009227dc35d0c75051e2fb85330bc63f741d540e984b20afa05bc011028e02dc54d84fb01d22b8c0c58a5c8b5f02fc14cc5850b1a14c408f40e9886a2b6c07480470a6612342158adf0d0229741d58cb5029a2b9c01c818900fe2b2c05e828305360a645628d2119e913ee27d8a16816f051c05b85af070a1a840c4818714411a86508818d14d116be50a8a5b033e0e14553412d895204b224ec5850afa3cea21ec15d0d35085e2708216816f02fc00885850b1a14c421a80b7023f115469c40b7828e004421a843d01fe011c29985af0d360fa41d584050d422ac45598a5b157603a428d83d10346118c55386e30dc21b6c34b8661016e3c340e98aaa816f00e4044800d1a2a02dc141829b15462a7c123849d023e01a2350c6a114ee06241c28b4e8d4307240c58a7114de03a428d83d119de3cc234dc5e30bee125a2d7c011085613c221ec435087a2acc1c28b47031229c221ec531086e34e421d8ab114de06241c28b42886b14cc1f38434828f10f40a3855b002216142c680bf01263cbc22a855d0021051e05f80110b0a16342fb857d0a6214cc2f1814720020eac24b843302ba041c0fe867d035600942ae843708b21cac24f85af0d3628440d2838514d11a6e0d081a3070a28822d7ca7716ba28c454a87130116038c33f86671b81157601285eb0bee14c469c84c3135e268c6d34147817e00442c2858d0a62249422a8d3909ca004424685311a7217dc2f584b90aba129c29889a9134e136c4d586030ab226b42cc8146894f16bc25184a7151916be5b984ad152515760aa8f1c887b011c05f80110bd616142c685f70a62297401c842308aa2b6c69c80e9087a2b5c69285af09b6123456f8eb90972053425189a7135226b42cc86071c0a1cd438385390aba362234ac533012610ac7078f248b5f14c469c8a5d08462b6c57181a10a3616bc50b455b80a2156a2d7c5eb0bee16bc3ea84c30ab704542ad44238a660f9c49283ab15c6108c0d08a168d1f05740fe46818bee14cc2f183eb0b6119f60ea81fc8b5f369c01244e5887a10fc5b7438190da0e0427084e5132d0e06436889109ba21ba1bdc5eb0bf23882197c4271ec90b2e44384e910d5089e27584ed1325085e4e2887d09da272a008c01114d907362988533126d031e48380a71319023607c81fc8023031c596814b039a004410b8b1b0596289c046822715a63acc078819716d63d445b2852316aa06fc6b881f4844f085c06385eb0bf20cbc709822706410cbe5aa82cb144e023410b8b1b018e2cb40a585eb0bf206ac19083231a3a0b240ec86b7155e292433080e705623bd2165c0c7039a004410b8187155e064c5698ed5059317ac2fc82271b62384a113c5850b1e356472485eb0bf23a548104217839a) (q (ReplayFast.packedGroup 6 0xadc1878157001a05440008405099a020c1d986510172128c53740b9861e05441d98d8d0ca2222c0c984a31451020e34d8011124a0f7409782b70a66000420284cd099e0eac041807f061e00340a886951e0e02e4013808908d200e42b0864f0ca22ac451d8665093e12a47868a7d035604f2234ca6f14b628dc21d83db0cd61b6c23444cf861e00340a88011124a16c453880390ca113360088925001a07047838ec88003004434d8925001a0edc34d8011124a0f740ab82b7000213345378925087229c2266c69b002224941ee812f056e0c3c0068151007201a436d865108d616c221ec1811e410ece01c803714210c3e193831b1d3d0006006815100222494021830f099a16c423186e30db619c46ce84cf087a00045378039095e01a455880471d3e3bb452540018d9a3c4c00083b30ab21ffa2d8c011124a128c5b7456182fe1a02266c011124a00341dbc0e103823b240488f24861f054426686eb0da60c3c07980f103822dbc58f83b7079a247a187c4cd0dde108c36b8b6e856f004434d8925001a14c42998d3907be1cac21b83ab093e101421585651d92054426684230dd228ac538803703261d640344157801a0544008869b124a14c42998b811d8203cc0ab8d3907be1cac21b83ab093e10142114157801a0544008869b124a3b0415b8a350c862e0407983dd16ee013401b864f0d1a07bc0d5864b0cde04bc3288a7b093e023c2a58157021a04f215bcb77009a0034008869b124a2e040798ec102a20f7453d8039056d04be008869b124a0f740068533061e19542d8812f170e2e0451a8ec101e610ac53d83ab00720f7c5bb804d056f1944325808f0cde156c2578abe825f004434d86550b620034187892507ba14cc0978b351662287c533852701e610ac01c83ab07be2cbc02686510c9612a43378a87095e156c552412f80221a6c49282b70caa16c4006830f07ba04bc02385610cd2149c515865d149904be34d8011124a00343108b7914ea28b407986950cc6192c0978ee88c431a6c0088925001a079c31088e30a4e3ad4515842b0d2a3c1c7588ee903821a060888edc856f16142be82b701dd1586008869b0caa16c402385610cd328b432e8a508cc71a6c00680110c9601a433786e91eb229d451684af0d2a2ada32ac655049e09441258b1316962bb232acb3b049a09245948b4b160116c62b2800d01d6004434d892507ba16c43218f0f14f5190e006819314f516c600685b10c86064c53346438aca3b1a2d8c5650b62158453a45b18aca00340c98ec68acb0034008869b124a3ada2b0c62111c515760dd8b5a89cb16142c785310a6a095c11d8d1f021237e208fc1af023d127624e8abb02fe29da24ec185032e296a21fcb7d032e29c221ec045087a15642b0874500d110f6022853110221d1c2b2806888470f642318d8b09990f6e0d78f3086f703c40758a1c864f01340258b08861f05440a78b34842708f46ac8ae8838303cc775414d946e29bc538811f88761bb2077c03900762982057c5850b1a113c75e408f970e3bc45bb400d801a023c05780ee81f72a641e98a8c81df10f407c81fd03b20dea057c00d015e03ec008408f815e0034047801101de03ee492849c81df28dc2fc85e314a60e2c5218385148a0c3c0d182fd10c2216426f8856815f004405785cd0c4e17ac2c2858f0bf20b048238320815f00441f585cd0a660eac00680430b0a16342c7857d009e03e42e580af091a05742198cdd0382024412c82bd01ad02be008800d0b9616142c680ef1c26076408f80ae81df00441f585d8815f113c2ae400d811e004451e800d0b9a189c2728011011e28f400683eb0bb22b2456d8a5d029614cc1f583ab009e010c2c6857d0a6a096412f8ac3158239f40578adf091a10cc0488033021a049477b8674815f012c56280f514ba00e426283d90d0210fc6c7400d81de17441f380fd086a24940578ac10bee178c2b18a5d092e108c00640ef95ce2b6c1ed8a5d0426285c077832701f6052c0a68ac9205a2b7a07dc0af15820f34561820100962b9c125803b0086192c33780fb1d162a6a07dc3cd158603ec02785350a660264776803314fe0434321421394ba16142be8213029605345648adf205a174a109c04f0a6614d402180910066043407b8a5d15b62b9c0578ac1049617dc2f185b101ea2b141e68ac30402198c15482991dda2a6c33486a1024219b433986550d3208a41098ad705060f7c09f8d431c7d1a861c48e7c8cd3062c7928ae285330f3414c4663879a013c29985350086024401980f70bd617e475e80d7065216142c68531026e3e6a2d8cf0715ce02bc560824b00762b6c1ed85b10c9619bc02785330a6a010c0488033021a2974215869b024a39f481683268b6317dc29985e3009a012456b8a7f07be04fc2d842b79696174a057cae7056e02bc5a583278b0a15f42e942b795ce02bc56d853504ba3a0410e82f7061229741938adf029a1a6c15b865d88563c1a15bc03915960a0c1ed858f0afa285c15180ef033e15346a582b715850c9e02780430b1a15f429983e9091a057c1d59049086502be02780430bee0f9c49280fd015e0974740808702be407a057c531056a2b5c1e98435142e00dc29a8ac9015e0a0c12d82211a5a2b1417b8ac301da2974211814b024e19bc6a540af9592094429882b515ae) (ReplayFast.packedGroup 6 0x91408f8a1f1e36286a08fc011000215f424681470b1a019421985cf00ce10140068f370aa60a0c12d8ae9079a28fa080c011000215f424681470b1a019421985cf00ce10140068a7714622e2408f814901d62dd402683d302023cdc055855314a6002c14183cd1dba096c5744101802200042468065001a28c40758a770292020c0338658810701940088001091a051c202800d00d203bc51880eb023e2dd408080831575047e0088001091a0194518857d028e16342198067080a0fa42988d39056a04fc21b8a53152a073c73c4101801a0044000848d00ca03bc51880eb0afa051c2c684330b9e2e2403481490072019c20283d30202294c79b865b1b3219c47898d4b091209445878a9506362cda080c011000212342be81470b1a019421985cf01de2e245188069001a010c02783cd1dda2c3c73f8a9481df1474006408f81d6020e2578e3b087901a60088001091a003428e8a7680cb01940068523001a004421a80650002123428e8b7c80cb01a481781010a6a3944008843500020fa400680430bee17e403280f3038229c457c8ab3009e02441e6902d095e354c5858b310cea047417f8159010e098c1038b8080cb01a48178011086a019c000848d028e1014006808314e2296c0478a37035e03bc33586610db61a240f7806508c616bc21d8a6e81df00340d780110a620f6c730896514dd023e29a8e51002200040418a61086a29c4034902f01de019c2468147080a0fa400680430bee17e40278091079a40b46a98a6314ce0474025823f029e04fc53783d10d05020e080801100ce000400680430106013c048902d1aa6043469a81ab207e035a041c069205e040429a8e51002210d4033800107d20034021808302f2023c08f812914fa14d472880110002040402183e902f201a48178ea9086a2acc2fc85e3062216142c6853102b204fc043845304c609545508ab1157e10ec4a34129822206bc69a411f801a0524008800107d2290c51d8a4d147e28e4124813f149601341e88560811f0034094808e810700340a4805100aa04bc041808f821e34d40d6899e81070044000848d028e10140068a8d147229f41e8811e80d3040429a8e51002210d4033800107d2003402185850b1a17e42f1831300d2023c81681790382014402a8453025a04bc0418a8d14722a0c544843b06021eba041c00d0292020c244412f801a07040088001091a2df45268a8f036a37aa096c58d0b0a01542298053008a014400681c10292004400085e30bf20c4c246853107c204b457c8b47149a2a3c18081b51ce21ed41d787ae825b0044000848d001a14941e88aff152a2c3c11f80c4811f00340478523001a01a40a485351ca200445958067024e19d435e843516623bec57c408f802201a4033800d029214d47288b2b024e19d435e8435011e017c079832d1661023e0348067001a052429a8e511656049c041c66f1e3101a600880010a6a39440778101086a019c24683e9001a010c53b8a710a4a03cc034805102b204fc0bc808714de299c11e804d07a2053c655406994b23a4c00681430022000421a8a71091a29dc292810100ce051c20283e9008640b40bc8a3700aa06d453783d10299019e0088001091a00347468013205e019c53b819d14d1019e0088001091a00340cb8195169d004e0088001091a12740064001802200043138ed5002200041f582590bb100062988535000208f40338b870026093c1228b23161a3944041823a80cf000411e812f00221a6c49283dd001a16142c7857d0a6214d42998067049601a421583ab07be023c11d831b025a3a0410e8e5106123e02096ca6115f22bcc5418af70a4e043c0db812c811f14d45888e5115d101a60008067048a04bc008869b124a00340478b0b0a4e01a2047c00100ce092c097823d049e04f402f831b011d04f62c7857d0a6a2bac2a38e80811f14c429a823b055200341e6808314c228645798a83147e06dc0608d011dc1020e29a821d206a389a034c06900c6017c11e853514c6286c5748a8503263a0410e82f70506153434581ef036e2c12034c06300be08f429a831b14c6286c5748e81043a0bdc14181930105019e000806300be08f409780110d36249400685351d8229ec0348e81043a0bdc184828316a606540338a350107153478c406794f6003434d812f000200444928ec100d23a041848b53032a14d4299842b1ca20eac58883df00ce0c6c047406980be00340088ae904262c04154824706362d845948a99036e0f347708a570cfe39cc3338abf01821a5451a4013970e092c57e4001800229d40068edf025e004c18780110d3624945bc80f307ba158455b80690d2a28b2034c001001a004434d892507ba3b7c53a8b7901e604bc009830f0ac22adc01c8b8716e63c4c34685650086064c2f781ef15260144776855d14a1004e2b2800d00221a6c492800116f203cc1ee85310a6634e41ef8437075610142158edf14ea118c51683b303261b8c3ac864e8003004434d8925001a0edc00680010a4e04bc008869b124a0f7415b830f02a214cc04180390c9601a46cc866f0d9e04f41d5807f0b62158477480131cf628aa009cb6f0a9617bc0098a8f076a0c6c4c2413d80221a6c492800d0a4e10142158a2b032602e67ce80aa8107003400080110d36249475a4001825e004434d892507ba))))) (q (q (q (ReplayFast.packedGroup 6 0x150409b81cd1451017600580f300ba00042988535007e394403181c114822be40278091079a2d1c6a98b0b021a01a429b8b8100be02ac559808f010629c45ab8675060206c435e87231dfe2cc42458eb6815714d47288af914e2394c1418f56811f018c00582990381017e07980630a6a002c7288af903820f345858201009e00fc0488d53021a290402e805f01c21a4c34c8673010619dc5474083811e2d1a034c0f30a6a002c728806315f207041e68b0b0402013c01f80911aa604345208b4700ba01a434986990ce6020c547808f8ab63b2c53883010241020e02e805f01c219da034c20100be08541418e1080cb3b9c00040638ba2002a022c447002714c429984668023235427b88de801703c41bd89ed01e6002c58f400d80020e742fb85e30935002e000839d0bee178c767849a80030044006800b00020dec21a8062800300340098149002200042468065008a3a340f6806900220004246800d028e101400980451462023c55d804301062a540288eed037a294a041c1b90019019e11e824f04a2092c09e8b12808b004421a8045001a0004246806700d303bc0224065808a003400980110002123434580651d1a065c21a80678a462df2032c0110002004c006866f095e01142468147080a01942448067086a01a42ad8a8f0a4a2a52034c04500220004246800d1566149455d4067808a0044000848d001a14745184045801a004c0a4803900160044000848d028e1014022843506f63a34033806901061a2c3468065143a117c5144083801a0044000848d008a10d4746800b06f6004c0a481f680d301140088001091a03a40a34067801a0044000848d008a10d4746800b06f6004c0a4806900ce3c64006801100021234746800b06f6004c0a48147080a19bc0328127143e0bdc17f87511431019e00680110002123402284351d1a002c1bd80130292051c202806680d300340088001091a011421a8e8d00160dec0098149028e10141f78067946a3c64032cd990cde02e2022c5850afa002c2e980110c4e018c0068013029200e40088001091a0fa42988f170ad601bc11e8259008a34e419380650ce2193c03383d1087e2cc47a98af880cf004c0088001091a00345ba8af7165e065c7a9406580c600340098149002200042468147080a1a34371806508d60f445ba819703ed0196031800d002605240088001091a10fc0fb40638016003407980f1163d011600680130292002c0088001091a051c2028437008a1a343718461087e2c7c07881f6808b16342c2844f0ce215f40088001091a051c2c68433001a004c0a483e900861614298872b027e127c22a80911aa604340918eaf001a004c0a483188027002c0088001091a051c20283e9001a14c453b8a6501e2004c69c813f086e296428e81b9028611b453881f51b721182009c00d002200042be848d028e163453780450866018c009855b14b2050c0498405001629940788a7107a229dc292846b0db61a4437386b303ea06ac0da8a3701ee035c78282a91ae9018e0088001091a051c202800d001629940788a6f008a29c41e88a770a4a11ac36d86910dce1acc2be858d086607c40fb806302860b3c52c82a90ab6296c0d780af146d0116006800b0022000453280f1091a051c2028535086a3a34508804514f60fbc533814f00d207dc3458d9901620a0c1438df114c101160088001086a284401b800d091a3a34026800b14ca03c40a3840507d2010c2c2858f0a62093c1e9806514ce057c272804514c603f42a082bf146e3cdc157865b0cae24d4327866103d60302032c3d3001600440008a65049e10d45088037001a1234746804d01e229dc0a7851d1955011600580110002299421a8a11001a123474683e90086163c2be853102be347c5318541008a28dc0278d871d0a0974530828710850116008800107d2057c0218d1f14c61504508800d091a3a340058a65028e10142c2858f0a6202fc79b82af057e196c3d186a3010e08a412e820114c1002e0088001091a051c1f480430b1a15f403284330212173c0058a7b015629bc0228251048a299c78d8a62808b0034005801100020114533814f00ca284407580370afa12340a3858d0866173c53d808300ce01341e98caa808b003403280110002002c50880eb006e0fa42be848d028e163421985cf14f604240338405008640b40bc8a3700a2011402a8f3714b229bc32d8143060d002e0418011000215f424681470b1a019421985cf001a17e429885e3001603ac0728a35141e0ad41e6902d1452286c5a58311143e150450c82ff12b9002e033800b001a0524041865881570044000857d091a051c2c6806501d210ca005c57d0022000424681470b1a019421985310252031400580e71451002e09480c5023e00340a48101002200041f4857d091a051c2c680650866173c03384050086023c79b80ab0112000c0058edd1e3e03ec028813f1aa6045455840fb8a6203ec15a8a388253040400880010afa12340a3858d00ca10cc2e78067080a00340218a35011e3cdc55f8a57009e3bb478f8a98818b01340068149007215f40088001091a051c2c6806508660424033840507d2010c1e9811f018a192c76e866f0016049c05582f71426399c0288a1902f23d4c50f411f8afa0044000848d028e1634032843302120fa402182510496) (ReplayFast.packedGroup 6 0x1bdc39c84d90ade18e2021cce517be103c671401b80b6006a020c6a70e6a18e201fc5950861006e048804106d6020c1a9801b00ea01cc03b8079017e20c43c9875f04d2207c108803f0f9a410c7968cf6807f006c01f87f88083006c40d80bf0106024400d87c700820dba01fc01b007e010c7dc80e71015010613682e3003620c42cc860b06a600fc02085a705ba1d7c15080e90c761cb4686834302d21fe2074c01b1062136c27781f30f9902fe00d80bf0f55024600d87bb0036206c01f80410e0a006c3c982110ebe006c3c98041007e010c7b687cd1f720242073c4f50fad020e00d87ba808b011466b8301187901a66198bcf0326323202bc30105fe2f4a00dc01b0106016c3dc80e90036039c034805700b61ee4414860f015a1f0c3ae8075007e010403c8385100e2f241bb877901f635e426384d518562f2c0c98c8281cf006c02d87b90106039c074c2111029039e00d806900ae016c3dc88290c1e02b43e18075008201e44038cc306ee1de407d8d79098e135466240578036020c1a980570036039a02bc0570f71039e17b8d56815b0b8c73440838036020c01f80410e0a1e3a041c01b0f1e20a400d803f0082020c38187c28107183c1a98069003639a4171836d0f7101a605f801b0f4d011617d804480b30dcc041403586c6167c2968211006a33c402c8e1d0e6a1a9c09086fa80b3101c20988190af100d61b1859f0e021c2c368870f0d521ccc148840b1c39006e02d811f017e006c3ca87810f3e33f439a87071c62155c3ce850d0a121e643cd8e330f4a3f8c3d0401b823e016c086803500d21e2c3c180e91b9a1cb46758059017e006c3c687630c1e3ffa034c11f00b6043401a80690f6633f43968ceb015a183c40940ad9ffe1dd46bc80ac80d301d4039807700f2353c13485b300d218ac03a807300ee01e46e688030e6a1c1c07380a7081233c43a640e79b9a1cd4353806904d216cc315880307ea167c14882110f6100d6034859f006a049c3c280e70f7d049e6c98dd681cf14b42d9859f0c5609a40738dd10e6a1eb438386a70df60d8c1088cf102431024148403580d2167c05f80350e861e543c0879f0f2e049c1b18cfd042209ac17187350e661c1c35386b50de233c4718828d20760c0c182839f04a2052c37f8330823f016c2d380690b3e047c090810d02520ce46ea8e5c825300fc020812906a61c12094c10d024216cc08f80690b3e37ec307803f00821c0c3e04121823e04840344127817e183c3d24121817e1e5430485a70b3e00fc020870305ba37543cb82a105c6099c3a584ef200d047e2d380690b3e02fc01f8041023e0dcc3ca835919420b7439682a10de63434133874b0e1a1e7208fc0bf007e010408f87030f2d047e08f85a70c5600fc02085b302420b746ea82a104ce200c1fa87bc824300fc0208702823f02fc01f80410f3e0dcc38187be810709b42ea406980d2020a086c6010c121eda084c3730e29040609d820a81f71f9c3e184910ef103be70e8db519e103a61b2874881cf33f431a835d0f59031616d8d4c818309e46be82ed0dfa08e430e8f6b0e4901a601f80431f7201a205fc07500e601dc03c800e817314b46cf40b1838a2faa057c5fb093502ae2fd8498811f307c7d08c6880c72e7c60d8181182101660318786803b03542e082c10576165411c89fe801f003c04380590156023c06a85c1003a02bc11c83cb1d1e0b6c16040af81aa00747b582bb0b2a27fc6b485cf045502b673287de811f016405580d5001e021c00b8019011e3412055c00f010e01a4007808701231f5c40584f50ff101a603487ed0a021f42047cd7902f5020e3e584f70f9101a627b850d0fa5018e27e878880b3003c0438019002e0164031877d09ee1dc2031c00f010e006400b80590a2213e440540598ff21db428a85170fb601643e8405b85ca0ccc6c040598ff21bf43f985ab0c2a1db43fb87f50c02018c3de837500b635743d8874105ca01646c0406382ea35f202dc37505c60d6480540598de236bc3f840578c1a0b947ea400f809e015402b800f0fb20164687400f80ae014c0278051001e016c3be405980a6013c2ca85890589015e029804f00a2015c68b805900b70aec105838703c5016602c876b0a261da202cc5150a2e1f3a02bc05500a6013c2e08e8f0589003e28787fc801303b41438f610d3a1a5c365865b0746003c056400787be3a1a002c0570012001c002800300b20c040cf805b0dbd018604283bd0475017e04d859680bb13dc432404585fe311200ac42709e1002e03080eb01ca002c02e8ec9141e173c1e68a35143601145148541002a284c000804514520e4450881b9095a115c389401581d601740058ec90b9e28d40728a0f079a286c0228a290a82017c0278eed0029017e00085310082203c29b8a18802b03ac02e8a150016039450783cd14363b242e78a35008a28a42a0804f000214c402f9035143214dc00a880f1aa628940d8813511d1005602e80eb0016039450783cd1436286410080011d92173c51a8a11022205fc0228a290a820e4402c8061007a022451281b1002a190436786851e120ed4283816c80bf2854508817f079a286c2e78a350b1e17e4510834f00be2894298833b0362114441a854101a2004c514405f879a286c2e78a35009e14c4512833b03621d4c22888351aa6)) (q (ReplayFast.packedGroup 6 0xad479980f916420b0411d8a4f056214fc1da8fa688a7043446542458afa163421842438a3e2b82120c243048a093c1208ccc848b090c664824519a1090e1218251049a332a228c2fd060232fa225c1411dfa3b82223c06303321afa221c189031a2e5a031cdc900c506d66268c67036a2fd2220c1b3016311040e480b088832fc40e78c48887f13dc43e443d874e00ca1cbc39705ad01e62fc807888771cd438380831c6110d62d089b8886711fc26884988037013c00d44278b0e1644229409f8132027c160441580723b12209c10307ce11e2207c1151ef1102e0878ea2881318a47eb44079826319c0c98bb2880732b42098bc088030d2c1edc3db12190ff643f850911050fee496850912610d2e1a584f709fa24121a5c34b12210fd64b984f312f50fbe0c3818118390fa681e817a82d705ac41c9009117905ae0b5886702ce25d20b5c16502d6220a1dec3cf077a239c4eb850b13d10f86028805304150f760298259010d05360a7814c87b7142448343d987b213dc27e894a87b32554284894c8687258c1a18958877b0ef47e788d2877b14447ef42c5858a2ef464a819f18390b161de819505890f4e14583d18a6e0e1a11ec23d17fe0a1c5c843cf879e141427f84f913990f3e1e788dd09e623421e7c4fd09ee23321e6c6870799038e6488c8105fe307200cc0e309ee14144634017802e00640bd43cd814e168c0d343c586ae02b21e0ccc319aa0bfc61f4387870e24721dec95f187d0ede174821c870f243c27b8912868309b41b98340869713cc485434389e6254a17ac2f502de0d2a162cc1d03322e82060c5bf04f208e46be80c11afe0264162433184be099409040b985c602e218cc4fd0a12279a106c2390419098680c8496846f098412e829c81f70e044c8840501f613bc1c3413d86b204f2106c5bd1cbe0f0406a82c504f609dc1888033026a38e209fc16909ce04fa0f9c3f512fe138c694413188fe0c1200ec4f509f213dc279801d0262276c41388ed138204ec0f9820d066a0cdc2608086841b1244228826d1406261c4b382e30276187c4138d490bf6130c1df831101a207940b1889709c20d5c1a186c70e72089c50541f3819607ec0f141f184a63e62098c01d026213dc27a89af09f2232c248896d04da261c4a482e303e226fc4e184df06b218fc11341f182d221ea098c01d09ee13e42798025055207c4468823707820ef430e85bd1f3e0c640988ddd03e603441db808682630c6401282a903e2234411b83c1077a18742de8f9f041a0cc40438131045a07e41d9d03d06210cc62398e9a863308cc2b48dc2841b08dc1e083bd0c3a16f47cf844108961004188820d1ebe08b4156420d8c3a16f47cf8237078210041888595004a0aa40f8898f09ba155c2a789d9065204d44ef8299041a40aa11bc025055207c430e85bd1f3e154472f888f04b208dc2b389dd13b240944c784dd07ea0cc41ff831107663dd411683188767110c2398d09010d0cc6812898f0b36180c2ab888f08b2113c065845b010e10541ce839b076d08de2de888f122e18747cf826683e318742de8f9f1ab60f14719823703e20c142f982b7080237fc22c80fd0b8e0272182ce331ab6096411b83c50c3a16f47cf8331097218cc09c81590532006c22c41f1827607c200ec4f509f213dc27983b30c3a0ed42de8f9f003a24bc4578d5b078a04ec11b81f1911e0adc261401d8c3a16f47cf822b19d208e437e83c111a2007406a8f6b03e2115413d8305076f0c4411643b589ea13e427b89af11961f6449480cf827633a411c85bf1c720f0c18880cf1fe90ece49e89db104e23b408289c08083167c1b384ef008233da1d7c1fb03f2021a1d1c62d204d0e7e1fd839a8723099c1cd403b806e00ec01e8039185a2e642158c288257070c0a2812b1df234721c3c38103ee279a00dc01b1b0d0dee00d882486ef006c4fc433d803633fa16cc01b05b10cc600d8e46864f006c705431980361be2189c01b0aa90c4600d8e6a861f006c6b5430d80363e1a183c01b1e910c1600d8d108607006c65142d78036395a15bc01b1bdd0ad600d8d96855b006c6c242998036357a146c01b07f9099e00d848084c7006c68f425b8036346a019c01b0065021e00d808684ab18c40bb423d85120a145c742298142100a113c6070e79041600d810482570514095421587b236ea01ac6290069084e3169030835b181c0d641798b7205e2103c1550cf908062d084fa83ef138411341f387f211ba0f8c5c12065049e088812680e710040394005851600120f7c485200907b6178848683d7183465341cd8c1a0c320e0c60d062506c616b822f057506b6314865282f30fe47d4416d8c5a16d20abc03d079d05361268e34828f0d9c1b18862827f0d7c689413d8c8a1b041718ca10ae20cf2097cbc31966103c657412d8bbe12fa094c38b0415049e0c48ee282431834188411f803639ac6b040e985ca03a2086c43701c63efc27a88dc81f70e0444140e98c3e34f2073c247055a3cd205fc61f0971028e1058e29064502460488a0109d6226a048c4e909de224a041c35504d60b8c108860b0b3a1cd4399872d0e0e1a9c35a8d0d19e20a3481d829106060c141a183d7049a061c0a5868080f3006c2fa873b1ad901de015802f02f501d62d4827501660a82039c27b01a6028a02dc6c50d8e) (q (ReplayFast.packedGroup 6 0x22020cac3fd07be10fa0c1c19d032a068c60f81831829068e0fb8191181d06560ce81a3032a0c020cec19d183607dc621419d834632740bf8c76830b06140c1819d157906165a881851551111e7ab81a48317052461d408f811e111c0c58baf0342303a0c5c18f03162e5a220c0fb14662b940c98a7884470c5c11142af97ee0abc636441181fa372a206c98106ae25820ffc58503fe123c22043a1882210345df424b84960e820d1c1a303ee062c63244618b520a4c2cb445f916e22741ae88b08497092c61782fb1845111e38b808f030a066c5ca4443830e062c0c48bda888315ec80d43e580e201b426a43d181f6023e221808e859703ec16541f7832e06740c28c1083330f440fb8b9b033230c21e8cc8b176e067c60b41f7832606545e6403f8b0600fa0c0c1f708822f6c0c08c7683ef060c0ce81f687030f441c0819b032e2e6a0adc3851c5d0216042815a876f0f945f3438197a2064c61a4317870234aa146c28d087a0c5a1c0c3b706150b2e1c082cb11050c060c48c6885fb0c1c695424b87420c0417e8cb8808f012402341bb85d204820dbc1b7037632e41258cd088871c5c60a81811749018e223806308863ecc6074085974e2f740c98c44810302140404457800229bc533814f02ad11060cd8185176107de0cc8bb481f707dc07d4439975a064c606442f90b222441ac886687a3323c1e88c16854b15f42c782a4881715ec7f741a58872102c2178b97034a307a21cc439033206540ce8ba488733e2c0cb819b173d10be0d18f891785102e5dd8f891835056e64f8c21033e2f120a0c15b02810f960c9819717250f4e172812087a306845db43a584d61b0a057c32306220e9c05743a19976333c17f8c308723227c1ac88a4862f0e4401942418a3a2f820dac039007a00dc5d14145843e3a0c120404d862e17f42c781b4808f01340234141828230140a28c18836f06ec0db431f991a0744629430d905a158c1c3425180020a7450e8b1516520f4c57541b585823562058c1b5016102be2f380ae80970124025415b8292056a0ddc24f048e09340dd8cc0836f06ec0db42418a6a17f20ddc315048106de12482511979012e026804b18b505060a58149028231520dac441036a06ec0db8be884870a64687415b829e050c603412b809e03dc043412587e21352091c30d0735044e2df8f9e808f011c5f74111850e0f42054c21d0241000e6cc80030151043e089812a81eb169421740618c621644030811115ba090c28d8ae509e212342028a5f15aa0f540ad8a810282043c1f2831f09ee13e427a8713074219ec33f8ad90cde1a7c36c805507c6048c09283a501ea266c3058da5077a0fd44ef8d6902d20b8c2cc892f04da192218fc3e500c2044456e851b15ca090c52f815b1502043c0a0848d15aa0f5427884050b2218c418f85050a021c4c1d0867b0cfe2b64337869f0db201541f18123024a0e9407a8da5077a272c4b78d6906ca166402c892a81eb134c156846501ea2b1a18fc5f50bd218c4444831f12f50f96088806102b617d42f48631093e13f427983df07ea0c7e4f8835f159a080e1bf832282b701840888add048616442c3815b093e369415a844e82b7056c030811115ba146c5728243091a2b5427884050b22161c318820309ee13d41d08ad9096a36941fa845502d21dfc54e420380c2044456e82430b22161c10189cd096a113c56c84391365080e030811115ba146c5728243091a2b5427884050b2218c428083a115b212d46d283bd12de35a4495837315a1056e030811115ba090c2c8858707be056c444887d0a0212d4227887082b7018408883df15ba090c2c8858709ee13d443d8f5d110104461f281490a42148c1018b7b09e212342028b6702b62ad40bf8111095e0c7c3368b710cf20f7c2058a91096a21f427b888087bf13f4279888882b7148c101852116f6123427885910afe10c41f280610c6205dc04981ab02f6045454883df1666056c76681951692078c22580f705fe346457d43df8b0e15fc1c4815f06fe174c5a483f1032a0f7a1f2c52314e50d0e1ec834287bf135424f87131c8a122215ac3e3096a056426a42038a4614745bf415b849a094459085cd170501861c580610bea17a42c88587077a36947448454811b17d42f4832280c3023415a849f00c20e140ad8e63169a12d45a2843909e2101424683a1168102362fa85e904060ad41c683df071602342c3857f0ba60f9407f83dd06410f962fa83531a56164c2bf86310546208c09d801887bf161c2bf85d30be617a41f883e509710ad62f485f51c41056e28d8b50811b16442c3844f07761154101808d0bea056a101c5f30bd205540ae84bc811b16442c3808d08a901862c8858700c213f427b82b5040604ec00c845308a90ad62c88631077a36947378d691b7e24aa101c0610bea17cc2f485910b0e130c25e820308aa00641c58d48840705742fa85e901f23f6c1bb415b81f235241318d6080c32d642fa85e90b22161c15a844f08aa03e422b8d6903b20c8c194815b04ae098c1bb825b00c20f7c1dd8b7b1706080c5b38e5915f614dc4ec44578b22161c15a845501f2113c2fa85e9079e0eec22983230652056c131445381f202da15ac2b508a60ed627c8502856b36942f485f51b4217cc2c985871a9204ec6b0815b098612f412b83e306ee) (ReplayFast.packedGroup 6 0x1694161842d086212540ac8fc3061e0af2056cca9010102a61b5808102ba0b74054808f07de0a6c03a8293058600346d285b9201a0fe47a3843f024a17d411640a986da0b7447184c509e2136c1a980a913ae28044c1896313d227dc30982e308fa06b2054cd330c1e18042c04081858602b479c840b02ba06941bf80ad06de020401482e5015102b6205815d015a06940ae8561058639ec16e83e501020574014821f1e9e40742b240ad8816238c1a9836d015a0b3411489d71402260c4b189f70c2618042968599081211f44f442cd9f1e3692114c35306da238c0ae809302f604542b7860f0aa902b616e82830816058c16188e302ba06ac73d8381188e02b45008983012226644b1860109c6167c171864904da0de416686b10d9102b61618e7b08160034471815d0c1e01dc220856f015a0fec80b82291edd102e24682c30ae2156c26d82c307ca238c0ae84c505ba102c2bd89d71402260c309860106be160671e87331b4a1bc46e982268af7238c0ae856f0ac2063c30780ad1ee20fea056c0ad0685102e16e85a71cf6102c2bcc4eb0ac9156e24682c30ab615c679c857109e1156e1a984db02c6238c1b68de50ab6275c500898313d2258c30986011c7a11f4171873300b63e922adc4f1091a156c14d85719f7236922adc4f10ade0e0c03a817b022a156a2b7c9710a1225d22adc8e30c1e0db41a9815d0aab36941a18ff1015a15a21fec3fd112514967658aca89cb024427d8f7b17b5101e4e284e713a90fbe78381e082ff101c1f78bbd02fe2e8218ec2cb1ef60c745ed43b39efe0eca24ac12506a90576768815c863b07dc053840282bb36942dc815d071a04941aa8cf9063901160228cda88e3161c2c88454821f31d461f818717ad011663c8cd719a6318c6638045021d117e5e98c37030e31c2217c9e902d2260a1f3c18118ce0744624412787c2122201cc0391c12049a1cfc8db11760d64459424580020e74122439584ba082a1c8c3e1064612242fd839e86c7097410d4057973e015c5e343558b0216242e940eb81d6117a17ec3eb07b907d62c1858b0ba506060e281cb18ad03ae1c8835506c622fa044c69b01120bcc6d283e719da0ef40b78299032a34cc0758ca90302100c1b38bdb014e14940fb4181995235047828f8308a903ae04483bd059605c424a83a701d503d647284e711a503962aa842f0ab5030e1ca84e481130f9c04483bd1b4a142c699819506be078406a8569018631dc0b489e906e63362061c50b032a34cc1af80f5030102261f3807702ee06ac6d2850b1a66065421b835f0ade0d0c23880c319c232740a8808905f9030e69984030b4206541af8da50596143c1fc805907f608344ff40898112024c04c8c0301ca030c6cd81f48adf0f9c28581951a660d7c0b182e30c1211c4274840288e30f9c28581951a660d7c6d280f508e232722b4c3fb127511c6670843702ee06ac03b821519be11b42388e0c81eb03d46d2456186663f9a217c55506ca0d9c47c440d8ac210341b3835f11fd103648c835b1301063e217840d085e0d7c1b2894083033c140c0818e8a1f143c50040f585960b747c780f5016a0ea42b2c087071d063e5dd818f18c9086619982190615158e1998ff9061515864488f411081157630989d6812302444cc455b90b20d8c4204555923222441b08960886b22f447388e5114610d44564297852e0e3a2a3c60905c619221f3c5190ba2151c1e7851903c20e3c07e849507ce021a2a8ce7719f5151e2a885190a8e154e2368da48aa306940ca40eb85e60bd401940e581d603945c9447388e211ca138c2dd0b4e1c14151823704e2087a272c00709c915362ef8f3c8a97266c4a2835f12d5151e0818e7a88bb183422e42fd86660bf2043c337066a021a2a0c36711e514ce30186248a3b3bcc0498eac8a33146428e40b98c5e02e228ec51d0a42148c673451d996e147c659447588ee11d4043451b84e200ca28cc5190a3a146c65845258c6236947e68f7c8a2f3df46d2450f93d2139c449450b9cde260a277c5c509dd02ee2c785f906f60d4204bcf0501763d9404b845481b703f420d8fbd01b5140e257842d1f6913fe278848d1f7110e621c8c58876f0edc5fe44fb9332029c48d44ef8b92165a274c5a109d113ae1f883ed0ba513a6135864889cb16e422c44e389c6323c0768bc289c703c40758bd089bb04ec26cc22f04150ece1d98322899f13b470b44cd8b760324712447388e6021a113c5a51f95084e113859904261cd2260c3bf07fd022e158808a897f0e7407744b783922fea257c57f0b2210c2256cf051e720792240c481153a072c56844a9890e11e224ec1151c8512261888322890f121c44985111105121e27c85051111043608680199f7e006446542158a4e08520bec1db02f90ffe2dc902483df0ffc0f7448584de3fa2189c61b062512060d981bf1559068e53c81a315c911e641b883b09ee20e21dacfbf00320ed2237c4b703c511ae1638d4888d318c470f41a1975206846024467971a06845f2446597520a1c627446188c2118e231887b09ee21c2231c4f50a022222230c89310e61434441443f8bd617a42308d14880710041a5891a8743015401982670726126a180c9c71cca41144fb41f793322644284898c825f04bc1d084028347065c0bf8abc832b0654449819d87be)))) (q (q (ReplayFast.packedGroup 6 0xfc04480b989fa0d0c27b812e8113340c1b5851d01110256012803f05ba405c044854b012a089c2ab82150172277c4a98973125e27340a68e16817308542a580b912d625a471e8613098e180442840b9842a152c0d88613098e181431187210c8a18dc1164095804a02242a59017012a277c4a9898f12e624bc0f9859f05c609b432481691399025601f80250112405c16e828f007e08542a58229017213c42dc8e170c121ccc39687370de2343432381b1098e1cc42ab8f5b08b614a41fa81e705c63f640b1821e811316e431882731a4602241b5897705860252097c96f125604bc4e4428f89e625620d8c4f313dd02e64c48a0d017227c20b8c1b102e105be133816f1285099e1b0835706ca240211cc4f3042a25ec4f8891112b21fec70e843b13d507de5ed81a989e607dc48841478352051c1b288fc815f13c47e983d080eb0f84105825300ea02ba116c4f313e104d603b83e102f604d4244422989e624ca10fc1e11e0e0f4210ac4ed09c227c2106c20d1876324c0c98bd4841b2ee40cb819b1739025e2dc8f051bba025a0fbc0a7132907ce3008609129d06c61b2836711e906b67b98235052a341c15d41a992d60d84491417192a20d84484416f86ae0d6c47d41138bda126205cc16913be26844b5861308fa02e44cd8112829b1cb417181691a1a3f62048c6010c26139c17180911c2d04be30783c4824b0a841b740e59a8e38f2063c60f1f8d024639686f30e6618a423e84e70ae902061af893e807f00fc0ca405b8c6236947a38ddd04fa3c1401983a71f7100fe02d8081007e031c50081251236168404089d700b6258c4f4850f1bea1cd43838507137a02444b1891b19da40342ab8e3113ed02464f48507137a0fe4012880d0c6205bc0b885a51e8e3774236827d1e0a10f42184081818e2804072891b06ce13ec048899913ae016c04081ab13d213c4097896306d21394736412f88fa0d9c2cf86290c12410c28387350e661cb439b8da50dba1bcc34385b90bae10646ec809708b60e740b18a2f17b62f8c10a84a5025e06a438d837d05f231ca072c05b1c06031c4eb805b133227a423e8a0104e6258c07290428113169c1398d0305ba0dac04482a281cb1cb437980e51bb1031e0a680c700b600fe6d28ddd01a2342c236836905e6380c69882f51e0a00cc1d3803e829b016c06383691c0639b42788d3308020d9c18e40e582c63542063c125018e0f6c07289c5080e14344d2894d13aa37747828fb9097e273a072c12507b6031c07284db0a2d03be0528fb881cb169418c8da50a120d0c6ee846d07f23c14218839d01de2782063c05b018e0b6c6a68da4818f016c092840309e20b2c0728081035605344ea89c5131a24b406385a11c9616cc134873507463f4c517414d8806039427882cb0632369428481f70ad2168472585b90fd61fbc05382690e6a025c5f18bdb0d4e0dfc1c2828f11c62f545e184c9029902262788ec31e4602220aecf8506510496654805a82270b8c302862f0aed02e623e9010815b16946ee86f507fd016e02d850a8153185c6e687350e6618f4378821e8107187411c8ff680b7016c4ea80831402202428981131375020e50080a912720dcc30b8fc70e7e1b041a0816913cd016e041805b13f6275c1af88e3017227dc6e687350c7a1c7405689bc8173020c02d89fb1276238c1af89f70c02275c30c8dcd0ab21cd4399863d0de205742a140ad901a044a02dc61d0106275c40688e30c02016c21789e908fa07cc6d281f71e7e3fdc23683f9026a0c9a02dc0810106238c056853f101a0d7c02d893b1e86083405c822b1bee179c2fd89f70aae08a42cc81250e41016e041896305c6275c1af842f13d2143c7ec847d00b5020e0d680831b4a0ccc1f0811385b603547fe81b11a1211ca05cc60104723ddc80987210c8a08b2041c1ad0106168405c8907202e269428689c48173142448690170a2626c2041c1ad06be238c056811311c6180431a87330de21cd431e80ad01060b8c4a6895d043e256a041c2db11c6180431a87350e0e1ccc056862f017214b438d808313a225344e28fe3135e405c483408388fa020c4aa40b98e6a18f439989f3139e38ac28984ab136a3f841128fd08107144c39980b90de21cd431e8601043e128440089b70c46405c041891482271804040861d045633a411c81130ace404c1068df7078e0e6411687330de208a2116cdcd0c6a16841c342298bfe126210fc55902ba1c420d6c1ad06e60fea0d6c8e30c020d7c1fd805904da166409f89e082bb128c31141258c0e1b943228539092618ea054c3531c5e063a040c3fd015202040ae8063024a02040ae82dd1f1904960ae80811f1a057405485a701020b0c1f281250b7215e2092c1df02b2135427585bb1d7a0782054c0a9010205747c68da5024a13fc7c7412582ba0204278808e815b183c2ae4081835a0b0c0568f3907ca0574040816f02e20bcc0198267024a0b6c0d282c307ca13c427f828d056a3f0a092c38f02be135409283ed06aa37820d6c08106d20d1c1f2837b0c620b0c0568f3902ba0dfc1c181ad0702311c6d28d4d1e8e058c471821f13ae28044f489990c0211f40f9421f85960b0c79c83fb055634cc0fb83d90802029c020c041174a0bfc5ea41ad868e0f941bd863105863ce424684f109fe06b420d84ee835b) (ReplayFast.packedGroup 6 0x17dc2f885e304ba0c240a2411180022884577811116a504d60058ac501da285a097c5351aed04ae09584cb048e2bb2096c25f039904ae2658b12825314947658a9b0312297208fc18515ca2a740c88acc823334bc185820b0c3a3f12089cbe5033e2e3207ac333061503c6038806f0bb1036e1728d2f041618747cc8120818b08140dd8280818709341678da3065902fe1b088b681730bb430f8202816b3aec50b8acb033e2972053c15d064502561b283671139024e1058c6b0475005e212841b002d01161db804508cd02161b2835f116101de129820a80eb177c089406380ca107a02fc0f509c213b446d405788fe3c0c1bb84bc805304ec30f84910052061a012c61f0911002635186ae800f001c012838d07120024248816e8013001c16e838d03c23c140314007804a002402f80070c3e04ec1c58d4907c2082c2f385fb05de0bc41308f03010a0e841d7839304660f247c780d10185001e09d80ff095a187c1c58d4900ae0f842f385fb04c23c0c0428f2900ea001a02fc0250922187c09d800901263dfc0ef81e3207a01dc01480c5023e0adc0af825709860f8c095805e81270094248861f0276077c03b83b28117153c2a2408588fe126a02fc37f07160692025c24d0115011e023814f0315011e649814b183d01160cd8197171500262788025027600240fc81fb0096169401280450b8609641ee825b09d612ea022c00900960e2c0fc81fb008e017c02282c9004a02142e2802509221694012861f011a3d2c09a40858b4a174c10a85b70125017e2d2846d1f6e0bf41134045804a11fc025800903f607e4022825907ba096c26880be808b00942d2804b00a600241c581f9008a3f9426e8474808b00241c5802500960c540db8047070a1c142d281ab010a171421084910082079402281b1184a0254143808d1442017a042c47f0b4a174c10a85b7068a0212049c48d13a5017e113841b00be3d32025c0250276012a042cd39017d011e0048385071607ec012804703ae39ec79c80931ea216946c1808500a6029c12c82a7028d029e0fa8f5b0e3e349c2db8f98810b002402381d50251011e2788025027610ac0128015008e11fc00481fb03f20214053805304b20f7412d82a7025a10ca053c2bb20263c12042c025001207e40fd838b002a011c025825907ba159c026c61f0145012e0948008808f009409d84f10b4a3f941138ebd03c900ee0538c9a801300940048d62802f18c47dd400982e2123c24684f10b4a009400b80090b86172c25782450c3e12447da400982e2123400b81b503260dfc0cc84f11f72009426884d3091e16942028085042a09c412785c508ee36dc131812f007617a42f5846f09663d2c06d8f4d009601041548bd907ae00240788d95028605246044009990e31fc0048bba8077169401284910082053405c8fb4802f064c1bf802502e21344269848f091a11fc27884db1ea212447ca8021026e046410885c304ca187c2b28329002e04ac07080b5009a00ec6d9804700822b345358b41162e2d2459e8a4715e205241ea824702f508467a880930b4a089c7f285d31d7a161c2c2846f0461064e0128171091e123427885a508fe0e3c0c985cb0422187c12284690a050846235838e83270e3c012817109a6123c24684f10b4a11fc8068211042a106c0c9804f01323d3400d821706de12141299012842f02ec7de4193842a17142d280251b6611bc09d8d49011a0e442fc8f4a82af000422b8157032628a210ac5a506aa10c2108c2c71ea23f942e98ebd0b0e161423785fc83ef31ec642823f18f907ce0c98c0a82f70ac46ca4171804a11fc2788171025e12f425d817b0c3612641d48d39044e3c441c7417182e20092031c38d0706018a0d8cc5d049630c42258cce835300cc15b8ffa830f12ec02a82d682f7177c2f284bc81132f6c0448c7682e30dfc0a340178052005c05a821a82df01dc0b1c13b0c3e0eca062cf7f0276187c81e80c4829b288c566819314d501060b782670081051e30f8056825f04ec01240c580520b5c09b817a81733aec565409591fa23e427b88f680af04ec72a8d48808b092c22f8c2500ae025402240af88a2309c17d8c3880af015c1438c248027004c12240a78a42147c64c409585fe0e1c29b8c408113061c621405b84221674148404384d618bc7cb40259b4a0d0c01f80250112010c04a80a7042e13dc4e5805b1b6a385a053c03f00860254278821702e213dc04b898b014e2f6c5188a3306de0e141c180c5015e2f0c5e88bdf12560d1c2918241056217242248b92812b0d2c01f404382e200fc4ef895309da385c39a87370086254c70b87350e0e242c02dc0971f720e7467883008087273436e803f13be13b448585a109e2263c0538419079a105c1ce897308b603147e98043125e2f6c517838304d20e8c1598bd0804b00fc27e802480830d7c2a04025868600fc0448239007e022410a8041004a18c46858f47012a09fc17a805a812b051c8068557012a181439887270e421c1c3228637124638c45034095941a248467e87350e0e38c45024041811200fc165814709e206c4263834300820dbc67082c3017a07da020c0891fa600fc165814709e207dc01f8089018a08a40d48fd309e20b2c1a584f306fe09a44ca804113e1022604a85b9007e405c0448d0b017202ec6914089a02e)) (q (ReplayFast.packedGroup 6 0x31c0dc81bd175602f45f640c798ae2ef40e780bd17f5010e02181c9038a2fb2021cbf5039e3132009c487029a00d42488035018e2134433889311060534448861f0276003c4c38135111a21640c786150c120b8c02188412026004c23f8147045e015a063c8e31126219c1b9814d006a2244063873f027a261c42c413f8a1a1404441413580d621ca094c4f70251033e06783bc808b311c0e9804481670d5c19f405181660142097c131077904a62888034822f094c1ca4077846e01dc14e40fd8c3e04a2067c007032902762c5858301fa0272007c00f019d04260078134820b003c09740ef801e06a2060c00f08e9021e00780868163003c1464079801e090a038c00f00f101be007811680db003c16c406b801e041202ac00f0621014e007830680a3003c181404f801e0ada019c00f055900860078298803f00cc007c0ef003e00840078f7f02e9008e0dc8bfa801f013c02881dd001e0bb4036806b009e01440378071016236843be861f0ed613f401a400f801e013c02880b0801f008c036806b00de01c43be87670eee1804029800f0ec9014e060837304da04fc3b740238182013c02a881d00460144029800706d20462029c83300aa014c028877b05da0ca430f85150fd1015608480c100a6008400f804f00de01c43e2882b0f52053c3c882dd02a605cc3bd816500aa208440b856b0ab20abc6374153829e1e4408480c100460144003836d0231053e08487a9029e0ccc1f0414f8182007c14187c506b600841b7800702e61dec0b2837118e904de307856c8213014c0278ff281df0e2c1f040c18ec21d6c27b875680ab015402985b71cbd01662d08059109902d61f481de815311fc24684bc80e7072c0e28c6080b711fc30f80b4807305ac554403591ce00d465488bd107223941af803911c62394300883900be18da01cc839195222f4472835f11c61cd43838039116a07ac46f820f0b3214ec02c85570ab2016c45640398e5a343439a863d05ba238c4728ca9117a0424456826f0b76322415e88e1044a1c6446f4035914600e445e88e311ca237c01a88ad10720d9c30081370e6a1c1c31880c111c23f8c05488b501d2233a01ac8df114620e41b38601026e1cd42d9803513ca22d202dc22b11c100d613485a110720d9c01a88c300b6234a01cc8a311ca20e41ad826b11c6180409b872d0de6343401c88c30e1a234a01cc8a311ca0ce421a85bb0b4209ac3b9817702d6234c2848039119e22d47df861f1e7e3fdc236809700e604e411a812e80b714b413487070d4e05b4678805b11920e74077414d807e20e20a5c1151c810526132825a828f04cc30f84d3097904361da810c805700ac70841458b8216fc69c40438b5a14bc1fb862f0b4209ac1d280430bba1cb426b820082330ccc08c41439cbe15aa09bc5a10c6904d613a851a808316e422a401580820052097c299206e00ca00bc16702d222fa000c001002d04ae0008fb08253000422e41258002400a074c00101d104860008fbc822f000419e411380023d12088c0011edd03fe0008f4681e3000478540d98002113205fc0011a7902f600080d8813b000404e40bb8002045a05ac0010bf902564238e1d10c5019e03380bf1149019e003809480c7018c162406582ce3e444bc4015802a0f9c0dc8c4c80c706fc0e9811317f101060df83e6807b00f40e581bf03a62fc201ec03d096e319a01ec1b3037a2fd2012c3e1004900e61ac8546800b179c002401583660602009c2d5099900361b68218801727f41cb40058bbe07fa001c44703050006006800300020e2c1924003800203c402a805300a217ac2fb853113fa0f9425387e50fba1f843f185591dde240a000c001071a000c2c7857d000a0a8c005812f04a2044409285f9025e07042c7812106920102005c0050b9602f2002c5850afa00542e9800101fe000c2c785f90afa0e2c6958751053e025c0328063000e1a3a001c3850003000400280b50006173426d85f90a62002c5a58d2b16560a9442d885d10be20f4430814b0ab20534815400b8712000a000c0030a6a394400285cd0bf20704000839d0a62004c7ab832f025214f41c48b2b10b6217442f874f0ab2002a009c2dd000500161c18003800200f42c7857d0072004c05d82a3016a04d4097814304a204440928387000a0f5c03385371432298416881490d5a000c7504005824a2c0453d8a351c9e091c00281490cbe1052090c3870a6220f442288430ab2393a05dc0390b0a15f400a85d2802717ac2fc8013026e0512009c57d0b0a00e42e98015026a00041ce858f05420c341bf81210256051c05d84f1080a089c0098157095100e62e58039017b091427840398a6200e412f856b07e2019201cc0390762163c2be829f1e2a025c09480638b1e17e41d88f15069e15f414f80bd1e0a070426d85850a5617c4298806307e2122c2ec8b2b04b220f4430885b10ae214c42a82bf06ba084c424403986fe17e42f5806507e2157a005cb5315ce2cec5808a7b157e002c0a38249007105361458a348287163c2be829f00020e740a1412f8bf214d409782208243163c2fc857d024104be0978d2a828b0514129832082970004577853716a504961428289143104860908124828f05240a341458bd617dc2f885350bc6412c0a24147829e299a0a1cac1105a054c1c341378bd6) (q (ReplayFast.packedGroup 6 0xd4079801111ba137c45c80a91c2a1cdc34387330de21cd436e87071182006c23e88d108f623bc30880030c12231447585591bbe14ec299839d041e0cac013803303de04247f680a5034e11e2019c7330de21cd431e861f003216b4427402181e60044460801b0bb62674097401b802223bc308803501e6237426f852f117218a400d88c10152021402f401b802223bc45c80f31952229c67e87350e0e3f8c47540118066279400881291175004601a80f30022006c23c84ed09ee22ac03288d880370474079401181e604740198333006a008400883cf0c3e009c7fb8067003500460798dcd0021008601980830261006e39a863d044a16ac30a8549075a043403c80210572034c027801a806704a4019853f007500ce01a80f301ae00d409880f3027a1824067803301d618dc28080190e6a18f438387330c2a16ac29781290c5222ec45083cf05c639a42d0826b0e3622ac37d847b07e6006c13b827b00da187c1d683bf0a92015400f82251ed101b62d58615003609dc30f8129027a3a3c261813901ee0e7467888d48037170430f813f09721164261844f02b233e400d822f00d904fe2e083ad07761524112806c806704c430a85ab0a5e04a406780f3027a182401a8629073e22ec1718e6911560b4c13780330c6e1cd4399863d0e3611ec08683cf0b82405430f82bd01a6089411782350a920eb425c84c302b204e400d8104826304a446b40cf821a03cc09e803508f2133c39a8707195204a445080cf0262235c4fa8fe311a904f601a84f7116504d62c5827f013a0412079cde711e103761b482e71bfa000c07981f501ba0bcc09a402383a2008a015c02b1f5d009e30f80268203120c08040f386d203ca02fc7331c2900ce02f8478803b045408d808d041615346524003870604f401982dd00060e3400983891b7a007428c413d8006065209ac21d0399045e2328c5281b7036c08b83d2814f00ac0ca402d85e200b430f8131014d04ce0ed814a8133026408a81db05e6041471b807b19e635ba097c8c11172229c3048122825b261c0ca40f781a603da093c00d0079048e1ae84e880a316a47008051003d047e23c8887016313e4009405d80260174434405385d60ba40298393016104761af8478820f03f46d4835082030bac08e402f85ca0ccc6a4801701d1009e01780270272049a011c1cf004503f613c80de815302a445c401784aa005a07bc1ef003d03be02a83208177007c0278122814706e40f9409798be06e4648409583a210e2042c2e30c0a1c6a03bc4b101f9007600e84f0807702dc46b402b930e001c1c580f5071a07e40fd802b020200ec04b822708c100ae4c38007002602541c5838501ea0e340fc81fb01ee04c4080861f0a9a0c8c04680bb0056028c0f882ef109a021412580ef056207947918077047a20fc27b8846805700ec01584d906ed03de4c3800708c103be06880ee81eb03d4003833301ea001c1c28e2c81eb04ec0ca40f381e6041c7018e1b040e158a079c3331b790376132812c81af13b423c4095800e0352033c2ef1fd5010e02181d103a6072c5f4403b8c3e3954191400380760b741c68383000500ee16e82df071a02541c183890ba20c5c0038067019e00d401d803389a6134401940958356025416d8f5509e237740864095871a00f40d5838d05b60b8406b80dd013613c424080fe80b304ec38480068057187c6a2401d80b2222402c802b003a004c31880e90339007602c84db00260354423809511321cd438388951fc60072015c02b00b2226a015c46100560164434402b89b60164423801306ba226471e83df0e6a2204383847f060a00ac6b288951c6203a406a405980b2004c27b88650a0a11e4072c49103290166009805909ee221a02cc13f01ca004c41f887106ba0164282847900d60652072c4f700250356431801309ee215a01cc527007102de097810c80cf001c03340058bc2001204ec593013902be23f8146815b0bbc0d6400b809e002a055c2f319e6024a054c8c106b223c2044c5e70155021605783c080e701cc63a81d118950196307837301ca3f1a00bc00d157a005c08f8a55002e2b940d785930b0e18c41c18b5f05822c9c15888a902d222aa00bc63114aa164c2c3838d070a2d7c59382c116a2071c158833b115100360448017017a00341c281a2802f0224782800d06da001a006c0891e0a00340f38185017a0194003400d81123c1400b8abd18d202f4078800c802f0224782834d0152005c006c007130e003408c80d51b49005e05e85e916be2a5c5a88f3f002e070c04240a9811203dc05480bd016e047a054cf05000e0764032c0f506660a5a00bc065002d025e1f883dc802f005c46d4089811e025c1c28089088606345d24097982a2ed40cf8089070a023a045c209011500e60a880f3084500ae015807d00fe11b42c3857f0ad60b842e9402b805611b42f985e107f212641d48097015a17842f98497093217a43188061008202a4009840d02fa04cc1b78007007104ce2fa83310ad5025e2f085f3005612641d4846d015a161c2bf85d3012e161c2bf85d3026600ca04bc38900660e340b0402b88da161c2bf813d012e0f8c09a872b0796174c0158fb8812f04f423685e90afe12d404b8f7d01523eda09ec46d084e05e478284fe826b1cac7938e4d1f71025604a889a818f) (ReplayFast.packedGroup 6 0x4e000471780048003000c00880010025000e1bf8059007e000c003855300c1001e00a837f0056000c02c80071b4a3f246ee80ff01a20312001c02b06fe001c1c18385001203ec78382f709e2138c006817d041a0e04023800301b5002601580fb002a0e1400481ab06fe0e0c0f081e3022a002c2dc801709e204945198b5f167229540258b2680170dfc02c8da480133c1c7bd81e0800b002c00380010021000e15480c2800306ac00780010356000c1c58e13070a02aa001c1ab0c62000401389e5003602f400480c71952000c002820b1c46025c01b814100d2028c076824d0216315c07180490c9900160d586310002009c00d80bd00120dfc162400180020e1400e4001835600640d5801f195200247c18027188e0bb431884f1021a0ef400084450c3e11fc02d80050971007e08a81ab026605d40508041021900760d58019822a1542004c0190012004200ccca9004e00640034009803a002400d81ab005e33ec13f859519da0bcc176801d00420454016861f003e02ec01483890049007e01782f319f609fc6768115003e0e4c0114029803a06ac0178ced005a0bcc08a8cfb04fe35041c7831b06260cd4004804f003e16541cd83b9010e00c40818028806315ac0fa402d881e00b2011c02f19f600247478d41003a008c00181f5071e09941f5831b028500b6001838e804700bc00e8413005100260d5802f1a8233b40108da9082202640178cfb0b06350401081ab0c62044c00e8ced0822174c6e580e105e632a44f2802d03563b6c01181bf03a2022c18f8117189e31440fb82d10012039a017c2ed003a0084318802b002200bc1a38033003636a46e5807f00fa01ec1bf80b9040603fc2a6809309aa17b424c8031075500ce318802b005e009c1a38011003a04cc24e804509e203fc086402f8056003a016c3631ece0e3a00ec38505e6008400e80f5004e0464003401d870a33ec676838b0042384c00e8e7680570da401540259cea0e3a010ccf3070a18c40168279195235f46798d55070616ec04f881d026605d408d802505da004401784f101fe04840108203083a01d2012c61f004a01bc25e838b091e00be013801100363c1404a8011004e06fc0e881a0805b3864015c007004d00a6031802789520394096800a80330ccc06e40178b92381a009c177001f005c008803d003213c4014800f004e002c3068013077a043423f8de3017e12e421480530136036200cc02b0026005c0088019011d00ae0138013032a03a400540298c3e0ef2007c0270016003c00980770779009e1de80170022009c1768d5103da09f401e8135020d009e23f8017001e004413c8351007a009c2f384b50932359c0a284f1085201c200bc017070a33b200bc15b0015004e08680130022121c2368016802716442c38631001e0184009816b156a0ef4086849f086e11c422784b51572114c54e8039080a005e27882cb002d003e015800f071a384c014800b020200441c5804301f21a3c695830b1ace022427883a700a2088a015c385001d00a631880111aa235f42c1858b001e04ac02140238b16165401180de804f0bb41a8858b0b2a03f413c8023813a113a00dc01b00462fb40de8c56802b0db400a402183560b0c6bd401586d6002a007c01503be0042005c00b02ee003a00dc023037e074c5f5400f80160044010800f0902006605e803c801f003c010801b001600440bf81cb0032379c50084f913e100861c2801b0016004401081c903a631d2010c01b00160044010815500e5008600d802117e603e400581fc8043006c007800b0022072c0398c01167a03c4087401b831e002c008800f09f2006c040895680370d941ab89788033006c005801100320084282897a8043002c007801b02ee008400881e918ea0e146334021801600441b8801b00160044007850502ee13b400c83cf12b224cc086860905c617040f680af0246000c4888e252026034c006822f046a041406084f0803700644aa818f0032002c008860912ea27a417183750ada185405b89e28033002c00885110016004400c84f9130500660058011003213e44b1401980160044007854b09ce059c00c84f90122275c00d80b30d8e1ce470b401b82ee139c008816706e2000c49d801b09e2049c1c28c76803702bc30f810d0982089c6ee80cd07fe034c0a4872f01dd006600884f911c5003e005801100ba0354171800f0c120d64058888511120dd409b400f823e002e003819500320dbc053813b03be40f401483830016003c01680b4801f04ec0ef802b0c3e3f0403e8f0306fe04ec0b183c30099002e2d3802b0c3e04ec035800f019202b42dd800b09d60444043808c8033001c0018013000e029c0ca802b0276187c1c78337066a006406580568033001c2314011802223740798011003600d426f847909e613d4468801901d200bc030846d09e1006e008801b016e23b200dc011117200d407988dd09be23bc00d8ca9114e36b4475401b802203cc00d88c50b3e008200dc03501e6004446e84df117202a470a801b08fa234423d88ef0c12009c019855911d5009e01a80f30022237426f88b9015238543968d0d0e661bc439a863d1182006c23e88d10c3e11ec47780030c12089c23c8557100a15cc42740218042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22334 : (runProg 6 (evenMask 217) (s22334,get4 s22334 0) p22334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h47 h64 h74 h78 h91 h95 h96 h106 h109 h112 h114 h120 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have good : Claims4 f s22334 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4655 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R Z6992 u95 95),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z171 68),(R (R Z4875 u78 78) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1070,Z6176,Z1070,Z1070⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7402 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3428⟩,⟨⟨(R u68 Z372 68),(R Z5113 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z6394,Z1305,Z1305⟩,(R u47 Z2409 47),Z3775⟩,⟨⟨Z654,(R (R Z5570 u112 112) u126 126),Z654,Z654⟩,⟨(R u96 Z1646 96),Z6666,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u117 Z2740 117),Z4122⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4704 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u114 114),Z5990,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1961,(R Z7080 u74 74),Z1961,Z1961⟩,Z3072⟩,⟨⟨(R u65 Z219 65),(R Z4913 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z6242,Z1125,Z1125⟩,⟨(R u47 Z2190 47),(R Z7453 u95 95),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3500⟩,⟨⟨Z461,(R (R Z5191 u124 124) u127 127),Z461,Z461⟩,⟨(R (R u91 Z1389 91) u95 95),Z6472,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R u47 Z2461 47),Z3859⟩,⟨⟨Z670,(R (R Z5707 u126 126) u127 127),Z670,Z670⟩,⟨(R Z1734 u42 42),(R (R Z6739 u74 74) u95 95),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2762 53),Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4761 u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z6054,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2004,(R Z7129 u74 74),Z2004,Z2004⟩,Z3323⟩,⟨⟨Z302,(R Z4978 u127 127),Z302,Z302⟩,⟨(R Z1179 u95 95),Z6294,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2240 u111 111),Z7520,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3591⟩,⟨⟨(R u4 Z548 4),(R Z5333 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z6540,Z1471,Z1471⟩,Z2623,Z3883⟩,⟨⟨Z716,(R Z5746 u127 127),Z716,Z716⟩,⟨Z1803,Z6787,Z1803,Z1803⟩,(R u117 Z2848 117),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4797 u78 78) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z6114 u74 74),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2051 u56 56),(R Z7248 u95 95),(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3382⟩,⟨⟨Z334,(R Z5037 u112 112),Z334,Z334⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6332,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2352,Z7759,Z2352,Z2352⟩,Z3689⟩,⟨⟨(R Z595 u74 74),(R (R Z5401 u112 112) u126 126),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1517,(R Z6594 u95 95),Z1517,Z1517⟩,Z2675,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R (R Z5817 u109 109) u112 112) u114 114),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u68 Z1851 68),Z6870,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2931 121),(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4668 u112 112) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z5867 u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z7043 u74 74),Z1931,Z1931⟩,(R u57 Z2953 57)⟩,⟨⟨Z175,(R (R (R Z4882 u78 78) u109 109) u127 127),Z175,Z175⟩,⟨Z1090,Z6194,Z1090,Z1090⟩,⟨(R u106 Z2163 106),(R Z7414 u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3469⟩,⟨⟨(R u68 Z379 68),(R Z5163 u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,Z6422,Z1325,Z1325⟩,(R u47 Z2413 47),Z3782⟩,⟨⟨Z658,(R (R Z5586 u126 126) u127 127),Z658,Z658⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6694,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2744 117),(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4722 u124 124) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z6002,Z940,Z940⟩,⟨Z1967,(R Z7087 u74 74),Z1967,Z1967⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z249,Z4923,Z249,Z249⟩,⟨Z1129,Z6256,Z1129,Z1129⟩,⟨Z2198,(R Z7457 u95 95),Z2198,Z2198⟩,Z3534⟩,⟨⟨Z493,(R Z5267 u127 127),Z493,Z493⟩,⟨(R (R u91 Z1393 91) u95 95),Z6486,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R Z2480 u64 64),Z3866⟩,⟨⟨Z678,Z5720,Z678,Z678⟩,⟨(R u106 Z1749 106),Z6749,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2789 117),(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4768 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z6070,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2013,Z7173,Z2013,Z2013⟩,Z3341⟩,⟨⟨Z315,(R Z5005 u112 112),Z315,Z315⟩,⟨(R Z1203 u32 32),Z6306,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2250,Z7567,Z2250,Z2250⟩,Z3610⟩,⟨⟨(R u4 Z557 4),(R Z5372 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),Z6548,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2639,(R Z3978 u78 78)⟩,⟨⟨(R u47 Z720 47),(R (R Z5793 u109 109) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1814,(R Z6797 u95 95),Z1814,Z1814⟩,(R u128 (R u120 Z2899 120) 128),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4825 u78 78) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z6130 u74 74),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2055 u56 56),Z7303,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3388⟩,⟨⟨(R u4 Z341 4),(R Z5042 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z6350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2362,Z3696⟩,⟨⟨Z609,(R (R Z5416 u124 124) u127 127),Z609,Z609⟩,⟨(R u96 Z1527 96),Z6610,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u120 Z2699 120),Z4080⟩,⟨⟨Z762,(R (R (R Z5822 u109 109) u112 112) u127 127),Z762,Z762⟩,⟨(R u68 Z1859 68),Z6901,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2935 121),(R Z4616 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4676 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5958 u74 74),Z882,Z882⟩,⟨Z1939,(R Z7058 u74 74),Z1939,Z1939⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,Z6212,Z1101,Z1101⟩,⟨(R u106 Z2176 106),(R Z7435 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3475⟩,⟨⟨(R u1 Z392 1),(R (R Z5171 u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u74 74),Z6442,(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u47 Z2417 47),Z3806⟩,⟨⟨Z662,(R (R Z5680 u109 109) u112 112),Z662,Z662⟩,⟨(R u1 Z1663 1),Z6721,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2749 117),(R Z4184 u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4730 u126 126) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z6014,Z950,Z950⟩,⟨Z1973,(R Z7108 u74 74),Z1973,Z1973⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z254,Z4938,Z254,Z254⟩,⟨Z1137,Z6266,Z1137,Z1137⟩,⟨Z2219,Z7474,Z2219,Z2219⟩,Z3548⟩,⟨⟨(R u91 Z525 91),(R (R Z5285 u109 109) u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6510,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3875⟩,⟨⟨Z708,(R (R Z5725 u109 109) u112 112),Z708,Z708⟩,⟨Z1787,Z6769,Z1787,Z1787⟩,(R u53 Z2820 53),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4783 u78 78) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z6082,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2025 u111 111),Z7189,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3355⟩,⟨⟨Z322,(R Z5028 u127 127),Z322,Z322⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6316 u95 95),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2270 106),Z7641,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3641⟩,⟨⟨(R u4 Z564 4),(R Z5388 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1499 u95 95),Z6556,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2660,(R Z3988 u78 78)⟩,⟨⟨(R u47 Z724 47),(R Z5797 u112 112),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u4 Z1825 4),Z6825,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u128 (R u120 Z2905 120) 128),(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4851 u78 78) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z6146 u74 74),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2062 120),Z7343,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3415⟩,⟨⟨(R u4 Z351 4),(R (R Z5056 u126 126) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6364,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),Z3732⟩,⟨⟨Z639,(R Z5552 u112 112),Z639,Z639⟩,⟨Z1567,Z6632,Z1567,Z1567⟩,(R u53 Z2725 53),(R Z4094 u112 112)⟩,⟨⟨(R Z781 u32 32),(R (R (R Z5837 u109 109) u126 126) u127 127),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u68 Z1864 68),Z6917,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121),(R (R Z4626 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4689 u114 114) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5974,Z895,Z895⟩,⟨Z1949,(R Z7071 u74 74),Z1949,Z1949⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z6226,Z1116,Z1116⟩,⟨(R u106 (R Z2186 u74 74) 106),Z7447,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,Z3493⟩,⟨⟨(R u65 Z430 65),(R (R Z5176 u112 112) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),(R Z6458 u95 95),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u47 Z2455 47),Z3833⟩,⟨⟨Z666,(R (R Z5692 u112 112) u127 127),Z666,Z666⟩,⟨(R u65 Z1700 65),(R Z6734 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2758 53),Z4210⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4744 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),Z6034,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u47 Z1982 47),(R (R Z7119 u74 74) u95 95),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z276 u78 78),(R Z4951 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1167,Z6276,Z1167,Z1167⟩,⟨(R Z2236 u111 111),Z7501,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3583⟩,⟨⟨(R u91 Z535 91),(R (R Z5296 u112 112) u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1447,Z6520,Z1447,Z1447⟩,Z2581,Z3879⟩,⟨⟨(R u47 Z712 47),(R (R Z5735 u112 112) u124 124),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1793,Z6782,Z1793,Z1793⟩,(R u120 (R u117 Z2835 117) 120),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4792 u78 78) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R Z6102 u74 74),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2029 u111 111),Z7198,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3373⟩,⟨⟨Z329,(R (R Z5033 u109 109) u124 124),Z329,Z329⟩,⟨(R u96 Z1216 96),Z6324,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2320,(R Z7737 u95 95),Z2320,Z2320⟩,Z3647⟩,⟨⟨(R u68 Z581 68),(R (R Z5396 u109 109) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R Z6580 u95 95),Z1507,Z1507⟩,Z2668,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨Z736,(R (R Z5806 u114 114) u127 127),Z736,Z736⟩,⟨(R u4 Z1836 4),Z6840,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2922 57),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4856 u78 78) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z6156 u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2078 u112 112),Z7360,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3422⟩,⟨⟨(R u68 Z365 68),(R Z5081 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1291,Z6378,Z1291,Z1291⟩,(R u47 Z2405 47),Z3741⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5564 u109 109) u126 126),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1578 u27 27) u32 32),Z6654,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,(R u53 Z2736 53),(R Z4114 u126 126)⟩,⟨⟨(R u96 Z790 96),(R (R Z5844 u112 112) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 Z1900 117),Z6936,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2943 121),(R (R Z4646 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4662 u112 112) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R (R Z5856 u114 114) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),Z6997,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z6178,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7406,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3430⟩,⟨⟨(R u68 Z373 68),(R Z5114 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,Z6402,Z1310,Z1310⟩,(R u47 Z2410 47),Z3776⟩,⟨⟨Z655,(R (R Z5571 u112 112) u127 127),Z655,Z655⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6668,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u117 Z2741 117),Z4126⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4705 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u114 114),Z5992,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1963,(R Z7083 u74 74),Z1963,Z1963⟩,(R Z3073 u64 64)⟩,⟨⟨Z225,(R Z4914 u112 112),Z225,Z225⟩,⟨Z1126,Z6246,Z1126,Z1126⟩,⟨(R u47 Z2194 47),(R Z7454 u95 95),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3501⟩,⟨⟨(R Z462 u42 42),(R (R Z5192 u126 126) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6474,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R u47 Z2463 47),Z3860⟩,⟨⟨Z671,(R Z5717 u109 109),Z671,Z671⟩,⟨Z1735,(R Z6740 u74 74),Z1735,Z1735⟩,(R u53 Z2763 53),Z4236⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4763 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z6058,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2007,(R Z7133 u74 74),Z2007,Z2007⟩,Z3327⟩,⟨⟨Z303,(R Z4995 u112 112),Z303,Z303⟩,⟨(R Z1180 u95 95),Z6298,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2241 u111 111),(R Z7522 u95 95),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3594⟩,⟨⟨(R u4 Z551 4),(R Z5338 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z6542,Z1472,Z1472⟩,Z2634,Z3907⟩,⟨⟨Z717,(R (R Z5752 u126 126) u127 127),Z717,Z717⟩,⟨Z1805,Z6789,Z1805,Z1805⟩,(R u128 (R u120 Z2890 120) 128),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4798 u78 78) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z6118 u74 74),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2052,Z7255,Z2052,Z2052⟩,Z3384⟩,⟨⟨(R u4 Z335 4),(R (R Z5039 u112 112) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z6334,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2356,(R Z7772 u95 95),Z2356,Z2356⟩,Z3691⟩,⟨⟨Z599,(R (R Z5402 u112 112) u127 127),Z599,Z599⟩,⟨Z1518,Z6602,Z1518,Z1518⟩,Z2680,Z4050⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R Z5818 u109 109) u112 112),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u68 Z1853 68),Z6874,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2932 121),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4670 u112 112) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5868 u126 126) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1933,(R (R Z7044 u74 74) u95 95),Z1933,Z1933⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,Z6202,Z1093,Z1093⟩,⟨(R u106 Z2164 106),Z7424,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3470⟩,⟨⟨Z384,(R Z5164 u127 127),Z384,Z384⟩,⟨(R Z1335 u74 74),Z6426,(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u47 Z2414 47),Z3783⟩,⟨⟨Z659,(R Z5672 u109 109),Z659,Z659⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6713 u74 74),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u117 Z2745 117),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4724 u124 124) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),Z6006,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1968,(R Z7090 u74 74),Z1968,Z1968⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z250,(R Z4929 u109 109),Z250,Z250⟩,⟨Z1131,(R Z6258 u95 95),Z1131,Z1131⟩,⟨(R u47 Z2200 47),(R Z7459 u95 95),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3545⟩,⟨⟨(R Z514 u27 27),(R Z5277 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1394,Z6494,Z1394,Z1394⟩,Z2507,Z3868⟩,⟨⟨Z705,(R Z5722 u124 124),Z705,Z705⟩,⟨(R Z1761 u114 114),(R Z6755 u95 95),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u53 Z2817 53),(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4773 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z6074,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2016,Z7178,Z2016,Z2016⟩,Z3351⟩,⟨⟨Z316,(R Z5011 u127 127),Z316,Z316⟩,⟨(R Z1205 u56 56),Z6310,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2259,Z7576,Z2259,Z2259⟩,Z3613⟩,⟨⟨(R u4 Z560 4),(R Z5382 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u95 95),Z6550,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2645,(R Z3982 u78 78)⟩,⟨⟨(R u47 Z721 47),(R (R Z5794 u109 109) u126 126),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1815,Z6801,Z1815,Z1815⟩,(R u128 (R u120 Z2902 120) 128),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4841 u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z6132 u74 74),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2056 u56 56),Z7310,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3390⟩,⟨⟨(R u4 Z345 4),(R (R Z5046 u114 114) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z6354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2363,Z3725⟩,⟨⟨Z615,(R (R Z5417 u126 126) u127 127),Z615,Z615⟩,⟨(R u96 Z1528 96),Z6614,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R (R Z2716 u114 114) u124 124),Z4088⟩,⟨⟨Z765,(R (R (R Z5827 u109 109) u114 114) u127 127),Z765,Z765⟩,⟨(R u68 Z1860 68),Z6902,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2936 121),(R (R Z4621 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4682 u114 114) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,Z5962,Z885,Z885⟩,⟨Z1942,(R (R Z7059 u74 74) u95 95),Z1942,Z1942⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,Z6214,Z1110,Z1110⟩,⟨(R u106 Z2183 106),Z7440,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3488⟩,⟨⟨(R u1 Z398 1),(R (R Z5172 u112 112) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u74 74),Z6450,(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u47 Z2418 47),Z3809⟩,⟨⟨Z663,(R (R Z5685 u109 109) u126 126),Z663,Z663⟩,⟨(R u65 Z1689 65),Z6727,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2750 117),(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4732 u126 126) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z952 91),Z6016,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1974,(R (R Z7109 u74 74) u95 95),Z1974,Z1974⟩,(R Z3179 u64 64)⟩,⟨⟨Z264,(R Z4944 u109 109),Z264,Z264⟩,⟨Z1138,Z6270,Z1138,Z1138⟩,⟨Z2223,Z7475,Z2223,Z2223⟩,Z3550⟩,⟨⟨(R u91 Z529 91),(R (R Z5291 u109 109) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6512,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3876⟩,⟨⟨(R u47 Z709 47),(R (R Z5731 u109 109) u127 127),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1788,(R Z6770 u95 95),Z1788,Z1788⟩,(R u53 Z2821 53),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z6086,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2026,Z7190,Z2026,Z2026⟩,Z3357⟩,⟨⟨Z323,(R (R Z5029 u109 109) u112 112),Z323,Z323⟩,⟨(R u96 Z1210 96),Z6318,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2272 106),Z7650,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3642⟩,⟨⟨(R u4 Z566 4),(R Z5389 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,Z6562,Z1500,Z1500⟩,Z2661,(R Z3994 u78 78)⟩,⟨⟨(R u47 Z725 47),(R (R Z5799 u112 112) u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1828 4),Z6829,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2908 120),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4852 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R Z6148 u74 74),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 Z2066 120),Z7349,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3417⟩,⟨⟨(R u4 Z352 4),Z5074,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z6366 u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u47 Z2402 47),Z3733⟩,⟨⟨(R Z646 u78 78),(R Z5558 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1568,Z6634,Z1568,Z1568⟩,(R u53 Z2729 53),(R Z4096 u112 112)⟩,⟨⟨(R Z782 u32 32),(R (R Z5838 u112 112) u114 114),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1871,Z6922,Z1871,Z1871⟩,(R u121 Z2940 121),(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4690 u114 114) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z5978,Z911,Z911⟩,⟨Z1952,(R Z7072 u74 74),Z1952,Z1952⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z6234,Z1119,Z1119⟩,⟨(R u106 (R Z2187 u74 74) 106),Z7448,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,Z3495⟩,⟨⟨(R u65 Z431 65),(R (R Z5177 u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),Z6462,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u47 Z2456 47),Z3837⟩,⟨⟨Z667,(R (R Z5697 u114 114) u127 127),Z667,Z667⟩,⟨Z1706,(R Z6736 u74 74),Z1706,Z1706⟩,(R u53 Z2759 53),Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4750 u78 78) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z6038,Z966,Z966⟩,⟨Z1984,(R Z7124 u74 74),Z1984,Z1984⟩,Z3183⟩,⟨⟨(R Z279 u78 78),(R Z4971 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1176 u95 95),Z6278,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2237 u111 111),Z7502,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3585⟩,⟨⟨(R u91 Z538 91),(R (R Z5297 u112 112) u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1450,Z6526,Z1450,Z1450⟩,Z2582,Z3880⟩,⟨⟨Z713,(R (R Z5736 u112 112) u126 126),Z713,Z713⟩,⟨Z1796,Z6783,Z1796,Z1796⟩,(R u120 (R u117 Z2836 117) 120),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4793 u78 78) u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z6106 u74 74),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,Z7220,Z2030,Z2030⟩,Z3375⟩,⟨⟨Z330,(R (R Z5034 u109 109) u126 126),Z330,Z330⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6326,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2348,(R Z7739 u95 95),Z2348,Z2348⟩,Z3651⟩,⟨⟨(R u68 Z589 68),(R (R Z5397 u112 112) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,(R Z6582 u95 95),Z1508,Z1508⟩,Z2669,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z742,(R Z5810 u127 127),Z742,Z742⟩,⟨(R u4 Z1837 4),Z6844,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2928 57),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4858 u78 78) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R Z6162 u74 74),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,Z7398,Z2083,Z2083⟩,Z3424⟩,⟨⟨(R u68 Z366 68),(R Z5086 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,Z6380,Z1299,Z1299⟩,(R u47 Z2406 47),Z3756⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5565 u109 109) u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1643 96),Z6656,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u117 Z2737 117),(R Z4116 u126 126)⟩,⟨⟨(R u96 Z792 96),(R (R Z5846 u112 112) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1903 117),(R Z6937 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2944 121),(R (R Z4647 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4664 u112 112) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z7038 u74 74),Z1924,Z1924⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z6182,Z1087,Z1087⟩,⟨(R u121 Z2123 121),Z7411,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3446⟩,⟨⟨(R u68 Z377 68),(R Z5157 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,(R Z6414 u95 95),Z1313,Z1313⟩,(R u47 Z2411 47),Z3778⟩,⟨⟨Z656,(R (R Z5576 u114 114) u127 127),Z656,Z656⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6674,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u117 Z2742 117),Z4134⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4707 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5994 u95 95),Z917,Z917⟩,⟨Z1964,(R Z7085 u74 74),Z1964,Z1964⟩,(R Z3074 u64 64)⟩,⟨⟨Z228,(R Z4919 u126 126),Z228,Z228⟩,⟨Z1127,Z6250,Z1127,Z1127⟩,⟨(R u47 Z2195 47),(R Z7455 u95 95),(R u47 Z2195 47),(R u47 Z2195 47)⟩,Z3505⟩,⟨⟨(R Z464 u42 42),(R Z5207 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1391 91),Z6478,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2469,Z3861⟩,⟨⟨Z672,(R Z5718 u112 112),Z672,Z672⟩,⟨(R Z1738 u42 42),(R Z6744 u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u120 (R u117 Z2782 117) 120),(R Z4242 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u78 78) u124 124),Z88,Z88⟩,⟨(R u4 Z980 4),Z6062,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2009,(R Z7135 u74 74),Z2009,Z2009⟩,Z3331⟩,⟨⟨Z304,(R Z5001 u127 127),Z304,Z304⟩,⟨(R Z1181 u95 95),Z6302,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2242,Z7526,Z2242,Z2242⟩,Z3595⟩,⟨⟨(R u4 Z554 4),(R Z5339 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,Z6544,Z1479,Z1479⟩,Z2635,(R Z3950 u114 114)⟩,⟨⟨(R u47 Z718 47),(R (R Z5789 u109 109) u112 112),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1808,Z6791,Z1808,Z1808⟩,(R u128 (R u120 Z2893 120) 128),(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4818 u78 78) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z6122 u74 74),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u56 56),Z7297,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3385⟩,⟨⟨(R u4 Z339 4),(R (R Z5040 u112 112) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6336,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2357,(R Z7783 u95 95),Z2357,Z2357⟩,Z3692⟩,⟨⟨Z602,(R (R Z5407 u114 114) u127 127),Z602,Z602⟩,⟨Z1519,Z6606,Z1519,Z1519⟩,Z2681,Z4056⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R (R Z5820 u109 109) u112 112) u124 124),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u68 Z1854 68),(R Z6886 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4672 u112 112) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R (R Z5872 u124 124) u126 126) u127 127),Z859,Z859⟩,⟨Z1935,(R Z7049 u74 74),Z1935,Z1935⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z180 1),(R (R Z4884 u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,Z6206,Z1098,Z1098⟩,⟨(R u106 Z2173 106),(R Z7425 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3471⟩,⟨⟨Z387,(R (R Z5165 u109 109) u112 112),Z387,Z387⟩,⟨Z1336,Z6430,Z1336,Z1336⟩,(R u47 Z2415 47),Z3789⟩,⟨⟨Z660,(R Z5673 u112 112),Z660,Z660⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6716,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 Z2747 117),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4725 u124 124) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u27 27),Z6010,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1970,(R Z7091 u74 74),Z1970,Z1970⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z251,(R Z4930 u112 112),Z251,Z251⟩,⟨Z1134,(R Z6260 u95 95),Z1134,Z1134⟩,⟨(R u47 Z2207 47),Z7462,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3546⟩,⟨⟨Z515,(R Z5278 u112 112),Z515,Z515⟩,⟨(R (R Z1415 u27 27) u32 32),Z6502,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3873⟩,⟨⟨Z706,(R Z5723 u126 126),Z706,Z706⟩,⟨Z1765,Z6760,Z1765,Z1765⟩,(R u53 Z2818 53),Z4258⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4776 u78 78) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z6078,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2022,(R Z7179 u95 95),Z2022,Z2022⟩,Z3352⟩,⟨⟨Z317,(R Z5021 u109 109),Z317,Z317⟩,⟨(R (R Z1206 u32 32) u56 56),Z6312,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2264 u42 42),Z7586,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3620⟩,⟨⟨(R u4 Z561 4),(R Z5383 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u95 95),Z6552,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2647,(R Z3986 u78 78)⟩,⟨⟨Z722,(R (R Z5795 u109 109) u127 127),Z722,Z722⟩,⟨Z1818,Z6819,Z1818,Z1818⟩,(R u128 (R u120 Z2903 120) 128),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4842 u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z6138 u74 74),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2059 120),Z7330,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3412⟩,⟨⟨(R u4 Z346 4),(R Z5050 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6358,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2364,Z3727⟩,⟨⟨Z621,(R Z5541 u127 127),Z621,Z621⟩,⟨(R u96 Z1537 96),Z6622,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u53 Z2721 53),(R Z4090 u109 109)⟩,⟨⟨(R Z779 u32 32),(R (R Z5831 u109 109) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1862 68),(R Z6908 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2937 121),(R (R Z4622 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4686 u114 114) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5966,Z887,Z887⟩,⟨Z1945,(R Z7064 u74 74),Z1945,Z1945⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,Z6218,Z1113,Z1113⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z7444 u95 95),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),(R Z5173 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u74 74),Z6454,(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u47 Z2420 47),Z3823⟩,⟨⟨Z664,(R (R Z5686 u109 109) u127 127),Z664,Z664⟩,⟨(R u65 Z1692 65),(R Z6732 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2751 117),Z4190⟩⟩,⟨⟨⟨Z35,(R Z4737 u78 78),Z35,Z35⟩,⟨(R u91 Z954 91),Z6022,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1975,(R Z7114 u74 74),Z1975,Z1975⟩,(R Z3180 u64 64)⟩,⟨⟨Z270,(R Z4945 u112 112),Z270,Z270⟩,⟨Z1146,Z6272,Z1146,Z1146⟩,⟨Z2224,Z7477,Z2224,Z2224⟩,Z3566⟩,⟨⟨(R u91 Z531 91),(R Z5293 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6514,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3877⟩,⟨⟨Z710,(R (R Z5732 u112 112) u114 114),Z710,Z710⟩,⟨Z1789,Z6775,Z1789,Z1789⟩,(R u53 Z2822 53),Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4788 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z6088,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2027 u111 111),Z7191,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3359⟩,⟨⟨Z327,(R (R Z5030 u109 109) u114 114),Z327,Z327⟩,⟨(R u120 Z1212 120),Z6320,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7688 u95 95),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3644⟩,⟨⟨(R u68 Z577 68),(R (R Z5390 u109 109) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R Z6570 u95 95),Z1505,Z1505⟩,Z2665,(R Z4008 u78 78)⟩,⟨⟨Z732,(R (R Z5800 u112 112) u126 126),Z732,Z732⟩,⟨(R u4 Z1831 4),Z6835,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2914 57),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4853 u78 78) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z6150 u74 74),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u120 Z2068 120),(R Z7353 u95 95),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3418⟩,⟨⟨(R u4 Z353 4),Z5079,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z6370,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u47 Z2403 47),Z3737⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5559 u109 109) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1569,Z6638,Z1569,Z1569⟩,(R u53 Z2731 53),(R Z4098 u114 114)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5840 u112 112) u114 114) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1879 53),(R Z6923 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2941 121),(R (R Z4638 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4691 u114 114) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z5982,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1955,(R (R Z7073 u74 74) u95 95),Z1955,Z1955⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z214 65),Z4905,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,Z6236,Z1123,Z1123⟩,⟨(R u106 (R Z2188 u74 74) 106),Z7449,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,Z3496⟩,⟨⟨(R Z436 u74 74),(R (R Z5182 u114 114) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1377 91),Z6466,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u47 Z2458 47),Z3839⟩,⟨⟨Z668,(R Z5701 u127 127),Z668,Z668⟩,⟨Z1712,(R Z6737 u74 74),Z1712,Z1712⟩,(R u53 Z2760 53),(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4752 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z6042,Z970,Z970⟩,⟨(R u47 Z1986 47),(R Z7126 u74 74),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z280 u78 78),(R Z4972 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1177 u95 95),Z6280,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2238 u111 111),Z7510,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3586⟩,⟨⟨Z541,(R Z5306 u127 127),Z541,Z541⟩,⟨Z1469,(R Z6536 u95 95),Z1469,Z1469⟩,Z2585,Z3881⟩,⟨⟨(R u47 Z714 47),(R (R Z5737 u112 112) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1797,(R Z6784 u95 95),Z1797,Z1797⟩,(R u117 Z2844 117),(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4794 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z6110 u74 74),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2031,Z7228,Z2031,Z2031⟩,Z3376⟩,⟨⟨Z332,(R (R Z5035 u109 109) u127 127),Z332,Z332⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6328,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2350,Z7754,Z2350,Z2350⟩,Z3675⟩,⟨⟨(R u68 Z590 68),(R Z5398 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z6586 u95 95),Z1509,Z1509⟩,Z2670,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R Z753 u111 111),(R (R Z5815 u124 124) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1838 4),Z6846,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2929 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4868 u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z6170,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),Z7399,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨(R u68 Z367 68),(R Z5087 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,Z6382,Z1300,Z1300⟩,(R u47 Z2407 47),Z3762⟩,⟨⟨(R Z651 u109 109),(R Z5567 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1644 96),Z6658,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u117 Z2738 117),(R Z4118 u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5850 u112 112) u124 124) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u117 Z1907 117),Z6942,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2945 121),(R (R Z4648 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4666 u112 112) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5862 u114 114) u126 126) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R Z7042 u74 74),Z1929,Z1929⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z6190,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z7413,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456⟩,⟨⟨(R u68 Z378 68),(R Z5158 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1319,Z6418,Z1319,Z1319⟩,(R u47 Z2412 47),Z3780⟩,⟨⟨Z657,(R Z5580 u127 127),Z657,Z657⟩,⟨(R u96 Z1649 96),Z6682,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2743 117),Z4154⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4708 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),Z5998,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1965,(R (R Z7086 u74 74) u95 95),Z1965,Z1965⟩,(R Z3075 u64 64)⟩,⟨⟨Z248,(R Z4920 u127 127),Z248,Z248⟩,⟨Z1128,Z6254,Z1128,Z1128⟩,⟨(R u47 Z2196 47),(R Z7456 u95 95),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3531⟩,⟨⟨(R Z466 u42 42),Z5259,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6480,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2472,Z3862⟩,⟨⟨Z676,(R Z5719 u114 114),Z676,Z676⟩,⟨(R u106 Z1743 106),(R Z6746 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 (R u117 Z2783 117) 120),(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4767 u78 78) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z6064,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2010,(R (R Z7141 u74 74) u95 95),Z2010,Z2010⟩,Z3337⟩,⟨⟨Z306,(R Z5004 u109 109),Z306,Z306⟩,⟨Z1182,Z6304,Z1182,Z1182⟩,⟨Z2248,Z7529,Z2248,Z2248⟩,Z3596⟩,⟨⟨(R u4 Z555 4),Z5368,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,Z6546,Z1481,Z1481⟩,Z2637,Z3954⟩,⟨⟨Z719,(R (R Z5790 u109 109) u114 114),Z719,Z719⟩,⟨Z1813,Z6796,Z1813,Z1813⟩,(R u120 Z2897 120),(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4819 u78 78) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,(R Z6126 u74 74),Z1023,Z1023⟩,⟨(R Z2054 u56 56),(R Z7298 u95 95),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3386⟩,⟨⟨(R u4 Z340 4),(R (R Z5041 u112 112) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z6342,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2358,Z7833,Z2358,Z2358⟩,Z3694⟩,⟨⟨Z603,(R Z5411 u127 127),Z603,Z603⟩,⟨Z1520,Z6608,Z1520,Z1520⟩,(R u120 Z2698 120),Z4068⟩,⟨⟨Z758,(R (R (R Z5821 u109 109) u112 112) u126 126),Z758,Z758⟩,⟨(R u68 Z1857 68),(R Z6897 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2934 121),(R Z4614 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4674 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5954,Z864,Z864⟩,⟨Z1937,(R Z7053 u74 74),Z1937,Z1937⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,Z6210,Z1100,Z1100⟩,⟨(R u106 Z2174 106),Z7430,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3472⟩,⟨⟨(R u1 Z389 1),(R (R Z5166 u109 109) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u74 74),Z6434,(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u47 Z2416 47),Z3801⟩,⟨⟨Z661,(R Z5679 u127 127),Z661,Z661⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6717,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R u117 Z2748 117),(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4727 u124 124) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),Z6013,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1971,(R Z7107 u74 74),Z1971,Z1971⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z253,(R Z4936 u127 127),Z253,Z253⟩,⟨Z1135,Z6262,Z1135,Z1135⟩,⟨Z2217,Z7464,Z2217,Z2217⟩,Z3547⟩,⟨⟨(R Z517 u27 27),(R Z5284 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1418 u27 27),Z6506,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u57 (R u53 Z2518 53) 57),Z3874⟩,⟨⟨Z707,(R Z5724 u127 127),Z707,Z707⟩,⟨Z1782,Z6764,Z1782,Z1782⟩,(R u53 Z2819 53),Z4272⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4777 u78 78) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z6080,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2024 u111 111),Z7188,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3353⟩,⟨⟨Z321,(R Z5022 u112 112),Z321,Z321⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6314 u95 95),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2268 u42 42),Z7633,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3633⟩,⟨⟨(R u4 Z563 4),(R Z5387 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z6554,Z1498,Z1498⟩,Z2649,(R Z3987 u78 78)⟩,⟨⟨(R u47 Z723 47),(R (R Z5796 u112 112) u114 114),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u4 Z1822 4),(R Z6820 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2904 120),Z4520⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4847 u78 78) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R Z6142 u74 74),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2060,Z7341,Z2060,Z2060⟩,Z3413⟩,⟨⟨(R u4 Z347 4),(R (R Z5055 u124 124) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6362,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2368,Z3729⟩,⟨⟨Z637,(R Z5551 u109 109),Z637,Z637⟩,⟨(R (R Z1551 u78 78) u126 126),Z6630,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u53 Z2724 53),(R Z4092 u109 109)⟩,⟨⟨Z780,(R (R (R Z5836 u109 109) u124 124) u127 127),Z780,Z780⟩,⟨(R u68 Z1863 68),Z6910,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2938 121),(R (R Z4623 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4688 u114 114) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,Z5970,Z888,Z888⟩,⟨Z1948,(R Z7070 u74 74),Z1948,Z1948⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z4897 u78 78) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z6220,Z1114,Z1114⟩,⟨(R u106 (R Z2185 u74 74) 106),Z7445,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,Z3491⟩,⟨⟨(R u65 Z428 65),(R (R Z5175 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),Z6456,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u47 Z2421 47),Z3830⟩,⟨⟨Z665,(R (R Z5691 u112 112) u126 126),Z665,Z665⟩,⟨(R u65 Z1698 65),(R Z6733 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2752 117),Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4743 u78 78) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),(R Z6030 u74 74),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R Z7118 u74 74),Z1977,Z1977⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z275 u78 78),(R Z4950 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,Z6274,Z1161,Z1161⟩,⟨Z2225,Z7479,Z2225,Z2225⟩,Z3581⟩,⟨⟨Z532,(R (R Z5295 u112 112) u124 124),Z532,Z532⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6518,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2576,Z3878⟩,⟨⟨Z711,(R Z5733 u112 112),Z711,Z711⟩,⟨Z1790,Z6781,Z1790,Z1790⟩,(R u120 (R u117 Z2833 117) 120),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4791 u78 78) u109 109),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1004 68),Z6094,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2028 u111 111),(R Z7193 u95 95),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3372⟩,⟨⟨Z328,(R Z5031 u109 109),Z328,Z328⟩,⟨(R u96 Z1213 96),Z6322,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2302,Z7695,Z2302,Z2302⟩,Z3645⟩,⟨⟨(R u68 Z580 68),(R (R Z5395 u109 109) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,(R Z6578 u95 95),Z1506,Z1506⟩,Z2666,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨Z733,(R (R Z5801 u112 112) u127 127),Z733,Z733⟩,⟨(R u4 Z1834 4),(R Z6839 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2918 57),(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4854 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z6154 u74 74),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 Z2072 120),Z7358,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3420⟩,⟨⟨(R u68 Z361 68),(R Z5080 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,Z6374,Z1288,Z1288⟩,(R u47 Z2404 47),Z3739⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5561 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1573,Z6646,Z1573,Z1573⟩,(R u53 Z2732 53),(R Z4112 u124 124)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5842 u112 112) u114 114) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1885 53),Z6930,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2942 121),(R (R Z4642 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4692 u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u114 114),Z5986,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1959,(R Z7078 u74 74),Z1959,Z1959⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z218 65),Z4907,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,Z6238,Z1124,Z1124⟩,⟨Z2189,Z7451,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z452,(R Z5186 u127 127),Z452,Z452⟩,⟨(R (R u91 Z1388 91) u95 95),Z6470,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,(R u47 Z2459 47),Z3854⟩,⟨⟨Z669,(R (R Z5706 u124 124) u127 127),Z669,Z669⟩,⟨Z1724,(R Z6738 u74 74),Z1724,Z1724⟩,(R u53 Z2761 53),(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4760 u78 78) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z6046,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1995 47),(R (R Z7128 u74 74) u95 95),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3321⟩,⟨⟨Z281,(R Z4977 u126 126),Z281,Z281⟩,⟨Z1178,Z6286,Z1178,Z1178⟩,⟨Z2239,(R Z7513 u95 95),Z2239,Z2239⟩,Z3589⟩,⟨⟨Z546,(R Z5332 u109 109),Z546,Z546⟩,⟨Z1470,Z6538,Z1470,Z1470⟩,Z2613,Z3882⟩,⟨⟨(R u47 Z715 47),(R (R Z5742 u114 114) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1802,Z6785,Z1802,Z1802⟩,(R u117 Z2845 117),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4796 u78 78) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z6112 u74 74),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,(R Z7239 u95 95),Z2032,Z2032⟩,Z3378⟩,⟨⟨Z333,(R (R Z5036 u112 112) u114 114),Z333,Z333⟩,⟨(R u120 (R u96 Z1226 96) 120),Z6330,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2351,Z7755,Z2351,Z2351⟩,Z3677⟩,⟨⟨(R u68 Z592 68),(R (R Z5400 u112 112) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,(R Z6588 u95 95),Z1510,Z1510⟩,Z2674,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z5816 u126 126) u127 127),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u68 Z1848 68),(R Z6852 u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2930 121),(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4869 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z6174,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7401,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3427⟩,⟨⟨(R u68 Z371 68),(R Z5108 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z6386,Z1302,Z1302⟩,(R u47 Z2408 47),Z3763⟩,⟨⟨Z653,(R (R Z5569 u112 112) u124 124),Z653,Z653⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6660,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u117 Z2739 117),(R Z4120 u127 127)⟩,⟨⟨Z811,(R (R (R Z5851 u112 112) u124 124) u127 127),Z811,Z811⟩,⟨(R u117 Z1909 117),Z6949,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2946,(R (R Z4649 u112 112) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22334 ok22334)
