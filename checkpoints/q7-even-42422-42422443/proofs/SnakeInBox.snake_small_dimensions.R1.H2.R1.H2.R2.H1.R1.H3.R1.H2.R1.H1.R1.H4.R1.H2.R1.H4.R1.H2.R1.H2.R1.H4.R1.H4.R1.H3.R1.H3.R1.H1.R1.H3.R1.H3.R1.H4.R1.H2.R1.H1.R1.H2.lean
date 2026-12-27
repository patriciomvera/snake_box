import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s37681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 8191210130727875624974) (lf 90117)) (node (lf 55528894308389) (lf 117654589980677) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931139) (lf 9298122879135705120814) (lf 13758931139) (lf 13758931139)) (node (lf 7584145481) (lf 1022399588717477908) (lf 7584145481) (lf 7584145481))) (node (node (lf 1646727) (lf 3318163) (lf 891816090379272214) (lf 1646727)) (node (lf 11068532857727317475340) (lf 138547391594608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 918836585276473402) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 1022418281489170468) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 113254932381703) (lf 140750106181670) (lf 10805715085)) (node (lf 97318457409680) (lf 1144026463994478620) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832672917) (lf 1144026463994691660) (lf 14832672917) (lf 14832672917)) (node (lf 9445854497302812229816) (lf 17181925564) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029725442067) (lf 918833288956182580) (lf 8117504245614475083838) (lf 50029725442067)) (node (lf 12416622761) (lf 9371864818334892130348) (lf 12416622761) (lf 12416622761)) (node (lf 1567303803656044572) (lf 136347495825498) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3293449) (lf 1153009474932572172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597573) (lf 3375425) (lf 6493947549655459119124) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1144031962157006934) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 963883583311200390) (lf 1144009971320274990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 893003) (lf 1022439171136667668) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3506539) (lf 8191345245313766752282) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 837764092583575580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945543) (lf 102261293006906) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 1022425978204897318) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 9060614172) (lf 7674701315354766327856) (lf 10403111059)) (node (lf 12550824099) (lf 6845841436) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1117005965339344974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 140752723689542) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069837) (lf 102261292744709) (lf 1153043564356943952) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 94564845830188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 138546787516518) (lf 1827031) (lf 1827031)) (node (lf 3227925) (lf 8117396131735627300876) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3342663) (lf 6789140490831622602772) (lf 565253)) (node (lf 466985) (lf 139646433181701) (lf 466985) (lf 466985)) (node (lf 14564270277) (lf 927840485325258804) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 140752723296278) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3449251) (lf 7231952427191074488352) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 95664357097500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 1144016568390123578) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 990888681689284656) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 963864887183458348) (lf 1153042462697816112) (lf 1237015)) (node (lf 101716973625493) (lf 139646433361948) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 9372062995410194464846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 6493893502061884063756) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595727) (lf 112157702848517) (lf 14966595727) (lf 14966595727)) (node (lf 1432213954964701230) (lf 1144008871808729132) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14966988961) (lf 1022408384273760268) (lf 14966988961) (lf 14966988961)) (node (lf 3490077) (lf 5903624714399380570126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335879) (lf 3227993) (lf 140750106034196) (lf 335879)) (node (lf 11611234467) (lf 139646433263623) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1116991671688183860) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 1022407286104293408) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 8117504229121800667168) (lf 7600842263877932630150)) (node (lf 1450033) (lf 963872580610506780) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9150548943038434689100) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 104466221916222) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 927837189676056622) (lf 1153043562746331192) (lf 5972893717)) (node (lf 12819161239) (lf 810742498443296812) (lf 12819161239) (lf 12819161239)) (node (lf 16711885001) (lf 1144031961552830550) (lf 16711885001) (lf 16711885001)) (node (lf 17249050873) (lf 8191020978444014092300) (lf 17249050873) (lf 17249050873))) (node (node (lf 999903581619536014) (lf 113258758094926) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 175926021652512) (lf 918829987535618094) (lf 175926021652512) (lf 175926021652512)) (node (lf 1153043564894748832) (lf 1022405085873045518) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3260711) (lf 7305658328797149446158) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 90119) (lf 3277113) (lf 8191237152325639897102) (lf 90119)) (node (lf 88255274414891845003001860) (lf 117656670568534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 95665028546606) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584129097) (lf 1022408384810631188) (lf 7584129097) (lf 7584129097))) (node (node (lf 1646725) (lf 3424613) (lf 1153042460952985622) (lf 1646725)) (node (lf 103915460059277) (lf 139646433361927) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 1022425978070679588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 6040027141) (lf 8191291208715307974694) (lf 14027071633)) (node (lf 3959857203) (lf 113256543404060) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 9372062994310682837068) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1024123) (lf 1022439173955239998) (lf 1024123) (lf 1024123))) (node (node (lf 10404368996933625331722) (lf 98962757812231) (lf 1153043563148984382) (lf 10404368996933625331722)) (node (lf 136901614280873) (lf 927836088755142700) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980353229) (lf 1144050653250650202) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8191048004439824875540) (lf 1597575)) (node (lf 11745419427) (lf 6845841413) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 9298276001523035996206) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1022407285433204758) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3408241) (lf 8117306070738196004896) (lf 10403045515)) (node (lf 26941189349415) (lf 94564040146972) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1144016568389943354) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 1022438072832983078) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 136348502523932) (lf 1153025970023153712) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 139646433181724) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 113257214672974) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664395965) (lf 1022439175163199568) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 1144016568860000314) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 1144008871808548908) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 1144052852273938534) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 140750105968652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3539277) (lf 7010555462912068419604) (lf 1613957)) (node (lf 11879653541) (lf 8926314596) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 9150512901047276126260) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 1022413882771505178) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 3391869) (lf 8117396142730743578656) (lf 918828891447050372)) (node (lf 97318524477583) (lf 1144009971319816220) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226405969936) (lf 7896134317226884448332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566565) (lf 140752723509296) (lf 8389566565) (lf 8389566565))) (node (node (lf 1252047976952643590) (lf 94564845453317) (lf 7674701319752812838968) (lf 1252047976952643590)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 117655261102166) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358953199) (lf 8117206980551277395980) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966546583) (lf 1117004866834595916) (lf 14966546583) (lf 14966546583)) (node (lf 12819325103) (lf 7600869301964008489006) (lf 12819325103) (lf 12819325103)) (node (lf 14832836769) (lf 124807187365900) (lf 14832836769) (lf 14832836769)) (node (lf 3244321) (lf 1153002877996924942) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335877) (lf 3359067) (lf 8191210134026410508308) (lf 335877)) (node (lf 12550791339) (lf 9060614246) (lf 12550791339) (lf 12550791339)) (node (lf 59929625468941) (lf 98963563511860) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371571884) (lf 103364831240224) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3288473615) (lf 9060614149) (lf 7674593222366639472676) (lf 3288473615)) (node (lf 7583703087) (lf 102262098051100) (lf 7583703087) (lf 7583703087)) (node (lf 14832836819) (lf 112157702963276) (lf 14832836819) (lf 14832836819)) (node (lf 16712130775) (lf 124807858847814) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 95666437914670) (lf 972886383780364358) (lf 10268893333)) (node (lf 1107989974287270054) (lf 837764094731173932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51133398212635) (lf 9298276023513268551766) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 6493947545257412608012) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 113258624057422) (lf 2214830097) (lf 2214830097)) (node (lf 4765294659) (lf 9371864819434403758126) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1022418280012775438) (lf 811075) (lf 811075)) (node (lf 3391789) (lf 846773496498749454) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 1153030365788028942) (lf 286731)) (node (lf 6641602578041397330052) (lf 1117010364258517078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 95664357539886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098313) (lf 124807187431444) (lf 8121098313) (lf 8121098313))) (node (node (lf 1384601) (lf 3424615) (lf 8117288053041151606810) (lf 1384601)) (node (lf 130304812916909) (lf 1144050653720461432) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 927843785336537146) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 1022435873675477028) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 6711115781) (lf 8117396151526836600880) (lf 1543675923)) (node (lf 11289668610479358230546) (lf 1144027563506122780) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1098999269854576788) (lf 963883576800755790) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072827) (lf 1022435875822960708) (lf 2072827) (lf 2072827))) (node (node (lf 12550627475) (lf 1116991672560844852) (lf 8191345268403510935620) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 963864884297777196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 139646433280100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7231916387398939181068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3260741) (lf 7010483405318030360596) (lf 1335443)) (node (lf 3288670247) (lf 8926396506) (lf 3288670247) (lf 3288670247)) (node (lf 598085) (lf 837768492777685044) (lf 598085) (lf 598085)) (node (lf 109412288176133264657432618) (lf 103364160151574) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 3506545) (lf 7010555469509138186272) (lf 1155085)) (node (lf 26941189316623) (lf 1116987273641295900) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1135009369001066554) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023651) (lf 103365904982064) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 138547525812252) (lf 1153029268558086192) (lf 83417800140907063963435012)) (node (lf 11363716797751741415444) (lf 138546787418140) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441649815) (lf 113257214689358) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 1022439175700070488) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805797015) (lf 112156226453511) (lf 10805797015) (lf 10805797015)) (node (lf 138551150198964) (lf 1135001672419672108) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967087321) (lf 9372081032898448162936) (lf 14967087321) (lf 14967087321)) (node (lf 3293463) (lf 1153025967607234572) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3211601) (lf 8191147083631627206676) (lf 319495)) (node (lf 3154485291) (lf 9060614244) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 963869283149594676) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 1022421579353014298) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 999902482107449376) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 98962086723612) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 927853680941187148) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 1022424879901212728) (lf 2040053) (lf 2040053))) (node (node (lf 1761431) (lf 1116987273641295877) (lf 1153025970560024632) (lf 1761431)) (node (lf 12819308711) (lf 783720899873718316) (lf 12819308711) (lf 12819308711)) (node (lf 12691900403601495359512) (lf 117654590095446) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445881521099734106334) (lf 5903624713299868942348) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819030159) (lf 1144026463994478599) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 7527109347266800336942) (lf 17114325167) (lf 17114325167)) (node (lf 17248755921) (lf 1022431474018287628) (lf 17248755921) (lf 17248755921)) (node (lf 3195173) (lf 6493974567954688507918) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3490139) (lf 1153043560330412052) (lf 598033)) (node (lf 1417261) (lf 138546787434501) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1116991671688282164) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1022425977802244128) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 95666571690012) (lf 140750106165284) (lf 5435957261)) (node (lf 7583703081) (lf 927853678659469340) (lf 7583703081) (lf 7583703081)) (node (lf 14832787605) (lf 112157031956556) (lf 14832787605) (lf 14832787605)) (node (lf 2023639) (lf 124809066807384) (lf 2023639) (lf 2023639))) (node (node (lf 10805780629) (lf 95666438012974) (lf 999917877149286488) (lf 10805780629)) (node (lf 1107989973884518550) (lf 9371783753541599313964) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 104576584825608357357895706) (lf 7517012058) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 6051252709085342334988) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 1144027563976278094) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 927837188266770478) (lf 13624729795) (lf 13624729795)) (node (lf 6778560549) (lf 1022425976594284558) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 7674674275065304383502) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8191345238716696985614) (lf 77978150488493595035746308)) (node (lf 810742502202318980) (lf 1135024762902249558) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7896134315035445444742) (lf 1144009971320258606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605524254760) (lf 936830092997951508) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1138699) (lf 3342697) (lf 1153018271965249562) (lf 1138699)) (node (lf 130304812884109) (lf 1144052852743716988) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 963872581684478010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 1022413883576811558) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 9060532252) (lf 891816092124102704) (lf 10134659219)) (node (lf 12148170899) (lf 117655261069340) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 9371909873022863589454) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347548) (lf 1022431477910601798) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143888236557) (lf 918836583665713157) (lf 8191345269503022563398) (lf 18143888236557)) (node (lf 103916399648923) (lf 9150548925446248644652) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576329145188302926) (lf 1135043453861691492) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3293455) (lf 8117360102938608271372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8117288049742616723476) (lf 1089541)) (node (lf 3825541157) (lf 136347495645191) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 918833286741590068) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 3539315) (lf 8117360113933724549152) (lf 81000833945388945089052676)) (node (lf 91276186993368266130636814) (lf 918829986595848220) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092016033906830) (lf 1135009369001082938) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 1022425978875985968) (lf 1859795) (lf 1859795))) (node (node (lf 10268876947) (lf 139647037456412) (lf 1153035865627951152) (lf 10268876947)) (node (lf 103915996995733) (lf 138546787434524) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1117005965339525198) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975227999) (lf 140752723869788) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10805764239) (lf 112159246549068) (lf 10805764239) (lf 10805764239)) (node (lf 4228341807) (lf 1135001672419688492) (lf 4228341807) (lf 4228341807)) (node (lf 14967054545) (lf 1022399588180606988) (lf 14967054545) (lf 14967054545)) (node (lf 3244315) (lf 1153035863212032012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3424599) (lf 8117396136133673811988) (lf 1368199)) (node (lf 3959808043) (lf 138546787418117) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 9371909858729212428340) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1022435873004388378) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 8117423164328507850784) (lf 9961593105863866925062)) (node (lf 8781442908838841073806) (lf 1116991671687872540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 963882476483821644) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1022435875017654328) (lf 2007221) (lf 2007221))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 8191246182614638837816) (lf 3825410071)) (node (lf 16577405095) (lf 9371729710346070769708) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 1144031961552814166) (lf 16711885015) (lf 16711885015)) (node (lf 9408965512754617893054) (lf 846758103201513484) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771900466610318) (lf 963883579015348302) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228325409) (lf 837765195719196718) (lf 4228325409) (lf 4228325409)) (node (lf 1153043565163249872) (lf 140752723214348) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 3326245) (lf 1153009475066789902) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3342685) (lf 1153018271696814102) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 139647037456486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 9372062981116543303732) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 1022439171941974048) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 112159112134684) (lf 1153043561404153892) (lf 9731956877)) (node (lf 97318524526737) (lf 112157031759900) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443449541) (lf 1144026463994675276) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466033208) (lf 124809469460574) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 140752388063326) (lf 14563942553)) (node (lf 8120639541) (lf 918828888695078956) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605901) (lf 7517028442) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 7010483400919983849484) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 117656804606038) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 963865983809404974) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584145509) (lf 1022438071222370318) (lf 7584145509) (lf 7584145509)) (node (lf 3227955) (lf 140750105985038) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 1153025967741452302) (lf 155653)) (node (lf 55528894341157) (lf 117656670486614) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758963909) (lf 9371909855430677545006) (lf 13758963909) (lf 13758963909)) (node (lf 7584145449) (lf 1022401787740766228) (lf 7584145449) (lf 7584145449))) (node (node (lf 1187973) (lf 3342687) (lf 972880883672088598) (lf 1187973)) (node (lf 11068532859376786243596) (lf 138547525812336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 918836585410691130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 103365099675684) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 113258757996572) (lf 1153025969352065062) (lf 11879456909)) (node (lf 97318457376912) (lf 963883575726948380) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443482261) (lf 1135019264605814860) (lf 16443482261) (lf 16443482261)) (node (lf 1121531563521802424) (lf 1022424880303865918) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 32437539397643) (lf 927840488210939956) (lf 1153035866567475262) (lf 32437539397643)) (node (lf 16711622837) (lf 7896134299634698403884) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846287601692) (lf 138546787516506) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3408193) (lf 6789095454835348815892) (lf 1138823)) (node (lf 10847144907794660253702) (lf 6711623685) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 1116988373153480750) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 140752723279892) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3539307) (lf 6493992592248802672672) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 102261427224634) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 936839988602601510) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 136347495137285) (lf 7969849220534656024624) (lf 14161207443)) (node (lf 12550824083) (lf 7516930076) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1135020364117262414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 1022435876628267088) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888187405) (lf 102263507681338) (lf 1153042465382170712) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 94565516918828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587343) (lf 139646433362022) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 855787292689154060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3375437) (lf 7231862348601457147924) (lf 1155205)) (node (lf 11342766245) (lf 139646903238746) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 927840485996347444) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1022405086678351898) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 3187075) (lf 7305739403486046912544) (lf 112711552868493)) (node (lf 97318524510375) (lf 95665028186140) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396576851988690042896) (lf 9298276008120105762874) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389599349) (lf 1022438073504071728) (lf 8389599349) (lf 8389599349))) (node (node (lf 1252013892092182534) (lf 94564711235589) (lf 1153043562209460272) (lf 1252013892092182534)) (node (lf 103915996881045) (lf 1135043453861691420) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 9372081009808703979598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902398014) (lf 7010402336126691033100) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841505) (lf 112159112429644) (lf 14966841505) (lf 14966841505)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 17248805025) (lf 1022413881831981068) (lf 17248805025) (lf 17248805025)) (node (lf 3522845) (lf 6493920524759159963662) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598023) (lf 3277145) (lf 7231979442191768993812) (lf 598023)) (node (lf 12550774955) (lf 139647037456484) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1135006070466101300) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1022408385615937568) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 113258757996549) (lf 8191291205416773091360) (lf 1187857)) (node (lf 26941189365801) (lf 102260621656092) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 9298122895628379537484) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 107764756799556) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 963865986695086126) (lf 990896384243367998) (lf 3825475609)) (node (lf 16577454231) (lf 9371756731943835041836) (lf 16577454231) (lf 16577454231)) (node (lf 16711885001) (lf 1117010363386036310) (lf 16711885001) (lf 16711885001)) (node (lf 141304291885304) (lf 1153002877862707212) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 999903581216882830) (lf 113256409186309) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 175926021586976) (lf 918829988206706734) (lf 175926021586976) (lf 175926021586976)) (node (lf 1153042465383121056) (lf 1022407284896333838) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3309863) (lf 7674593210272011567118) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3309881) (lf 1153029266276384782) (lf 155655)) (node (lf 88255274414894044227608580) (lf 117655261069319) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687948871) (lf 1116988373153300526) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584129065) (lf 1022413882368851988) (lf 7584129065) (lf 7584129065))) (node (node (lf 1253521) (lf 3457381) (lf 6493974574551758274586) (lf 1253521)) (node (lf 103915728511141) (lf 139647037456496) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7896134307331279798330) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194641) (lf 936838889090973732) (lf 7584194641) (lf 7584194641))) (node (node (lf 14027202705) (lf 8926216220) (lf 7305739412282139934768) (lf 14027202705)) (node (lf 3557187619) (lf 113257214492700) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269854691476) (lf 9372081008709192351820) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1040507) (lf 1130525565012131902) (lf 1040507) (lf 1040507))) (node (node (lf 10404369013426366930962) (lf 98962892029957) (lf 7674737355146901635140) (lf 10404369013426366930962)) (node (lf 1116994424494424216) (lf 9150512896649229615148) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353229) (lf 1144052852273938522) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 6789194529629104635916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3178821) (lf 6493974571253223391252) (lf 1204363)) (node (lf 783718705347707014) (lf 8926314586) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 598087) (lf 9372062977818008420398) (lf 598087) (lf 598087)) (node (lf 811083) (lf 1022408384944848918) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 3441009) (lf 6494001599448057430048) (lf 11476885643)) (node (lf 34637904994347) (lf 94564711235612) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439662223) (lf 102261427306554) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 1022439172344627238) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 138546786828293) (lf 7305793455477668479024) (lf 1220629)) (node (lf 11363716797751741530148) (lf 6845923356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610110881991) (lf 1117005965339426894) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104127525053) (lf 140751447810128) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164982626875818004) (lf 963882479369502796) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100906021037) (lf 94564845912108) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967038159) (lf 1135043453861691504) (lf 14967038159) (lf 14967038159)) (node (lf 3211543) (lf 7674701295563557027852) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3457359) (lf 7231916391796985692180) (lf 1105927)) (node (lf 12416524453) (lf 9060532324) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 9298086853637220974644) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 1022418280818081818) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918828891648401540) (lf 3416479) (lf 8191183119025716002848) (lf 918828891648401540)) (node (lf 131403519221927) (lf 918833285130780700) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 927853679464792140) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 140754334122032) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253527) (lf 94565516541957) (lf 7969849224932702535736) (lf 1253527)) (node (lf 9002857884217955877012) (lf 7600842279266732589100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248486510664) (lf 1117010363385856086) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141304358953183) (lf 8190993956846249820172) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819062927) (lf 1135019265209892940) (lf 12819062927) (lf 12819062927)) (node (lf 140200551866543) (lf 7896017207143898185774) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248788689) (lf 1022421578413490188) (lf 17248788689) (lf 17248788689)) (node (lf 3277089) (lf 7305586271203111387150) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598021) (lf 3391835) (lf 1153025968144105492) (lf 598021)) (node (lf 11745452171) (lf 136347495743493) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1116991671688265780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 124807187529760) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 94566925828124) (lf 6789194542823244169252) (lf 5435957263)) (node (lf 62125695672361) (lf 1116994970222805020) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564352197) (lf 1117004865827717196) (lf 14564352197) (lf 14564352197)) (node (lf 2040055) (lf 114361826566224) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 95664357097477) (lf 999907981544636486) (lf 10805780631)) (node (lf 1107989974287270038) (lf 837764095402262572) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909840411) (lf 9372062999808240975958) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 846761401736445964) (lf 3227907) (lf 3227907))) (node (node (lf 1297054836503805968) (lf 1117005966212005966) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13356277955) (lf 7896134300734210031662) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 103363623280654) (lf 811043) (lf 811043)) (node (lf 3457325) (lf 7674638246268285353998) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 8117504219226196017166) (lf 548875)) (node (lf 774711505958748292) (lf 1117010363385823239) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 95665028628526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098281) (lf 1022421578950361108) (lf 8121098281) (lf 8121098281))) (node (node (lf 1646745) (lf 3457383) (lf 7010555466210603302938) (lf 1646745)) (node (lf 130304007577741) (lf 1144050653250650119) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 9150512904345811009594) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 1022438072698765348) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 8926298140) (lf 8191183127821809025072) (lf 1812111379)) (node (lf 1482931) (lf 117653784674332) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 963883577471844430) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 1022438074846249028) (lf 2089211) (lf 2089211))) (node (node (lf 12550627467) (lf 1116991671687872519) (lf 1153043563551637572) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 963864884968865836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 136347495825508) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 7305703363693911605260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7231844334202947633172) (lf 1597587)) (node (lf 3825541159) (lf 9060614234) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 837768494254080052) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 124807187447830) (lf 1958125) (lf 1958125))) (node (node (lf 24740957921293) (lf 3539313) (lf 7305703374689027883040) (lf 24740957921293)) (node (lf 34637904994319) (lf 1135001672419213340) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1144016568390025274) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 124807187660848) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 139646432673797) (lf 8117459201921619902512) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 139646433263644) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 1117005965339443278) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513899808129212) (lf 140752723837016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805797007) (lf 112156897542149) (lf 10805797007) (lf 10805797007)) (node (lf 138551150198956) (lf 1144008871808630828) (lf 138551150198956) (lf 138551150198956)) (node (lf 14967087313) (lf 16845865059) (lf 14967087313) (lf 14967087313)) (node (lf 3326231) (lf 8191237151226128269324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3244369) (lf 1153018271562596372) (lf 581639)) (node (lf 3020251171) (lf 136347495727109) (lf 3020251171) (lf 3020251171)) (node (lf 13758980291) (lf 963869283820683316) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1022424877887946778) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593089371192508422) (lf 3539325) (lf 140750106132512) (lf 9961593089371192508422)) (node (lf 131404458745999) (lf 98962757812252) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 9150512914241415659596) (lf 14027432081) (lf 14027432081)) (node (lf 16712114357) (lf 1022425979412856888) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1116987274514333740) (lf 7674737348549831868472) (lf 1253401)) (node (lf 12819308695) (lf 783720900679024684) (lf 12819308695) (lf 12819308695)) (node (lf 1549304248486395928) (lf 117655261184086) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445881521099734106302) (lf 6051198665889813790732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966513807) (lf 963883575726948357) (lf 14966513807) (lf 14966513807)) (node (lf 2089151) (lf 7896044228741662457902) (lf 2089151) (lf 2089151)) (node (lf 14564335777) (lf 1022435872064864268) (lf 14564335777) (lf 14564335777)) (node (lf 3227941) (lf 6789122473134578204686) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3539291) (lf 6493974572352735019030) (lf 335897)) (node (lf 26941055131661) (lf 138547391594598) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1144013269855158324) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1022431475360464928) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 98965106622492) (lf 7674701308757696561188) (lf 3288604689)) (node (lf 7583703057) (lf 963882476215304220) (lf 7583703057) (lf 7583703057)) (node (lf 14161584277) (lf 112157703045196) (lf 14161584277) (lf 14161584277)) (node (lf 2039929) (lf 120958896332892) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 140751985410136) (lf 12416393365)) (node (lf 1515577) (lf 7600977387255553949740) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 136347495727194) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 6493974566855176880140) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1144027563506122759) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 9150512897748741242926) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 936826794463068174) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 8117396132835138928654) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 1153042460416114702) (lf 1138821)) (node (lf 1368103) (lf 1144031961552699397) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 95665028644910) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909421) (lf 1022431474555158548) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3359083) (lf 8117396139432208695322) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1144052852877934716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 963872582355566650) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 103365233893414) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 7516422149) (lf 936852088397889584) (lf 10403094675)) (node (lf 1532083) (lf 1117010363385823260) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 113256409284686) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 1022435875957178438) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129505521691) (lf 918836583665713159) (lf 1153042464174211142) (lf 51129505521691)) (node (lf 103916399583387) (lf 9298122878036193493036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576329145188270158) (lf 1144050653250650212) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326223) (lf 8191147079233580695564) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3227975) (lf 8191075026037589147668) (lf 106501)) (node (lf 335909) (lf 136348502523994) (lf 335909) (lf 335909)) (node (lf 14027399367) (lf 918833286875807796) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 1022435872735952918) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 8191147090228696973344) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 963865983540641820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1144016568390041658) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 936845486160740400) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 783720902088310828) (lf 8117540266714912718896) (lf 12147925139)) (node (lf 99517816152213) (lf 139646433280028) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1135020364117442638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975096895) (lf 140752723886174) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12819112087) (lf 112157031759877) (lf 12819112087) (lf 12819112087)) (node (lf 8523341883) (lf 1144008871808647212) (lf 8523341883) (lf 8523341883)) (node (lf 17248805081) (lf 1022401787203895308) (lf 17248805081) (lf 17248805081)) (node (lf 3277083) (lf 8191345237617185357836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3473751) (lf 855787293226024980) (lf 1630343)) (node (lf 3959775267) (lf 138547391594596) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 98962758123572) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1022438072027676698) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 3441023) (lf 8191210140623480274976) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 1144013269854748700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 963882477154910284) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 1022438074040942648) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 810743599364210734) (lf 8191291218610912624696) (lf 5972893719)) (node (lf 16577405079) (lf 7600869300864496861228) (lf 16577405079) (lf 16577405079)) (node (lf 1777865) (lf 117655261200470) (lf 1777865) (lf 1777865)) (node (lf 141304359002361) (lf 7010429357724455305228) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999887088542466190) (lf 113255738097669) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4228259873) (lf 9150422825756193669166) (lf 4228259873) (lf 4228259873)) (node (lf 999920078052524192) (lf 1022398488803180558) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3162407) (lf 7305649321597894688782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3162463) (lf 7305739397988488773654) (lf 1187975)) (node (lf 11068532859376786292772) (lf 136348368306288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 9372080995515052818484) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 140752723378208) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 112155286536199) (lf 6789194543922755797030) (lf 10805715087)) (node (lf 797232803100295312) (lf 112157702848540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564237461) (lf 112157703061580) (lf 14564237461) (lf 14564237461)) (node (lf 141303956054201) (lf 17181409379) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139161) (lf 1144009971319816197) (lf 8191237178713918963774) (lf 14564139161)) (node (lf 8120639529) (lf 918828889500385324) (lf 8120639529) (lf 8120639529)) (node (lf 51133398229021) (lf 136347495743578) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 7674566187574735667212) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 117654455762949) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 963865984614711342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121016421) (lf 1022439170734014478) (lf 8121016421) (lf 8121016421)) (node (lf 3375413) (lf 7231979438893234110478) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 7305793436785970806798) (lf 286725)) (node (lf 88253503491431971867082756) (lf 117656804704342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 95664223240238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121016361) (lf 1022405086275698708) (lf 8121016361) (lf 8121016361))) (node (node (lf 1253509) (lf 3514795) (lf 999902481436360726) (lf 1253509)) (node (lf 103915728511147) (lf 139646433361925) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 918836586081779770) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 124807187562532) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940557) (lf 117656670355484) (lf 7674728331454972461094) (lf 14026940557)) (node (lf 97318323159184) (lf 113255738097692) (lf 97318323159184) (lf 97318323159184)) (node (lf 16443285653) (lf 1144026463994773580) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315055288) (lf 936853182742134846) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738724379) (lf 98965106933812) (lf 8191345265104976052286) (lf 50031738724379)) (node (lf 16711622825) (lf 927836087278747692) (lf 16711622825) (lf 16711622825)) (node (lf 1810637) (lf 139646433362010) (lf 1810637) (lf 1810637)) (node (lf 3178765) (lf 7231862344203410636812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3473729) (lf 846761402273316884) (lf 1204359)) (node (lf 11342766243) (lf 8926298202) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 1135002771931398190) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022401787874983958) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3285391) (lf 6789140497428692369440) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 927836086473162780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 102262098313274) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 1022431475763118118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 136348368306204) (lf 8117423173124600873008) (lf 12013756563)) (node (lf 1482805) (lf 136347495645212) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1144027563506221134) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224653501) (lf 990906273875329104) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521685) (lf 102263507779642) (lf 1153043564893814872) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 1116987273641672748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1135043453861691494) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 990895281510514700) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3457357) (lf 6494001592850987663380) (lf 1220741)) (node (lf 11879653543) (lf 139647037456474) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 927840486130565172) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1022407285701640218) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3219847) (lf 7674674284960909033504) (lf 774698310208405636)) (node (lf 97318524510351) (lf 1116988373152940060) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 9372062984415078187066) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131109) (lf 1022439173015715888) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777027746147745798) (lf 94566926286892) (lf 855787295641944120) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 1144050653250650140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 117654455795798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544365527102) (lf 7305550241306580729868) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403111055) (lf 1117004866700378188) (lf 10403111055) (lf 10403111055)) (node (lf 1564859) (lf 9372062976718496792620) (lf 1564859) (lf 1564859)) (node (lf 14832836817) (lf 1022418279878557708) (lf 14832836817) (lf 14832836817)) (node (lf 3178785) (lf 7231790287708884205582) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139269) (lf 3293529) (lf 7674701299961603538964) (lf 139269)) (node (lf 11611234443) (lf 7517028357) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1144013269855060020) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 1022413883174158368) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 9060515845) (lf 8191345248612301635616) (lf 1140973581)) (node (lf 3288719405) (lf 102261292744732) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 9371909871923351961676) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 124807724630084) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 963865986829303854) (lf 140750240579646) (lf 5972959257)) (node (lf 16577257623) (lf 7527109346167288709164) (lf 16577257623) (lf 16577257623)) (node (lf 16711884953) (lf 1135024762163953750) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 6051207673089068548108) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 113258623959118) (lf 1318945) (lf 1318945)) (node (lf 175925618933792) (lf 918829989012013102) (lf 175925618933792) (lf 175925618933792)) (node (lf 827491) (lf 1022408384407977998) (lf 827491) (lf 827491)) (node (lf 3326247) (lf 1153012773601722382) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3326265) (lf 7969885230639977381902) (lf 548871)) (node (lf 99517413499043) (lf 117656804786262) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1135002771931217966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121000009) (lf 1022418280415428628) (lf 8121000009) (lf 8121000009))) (node (node (lf 1384593) (lf 3506533) (lf 6789122479731647971354) (lf 1384593)) (node (lf 97318390243469) (lf 1135043454465704056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 927843783860142138) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 1022431475628900388) (lf 7583965233) (lf 7583965233))) (node (node (lf 7674638256168252850316) (lf 6040027143) (lf 7674674293757002055728) (lf 7674638256168252850316)) (node (lf 3557187603) (lf 1117005965339246620) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070428668052) (lf 963883575995449422) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1007707) (lf 1022425980218163268) (lf 1007707) (lf 1007707))) (node (node (lf 10404369013426366930954) (lf 98963563118597) (lf 8191246189211708604484) (lf 10404369013426366930954)) (node (lf 1531963) (lf 9298086849239174463532) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 136347495743588) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 846773496364531724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6789122476433113088020) (lf 1335435)) (node (lf 1384489) (lf 6845841415) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9372080992216517935150) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1022413882503069718) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 3457393) (lf 6789194540624220913696) (lf 13624369291)) (node (lf 26941189349391) (lf 94564845453340) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 102262098395194) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 140752723427366) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465171) (lf 138547391594524) (lf 7674728336952530599984) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 7517011996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110881943) (lf 1135020364117344334) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345131228) (lf 140752723771472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164982626875817996) (lf 112156226453509) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139100905971885) (lf 94565517000748) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587351) (lf 1144050653250650224) (lf 17114587351) (lf 17114587351)) (node (lf 3227927) (lf 8117423153333391573004) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3490127) (lf 7674638249566820237332) (lf 122887)) (node (lf 12416589993) (lf 7517011973) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 9371873829932193398836) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 103364428587034) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3441021) (lf 1153022670414479392) (lf 1171471)) (node (lf 105015240155279) (lf 927840484519739420) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 927853680135880780) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 103366441852984) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237139) (lf 94566926385196) (lf 8117423177522647384120) (lf 1237139)) (node (lf 12819308723) (lf 7895990184446622285868) (lf 12819308723) (lf 12819308723)) (node (lf 1549287205854838808) (lf 1135024762163773526) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304358953151) (lf 1152999579327774732) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14966546575) (lf 1144026463994478597) (lf 14966546575) (lf 14966546575)) (node (lf 17114325179) (lf 810743596478529582) (lf 17114325179) (lf 17114325179)) (node (lf 14832771233) (lf 1022424876948422668) (lf 14832771233) (lf 14832771233)) (node (lf 3326241) (lf 1153003977508569102) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3440987) (lf 8117504222524730900500) (lf 204817)) (node (lf 12550758563) (lf 136348368306278) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1144013269855141940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 1022421579755667488) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 94567060045852) (lf 846773497975144484) (lf 2214731789)) (node (lf 7583703085) (lf 1135009369000722460) (lf 7583703085) (lf 7583703085)) (node (lf 14564352149) (lf 1135019264605634636) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 124808529936464) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 95666437931054) (lf 140750777450566) (lf 12416393367)) (node (lf 1107986675349635222) (lf 837764096207568940) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608357357961290) (lf 9372081014206750490710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 8117261023746805940236) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 1135020364855738446) (lf 1319065) (lf 1319065)) (node (lf 13624713411) (lf 927837186790375470) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 124807187382286) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 1153018271159943182) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 1153035863346249742) (lf 286739)) (node (lf 810740302977712260) (lf 1117010364392734806) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393167559) (lf 1116988373153382446) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160192310947151912) (lf 1022424877485293588) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1646761) (lf 3211625) (lf 8117360110635189665818) (lf 1646761)) (node (lf 103915460010125) (lf 1144050653854679160) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 963872580879171642) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 1022439172210409508) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 6845333509) (lf 1153022671488221232) (lf 1812127763)) (node (lf 12550840499) (lf 117654455762972) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721043) (lf 9150548944137946316878) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056379) (lf 1022439174357893188) (lf 2056379) (lf 2056379))) (node (node (lf 102264984453258) (lf 1135006071070359604) (lf 8117504250012521594950) (lf 102264984453258)) (node (lf 11585104749883086422042) (lf 963864885103083564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364418639) (lf 138546787516516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3342661) (lf 7305631310497920057364) (lf 1597603)) (node (lf 335911) (lf 136347495645189) (lf 335911) (lf 335911)) (node (lf 663625) (lf 9150422829054728552500) (lf 663625) (lf 663625)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731))) (node (node (lf 42334217805837) (lf 3359091) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 34637770743823) (lf 1144008871808172060) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 102262098411578) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023603) (lf 855780692867924016) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 139646903238684) (lf 1153030368069730352) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 7517028380) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1135020364117360718) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 999920070199853148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819112091) (lf 112159112331340) (lf 12819112091) (lf 12819112091)) (node (lf 138551150149804) (lf 94565517017132) (lf 138551150149804) (lf 138551150149804)) (node (lf 17248805085) (lf 1022395190134030348) (lf 17248805085) (lf 17248805085)) (node (lf 3162395) (lf 8117504218126684389388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171591) (lf 3260753) (lf 7010591491709087449108) (lf 1171591)) (node (lf 3959791659) (lf 136348368306276) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 9150548929844295155764) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1022425977399590938) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 7674701306558673305632) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 98962892029980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 9298086866831360507980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072821) (lf 936849884207251512) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 1116987273641295879) (lf 7969885253729721565240) (lf 1677910037)) (node (lf 16577454265) (lf 9150368781461153497132) (lf 16577454265) (lf 16577454265)) (node (lf 1777879) (lf 1117010363385938006) (lf 1777879) (lf 1777879)) (node (lf 9445881521099733975230) (lf 6493920523659648335884) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966841495) (lf 963883578881130574) (lf 14966841495) (lf 14966841495)) (node (lf 17114325167) (lf 837765194242801710) (lf 17114325167) (lf 17114325167)) (node (lf 17248755873) (lf 1022438071088152588) (lf 17248755873) (lf 17248755873)) (node (lf 3260709) (lf 7305631307199385174030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3178845) (lf 6789122477532624715798) (lf 598041)) (node (lf 24741897609229) (lf 139646433280005) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1116991671688364084) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1022435873407041568) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 102263641554972) (lf 7674737337554715590692) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 112156226453532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836805) (lf 1117004865827799116) (lf 14832836805) (lf 14832836805)) (node (lf 8121131097) (lf 124809335242844) (lf 8121131097) (lf 8121131097))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 999920076172542044) (lf 14563877013)) (node (lf 3825639465) (lf 7896125292435443646508) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825607806998102042) (lf 138546787418202) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 6789122472035066576908) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 1144027564110495822) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 9298086850338686091310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6912794663) (lf 1022431474152505358) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 8191183109130111352846) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1153043559927758862) (lf 1204357)) (node (lf 10846892702916925472774) (lf 1144031962022789206) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963880284776317062) (lf 1116988373153398830) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893027) (lf 1022435872601735188) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3391851) (lf 140750106083354) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 783720896249823260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 9150548933142830039098) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 124807187578918) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 8926396444) (lf 990895283926433840) (lf 12013707411)) (node (lf 1466531) (lf 1135024762163740700) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 113256543502414) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756252) (lf 1022438074980466758) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 15944730714125) (lf 963872583764852794) (lf 1153043563685855302) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 9371909854331165917228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967038159) (lf 1144052852273938532) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 1153018271025725452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3260743) (lf 1153009475469443092) (lf 172037)) (node (lf 3825606697) (lf 138547391594586) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9150503893848021368884) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1022438071759241238) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 1153018272367902752) (lf 81000834017453136196747268)) (node (lf 91277957880799342247591950) (lf 95663551791132) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434573) (lf 1116994970223247418) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 1022431476434206768) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 783720902222528556) (lf 1153040263674527792) (lf 12147957909)) (node (lf 103916265447589) (lf 136347495825436) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1144027563506401358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 5460875833932270125068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966595735) (lf 112159112347724) (lf 14966595735) (lf 14966595735)) (node (lf 8523341871) (lf 1116987273641852972) (lf 8523341871) (lf 8523341871)) (node (lf 14967054497) (lf 1022405085738827788) (lf 14967054497) (lf 14967054497)) (node (lf 3375389) (lf 1153042460281896972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 139271) (lf 3178841) (lf 990895282047385620) (lf 139271)) (node (lf 3959775243) (lf 139646433263621) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140427) (lf 98962892341300) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389501005) (lf 1022439171539320858) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892706443) (lf 3473791) (lf 1153025968949411872) (lf 13892706443)) (node (lf 8781505959783715618958) (lf 918836583665713180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 963882477289128012) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 1022439173552586808) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 8191327247407931654200) (lf 2214797333)) (node (lf 12819259543) (lf 810742496966901804) (lf 12819259543) (lf 12819259543)) (node (lf 2040025) (lf 1117010363385954390) (lf 2040025) (lf 2040025)) (node (lf 17249067261) (lf 7674512144379207122956) (lf 17249067261) (lf 17249067261))) (node (node (lf 999903581619568790) (lf 113258623877198) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 3825606689) (lf 9297996778346138517550) (lf 3825606689) (lf 3825606689)) (node (lf 1153043565163249824) (lf 1022399588314824718) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3211559) (lf 7674584203072756809742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253511) (lf 3244383) (lf 7969822184643240591382) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 136348502524016) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 7896125300132025040954) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1022408385884373028) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 113254932381701) (lf 1153018272770555942) (lf 11879456911)) (node (lf 97318457409704) (lf 1117004865827602460) (lf 97318457409704) (lf 97318457409704)) (node (lf 16443449493) (lf 1117004865827815500) (lf 16443449493) (lf 16443449493)) (node (lf 1153058410315284696) (lf 17181728956) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 8191246185913173721150) (lf 1269787)) (node (lf 8120639513) (lf 9150503889449974857772) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 138546787434586) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227913) (lf 8117288045344570212364) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 117656670470230) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 963865985285799982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040425) (lf 140752723230734) (lf 6913040425) (lf 6913040425)) (node (lf 3424565) (lf 7674701296663068655630) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3227961) (lf 7674728318260832927758) (lf 548869)) (node (lf 88255274378863047984037892) (lf 117655261069317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 95664357457966) (lf 1630279) (lf 1630279)) (node (lf 8121098341) (lf 1022407285298987028) (lf 8121098341) (lf 8121098341))) (node (node (lf 1384581) (lf 3375461) (lf 140750106050582) (lf 1384581)) (node (lf 97318390292621) (lf 139646903238768) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9150503897146556252218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017433774) (lf 1022424878559035428) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 11879587985) (lf 117656804573212) (lf 8191246172719034187814) (lf 11879587985)) (node (lf 1466419) (lf 113256409186332) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 9298276018015710412876) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1153058410180837560) (lf 1022438074443595838) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 50031738707979) (lf 98964972798004) (lf 1153042463637340222) (lf 50031738707979)) (node (lf 16711622809) (lf 927836088084054060) (lf 16711622809) (lf 16711622809)) (node (lf 2072797) (lf 1135043453861691482) (lf 2072797) (lf 2072797)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3522881) (lf 8117261028144852451348) (lf 1335431)) (node (lf 11745435815) (lf 9060515930) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 1144009971320356910) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1022405086409916438) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3375473) (lf 7231862355198526914592) (lf 13624254603)) (node (lf 1433647) (lf 963864884028997660) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1116994970223067194) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 136347495137287) (lf 8191210149419573297200) (lf 14161240211)) (node (lf 31339638579221) (lf 138546787336220) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 113256543584334) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224522429) (lf 1022438075651555408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129505521677) (lf 1116994971095728186) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 1135001672419590188) (lf 103916399665325) (lf 103916399665325)) (node (lf 2089183) (lf 1144050653250650214) (lf 2089183) (lf 2089183)) (node (lf 3326229) (lf 999902480765272076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3490125) (lf 6789194534027151147028) (lf 1351813)) (node (lf 12416524455) (lf 6845923333) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 927840486801653812) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1022408385213284378) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 3375485) (lf 7969822190140798730272) (lf 918813498284261508)) (node (lf 105015240155303) (lf 1135002771930857500) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540187664) (lf 9372080998813587701818) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121131061) (lf 140749300326448) (lf 8121131061) (lf 8121131061))) (node (node (lf 1252047977019793414) (lf 94567060504620) (lf 140750106329144) (lf 1252047977019793414)) (node (lf 9002857885867424759956) (lf 1144052852273938460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 117654590013526) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819062935) (lf 1117004865827602439) (lf 12819062935) (lf 12819062935)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 17248788697) (lf 103363489062924) (lf 17248788697) (lf 17248788697)) (node (lf 3211553) (lf 8117234003248553295886) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204805) (lf 3342681) (lf 8117423157731438084116) (lf 204805)) (node (lf 11745452195) (lf 8926396518) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 98962892423220) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1022418281220735008) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 9060532229) (lf 1153043561135718432) (lf 2214731791)) (node (lf 62125695688749) (lf 102261426962460) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 112157031874636) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 108864268427334) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 95666437832750) (lf 140750643232836) (lf 5973155865)) (node (lf 855785096216887446) (lf 7896044227642150830124) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52233044189211) (lf 1144031961552912470) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 5903651734897633214476) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 113256543404037) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 9298077843139431333934) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 6789194530728616263694) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8117459183229922230286) (lf 155659)) (node (lf 99517413531813) (lf 1117010363385823237) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1144009971320176686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120999977) (lf 103364025933844) (lf 8120999977) (lf 8120999977))) (node (node (lf 1646737) (lf 3539301) (lf 846764701210902554) (lf 1646737)) (node (lf 103915728511117) (lf 1144050653250650117) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139599) (lf 927843784665448506) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 936838890701586468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 9060433948) (lf 7969822198936891752496) (lf 1204243)) (node (lf 3959840803) (lf 1135020364117164060) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269451923604) (lf 963883576666538062) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1007675) (lf 1022431477776384068) (lf 1007675) (lf 1007675))) (node (node (lf 10404369013426299748362) (lf 98964972896308) (lf 8191291225207982391364) (lf 10404369013426299748362)) (node (lf 11585104751532957909034) (lf 9371873825534146887724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909938767) (lf 138546787434596) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 7010555458514021908492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3227973) (lf 846764700808249364) (lf 1597579)) (node (lf 2751782949) (lf 7516930053) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 7527109350565335220276) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022418280549646358) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 846773497706709024) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 94565516541980) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1116994970223149114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 1022418282294476848) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 138546786828295) (lf 8117450194722365145136) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 136347495727132) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804250415303) (lf 1144027563506303054) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 1022438076188426328) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478164980977407000588) (lf 112159112249420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916332548268) (lf 1116987273641754668) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114587343) (lf 1144052852273938544) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 8191210129628363997196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3178833) (lf 8117360107336654782484) (lf 188423)) (node (lf 1400875) (lf 8926396516) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 963869282344288308) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 124807187480602) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863553039) (lf 3473789) (lf 990895282852692000) (lf 43433863553039)) (node (lf 131403519221903) (lf 963869282075574300) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 927853680270098508) (lf 14027448465) (lf 14027448465)) (node (lf 16980582645) (lf 124807187726392) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 94565516541959) (lf 8191210153817619808312) (lf 14429642899)) (node (lf 12416606359) (lf 783720899202629676) (lf 12416606359) (lf 12416606359)) (node (lf 1549304248486510616) (lf 1144031961552732246) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304358887615) (lf 5682263784414951669772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966841499) (lf 1144026464464650316) (lf 14966841499) (lf 14966841499)) (node (lf 1564847) (lf 9371756733043346669614) (lf 1564847) (lf 1564847)) (node (lf 17248788641) (lf 1022425976460066828) (lf 17248788641) (lf 17248788641)) (node (lf 3178789) (lf 1153006176531857422) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3473755) (lf 8191345242015231868948) (lf 335889)) (node (lf 12550758539) (lf 136347495743495) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 98963563528244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 1022424878290599968) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 95666437472284) (lf 1153018272636338212) (lf 3288473613)) (node (lf 62125695672337) (lf 1144016568389681180) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832787653) (lf 1144026463994593356) (lf 14832787653) (lf 14832787653)) (node (lf 2089207) (lf 118759873077336) (lf 2089207) (lf 2089207))) (node (node (lf 14563877015) (lf 95666572148782) (lf 140751448539216) (lf 14563877015)) (node (lf 1107989974287171734) (lf 9150422824656682041388) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825608357357961242) (lf 6845923418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 8191048000041778364428) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 1144027563506122757) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 927837187595681838) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022424877082640398) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 7305739393590442262542) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 1153040261392826382) (lf 548883)) (node (lf 810742502000967812) (lf 1135024762768031830) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211393151171) (lf 1135002771931299886) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282196221107966115880) (lf 1022425976996937748) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7379454317793767374980) (lf 3309929) (lf 8191147086930162090010) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 1144052852273938437) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 963872581550260282) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 140752723410980) (lf 958515) (lf 958515))) (node (node (lf 3422773267) (lf 6845333511) (lf 855787295105073200) (lf 3422773267)) (node (lf 12148170915) (lf 117654589980700) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 9298122896727891165262) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 140752723673156) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236565) (lf 1144013270325116980) (lf 1153035867104346182) (lf 18143888236565)) (node (lf 105016045559963) (lf 963864885774172204) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576312102422495310) (lf 139646433362020) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260687) (lf 7969786150348663422988) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7674566191972782178324) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 136348368306266) (lf 3288670245) (lf 3288670245)) (node (lf 729161) (lf 7896125296833490157620) (lf 729161) (lf 729161)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 810743593928343580) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1116994970223165498) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056419) (lf 1022424879364341808) (lf 2056419) (lf 2056419))) (node (node (lf 10182836931263069331460) (lf 139646432673799) (lf 8117504237917893689392) (lf 10182836931263069331460)) (node (lf 103915996995749) (lf 136347495743516) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976533143) (lf 1144027563506319438) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 1022439175968505948) (lf 2089087) (lf 2089087))) (node (node (lf 14966595739) (lf 112156897542151) (lf 14966595739) (lf 14966595739)) (node (lf 1564735) (lf 1116987273641771052) (lf 1564735) (lf 1564735)) (node (lf 14967087265) (lf 1022398488668962828) (lf 14967087265) (lf 14967087265)) (node (lf 3195163) (lf 8191291194421656813580) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3342673) (lf 7231952420594004721684) (lf 1237127)) (node (lf 3020251147) (lf 136347495727111) (lf 3020251147) (lf 3020251147)) (node (lf 13893198019) (lf 9298122882434240004148) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1022431474957811738) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 7969849211738563002400) (lf 9961593105863934074886)) (node (lf 8781505959783715651750) (lf 98963563118620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9371873843126332932172) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1022431476971077688) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797335) (lf 1144008871808172037) (lf 8117459206319666413624) (lf 2214797335)) (node (lf 12416508055) (lf 9297942734051098345516) (lf 12416508055) (lf 12416508055)) (node (lf 16711885015) (lf 1135024762163855446) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 6789068428839538032652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966841487) (lf 963883575726948359) (lf 14966841487) (lf 14966841487)) (node (lf 4228325425) (lf 837765194913890350) (lf 4228325425) (lf 4228325425)) (node (lf 17248690337) (lf 1022439170599796748) (lf 17248690337) (lf 17248690337)) (node (lf 3309861) (lf 7674566188674247294990) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3244381) (lf 7010483406417541988374) (lf 598057)) (node (lf 26941055082509) (lf 139646903238758) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1144013269855240244) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1022438072430329888) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 112155286536197) (lf 1153042461892509732) (lf 5436219409)) (node (lf 97318524526761) (lf 112156897542172) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836757) (lf 1135019264605716556) (lf 14832836757) (lf 14832836757)) (node (lf 8120901689) (lf 122058407960670) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 140752253845596) (lf 12416458905)) (node (lf 3825639449) (lf 918828888023990316) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 139646433263706) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 846764700271378444) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 117656670388310) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022435872199081998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 1153022669206519822) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 5903651739295679725588) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1144031961552699399) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583378350214) (lf 1135002771931316270) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1007725) (lf 1022438071625023508) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 3457387) (lf 8191210137324945391642) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 810742494416699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 9371909862027747311674) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 1022424878693253158) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 7516422151) (lf 140750106263600) (lf 14161191059)) (node (lf 1466515) (lf 1144031961552699420) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 113257214591054) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065690716) (lf 1022439174492110918) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129237069845) (lf 963872583899070522) (lf 8191345275000580702288) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 94564711612460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 136347495825510) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 7010591487311040937996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3293511) (lf 6493992585651732906004) (lf 303109)) (node (lf 401449) (lf 138547525812314) (lf 401449) (lf 401449)) (node (lf 14027399365) (lf 7896134304032744914996) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 1022439171270885398) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 7010591498306157215776) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 95664222879772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 1135009369001164858) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056518695862450) (lf 1022435874480783408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 918828891043889196) (lf 8191345257408394657840) (lf 810731505810817156)) (node (lf 103916265447573) (lf 138546787516444) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 9298276019115222040654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529118) (lf 5903597691702104670220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819112079) (lf 112159246565452) (lf 12819112079) (lf 12819112079)) (node (lf 69823216705583) (lf 1135001672419770412) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248805073) (lf 1022407284762116108) (lf 17248805073) (lf 17248805073)) (node (lf 3473693) (lf 1153043559793541132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204807) (lf 3211609) (lf 999902481302142996) (lf 204807)) (node (lf 11745468587) (lf 139646903238756) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 98963563429940) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 140752723329050) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892968591) (lf 3506559) (lf 8117450185926272122912) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 927843783054671900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 963882477960216652) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 140752723574840) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 1153042463234687032) (lf 3825410069)) (node (lf 12013854871) (lf 810742497637990444) (lf 12013854871) (lf 12013854871)) (node (lf 1777817) (lf 1135024762163871830) (lf 1777817) (lf 1777817)) (node (lf 17249067257) (lf 8117234002149041668108) (lf 17249067257) (lf 17249067257))) (node (node (lf 999903581619568782) (lf 113255738097671) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 175926021652528) (lf 7896125293534955274286) (lf 175926021652528) (lf 175926021652528)) (node (lf 1153043565163184288) (lf 1022401787338113038) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3227943) (lf 1153011674090078222) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3277151) (lf 8191183113528157863958) (lf 1384583)) (node (lf 11068532859376786292748) (lf 138546787516421) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886822541) (lf 918836584605384762) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1022413883442593828) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 113258623778844) (lf 1153022670817132582) (lf 14026940559)) (node (lf 797232803100295312) (lf 1135019264605519900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482309) (lf 1135019264605732940) (lf 16443482309) (lf 16443482309)) (node (lf 1153058410315284664) (lf 17181409403) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 32437539397651) (lf 1144009971319816199) (lf 1153030369009254462) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 9298077842039919706156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 139646433280090) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260681) (lf 8191075021639542636556) (lf 3260681) (lf 3260681))) (node (node (lf 55528357437477) (lf 117656804687958) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512800755716) (lf 9150548926545760272430) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8121098343) (lf 140754333843470) (lf 8121098343) (lf 8121098343)) (node (lf 3473717) (lf 8117423154432903200782) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p37681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6e0b68096858f0b1c115531990ba1ea646187a88acb159404b52fd82ee4bf298bc4930a3a2762982c1eb260a1eb298ac85f0f3f23143cf5313885e154a988d3010ef51e1e0888144831b06343c3530f80ae01641b8530d8d9a22de46088b70d494c2e3ca886191762182984c7c50f23230c3c8530790c24c1645d87c8a5c74c149718d4ca60b16442ca8d22a6072144980c8c50f0d4bfe0a8836ca5fb041c04b52fb80ae01641b652f98212025a97bc7d10ef548c603c923110c54bd603c84c925e34bc43be52f390c24bc645d88528eff01e43bf88a525df218c2a952ed80aa0b7a3e9c8bb0fa5298e52f8a63012d4bae07f8096a5d346d41ef52e782f6025a972c5570a7d4b8e2c98d16a5c305640b38522a5bf0e4c40c85748a2308dc10245098a121ab428852dd87e60fac28352db8cbe1c7a40cc819105221ca91fc711247d21664608858909b221442652d9a32617c487c528b8cde1644371928aa5af042c04b51fd8e1e06142bd91fca5ab20a440c4893915e224a969c2e5057d235646a880f0e831c2c3a0869d071d4b468fa88c68c6f18dc31983d323554b3e38a872f0d5e0e72924c5e724914b3637086750e7d49ce8ff9272a59746a4964c24d07154b1e17283e2a58b114424052c38f8a1ed646187b4a58348c403c480786fe1f2445d88069017220440552bf89b2148a900c55524011dde3bb87e6a57b490439f48c98cde1cfa44fc89f0c611dc63b888c8a57702d47dd52b9897a1a3a920c57d0e1a235446c87770ee2231c43592410c421c7a93bc26924ed4ade0cd83e2a56b05f495052638e1a112432e9262a56709a432552b18e2a09a41e586830eb21ad41d252af81be12d2434c70d23fe21a493952ad84c6490a900c4df0a7d21a6434873f0eee1a4490052ab91ae21a2939c70d0ae215bc31392728e8b1c2c3a252a98cf61d12953c8c91196208a8ffc70911aa23643bb8771118e21ac8ff51cb8e2a472a952c26f032649be1e2926ea5471b5428552438e2a0c6c92152a18e2a0c6c1e2839ea53f138427180368fe305440ee4301a46a1fc217ec301011a0bf294ec715078e46aa94dc715078e1d6294cc6f102a20dc294bc6f106e1150e0a8853d8a861acc29e529588b2115c01b47198e161c64949d25125231c2c37086750e8117de2f385f6a51f0f443a9528d8bde08aa945d1bd0e7d226e3bb889b0c614a2631888c711ae226a438c847110a1fb23b9c77310e14a1e2be9282a4ef0c6c0be871524ed4a1632e85792507164c38592810e32231c3bb886911aa4782940c593089619ec38586910d2a1cfc8f8856ca4ff232c435527d88aa114c01b51f1a3e221aa93dc3ab0cca0a7293cc2c7060549de1e483a4a4eb224446d52738d361cfa938c5ed0bde00da937c71506360e92936c6e30b2a1cfa422c8af10891cce2c486630e6549ae32a84bd088e02d423652699192232c45447678ece1e440695267a366229a932c6672429498e46c877110d623543bb88c70af21c6434a856ca4c319bc92fc70b0e814976176868ea4b7437483581a31f61496606f925784d20f2416d525584d20b6a929c6f102a20daa928d23511a9493e3bb88c70e35493635e854491232304448524b84b20aea44ec89d0c61492620585f6a48f040c18152458c6221bc457889ea4870f141ce51eba3d61d1a920c70d0afa15b434a871c8e7f1c2c39f523f8b0e1b54396523d8ada11b491cd23910d148ee46a923991ae210a91bc869246b235c46347f5915e1fd2919c7f5115e2372918c8a50efd048e18f86bf02460daa917c3eb083548b6023824303ee0852062c043051e0312915c79f031b23143e3418b831a003c0c5411f823e047435f5229862a0e72913c31306d548960228313063e04fa911c04502e6025a910c1f70425487e36c8346a43b016c1f884510831486e2f68404a43339c42138e72a42f10e421d8480a42b1c54131864aa42708fc11d90a2a42301641238096a41f046c09f520d823605cc09f520b851e0c12903c043240d482614a9202a40f046c1a0813ea40b199c14e5203808603123e8c8c50fa120de461883689a3134404b5201918e1c828ffc56f0ae21a543108720a3fb0e543518572a3f7187439091f9918e1ddc40788b5071e18b4352461d8c3a188c352838f116e230440951f78d0a12e28fac8d7101d47ce0e28370a3e31dc446c51ef82a2078a8f6c417006d473e33091cea3d747541c951c98bca1b3432d91c8a3d3054429f51e7862a0d2a8f2c7ad11761e528f1c6f10d7d4786385867b08961cfc34d856ca3bf09541c9482791c20f8c3bac775104d477618d86bea3b71c7c311838ea3b31b2c32f871aa3af1c5418d839ca3a31c2c8eb48118e1647443bb88c7238e20443b888d923af1d0c3a286910c361c6a8e3c3910d2e471a8eac8d923a7232c40851d18e16203c46a83910d3a1d0a8e7c0b505014736184838ea3970c6c134839ca393080c2f951c78726188c38d51c58e1621a443587770ee2231c46c87190c361cfa8e1c7911186213a8e0c70b0e8623643b8886b089219848df869f0ad946fe385867d04a21d048dec63111b22276465889ca3771b7c8dcc6c706f21be28dbc2e50cfa0ef41ef8741236b20848d9c8d711a946c636a8734a35f02d40d651ad87e210828d5c6ef0eb146a604580910609469e12c825516a9) (ReplayFast.packedGroup 6 0x494439f539b9052214a9ccd1b30ada189c39f5397a4a21c6a9cac0ff05b519a6334864aa7270fac20c539189be141a9c7c4050a0d4e3693f856ca7170fe441a8078a713161424045618da215843805387899616142ec5385899e17829c1c77b0fc608729c0c52110b221b29bfc173027d4df6134839ca6f70c241c85377823e04fa9bac7690f254cd63d4876ea667198c39652fd8996114425752df8cba1c8296dd2370e394a3e361928b8cba15e48fe923da46e1c8291ac84b10dd482e331858b0e5947f626c857923f711242b651e18d02477e2d18750a3b7112c2b651a584a22262258c63f096145868b086f7234947361f5841ca38f014c9bb51b780a64dd2881c03b26653db638792de91af1c2c94548cb8e1a48f2462c70923f5230e38491da8c3f11248fe461d8c3e1872460c709238d22fe38591b69177164c8f048b98de2440a45ac713251d22be0d28f6c915b1c5499a48a58e1e47323c3c04f0f0d0b1e02c82c69147093497e48a18e1648d244fc70f23bd144601f8510910b1c2496d48558206482a1c9c70f072504c601e8130840f00fc1034209807e0822102c03f04090fee02083fa87f301041fc43fd80820ff205dc03b017502f601d80bc816f00ec05b40b9807602e205fc03b017d051602781448293013c0a44147809e051a0a1c04f028504d601e813481a3013406840d5809a035206cc04d01b1035e02680d6843f014410f422180a2088210ec051043904de01e813687ff01041ff420b807e082a111c051044504ce01e8132881f014c207441180a61042206c0530819104e02984128e871c2c3a147e991961fa23c1c8d70f051db6452876c9063229441847e1914a1f823eac8a50fa91e2e452878a8f2f22943cb483d914a215241dc8a510790c4645d83108ed722ec3b5482f917620ba3efc8bb0fbd1eb645d87ac8f4322ec3d04829917620ea400c82910011fbe41487ee8f8720a43e14847910a211a3e0c8850f812266457889e912f22bc4564883918222fa3fec8c10ff9207e40f888290f3207c43c4835903e20d2440c81f1131219e40f886690af207c42b4841903e210243dc881112d1fde44087f68fc722043f147d791021f5a3b4c8c50ed120b6462882c8f6f23143db476591861d923fcc8c310f51f6e46187da8d4b22e43524783916a1a92318c8a30c611e06450863086231fe418840798f0601e23bdc78100f11de63bd80788edf1de403c40198ede00623b6c76d00311dae3b580188ed31da400c51eb877e19f4385818504b247aa435c8d9119621ac2ba52a98e164aa21c7c70f071d0e463878390872b1c3c1ca47218e121c8238fc7090e3d1d1e38587468ae31c342b845758e1a15d22b6c70d0ad915be386856e8ae71c342b945f38bca17ca1f8c05b07e1031608180c4a3631c448d8522f80b648ba93dc26324f5496634292588e671c44399526d8cf649b2914c715245148861219220a41b0114906520f808a483a903c173240d4de6051920884570164115441d80b61072210c05b0841106e02d841a8833016c20c441f80b6107a8d6c05b23591d5638987548ea71c4c3a947578e261d5a3a8c7130ea11d663898758a3571c4c8d54213808e084a1d2c71507491cc638887308193010c06440c78086031a0fdc5ef03f50fd62f683f4827f011409f40e180aa0382065c0430195084602382108433011c10c4215808e085210bc047042d10160248404873b1c541ce439f8e2a0e7a1d0c71507410e8e38a83a2a3b31c248ec47358e221cd2397c7110e5d1cb6388872ca6c71c249b15359808e4d62946c0592519486e024921a8ecb1d9400c537781ee4dd6213931ca6e74dcc17482ed16ad4dce61282e5177d4dc620e85ed07e61afa9b7c6bf02524daa9b6c64504de09b435f84e589ca139c01b536b8c8a190c057927087e30fc420d53698d564d9e35886fca6cb196c101827aa6c71c343858d8aa6c3016c29e535f8bde191410a829ea3d31b843718d5ea20716848f45003a0060ac4881535d870e4d7298fc67d0cea307a86fd0df0be242a2833c4df0a191c1e368931e8e0b1c1435387069f5b3eb483381a321b115962b185649edb065c0d18f6ca6bb0e1404b535ba6b606940d38f60a6b741bc0d18fbaa6b301fc0138214a6af3de481881a921b14d562f181b70bb14d4e375838702960daa927c709249d4d4612c9347877e4d1a9a7c577101d4d361b9832aa68f19f446ac70911a9203e0228049268d1dde3bb880ea6971b2432b871b8e121c6a9a4c7ff0fd722bc3f553478aba14229a2c19d1c854d0e364865725254d068da83e08e3b1c2438e51cd84b24732142c2850c9548d626c85910add235638d923511a9212e457884aa11f164439f4f6b9ed63ddc0ce908e9ed7065c0d18f6aa49f493c407533f91a61dd41ef52938e124a4c38d45278a4e1afa99ec30906554ce63699338a6530b94994533b87620a8a99cc045008e0c4c1c18348a66f080c7425311a62201e299ac2c5059a0e92999c079262202fa998c26907860b7a997c083010e0bea996c641053d4cae8fa8820a653094415d53278ab21bf2992c55d0df94c8e18d8368a643155c29d488b915e222a98fc55d0a191d9e026876681a70134069477d91761df403c47cd90ae07ac40f87cca63b131c978d2f100f14bde03c92f70409222644488c11199)) (q (ReplayFast.packedGroup 6 0x1447f280532022015c6ff8dfd06ca0d7c1ab8ff70a7214c429a9017245a20347ef45399fee01447f280532022505c8058561245a3f7c40685f1202e262427e85388ac3014c80894171fee01447f28dff26e210f42b09017245a402ca8e8fde901b1b44a8e86f72016264c282853986523f22031c119027d01860288fe500a640446ff8dfd0db2517c03086d900a23f94029901100ae37fca8c406180a23f9429c8053202210f480b832500be018c03086f706fe20344338552aa3b1bdc2f88a56aa3720c4431551986ca0d7c9b8453986ae3fda29ac5350a721afaa2fc5350a72517aa8bc7c70f3e04c2a8ac1f70421544e36a920aaa230c84136839caa1f05c409f550d82ea483aa85c05700aa078aa84c4d90ae908661258218aa0f1dc49a553ef8d9e4fbaa82c50d08fa142aa81c7970f7554061d493dea7c3137c9f054ff8dd60daaa7ec17d29f715d43b988df24d92b065608ac2a9f348dc2b954f78e4248dc8ed54f58d02168c94d51df8d021d7c8ef54f38dde4772a77d0b521aa0f5c8624ac1a9de2b02847c6e3211d53c637591dca9df17e455f54eda72e1cfaa75c6630b1646c2a74c6d129cf137ca0851dd8e2a4772a72d2d511c2497aa71cabb0b222af2a70c6d90689537e1978ac68a8716ac2a154dd86261bc41b5432f8daa0cbaa5dd25f0c520e3a9eec2ed04f52ade1bc933c865f0cbc5628ab715854e162c38734956f181c55f4a9d91361f9a447c1ef27090cbe3b087110b0e157491f86350c9a199454e8abf27ba2adc101832f1003141c28486b309c64dfc380432f957e536c1fb94d90be6142c447812b10020cbc18394baa9b71b0455f86c90d8a1b345638ac5156e15743b093dca9b31acc37e54d78cde0eeca2154d587760954a1f54d3881649b42ca88dd10961262a68c4df1171533e3b988d10e3d533699583dea9971c4c37794689163211c45854c984aa0e3aa63c75d247d4b1626592c4a98b4d2ca61857d1809530e328871ea98346cc92f54bf8d661c0aa5ec6eb0706489a933d2670e7d52ee37586bea9730adc10e54b786520812a5ac4510d0a5232a59c017001e124c069840d10821e6aa58d4a50edd52be0888134891718cc31f84848907122c31c84828f9b03d43e684c2a95b1f5c41954ab8bea087aa54c0f5294f1f240f554a58f52050aa51c03b01e21dbaa50c63b0c92121aa4fc1a3017d52760d18132a937044c0cb81328fef21043d944b782561432258c4b1096d0bd63bd87f705e952661fc9497906a1e3aa4ac6ef07a61d529fbc09127ed524e181824d0e09524635386b30a15523e319863f090d523633393d8a91717e46ae548990420f82a43c09f0ecd5216215877ca9071944a40c6cb0e3551fe1899436a8fb1bbc3ae8754a49b1bc40a8924d253151ee33286d70e691ad6238847b0c950dbe11c803f009e0564960436786de1ad41b3547982c20444a3bc51d028951d60f9806d00de1f8c40587d704420dfc2fd8208a8e713ac27c86bea8e3128c0704125824a028c1cc8194a8df15549c9546d822204caa35c133280e1e1aa34c3130d7d519e19d813e8f1b01d40388077040a1f5c3d2878d28cb04c4a31c00f016d51861ad834f0d7d517e1af86bea8bb4fe4099545b8226067409954598f2e21faa2bc0a3018d51563d48144a8a7026c06980b928a34c043c9544f8262501c0a2544d863e00daa25d4250f291ee608a8189028a1eb43dc544983121ed43c24741a36647d43a05447904620848e991b30e81511635d86b106d9510e38794411132205446e8740a8831a64350943fa4be50f68ea838ea3db1394a0e853b029e47b2a1dc249042950e61258212a86f1bac1b45435a58201e43d78841028a005c20653af8b224ebaa19c6d9253e1432a18c69d071d50be08a8142a85b03a407390b4a85705cc19f838aa853027c069542781ea03ac7e854258f5a050a821c03d008200fc82151eb9af6369c6ae8c1d166e32dc371859123d5508e0f982209d4f3c6c2fa8ea6a8431dec43d8618a83f16142ed541d89ca14faa0dc6bd0a7d506612c82bea82f10e48e6541583e60812a09c28d0425504638a831b23c5503e18d93f4a81b494438e540b8202032aa04c131280f1e7c3d5540581f2032aa01c67d0e8d50063fe832ca7ff1b5c1d483150e5e18ec1d153fd86360daa9fdc23b25814fae361871ca7d30c6c1e393e927d54fe63c587a2a7ef022c18153f5878609a41d253f3889211ba2a8d2c10aa14fc695587bc8aa3218c2a853ef8cca0eac39753ed8cba1c7a9f5c6ef078e1d4a9f4c64107494f9e12c8f6ca7cb199439753e38db24f7637593dca7c31b6435f53df8dae1cba45ac6ef0d0622d29eec3830e014f6e12f82daa7b3097c32553d784060caa9e3c65d278d4f5632b865f17594f4e3739324a77b1d543ab86b527794f460508036a79f197c39053cd8cfa306a9e5c6cb0e414f2632f827aa47b197491e53c78cbe2dea9e2c315073d47fe8ff8742a34b19fc8d253c38896112466853c18d961c723c1c783118d4efe3be8794a77b19041ce53bb811e10129dcc4010a0d4ede1d48734a76b1a1432553b384c60e729d8c3150d7d4ebe36e86c327394eb632b86c90e414eae1319228a75309b4137929ea74f029490153a5841a0a729d1c7c103594e860be83a4a73f197c38d539da38a15b431086270e42) (q (ReplayFast.packedGroup 6 0x3cdcaad81a52af2483471055399cde065c72946f58cca1bd491f552f9c2e147470048b9811a022c1c546f598720eb435c85ed0ec21bd475488b908393aa6049809507151bd61d68c3924361c9c3b086f50b4254bc35c86ab1d5239c4a9c8e630bea47ac28e95871c4d54e635c86ab2a713aa6a9795892ade14747548b1596362c5c2fd8b149d5354bcac4851d2a4250ac90682472ad647ac2fa8ea8ab171a34761556f9e3a556cab781a5241a385aac4d57d2ab5561e031850aaafb55f490695370086028cac38057024249c2ac3ce01034a38f2abed57d1cb638f40cb80631c3d55f60d2819b1c06018c71255799e6e066c72e556f9e3a066c72a556b8852014c0b2952b034e06940cd8dbb1c063914ab7803f047603cc4c946f58ec20eb461c921b0e4e54bc35886b90a76556c35586f51ce239e428c91eb0bea398ca9cc2472856142a8f5cd511aba181c6ad46f598720eb4393921b2a560dcc1d581650dea54e479b8e931e3a10dc147803f0476014c28c8ec301e61dbc3d4814707b638f41a98f068deb1d748f595790dea55f42fd8cad18d255ac6cb557d9b4631bcab58cb4aaf31d743b08d9318ea32f46d686cd2ad547ae0b2875d0ec255e40f4957d0bf235746d391eb196e35ec1dd83cf0b223c22abec43714a6363452b86030efd55e630385ff0dea36446558c672ad70eecab5552f9cea3cbca97955aaa6b055c0ae8e3b00c6387290dcc39075a18f432186b90bda1aac33281772b0a55e4ab887270ec2170c1c588b9012a0934123841d095e486c7918f311d7e3a9c78d868d092234c290dc6452a5605dc1c5824d053e17b404a841d048e08b4043807f0d621ae435d86ab24360304938850b021e046c08c83712aa606fca9a8f291d1a3c6475e8df51c72146c01f842b01d255ee0ad8992aa6b10ccac0815b02861ecc433957b0a99486e0bb838b012a1ae4355921b0a0d30e63558665187254d4abcc5d50b921cb2a9ac6650d5630e4ac283ad2a6a1ac435c95791e46059cab887270b861bdc21b850b0a0e154c0b8806310ba04fc71c853f0f52043ca0b957cab0b175c2e6872caaf3199491f953518720eb435886b90d561c9c2e1850b0a0e05c4031920f027e14fc08794172af2059cac084332afa1ecc43395838dee154aac0c63d0c8612ec2578e3f1c6e124428c8d0d1c4a55fe2b38e3caafb0514abdc51b0a3a3c7aabcc63d0c8612ec25786b10d7214fc7978f311c76396478d85670922147c686553598720eb476f87270b86175c2ea8ed7086a3b7476c86b90d56142c0b88063027e38bc087815b0a364c660a293190a99262628c8988987330e473383ad1dbe1c9c3b08edb2a6a556eaa29547aa9a2cae2ff8607165554d60d381a50336371470695771c9530e6a9a8c39075a0f74aa387270ec2556ca9b828f1c160694a9955478d621aac37f8e232a4e556c14781a31bb154d661c83ad1cf6381439387611cee556c0d48dbd052a0a3ca948e652a6a31c66388c6b0bf231d2a9ac6f71cea1744739868d18d217ec6374c3987560eb433295351cf61c9c3b0875d1cee556cabc8e43034236f41478e652a8e1bdc73a85d109f630e2aa3ce432ab60f5caa38185196e32bc2fc8cbcaaf3018c7138159009e0114120920f023655dc03e817524e236f473a80a9007610dc37b85531bc2218cabac0e5258154d61d68063048219940b195710e4e1d84aad95752a6a0f740f4956f2a6255e401d81a71c7a3cbc02784370efd55e6ab780631ba636e46e18437051636fc1b792eeaadf0a3cabb8e48aa6b058c120956f0dee0a5414795772a6a3962abbd20f00fa547aa9ac12b0c8617b42dd85d102ea156c2aa920f2aca54d420e8e451cba395c0718e55007e124434691b6aaeb066c0cc8dd5051e54caaadd55b2a89018e0b48062aae706340f555718cca48faa95c5ef2a5555be0f295312ada069c6e986f71b8955b676d86f71e5d55ae18481a503360cb49bd9569a3ea1feaab3c6b90d56141aab2c4fb027e1204ab1c02b018d55867258e450652380aaafc4a3083555762f88e6eaab70de4a9f5559a45a5112aabc1570289555641887aeaaa7014c0278e36aaa31ac435c85ed0a8214fc250841aaa9f3ccc37b8edeaa9b2cd461dc5fb165930e67398e770c861204737846106f230ec2fd8c38a6bf020c046810502164d7a295c5ed0a561072aa5c2b105e923be47788f1012d11d623a9549887e1012aa3ce6d18c236246bd8ca7252223641e791d3114a302a97dc6b10d764beaa8fc0452a3d55165978b3d0bf22cdaaa1c079106a0ffaaa0cae70bf22b92a9fcad715aa17e4569553d91b254ee8e98390aa7339dc6ea81a30332387c9068e5aaa6f54dc6ea81a31c3d54de0d281a71b6d54d6705920f1c9154ce73b8edb07ba3b0aa98d5311cee37540d181991c3e543472d5531aa6236f40cd81a51b7654346db5531834e06840d48e432a1a3812a97c19b034a39649068e1caa5b05ec04b824d04960a7aa95c24b042954a67338e6106523812a93ce7b1dbe0f7476455259e3e3cc428e8e3e825b04b4186832caa47124c8e355218d721aac285551f823654660519270a8bf1a042d791aaa6574cac1f14dff8cde1b7492f4061809e01847e64993a46215324c4c433092210349cd84c2901b18cc31d82da8ac320ec4314539865204fc7e4406180c2) (ReplayFast.packedGroup 6 0x10e49c9522f887248ba910c04724415b0e34280df05bd46f62f391bd2521533617494ccad830ba499f948286330f1c8eb431786320c5a55bc6c7156d53361dc94cd2bbd5afe8fa838ea7bf0eb49ef56bd8b2615c2a72c3bb030a53941c956bb8dde1d4ab5cd1f10e8d5ade30d8623287d4b9e12692e68a9f092414683048a97152c03a854ead6b10cc07b876ead67041406554ad886217c4063920308b609c41ff94ad2d4d5ac63318734a92f10ec250841e8a0b03c423183ff292e02fa279c4f30a0a1afab57c5192d5e15862b0854cad5f1464248840ca86b50d4ae680032b115ab604a808f06055aae027815b0ef95aa604a808f06095a9e11a85f12d4b07cc10340d7892a035ab51c63909695a862ac853cad3f044c0b0969d833e04cab4dc49509855a66120969782ce1df2ac1c1672b050036020882f0efa00341fc56958206597ab49c0e501361254af99691a386130ab47c6410c9212e2a31c13304e2518ab46c329026d5a2e082847928ad5a262339452ad0f1e8c09a568581fe0382b41c0ad0156192ab1ec1052c790c5e18b803688d71974224857908d54be60b592f8ad0310b4230951baa360fe29d8c715276159fe18b8319252959f6223846aacf70bb49cf9679a4d21a3ab3bc6cf241559d62f686b90d6214ecb39c43b083559c628485070db2483aa25d429022a512a16ec7910f52034c007814285ab0b7432082d4acdf19cc15f566d8d021a0c5f7566ba4521b5cb34c63b0e69599e4708744acb7596c2405665919e222c2f956638a3a45b2b30c1012cbf028c901565d8d8653b2b2dc6672406120a876c20321d959660c487b50f3956c608895b086ab10b41f4849106a951b60aa946cacaf09c410b55cf86fe573c0a1565588ca06a4b29c09b2ca5088e15b8222aca7039405c56518ace165ab27c1f304395936020842d2581592e2469428aae755cc05c56498b4a1062b23c43d012d591604f95eeac8710ec2518418ac83116c261563f908201e2b1ec477018d56460829590844717d4111549988c65264b1342a58f5e050a14dc29b0c760a92b1dc15d021e48aab1cc7c703d550ce2898144803b00ac012801d006250caaaac7f7082151e61f494792aaa0ff2b1bc1972bad58d60bc84a6ac6700c4115551baa361532af1d5e307f9545ea8b81eaac63219c2a6562f833a5892b16c47d018d58ae08080c6ac530404901545981d612542b380d328b21662b13c0f108c602e2b12c09d017158560ae96148b531bb42d495e0ac47055c9828144ab9f202c3d855b182aa573cad856218c7212e2b0fc0e508c61254a29561d8136586e07280d2ac3305ec908435d86ba0d8c35f5617887a1062b0ac1112b91584e05080f9018d0d5628f840c869b0d541a686beac174c04416960aac23130c429884f105e1e441fc801301a5583e27684fd28c158363408756ac17119c0d383f9002602e2b04c0532909581e00e8025012d581600d8023012d580e213849109855196980946487db0fb42025601801e02e2affc13f0da2047aafec05307d24e2aafdc33f26fd526e0ae949aabf3049c0ca55f7867e4832052c0a5014e192aafac77d001604caaf9c49501a557c615b80d0aa2b090ca8a55ef8926034aad3c03d2b4d57b61f485f5081d57ae04d8463017557a62c395e78daa1cc2af2c0f92405129e0218101012d127e24f84a70c95578e4168838abc31a043ac55df87722292aeec6c30e3551ee1dd82550e8112b61d6947a859f12a4256864a858b0b14167864a8507044c194813084f309e43118282a60f07ac983854cabb7014421585f50ef657663f18220a7f700fc0ad804f086e4feaaebc157022a4c140a1531582c204cc98a854cabab107c210808f005e0382ae9c4df0aae1b4428655d182aa04440cf946aab9f501c09955cd90764b04003840cab97110c2518531083d57260d2922b83d648ac09955c7887212ac9c955c5808210bc96055c3813e0342767c29d0546040c0634eb39d660f74767549f81da527aae0c0a924e15466ab29518ab7f015403d95bd85be0c0aacbd5971d9d56ee0738df4ab731a3473955b7870654aaadac6b90d560fdc2864c458bea3112ad9c1552b6304440a155af8d621aec0df81b906e156b62fc8cfcab57319c63585ff18d156a60b2815d1c39569e96087a30265569672781991b91568e02380430545568637b804d0efd567e076959d813a02daa1dc5ef2875566e07b80e91be956666b1948ba9163552acbce1106523a12acad2c110120dfaac9c0ff0142564623c80c69cfb08ec11a8e7cab1f010401f8e86ab1b10d42188f0ea5ef07cc97b558781da03d46e854658f3e5192ab7caf90bf62bdaab5cdc903463842ab2c02300f6031aaa5c29d270b0d04a9546f58cca1bd43559384a4371ae4355850ca38f02840704e998d1a552a61cc23f046a3a62295c43d0a551bd632186450bda19941d68c3924361bd40bd95710e4e1bec2dd85d11d5222e41c5807f010e08b412682472a5a55948e385550839471eab586430c7a12bcac391c72add55f62139579a5821f2c0f551c7aab655e4215957d1ce61a348e3557d80a600f40ae957d01e64b04088851f2b131ebc0a255799cca069476151c7892200f4abc8e631d3205748e3556faade39c2ac3ce1b1c1638243468e172af312442fa8d30aacb05ecab2556b9cf2)))) (q (q (ReplayFast.packedGroup 6 0x5eee33097baa297431c8a54337866e1afabbbd1d32eee2272be0d1b30fcd5efe36e97b8af7b011c022834aaf7719ec2239442af730ef4bd957b78cea46f2bdac0c92db209bc9374fff879e03647ff51ef879e47ba352c70b0d49497632a925caf6719f492f57b18cfa5062bd7c66f0ca24e5a913c3cf244d5eb68f891daaf57204cbd546a58c4a1a9445b92d52f57236ca5d46258c5a1892bd4c1e103ba02a4070540d8cfa0ef4a06925e8177026c07280baaf4f091417d52b38e261a0c95957a585fa447ab5dc3d32d755de6bbc83a4af470f4c8d557a187565b3abcfc40b16695026088815528115e7618d83c707564ecabcdd45f16155e663f78872af2f2eb42fd8bb4a7b3199437a93d88b5b1bb434185acaf270ba4bc9579586f253322d6c5ad07a95e4e339868eaf231bb429d578f8d060f561ea8758aa2f065ca8b578d83ee0a7ab95c65f273e0b94128972b119d5e2e095832caf13215c00c57878bce19dc2258898a5ff1bc497f57858d620c6c1e2926f03264c3c0c89270a6db1bc49b65783816206b20b6c16d25915e0612882e5219d5dfe8fa97768aa310dc2a8577d8996176abbdd26f25425de613183b4ae275c4c1ca56fd8b4a5bf2bbbc62d0d420e3a369c6eb0da60e0c38143a1874a0e8418a83b4aeeb5cf48885773886a55e2a5fc6ad297d4c0e05c843526055dc621a877c9efb06747be56fd89965bf2bb7cbb30bf22eeabb6c3c92db95dae2d39718aed3111c44c57678cfe2262ba4d42902c65d223f0c7e10f955b4e12a82ed113e5b4cb705765812a08aabb1c17d0fe15d860be856eaebf2e8c1728c08aebb101c2fb575b84a2433ab9ed73d22494c0e98184c2aeb35c645625757a82e12babaac1f704555d4e1e393aaaea3034cba7d30903d555ce04e80ed033255caba6c0f10c225bda86cc3d707ba4362a04d4090285545e089815d2a2d5d2e0be970586365c12b71c3c72dc55d2621a93beae47179cb914267863a099aba3c4bd2cf95d16114947eae870614b9d5741832e0f82b9fc3cf24a55cf61ec90b8ae770ee412c8392ae731694957573784aa433c05a889f07b606b23f8c5a10fe15cd693f91d32e6715ccb98c62f07255cbe1e781dcae5b0d4416d572b8fd609fab94c27f035a1f043f6572784aa227c176881523ea1fac41096e1034e0f8ab92c24705a9426e0cb909aae471b9445b572184365b0ab8fc81523ea1fd441082bb07be086c1b98368ae3b1a04b8355e18b465782b83c4512e0d3db62258f6cae37011c021829aae331a0c1e891aa88bf117c34757178882176a67bc6530c9e33dab8ac4cb08a2121ab89c6a11131433e05a866104fd417682e8fa50346433ab88c66111315c3e12682faae1b06a4867570b84c60c541d383a2a7570e9c9d55709889615d295cc67125715c1e26584b49b2b36ac6ca85fb1b4136963038da4ae0b0f1c1d28641253911fe239847f0c955c0e893856721255c062248572adff02940634ecf9d9e028c15152ad87564ab2b7ec451255d5bee08180caadd318cc31f8480acd3198c96253578786303a8e5d66907454086b749021034a4d5a1e1c3c323955be61e496d6adef01e442b84c2a6af40840cf908a9f5b3eb49ab81a5034e3d6a810d021033640aab74d0b9209e065c84a5155a2aa5ba45e056f5848e08aab79d3f725914576082965ea2ab0bb41728c26a18f431c1eb83d9216d41f68ae907d0a3e4552887c5ff1b2102b605680a3090d431e88783db218d5bc6150961327b55bbe02b805503c15bb60858304add736246a0858f1ad55ba61748b58adcf35fc6b0858f1a6d5b9605a96caadc7475c32091aaadc3195413f56df8906121c024927cadbb169406f81deadb7224c2fb52af8d0a4aba318c4490c62226496a886f0c3d4e3684784d90b224e3446c56d981460322b58c5892d614e9613093a4adaf09a4914426784ce08a40fd56d58cb60b9413f96d383320f8aab4c1e50bb5134626984d0956f080ca649569156d5b46172825126c9196632c85e50406094444d87e7239d1d4e3af86e70ea55afe46386292d7d5b3e13191d6ad9b19f417488270e895b2e1738251153a09fa967c66504c64b3ab64c25105ce4764b63d3650fde234a9cbd39724bd5b16a4092d11149532618494c8a86b013ca1a51ed8b5647b28dec70b2379546e217951aa457057491555fd884a57f2ae7c1592b9d576e11a95daab7f01fcadf55cd80a65732ae4c15d2b915a6e27594d8a6db1c549b6537180b64dc2465c449119514162168504ad3310ccb4d5689886e5a62b3dc0e52d115976328967aac470454b114223846a088aa2cc09f28b151e62149478ac171b74b2e54d381da582aa59c0eb296551be33d94d2a88310fca3746258c4a5102ac1c4372b055a360af968ca5f3015c97c428382be0a0ab22c0eb2c8957be07595eeabe703acaf955ed886257b2a3bc15b28ed57ae07595eaaa6b0594a9a551980865462a4ec15d2939514e0729452a95708d4a5554b7847252da447c5a5111d4f4e3af93d28a9f040c2a7566b875259aa00ec13b003950561179414a6bf18d49af559f8332567aa3fc38328fd504e1249412a85b03aca16542781ee509a9e3c651278d4f5632893d48f0f05543c342c7848a0b1a42ac24d10a959de3b09676abcb0284af24061809a01828e3c0f9238d517e1e9945ea727) (ReplayFast.packedGroup 6 0x1a0c6d58c230772625446391f5302e1a5c6c08d930cae2312c4ad34b1b25624e6d695e11a7262540be98930eaa1d746d58d81167a15f4c169897a9a2358ac4ac5a72e09624e2c6859f2bc2358c6c08d392e131364b8457cb8ffa5eaabbfc25505da433ab98c43b083949263729248a5130eec2c886e309b206142ba98012e61493e2f297ca918b1c3c38d88cf118e5dfcc3446a18bca195c944934a8d3f493c1ca46998d3e1a4c34c86a1118950f61dd88d591aa624c34b943cb127497c34888d4b0a76074c2996c2b123194438d57db8bca1c3c12a97dab11f1dcc46f887325aa539e1dd943086430c8413683a4a98319f4963987110421a44a6051af889246ba9f8c6d529cd46be2bd857127e246babffd1b3255613642c897ff211d492633b9248b11b13642c886e327395af622596bcb117028c01b58898cfa0ef43a357eb8d461a6c34a96bf87765adeb5b97eb2d7e1c6ac43c1dd01520782c42c6d9008e01141a458838db25e8c31e94caa40b098c1d39204b103014497b587f8b4e5e3ac3ec6a30ae961c69cf92a7258d61662f29870afcb1c3cbf242bf8ce6616402682beb0f719242405879a26217c487757a781fa0b24bd3587787764e5ac3acbf90b2a2fb2c39c0f701e209fa871d0e30ba2174c87350e3a34217548715399a5564e62c38c65b234961be3718b1aa4a349443a2586d84a22272a18c7450e8618a4a1844a98c9212a416f586b85c20b6ac34c2592ecd619e13183a72485619607a9578b0c7169425858618b264aa2c2fc1410436216e42d8524b0bb19bc3a242bf84b20ba49a58301057d326664c92deb0b7042c26a585985d219cc384864f0bca0ee412c934b119e231c46987f5112e22648fa877524965064bc9973b07be0f8c11a80eb091e1824a148163277d615eb9d92d12bb9615602980510bed4cae44f82e52655614e203821b0bed614633d85930e7d5ae62c896b91141613e225984eb0970f342d38754b08f19c43398bf69b3317fc2fc8d98a4d31574368870099771a042574cb9895e32de21e841c996b0ba495c4ca3820e0c1264cd2692f25323e2bd984a990715ec9c64ae7993216946518c8f0896614465b8ae71905326665a94d11932328c65c8cbb0cde32dc6418449271a2b9e2bd8ae6997332e43ae9494996f32e4b3b8cb7308e32d2c28d4d11932169c2d28cbb191e613e33d938cb09b19bc9c6584b8cc202d4465584985da4ae2c22c6e311915b361de96cca5331bac3814cb9a53232e2be9c57d30594a66be99299197632d43af8cb70ca2517c64786c329a2326465184d90b1e6114a7b57d3a53232eca5fc5a72929507606f92af23ee133420e52999946534464c859109b232ac36486e3308a4e722a1c6dd0e7d105e17483e284d70dcca5f40ab82a21bc42d5868501be0f3c8f781e12fa609ac1148227082e50742a1853f0156105435e82db11460daa20bc179012e10f422184b084d70f3c2d5924d25325b0c20b826b28995f4e06f86850212041cbe954d18aaa5342c23c60719554b9626f92e4b08b15f45735843805a00c40ca52f7845e4bdac20c09b01a160fe1479694b07b1104024805501fa4b9ac1dc3ab304160e60b8920eb06f0f6c8a858358192032cb6c96fb281600ac045813f204160ce0818304b0633dd40d4902cb05f0324b6c826f07454ed613493b4b05b13642c791dab05722249d6559f82fa4fd29f9c57b27e54c46988959eae835d041965829a632000c4c958278b1e4a2ac12c1112b4d608e2248898ae1b068cb86569981d65a6206bc0eb01ad52ce21394b2afe31b8cbf845f78dc217dabc2c6452f0933de3288cf6a59f0eac96753d38da24f4aa58c0512961608633291b0a6b70574ad350e59802307c2058bf4a0775ea407e81e09eff4d6c872903b03523dfa316c86d10e622dc96a862d07294cce25d84868daf1b5c999581b8126606ac0fc6d7241531a62ff85fb18d1607606f91f6b037022c26a58198c0e2cca3dcc09f0f71513e088944eb02f09641c752b98ca64ae21f5c3eb080960563d0946cb027197432b8af6a633056c98c44c18982126209ec6d90a0e142c201813cb02306141c8580f8a16143c2ad8404aed31974bb4580d8c7e1222c05c70f0cfa096444c58098dae1cc2c03c8832f554f6638893d8af5b5fcc2c997ac827b04f404b58058aaa16742ec53df8cca4f7ac01c68527b5600696a88e1102e1dcc26c85910e8e5ffe3138574affb137c2aa853d0a7e1a9cbfdd22f0a195fe60c297018af65c02bfbc38d075d5fd633d8c46afe719ec2c98746afe319ec2ca8746afdf19f4bf753a3a746205abf7c67b17e95fb612882e7219d1dde3bb96e0afd75adc9cb53d98d0a4f6213ec25105ce09f2bf4c6510e415f9e1269222adb7015c02a81d8a8035004466485badb6216abf2c2592fa154061d492290c765402b88c70f04aa111cb8857e38dba2322bf0c8a12fbf47c484757dd8cde423abedc65b0f015f66b418194ae27095432a9712ac57028cb1557d78b1a077aa1fc3bf0cfa0964a1f57d581be1a14be9d2af0c920b6abe8c67f088e226abb3c44b2ecd52ee8d991f5297517de33a85f6a68f095432f9346af9f469446757cd91a24f023c1c3090f065202be5c64f1131513618e944c90230eec40857c9a2e61bdc8a357c78dda1afabe2d47b0fcd5f0e1bc86dd117d)) (q (ReplayFast.packedGroup 6 0xb7a976d8cf00b218f432283c925da633e35d98ceb1d701142f785ed0152046c01b58e98ca2195c6cb58e783a204a2c72c1a31b7d62ce35d85ef0d5662141a28347282662cac71ce2b0bea38dac70d51f00f6597ac6fc55d26d16376c6b8f18b1ab635473858db891a48bac6cc437086a3c8a23ac5ed08e9635e2fa8ea4b1ab17d473156658cae1b24b3293acb1a70cf4a9558d1886210dc7884ead9d5a17d479058cfb1964fd2c66c24d2dd93a5e78b85f11d2d632e0c8819324e1558e9bf85852ac5628e6cb98a318ed63260e783a2b18f58149015345a68a63160d181991c05629e2f798a6b18737342328f0eb183541420258b99b923b942318eecb16b36f473282771cc15dbe109833d054155767248e4b07ba390a9a2d3451c095336122928ca80320dc206535f88ee101299fc6b90d56143a92bc5ed0a621072767c5850809364699f934a94f31ac435d85ef06d60b1ca224a61aaba398206ec0dd09690e1e33686711a6d030ec5a8a7907060dcc76786b10d56298406186fd0ec217e453b8c731b52520c46788cd108a1ff41c38c21299a5e145734387870617e463986cd0c9e0e1c1b986b90d563644285812b065a0c24c5e8ae69b231d846d4838318e618f432186b90bda15dc2e585b50b0a34046c8870707ee1014ba38439095e34da6c8c57706e604ac9069401281e0c245734c1981f2025a061c6fb018529861c186f306e618d4a26855d26be29842ae8635289a56dc1c1864505c20ba414e829f183218f435c86ab0762495ca074a619b2218043018c6d1b3a520c4698775119e225c328866d14be298452e868f07ca03d4a9a807910ce5e142a983b11de14d7e6368d9d2906234c3ba86cb1b2219b45308a5d17660bb4b2e8603086a0f9407a83b52a6a1dfc7784a79b1723b3a061d8b92b6e3a5c1c186430c6a17b42fc85f114f229dc6398f170406110427a84052ede4d749af80c3090d62fe74b8edf0652388ac5dc4cb245d62d676786b10d5662ec76798b91d9e1d84c5a58bda41e503ac5ad8b50d621aacc5dc6ff317362e430385f91b4d62e68878d9a9d931a3476458b7829a04a2c5ad3490ec562ce08c936a9d673acc73558b18d621ae42e185d50a7562be2f7828b314f092410953378d621aec99b55b9ab7239929a4c6b10d564d22767ca871d9e5e1466058a384062f0292bd20d24ae5414b0958a18aba1d8a767cecf0d621aacc5093498aba1c0a99bc36903760db2767cd971b463b3cc518c769d9f629c99b82e106e6365c9a48bc10dea36bc5a08ecf1dea15f46c24ecf864a54ac3228635315e161476758af9682393c0c28d84b14f4cdc1708373071a365cc50838318ee629c9a4c3090d9a0954101936526920caac56ce930be23c4ac55c6b90d5662a6220850aa62339bc6e68e5301da057498858a5801e5272c50cd973142368a99bcd971b46628499b838d07060ebc1c698a4b14f2f04c52c6f507614cde6cb8da3266e628e1c198a0a66f365c32286352a5631dc14e93371781570609095c0b14317ec59e589f98f2626e63685fb18e540f659d8b450bfe2d027c0cf81207a069c7b14f81834a3e02b87c1072e1d4bae22192ea9f0306a47c058998cbe5772c4bc7630bc15de6bbc839ead4718ccb5158939bb2388c0d18e7ab0db0ed41e1581183460f92b10c2e505da25c2a00d4010e4151363b0923ea3c751348f153af89b24eba8ccc6332c4140668cf901909264662c00c4cb0961465e80a8497232d5e868d0919d09264072ba8c44728dd150e33d8542ae6b112c9c657038cbe61b2b23c135002a0822969c25125a54e8e32f83bd2f660b9412894c111ba23643f5877104fe069c38f53758d9e53c2920c05700b615128f6c4cb090546f69ba80d29b5b199c9624dab8346026cba84d9f88ca1254a294d9387b645926c0c05b2c8d358e33287349a7302d49d1889e997b0c24c0846298d3615d2160c451099612ca15cc2c10c520ae259eca7b167931d633e88d498471b8cc004bbd8cea095433091bc94f729ec65e8d81030a308c1dd8d391b562ef496a88e11b3d2ef61dd839326f60e4444f862918ea1a8c34e8bbd095a15dc92f973511b134e61dd81850afa5facc4c88c7255647d4b994c239b5a0f4cc494a7b878a624cc4d8b3d1b5a360453d8d390b26308c33e83bd1ac62ef4bd08dab24821d126b1d89b18460f14c498dad077a360453d8d390b26112c386827105ca0bf489385a11ac65fc446e98591b2529f6172912894f72cf4c4b926f04c62ef413783c506421694c4d8c23312636b46c08a7d14f60bf41de82e5224e5c0c2c891251ac61bc43f885c923d9625e2d283c5312636b4c4d8c230cfa36040be989f1b5615f4bf09896b13f626c61183c5312636b41de8d812f422ef417e82e5224e1644c4b589ba81e2cf40be83c5312636b46c08a7d14f6626c6d597a1313e34e40be83c5312636b46c0859331421dcc46f867b29a2423c6b158a19b02112c2ba84d9312d627ea07819104d20f1492c85a52d8608a41139295060a042c957589b94fa29ec2be989b11425af46b180ab1a7162762bc92deb12b0da40e3836cb127169c39b86ef31261dcc468947d312a36aac4dc77311a26266c4c871ca46b112cc16923509393e8e0d18fa2b1331b246c94d9fa522367ac49cdad312632f42d38dad2bc234e43aa87590eba) (q (ReplayFast.packedGroup 6 0xdfa74cc5ef0bda010cc45478d800a3c3ca1c803d05f60874768815f050637bc02687792602486c3d18057025618f432285ef0bda011c1a38eb70f1a0c94098810f001e044c01b8e530146373405b827124423a7c16c868d05622b0a3c6c21d02560d1c75b804d1da2057c01e85ef245a085c74f82711d310a0e0028f0f2872486c3d182fb00ae0874768815f007a17bca228eb705063a1c02395c11ca6044c0988325245a085c7728e9f04e20a54ac78dcd26021e32141d21b0f46511475b80051e1e50e417d8057043a3b440af803d06520a0c0988e5300160054ae0877900861f446e682770409511610e8ed102560d1c7438283038a394aa1cc0eb01ea37bc0dc8e6ea4370014c68921aa6df37bc74f9359848a0b24946521b800a3c3c17d821d1da2057c01e86b10d564b040298051009a3c3474f8def2436025421e928d1e221c0c16486f71d6e1a3459e521b807a001478782fb043a3b440af92c1009a37bc0298f0d00121e2c41e85ed0836123426384c308b6486c05b9311ac26373290dc04d1bde014474f827105da5e9c75b42fb884610cc213990b1e21001610e812b0d761aac0028349068e3adc76883dd2b19001610e8ed1320e39bc00283dd1d6d0016c838e6f000a394c089821d1da2057c17d81310f461f5409583471d0e4c4490d8deea62317bc1ec8f03058e0b3417e8e9f04e2505290dd9071cde001472982fb01ce545a3c6c09d01de02da17dc0051ca60874768824102be04ac01e86b10d721aec35b85ef0bda1aac1948e871dca011c1a3821526b2085c91682951d6e02541388e9f1b9a03bc028959d0f121df4b04990d1e1a557c9b74005ab1a0874768815f0256001407980ed01ce3adc6e68def068e010cc1f8055039a5704acb8f151c6a6424a274005843a3b440af803d0bde0f641ee8ee51e063adcc57983f058e3a1c6e68e9f065207cc00282a705fa09c43c69880843b04ac35586b90a1e486c75b95bd1cde03cca22815d26220bec10e879f2602191431a968b1b9a50e405b9465001e0c94c7c829f1dca0ed43938f16ab7b641c17d521b85f6486ca22958db20e39baa22d31105f6068c0d28dcd2d163c4a90dd311243637349c1d83f1dc9486e17d821d2602563490d8def0136511405b521bab1a486c988821d0f3e0154c8880a91d0e08ec0d98e6f02ba51940988271021e04449388e35265e6434bd382a727063a7aac6d58d2621486e988921b2b1b03b40728e6f036637ba90dc325043a4c04ac680b7001e56f4964921b0df63c5a90dc12b243556f610e879f02a604caac6c2fb288b09c4c6653119ca64c4417d821d0f3e174c2e68f112d3e3c4a988ce6f1ca608743cf949a85f704ac01e86b90d7617bc2f694451d3e0144c6882fb1d6e08c4a5c8e6f02ba0f6c78195bd056237bc02a98f72622010c05098e7006d4c46c7b94b9288a3a7c17d8eb704620144ac6803d1b9a50e498858f785f63adca228e9f007a0144c688231297239bc0ae83db1e0656f415881cb1bdd56f6787868d2b1a1df43ca86430c6a0bd413894391e2e3b946e695e51bde570c72996d9072e120439383b2a97304ac35c86ab0a1e518e2e78f16a87317bc138827728723a1a17dc21d288a3a7cc68958d260200f417d8def28c6373404d94b91cde56f4c7b9653016e630c1388f13314e5c3c74382a7045e06ec2e498411c6a3c44b558794b1ef06740da8e52ab7b52e4737810705f60934a22863d0c8a56f2a5cd4631b9a511474f98d100a2563401e815d31ee068c743822f2af1518e42a8ee485f752e4a228e9f043a6344c88958d31f639bc0ae879f260237340d194631d0e08bc07e824d05f60a9c9c158fba88a56bac68cf0f01ee03ac07898fd1d6d52e6c7d8ee4a88b56347878247251a511407b80eb1d6e0b246f75445a9720d5c71a8155288a00f496087af2b6552e6123928d054e17bcc8187af0f2e52e475b82c91bde61046e6941304763a1aa5cc2371d0e643c916421d8f56640c74f87dd0d6218f42f798d106a652e43ac8f17046a645410e81f31d0e56dc12582130dea1d8ac8acf030d6218f43ac83bd0185644e07a81eaa9730d4c78187dd046a52e40f98e87322354acc87c33d1dc952e6a5c81d31bdd63463d598d0b213144c2f6851b0a3e3c4465b8f0cb2070d5cc68d5b31c69563e02882350ef15116028804f1d3e0d5c71a533784360dcc99b40059e2e00140b181671cde1754788400586e6086c0029444a70701449c14005b1a208cc028800531ee4e0e743958f03e64e0a002c21b0d761ac41b98369320639bc40185d71e1e0dcc35d85ef0d566424192800501e203ac6e68def282663ec1a258d19e2e56342e898d0b207039cc81590d88466344215990ba4ae3c321a3c6bb0d5662bc1a3943ab21350ecc8499051cdd642678780f502c63a1c0f9958f0466014410e87db2b1a1dbac82c6b90d56641478b48038dee3c442ea8f16800b08cc028837f100620243ed821d000a563496059078bae3c5ac82c5cf0baa141ac81c1d11bdd640614a95e4b1ff3c5c2eb8f0eb1fb3b946f78dcd31f7028406258f9a70a54ac70a83250346057409858f7b15e3b92b0dc09b0bda57ccb0d8f0f091a125cb398f0cb1eb08cc10e58f38d9a1b2c5d84827904e4a42c78c0e701e6379ac77c5fb0bf22cf2c76ce2d0232382ac67c05500b2) (ReplayFast.packedGroup 6 0xa0c789cf2909263c7a787c00509ea48bc35c86b10a7606c47728f0d800a13d42e78dee9dcb549477285190a3638da772cf1b0a3e38ea6f7cd0f1a2217e42fd9369167917f6056878d009a033400286b10c7a190c35c8e791c0a00f466484b51ce648bc07584951ce248646f784f51cea14ec0b085191a1e34442fc85fd263939be2f680a308fa4eecb164defa45e39c47028cc91cf239dc0d48dbd1cd660fc7298e270a3e5c5c91792191bde3812729c05702423a62664c5ed087e11d42028e7708ee3322056c78d000a1ae435580ad08ea38562dc850a999306a46de40ad8f1a02b435c86ab0b7a13162db850a815b1e3402680050c8618d42f68e051ce603ac664844109ea14ac0e48405243239c4713845b090e02b42498155022239ac0628e651c2a214c2624e15807a17bc3d0877d026a08b411b8325042a39826f7c11102aa17b4202845b2b1239cc41e84c5ab721312664c0cd000a18f43218cc9096616aca0b4cc99ce639d4219878d1c0a058470a80eb000a1ac435c922f1ce2124c6648e9902421504713851d1a1e34442fe943499931e347028dbd035239dc2da8e7a8f1b033400280490d6218f432186350bda1aac27d811b0a021e346648def036e39d473b8e731c2a49c4a8f80ad1b7a101423284391cd612cc73895f70926399c38186f719a538567398e75019a18f4321805700b64dbc71384b3262e39c26f7ccc90236140427d804d019a18f43218f311e6e39e479484b5086603ac9178f1f09263734a8c8dd7007611942618ef910a657dcb448edc9b9b05c4907811b0c8618d424380ad31c206540da93aa999313ec02685ed087e101423b8cc9245e37347988dd71cf23c7c01d80e502e210a477c920f2bee0d0c76e8e9502ce08e403c88670bae45842a94dcd8b8216fc73d4cc98bda10fc26584048f1b0014280878d1cee33246cfc5d71e7133262c686430a02033431e84b5245e0a0c27d86b90b1a1ac4917853b1cee3cbc78e81710a32483c6878d110bf634541c193488f1b163408d80050d6218f432186b90f1a547c051805b248258f40ca84af05064a6c4ec89e10b22030a3c6c58d0aee001427d86350bda1e3421f84052e2a48bcb3a8cc91cea39c424b85191a1a343c689857d1a2e181cb3b8d1499931634b3a86b10c7a18d435585d72b0a1d4406192e30afa332468f8d1d0bf2346a664c4971e411e362c686430aee001427d80cd0c7a18d425a8487245e0a0c00ac6b90b1a1ac4002922f0a760052141c495092e3c6200ac635002a332c68d857f1a46513406ecd210c0e347a00ac6350af615f46648cd50b22531c06140058d6218f43218635000a385400a8f1301ba1e346f782831ca6046c6e68f151b3e39bc2e985d50aaa48fc7878481096a1d4424a95190186630c9718ccb0afa2bc271ad451016d367e358863d1b9a03746cf85d10ea2030c1418e53002a3c4c77286431e2a1e346f7855510063c3425c8497160a16445814d9f8506394c00a8f131dca1e346f78dcd1e2a001470a811b0c8618d478784811b3e486a6e6c0051c2a0a0c729811b01ba005478986430c6a16f42dc8e6f09023b94a8c8dcc8507037471a80dd0506005478999051cde066c3c68def1e2a159c321863d1e1e12d424a8b049e23540c0c44dcd9b9a1e346f780dd002a3c4c2dc852b1e1e630c786849328a51e3606e878d1e2a38d62dd8f168f1b38d400a86350c861e342408055000a3854c758e531e2606849884e35802a3c4c02a80051c2a63ac72985670c6a190c3c684812c26630c57a478d81ba0a0e2e88f16843b1474b1140ddaace005600a80051c2a13dc788843701ba50cc78740dd800a38541418e5309ee3c4456a8def0236087425d8f170b6a3c5406e878d1c6a015ca8f8dcd0a9a4c2cb0d478d800a385425d8f110236037417dc54d10ba1ea40a34283850608743c68f1127a2161417d94338b963c5a17dc057000a3854022811924e2026478a8f0f01ba0bec07a854d10ba21843c887c92be607ac6f7819926214f4678a878d1e2238d4c8481151e2e172c787938388664c6210ec005043a38529b7c6b10d72015c02d8540a66f01549e84ee5800a38540d38ee51b9a57dc97d951ea5df0a7c1da521baa323732781d3fb25dd3b4608c92709d6f0c940314e9fa4ae141a743c1a702ae07aa56ac05531d5200e2f697308f1b001427b8e14843b059427b8f1081bb3c540028e15008a18f432185ed0a26642428c8e351e1a015c21080dd24e1001610e8ed1000a3adca5c83dd1cdd0a0e2da8f16802b518c7374005802a00141418dcd034606a473794631e250a0e10e8ed10f1a4cdc74f828314f250e4c7f478d802a00149c1953885070a0c10e8ed102560d1c7438329002a057c01e85ef058e3c0c53c990d258220241bf83d9100639ba141c051009a4dba00ac21d1da204ac11e82391d6e0d1c7434005800a3c3c10e8ed102be005471a81110f1a373456a8131050603dc53c8eb695ab087476885ef064a0ca47438ee5052a085a3c6c0151c6a04440028f0f043a3b440af80f1050604c419283292ab23a1a141c111009e3c3c10e8ed102be00f42f6879d0f461ea49608423084e3c34a19841c802b0014787821d1da2057c095803d0d761aac17d921b10121e8ca1c82831bde01343bc87d10f1a3a1c1a48329026200541048ad50bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x48441258dc11b7e0ac40f980d529561e663f1879881b3037421f80cd00923c1c6dd809f01b201b406987950f421eb47988db900ae4dac45181191b8a057c6db40d981ba10ac06c82a7299a370415b8dcb037636ec2038db9022a17042e98ee51e1d3c1e2038f0681b3037406680491b76027c06c87950f421eb47988db900ae4dac0878119026636da783c5ed087e101406e84750c6a5c542e085d31e0d3cc6a3681151b6e51dc27d8dd29e1b17b4739843f08ea03742028dbd08b600ec04d80e501721e243c2879101aa1e84026842b044639d427d8e0528da389c7868e6702be09043be4f0d86ae398c15b83531cd9088e21587df009a1ae435585472d12142c73393851cc208ecb558e2706a60d5c73682231cc53c1e35886b90a7606c47728b02999700546654ec98d7217b435598a90809332e32184070c7a033425d85fd89662c1c58485f91615032e58385f9161102b62bc8b04802b001405680151c8617f406e8e7301d6332c73b819f1c0a13ec73a84330196116c6cf8e7109263c1a6cfc0eb245e123453d40cb81ba39cc066863d0c8617b4202808f0872032c2598e710dea367a665c0dd1ce603ac2f684f50a0211f473a8e05080a058401e808f087239ac0658e71052a0a3c24992132b7246da2fece431b7a4d140d085011ced00560568005002a17f42808cca9d8b3b247964ccb800a03342fe8ec519963cc432184750c7a12cc78685b7000a11d427a91c3033a374c6e890e51bad470e002847509ea386c7108e1d21cb124c3b34f319d8a13d435886b90b6e14ea786cdcf033a385a762c475009218f432186b90d76016c917941726d612d428085370251332e00285fd08ea395c0668e5509263954321800508ea18f425984f51cb21ac435c85b70a7639743b3c5191e1917f606680490bfa48bc6658081084610fc22098ab26d6043c08c8ec50b863b947988e551cae397424987669e633c3c0d08f2f263238f2787cdb92632374a762c6350c86121c355872d1d8a3ce40d08db91b9e374c784c51d26313b1672a8e571cb6367e249854a9997190c31a85ed080a121c2e985fd245e1ae402680cd00921aac2858ccb00fe08b49b5810f0232367c72c8dbb1caa3894214803b01ca056c6f7c51d1325367e6cf81a11b72373c6e9851d08524c626cfc04d1e3a37547978e3d00760394214815b266a51da665c6b90d56142c31a86430bda10142438109131217f4917804925f2332c04b8def1b3e06846e4833f25f537be0268e591b7639547128429007603940ad851d1c9e0cfc1a18e4b1c8a08e44c9498980921ae42f68093012201f404581791bde10122fec6430c7a03342fe84b30b8212e22fec6430c6a17b421c84050996121a00ac0cd000a18f432180dd002a131691794170b3a12d200ac005015a17f406e801513123c6472a84c501d6116c23e8f1d033e385c27d8f1b086629ee2619487109d26260568015000a16dc2de864301ba18f406684b30bfa262422d8a7b01d6109c0de84c310a6213c3d687912c8a57bc72c8e25001e51da6f7c13d19971ae435584030a1605c4b03813e93131ae408085ed0d56101406580c70a16024c37a802b027e5c2c2a58e5b0d621ae44c481bd0a81152e2a58cd50afa332a4c4cf2f13120614645851d037a38f24c4cd1b1a3a17ec3698d208a9715ec2bf8d22802b190c00280dd0c7a033425985fd0d621ae47628def09f6140429d87671e12116c78789892c8a1e54430854b002a3cba2a5c5191a1e34442fd854a9e1f005478e4f098d721ac429d86430c7a03342598f0f1e323c6c78491c32d313c3e79889899e463c9c28c85671a191d9e35c86b10a76190c31e80cd0966396472a8e571cb614640758d0d0af62624b4c80130ece213a6f7c0051d8a190c06e863d019a12cc2fe8101009a17b46f795210882101422d8f0f1caa395c70180eb084e130c7278853109e215c3e987912bde00f404c80112406031413882951c92391411b8511025e01e2787cf0f1e3a3c9c798c0eb2c8a1e6c42b96029e1f067c70d8e1701d6109c783d6912c8937be35886b9000a13d429d85cf1e423ccc28c8dee9d8b03740808e5d1e3e3ca477c8f071c4200f40cf8f3709ea11f479880cb02c20a541478e951d8a08dc34695229e0f397477c8f1f01ba3ca421380eb0bfa13ec784879b10ae130c22d8f069e1303aca144f079e523cc408086b10d56032c063828f00563b14afd868d0e063b7437b8b3c8bfb0374246922f1e2a03742fe878c94f703743c6c5c31e5917f6246922f0926170c79044c582021ac42f686ab080a032c063844100563c6c2628ee9051e57ec75c87031da61a3437b8a7a898b1ae435584c481bb17b421f935e815b0334002863d0c861e3405685fd1e1e028cb1e84b5245e3c543588f0f1ca61ae4002863d0c860334051963d096a48bc2a28e6f2cc21bd40248f0722c23c2406e80c3036a1d62784c6b11ca61ae42a296610dea3c7c77c983f036a3b14066863d0c8a3c2416d82b321ca15f45f640dd800a48bc77285911a36157406e51619e6e3c7428f8e3c9e0f18f432180cd096a1ac44ec8d0d1a2e15f470f8f371e4e38f43c387af036a632c3cb87591e0e322c06b8f17877e030a787c0050c861ae431a85ed0d563c3cc5584050a16174c2434f0f819a001431e864308ea12d49178f0f1e2b) (ReplayFast.packedGroup 6 0x190c040843f080637d4259814f1bbe547c6da846503af2bcc671857d19b1053e05e8ddd037a37ec2b384911a1902f608a9318802302fc00a80051bc201540a7843f01fe004405e97e701ba36f423a8e7715aa390c0d084fb1cea0a0c008935931aa1ac43558e670e061bdc59b40bd8446053c00884750d721aec3558e050a163324c1e9529069254fa008c43f01fe037423a82231cc21ae435598b5017a38142858cc9002102f606e8dbd1cca03bc322863504460a7cc5a82831ce210ac02985ed087e101422d84751cee03fc730823b009213ec56a8e75017a390c73381a102e6440c908815b31aa389c5d0856703a639e20a7c2231cc208ec01f8055009239cc21a814f09f639d40eb8e652b72385407b82050fa65aac713811924e20284c5a83571cc63adca0a420581ee214c2808e770992116c23296131b79075e0a78e7300aa01242f785ed040a03c46de80a1006e046453c814f00aa13ec280935901fa2b5432286bb049a488c21c98d50bb6169c0eb80c31cda0e94166c3bb15cd08161118e6126b2398c07e814f09f639d456a8e73086a08ec01f8055009217bc2f682051b7a028401b810f0232389c0ad94b0840b398c02884fb1cea39cc21a8e61047600fc10292c110c60b34ac18e66859b3984731803f040a07cc12692230872576c738420589f639d40b38e67049a488c21c98d50806390c2808e7708ca068457c414f9ce610d4702814f1b7a03c410282cd02be0584733983d1ce90b361118e6126b2398c028823b007e01243bc879f059a516c72142cda6b2398c02a85ef0bda02a4ae080371c4e043ca5842059ce6053c6de80f11c0a10d41118e61047600fc02a80490d62191431a85ef0d563994adc98b5053e2eb44a78bb531de0814ae08e2702aa0bd41538f0f035239dc73584f50e4e1c0c1da832507124bdc1158e62840b36f49a28aae829f381402a80490bde17b407c80a1006e043c0a7815f02aa05847338e271cea5704220983d1c86101473295b91e1a14da0a7c0550bda17bc02480a1006e043c07c8e051ce6088c730823b0d721aac66580f71cca4d6473181f3029e0a9c1668f072b82390c786885502621e743d187db0faa52ac1028e7104e210e492b950528092156a9488551cd53c360cf962d1ced3c1e9ac86b10d760dc20a7d35900aa17b42f78049014200dc35886b90d76471c0a7812903960dc20a7c63d0c86074c0a797569997584c1118e61047600fc739843519961df442987790f3e01542f685ef0092028401b810f1c0a116c23e9521026a54a4c1e95b90991332e35c85ed0d56014c0278e711c4e10e492b98c08447190c31a82231e0e332c76484872bca0a547354e159cce1ac435585470dee1c0c70a4ccb9996399c11186b10d5613ec73a87030dee3854c578e6a9e0f332c73382230d621aac27a8e750e061bdc70a8ecf8a020d1a70ad5b91679332ea95833d1cd5306623e96128ecf015402486430c6a17b422084f502f6101460c84868447015402486b90bda10fc23a80ff080a088c125952b012e05ec09e4223850639c421580dd1b7a00ec2f78e67044609c4c538217244239941928e6301de39ac1a18e051992057c09b879f2b1d088e7338241050639c421580530bda10fc202845b01ba36f405e84fb1c0a0d1c664815f1cca03bc88140bd8bda10fc202845b01ba36f423a8e770d721aac73a850b15aa390c0d0809d017a1e244309582817f00541118e7a802313ec70285ed080a116c6de80490ece1e8c3c587d5017e02f407780111cca52dcc1e8e668ecf381402a86450c6a51b4b468e271cce495c0b7952d24226354556453788b639cc21a80f70992214c3d0813328da054c0af8e27012e399c92b824731aa2cd2111c0050a6e332c111863d000a1ac42db86430d7217b42c28405087214ec2578f211e5a3ccc79d84910ecd332e11185d9038237f229bc0050d72332c11186ab08ea142c06e8dfd15aa3ce46ec81a11cbd088e2e982228507128c917422389ea13ec76480490c8618d42f785ed090e37f402a80a1006e1ae435d81b9036604a206ac4391d9d0056002801501aa088c0028537091a48bc1418f130b86332ec6f955a8a6f001429b86b908ea1aac79845fd82aa513a29bc00501ba0334024853700ae04640d8936a8a6f001427d848d245e1ae435885410b823b942eb98df162913167568a048447123491785ed1ce2124c24b8e731cf210fc23a80dd080a36f422d96530f12131427d8e751b7a039401d8222898b1ae43558e1481ab005400280d5098a39c42fe85ed0872101422d9417245e016c066863d0c861ae43558e73096a14ac29b8e751c4e10cc66595052a3e367c7214ccb88b6190c31a8dbd090e594c2808789302a38122fec5ed0bfa39c2262c0050c6a17b4262843f08ea037420297150bae2c2458398df31dd17f621f98bb0809131600280cd0c7a190c2fe80d98c7a190c26240d5802a0334002863d0c86101c6658f0d0bfa03542f6843f080a116ca2940d581ba013421580d91b8603a411f80d503623c1a798c5d30a153c1e06e8db91e0e36dc787c15530493c1e06e8db90bda10fc20284fb1ba6554428e84cb16050356074843f01ba01246dd80d51b7250a43ca87a10f5a3cc206acdbb013e08fc074842b02120134066805725f205ac9b5810f023236dcad3815f1b8a)) (q (ReplayFast.packedGroup 6 0x14c70b48e7802203b401d86b10d561c0c4c48005017e11d4c6c81a311d2239c37b894f924e1dfa473c8e71e3523a62f680d491cf090400881a301da00ec2f780532c121de43c4879f293a04dcb46800f064a3a44b2b80b6842b001428080bf842a1ae4355850b002202fc01d80ed034e06647978e5b1dea059456a95f71bf23b6c02684370dee09043bf40bf842a1ae4355850b017e00446e98dd502ca066c6dd8dc915aa57dc6da804d01ce37146e986b10d561c0c21b86f704821dfc471ca6b0f0b63bc5294215800a085421f85ed080a01243c284d311c51e1635c86ab042a142c02b92fb19fa4e143c248e3aab61ac4355935d0e05215631a971488470db40e88368843b18f432285ef048e08ac908835102164e5210ac0bf0022190c31a8487043a08547978dd308ca069c57c8af70bf22bea10ac011043a03d400285ed0c6a02fc3218487080a10e4211809501263b240b288e30a9a218c10a88e7034e066c6e78dbb1b92014c907834310a9239e6ea8f1d007606640298e5b1dea4b04afb82411db5085641e80f511ce085401d84651e3a014c960824104763b6c9c28e92842b17bc6e78053042a2152473caf915ee17e426448e38022087400285ed0c6a02fc3218487080a10e421180951d9218d432184870d621aac47182410476239447387031db6069c232956f15f9239e9c28e7d1d1214741ab8e2891cb36fc9c28dc491c718d4321848711ca17bc471803b129e085610a83431b91239602995531e3a373c4728063034e1b4c49348e382ca03d496087790f96218c98085530de6238cc8995a528563812472cf1d1b9e069c232956e91c72b544728f1d1b9e238c6f848e583ca14742ed81c91b7238f46ee88e3834e31ba10ec0050bda18d405f8643090e101421c842301023b2400880491e4e3c8c6e88f1902ca00ec0d380ed00a6087447289930a3a14644718e391e5207249b548e5848208ec76b93851d19238e28e85191c72074c794421d8236046410e8e56817f004400280dd017e03d407987d31d7a181605080c51dd902fe35c86ab017e142a152c2a51cb6065c70f42a58336069470141399e4e069470d40bf800a037400880bf15aa547cab2845b00b6394c68798d902720a94160885710ce13247918f191c7214742a642c180960b042fd860511ca01e2160c04b1496239c3078078854b181c2ff8a4a8273016c7298d0f31b204e442b88670aa63c8c6fb8f1b0926130a09cc6430c7a016c25980590096394c68798d9027230e403c88e311d2239c66598dc8273394c68785ef282660fc73e8079007e3a1205fc139000a037400880bf270a0b04a9a8063027e043c152955b0de6001406e98d90022529c43085531c763a44027803f04761df2152c0112a6a63640028e4903363cbc7498e3d27f60a92724ce591c8a389401f823b009e264c289851d282e3952160c0bf00220cfc1608e4f03363bd2160c6d32ab504f602b8ed0817f1ac435587032ab604f40088989000a0374c6c82c103363c9c76d8ef5017e09041a180c5051e3a4c05082fd007e37e4153804d277e570a160c13d0022262435886ab0e06001406e98d91cb2395c72582c104822cf4727868d0686392472280c5007e0284ad08dde9c2b48c4ac1413d8022262435886ab0e06001406e98d90bde018caad8e15027a085c14a8e4e827b00444c4800501ba63642f78e150336085c14a8ef48273001406e98d900921ae42f785ed0d56024c048807d0116054c202813d0a1604e4031937f2aee085470a86b10d561c0caad4e158022381470a819b1cb239147818e249c2b3cbc7498f031c793816160819b2ad937be21984c325e615326e6ced707ba3af210ec21d1c7121564a78dd31b7e059442a47858022039c002843f2aa2505c6e68d0f2aa603744a787851ba636e46e78dbf0a3a215611d89928f0b001406e894f0022039c2f6843f080a116c04d96530f121e143be879110aa0a9c0684cfd800a10fcaa894171b9a554c35c86ab0a1603740089385129e33f402a80ff244608b41268def1bf703cc0768dc29bdf343cabc4dcd885610dc78d4d0f82ca055c71d4cfd929e554c6fb8de31b6a37746f8843702ca08ec0768dee99971a346f384931d71332602980511d4131be2329652931305940b18ed8929f00fc01d8dbe90ab08b49468e7c8fab5d3cae147d381ea56ea111c4930f99053e01e803f1c0d02fe35886ab0e0655b4ac58b3c802b33ec67e860719e1004600280bf002200540a78222871310ac71b42238baa088c35886b9037206cc0e0853f282e175cc6c83891dca1ac435c853f1de202f4ac08e3887133b9472c8e551c4a397472b815b2632005cb5742c187123962111c6b10d7206e40e085d50a7e505c77282c1044514de9ac95ae87131bdc72542c18c8a1aec07d8989037e06cc1d285d500aa012435886ab0e061d841d88389067e62ac04b4223ab3247ac2ff85fb1aa5053e00885cf017d0366ad58c7131de181c6374015800a005405f80110b9e036435c86ab0baa142a06cc4fb1bee0364a0b8df1029e14642e18dfa81b362c42eb80d8829f18f432194171be2053c2eb85c30ec237d42598dfb2b3247ac24882058bf6343a0a7d4171be213ec6fb84370a0237e431e85ed040a10141118ddf0bae0b040a78df48447175c6e64205a82e37c427d8df70c7a) (q (ReplayFast.packedGroup 6 0x4b9cb468dc4844718d4002800709ea13ec76486430252121c08584410092090411d823504463714b0c8dc08447001400384f509f63b2406a845b0022594ca4f8271314e39f49ac8de2842b001400384f509f63b2409480d508b6004470f8dd5042a05740768f1d00a610ac11196530172527c6fc800f04e24d64ad398a71cf9088e002800709ea13ec09482151e3a10ac0088dd501da387c0ae803d01aa1e2498087a12c12563ca3682411c7a1f2476d4215800a001c27a81291baa18d427d8ec90c86121c06a845b245e0a0c24694531bf1084e076949b27f22392094c213307e17bca09800501ba001c27d8011025203d43e98e1b1d1a395c9ac983d29363a9476b87a5065251d2094c213307e001406e80d5000e13d427d8ec908b6004410a8e1b1c0604a46ed82230f361e4442b87c503d601d42618d9f0926385a111c005000e13ecb22942931b6385a094c5ef2826001400384fb042a381c06e8e1b042660fc0a780d50882004402486b90d7601540509359307a49c47048e0d02520144117816324ae55f470b4215800a03540088049042a0154050963b24e10856109983f020617bca09800501ba035400384410022012410a92e708fa088c2098e250bde504c002800709f6040c024844125ce084cc1f956101ba395c35d86ab069218f4321816f24ae025c25982451c8e39542498c448827044c9154223802205740028007088237a46ef8df51bc6377411c92571be2014c2138988842b00440ae805700b6104c23a8005000e13d427d8ec908b6004471b8ddd084e088a109c103000a037406a8007088200440248213042a60f497387d300ae38cc23ec01108eb0444915441380221f4c002800709ea3c9cb0a8e38854b10ac9604215800a001c10980d5002205742f7941309f6565c09b87a101ba3bb4a5480108427001400384fb1c210356002800709ea13ec0089537017e60fc7088005000e13d400881a51de902fe002800709ea13ec1528010800f00442f780d5000e085405f8413047e08ec75f941314ae23a205fc215000e08b406a8005017e11d4c6c863d0c8a18d42f785ed0476239c23e84050872278c1a8822b06ae294ca95821328260cf4b784a539c0e38a474481111e11278e2f78c39282639f2473c007046a085406a801111ce004410a800704760354116823f14a6295c037835713c5295eab598af31ca381a529c6450c6a17bc73f976f2a55278e2f7822b054e4d644748e071b7e38a46f1984123ca56ca474d5b72ab5239e039806f045a17bc7048dc11cfa068ca958213064a09c4a3296388f930d5c73e98af1d39104e11d8e90800f001405f8501000e387400895a901aa239c1608005017e11d479180f531b2262472c84131cde374a209c0070022001405f84752b52387479180f511ce00f478d96090f92068c0f540158ef24c04472400781aa001405f847531b2239c160801102ca0dcc003845b0a02005447484130efa264c3e489e31c2e36dca9785191c420724c6281ea93c70b040b2837308261dfc4c9898913c6551c0d18dcf0a3a14646dc81c91bad278e3798dbb318a556a474c0bf000a11d4c6c80d511ce17b4003845b0a0200544748405011e0b0400881650c7a190c7379613018e12cc04c89e3007a26243be8e551bbe1e54af749e382ca385c7018ddb092659143ca879b10c21df442b855313c6181c26348e9858200440b2800508ea294c70d803d13250056002847500221f4cb099586800f001405f8475002223a405f800508ea636406a88e7000e0b04008816506e6005452b841314de1de498088e515f2140470b4af988ea140470d8e03092612446ed81cd1c4129be160801102ca0dcc209807910ae29ba52bc00508ea140423e8e1b1c2e124cb098dda802b02fc002847531b2035447382c10022059401e877900f24c043cf885714ae29bc23e89930efe294c37984c90bfe0052537c00508ea37446e796031bae16d46ec4a578022068c4a7d8a5017123960cc9624882700f401f803b11ca36da160ccc906ae554a003c01102ca001423a80490826253c52984c310a6215c3d088610aa60b0400385011c2e00f4a4d80791caa0134aa995c11be1001e4149609000e103c2fd85851365294e0088165000a11d478c80530a3214747948e390392395c4c485011c3526260cb8a6e929f001423a801111d3038c3e99587014258b2209c1650a9a217441b88e901ea03cc3e98f191d7a104c9ac98d691d315344318def2b9a3c62473c00511d202fa06ac005017e239c06a8011131211d4c6c85ed0a02253c76c8ed71b8a383407a847d007a101421c8ed300a6264c3bc851d0f3e38bca4d8e531c95253e00280bf08ea140452b88e701aa00444c498d914a6253a537c1132b4d253e05f80050a0211d4008894f01ea1f4c2c296131ba1295e35886ab0e0600f470e86f711c5294e00280bf11ce035435886ab0e06013452986f714ae63bc5374a539ba630646fb494f817e0044002877900f21e7c43395831c3a374ca4d8e6f1cb1239e11f824104763abc7678e8081ab02fc008800501aa239c0d185011c19239e00280bf08ea035476c801101da00ec35886ab0e062624c6c88e91da6014c4a789932a9e14642da8edc81ab00444c48005017e11d4c6c88e701aa140470e40d5802203b401d80050bda1bdc06a85010efe) (ReplayFast.packedGroup 6 0x37942fa814f10660ff20a7c1f300de57620a1c00501ce02fc0878df107d2001c2f794131bc617c4021807101c612340a18057029e110c0b7809707fa09144158de5106e57b20a7c043017e17bc003941301ce378c087814300ae12346f8800500e2038c1fb86b90d5613340a78de5048a025c0b484b71bb5053e00283e90be2578caf64143891a039c6f884cd01ce377400283e90be201c40a18df70a3a578c206414381ce0014003806f01c604e46f295ed0bea20fc3f194228273016406c401180da01c4008410f800e038c35886b9100610ec06e84a1021e04e42e2853e8273038c0738007017e00142f794131bc617c4401843b01ba128408784790a2601b4038806f07ee1ae435592571bee14342a68169023204fc43296b3064a1f5c138820a821f016c00283f70d721aac74f80430d621ae429f80d9a5ce29e206ac4a301b902fe05f86ab2d1600141fb80552a3e1ae428740bf80aa010c0509271000e4d642f7941300ba038c35d80bf01aa038415388ad01ba053408780051c4a38a47158e3731c607cc1f494ab15ce03643ee40dd8bda59ca06ac5ef000e504c05f848d094a128c06a9359000a1ac431e86450d76391c7228e251caa57b40f981d10bea20fc3ac83a51ca22b9c3f180c3077e52aa06ac5ef000e504c0508055008649c408780bf091a129425180d526b204e40e880dc8273001471498e32b2217c4abf8d6e81bb028402a804324e212940f2814d03b90366002804103e617c43b481871add035635d800726b2017400280410c8a3aac74a8e5d1c7e3c7c0f983e90be217d4af68d6f107207443b483a5030e32aa05fc007014201540219271018a043c9ac806d00e2038c00280bf01c2123425284a301aa3aac75083e90a3e0046008814481ab043c03681430f5e20ec77495ed000902fe0508055008649c405f810f00da050a05fc007054e028406293590bde504c03787b10fc63a74b278e8480231ebc41d840c800f03cc07a98f11bf63af405080072b223b0a003c0f31bf663c402a857701ea3af40718007028202840f2800507ee1ae431a86ab0a1e141ca8f96130b724b140ee83cf01c1001e02a8043014249c400283f70d721aacc76812b2b26143a002c011000a001c27d84f5017e0374a9b80d51bf60364764845b04261e7c09c946d1b86053c6dc83db06a6372a109c01101b205740028007017e037406a8dfb042a00f42208049042605ec10e8c3905821de421585d11e41085605f8005000e13d427d98bb1d91084e05f80070022079406a85d12a4d053e06a80111b860f746e24139a6021e7c4a740bf842a035409c80bf048208fc7574139842a10d410940bf842a03540a78005000e13d406c801103ca54cc05f800b2b9102fe05f80d9000a001c0a78011042a18d427a84fb1d92190c243815d01aa116c0f2822313123c3c1a383892ab902fe0a78635000a001c27a84fb1d92190c243801101b2057401e80d508b602fc09c81a51ca610d4761958b1c7a08fc264804f25e1085606a814f000a001c27a84fb1d92004406c815d007a116c16c8475086a08542aa81a5282e562c16092f488eb035400380050c7a19142f7822d18721d9cb96822a842b0854aad43899ca638b21a3c03d086a1a3426488530f4257d216cc215000e001427a84fb002204e4aad42238022001400384f509f604e40a786351d92190c24380d902ba26247878e571ca638e210ac55d000d084e00880d51b99053e06a801101ea03cc75e40d9800a001c06c81298aaa505a06cc01101aa001400384fb1c1603cc27a8ec908b6190c31a8e1701b2121c70d8427025213244298213017e394c7088e0102ae0f74706823f2c12634c0a74213800a001c27d801101aa382c1ee8e0d1c461becaad412981aa001400384fb0d1a382a06cc005000e13ec27a8ec90252383426980d882530354002800709f6382c1ee801081b30354002800709f6382c06e8db7002213d4a9b84410092191431a817b242238242fa80d91bb60154975952d0496381c13b8aac81b3001400384fb088205ec02492111c1217d46db801109ea54dc06a8e0b1d92116c31e8645019a594c15882d90f1225bc3ef80972956092c0f98e0681ab001400384f509f63b2422080490c8618d409484870216036410a8e1701aa090411a8e0d2c32382206ac01101b2001400384fb042638340b181291b6e03b401d84f51d92035422d96090f120f64b2988e51c26376c0e58e02842700440948005000e13ec06c8db701da00ec220863509ea3b2432184870216035422d8049307a4b9c6ed80570096016cb298e011c2e1e240ab948481b3001400384fb0252004435d86ab042603b40738db5307a0d1c1a48dc51b7e0ca42ae80d88427035410987890f4200440ae8137064a50ec31a8005000e13d427d8ec90c8604a424385d10abe157496498be842b0014003863509ea13ec7648643025262ec2434213800a001c27a84fb1d9204a423a82131b9e2154917421388ea088c008815d042a001400384410c6a13d427d8ec90c8604a424380d508b60124109965301720264004800f2b4e58541c4805724ae49c40908e5487130e241418ddc88eb014c008815d007a18d4002800709ea13ec76486430252121c08580d508b61104024842b04463c3c3bc95a70f3e003c09b80b9064a36e4a1d80571b7e)))) (q (q (ReplayFast.packedGroup 6 0xe264d58591135d0d1e2f2889b0fce4d9216cc215012e01142c682d902a25ff216cc347042a025c2c69719058f0b1c16c4347842a025c2c6971929a20b1c5214345950e17e453b432394c616544f242d993ee16544ee42c7858e16442c789f0858f28742c989d48583011402485550a11088e36c83132f7908562c6971900aa016c10a822313ea47dc1e7821c8447016c2c69719042a01641e7924d1442163c522421f80b2015c35e86b306e1087602c80550c9218fc16f4215842a087410f89d90b22278210fc5950b2627e210ec05b00b2015c2c686f10a8a1af41e78370842b016c02c80550b1a1a14b4783cf05bd084e21c83ea82870384017802d2eca106a09cc19106464fd206ec03b009a55d206cc0eb2c9902fe27684fd0d7d01762ff8ae6803300648c784932319006624b84952315004600380191c4e00141fb86b90d5602fc00c8011000e389c00283f70c8618d471c80eb1bba584c24085cf1c81006600283f70d721aac00c805d017f173405f40cf804a04fa02ec05d019e035610e8004819f017400c800507ee1ae435585c90a19017600c801100ba18d4321800507ee038c067802b2712031a067c171000a0fdc32186bb0c6a17bc3558139027e0364a098345051e4e24b7d405d8032004432286bb00ba06d4051811b2bee0e740ca405d803205c400880e3000a0fdc358863d0c861ae42f686ab00ba04e406780d9049a050c28385b7096a14fc2108ee501aa03740758f22828700141fb86430c6a13dc2ad84812c0a031a06ecdf70baa37f206cd59b1bce03ac75e40d580e202f2067cddf01d6395a02ec0e3002200ac06386350c8600141fb93888033004400380e3000a17bc0a180070022085472181150032038c015805d1cca03a46f0800501aa39c41f480c708b601b4038821280bb00ac0628e6a8033001c72180110086038c2f781391bc203a404f8e652826398402e801900b6200c21d80d901b901762f78139058e076200cc005000e39c41f4805d00de010473198d503e600643b488410fba57b4067821e842b0044003800507ee17bc10a8e990272016402d8de101d23994a098a6131aa292a10ac005000e004410a8e732d16046c10ec3f7267d085600380eb01ee378473281cb1e0d084e1fc94a51055050e73980eb01ee378473280a126b2504c73194ad1cc104e602185ef0bda4cda06ec6b10d7204e42a04011802203bc07280f1000e00141fb86430c6a037410981430ba6200c2e285b91c4e37847328e711cee39e49ac851f08ce63542448cdc828703c400381428427050c35886b90ba616e46f080d50a89050e73985d51e59037600880f1000e1ac435c81430a8214fc2ce80dd0f1a39ca0a1c01101de0394003800507ee1ae435581430426088c160821d042a389a160c0051cea37dc75f85c10b9a4d647728f2f1d4e119c66e4223800a0fdc3218635091217342e58e7a843b03bc072800700da01c4002821d1bc23994738935907d21474c6a85610821087600283f70d721aac10ac5cd0a0d084e00880ef01ca03c40038e731bea14dc75e4187800a0fdcab34143802203940788071000a0fdc35c85ed0d56200c2108e391bea3c8c2558f290416084c72b4011800e36f40088dcf0286374407581871b69050e2e98142830f00446e78187000e36f403882150baa376210ac00507ee375c6dc86b90d56374c1058dbb04272b54286420b8a3602f20c3c0071b7a00141fb86b90d5614ac2db85068287200c09cc43b2aa1004600880071b7a00141fb86b90d56043c2e4850e821f56d400240119b72001c6de80110a3e147409c8dd6802300141f48db9021e37440758db515aa36ec08a81431bae12440084143800e36f403680050b6e3754b4081398b7a374a087c0071b7a036e2e6800507ee1ae435580bf8ba6141a003c071000a03b40738007017e561c6da93591b8203546e783e90bea036c6dc810f1b76045409c84110fee555a09cc0d51b9e147c28e8dd70b72374a087c00501aa373c1f48ad5039a36dc6eb851f2aaa1e1a06dc0ed017e001cac380e71b6a4d646e080d51b9e17d408780552b82036a087c005008e043c52440db817e03b406d8dc8821f17c46df40db821e011409e80bf01da001c0738db526b23704ac380d51b9e17d400298af1b7e17c40e886b10c7a191435d8dcb074a2b9c0e980db0eb23c5c608410f81da02fc6dd800701ce36d49ac8dc12b0e03546e785f500aa00146e498af1b7e17c40878a49029a49c2087c0bf01da001c0738db526b237046df81f3000a561c6db8113032e03546e785f507d201740388041013200643b688410f76074caf684110312163c6eb40bf800e03d405f86050fa502fe2f780072826039c00286b10d5602fc6f185f1021e37c40a181391bee082c02c82c704260d5c3818de9030e1bdc695840b02a23552109cdf71be207940028ddd28f2376ca8f81d88417039c05f8139021e37c400280070bde504c6f185f100e201bc0718de50bea061c1058617112a1f44c6682712d4d082e126863d0c8a1bcc6fe98cd06061bd416f83d10ec5061e6fb86b10d561c0c6f486f71b1904e607380bf021e37c400280070bde504c6f185f10086038c2218187027237942fa8a4b01b1061e221800501ce02fc0878df107d2001c2f794131bc617c4021807101c6015c0b78097048a) (q (ReplayFast.packedGroup 6 0x11e636c94ca868f11e4489832312d200e404380850106022453183470086293c2fb89b5247e161c252866523c20bfc4a289e509aa0b9c05a84bd1f2917de1a3951288f30c8c23c89730646181c4b844798bee179459e864f0ce628dc3868925068e544c91f89c50cca1124b72895287a31c34318434780721d743dd42238cb60d1a01cc223115a00e2111c03907a223a436e88f911ba236447087eb23a61dd41de8905149e088c41c89a508f209644a6889f2daa2472111c90511d20c8c0418087060600e41e8804724f62534be18223131d241647483230106021c181803907a2011c3038905134649ec4a297c30446261a482c3d111d2181c1de86dd11f223843ba88d923a623743f580392f2a261c23c89452da6244a47cd7b907a123a659e8a550bf229b2111c3a9044520e636e83d1134a1f244c7403990720c8c0418043008e021c01c830321de23a47c1403980722a0417483d0907300e454083d105d220e401c83230106011c0248087060661e452d4839907223a601c8a8107a21cdc1918083008a012404383030ec60ba447495d3101e285c51e85b50b224142474c03915020f4417483bd0e6e1d8c022804911d2068c1f188212366498437195d3142d23a601c892c91cb1194896483980722a041e883230106010c024808706060ba47c887d38be2296a3e4c309287d0f461e8832312d21b064b88607267225ca23cc3230106021c1d683032e350f4619189710646256c01c897712d21c2c04280830086011c04380890cde193c4c4896707a2080c49d866511de1b041d5830308f11b0619180830112021c04288ef0cca259c4b485e529d6568c4af824f04c618c44ae43d18646020c0438303064600e44bb8967131219bc04280830086011c043808907a224ec332927b11de11e614f895d049e53921e8c32312d2011c176860721de1d844b94389808a01242f8904a858f0c8c0418043008e021c333826306060a7a160c3bf11d100e60228043007200840238049011211e416088390712142416383d1090612ec26585d10b72438c20c90f91f7e41c48c9815d233a08ec07695fc87a30e2423c880f11ca271430389b487130b0441c847911ca19bc2c288f9135e26ac1c486e325790b0623c86d1058216144e287c913690b0636886c111ca0b041e89890858f010c024838923da0b1a1e8c8e5118e46cc3e9860707a25f8a3e9c8e50cde28448478a3688f3239423c87d30d825fa4c4e894e8fa711e447286510cde24143e989412fd2253e2bf890a92831b0c4a78a36920b20e44fb85790e3d11e6482894111ca19bc3e9890529a211e24a0c8c723660c8c4b397bf146d241646391b30646011402495d30e0e203c26b8577120a259c4fb86e32f71241646392ab119e1fac472866f064611243e9857312c624140be81852fda26744a0826324dd23964b7832312e219f447286d9107228243e98a3093130c8c02280490dba1b8c4b995d312c52396472896f808a01244c78a4f0cae26244b786dd0dc62cf4ae98a0893130c8c1de897092df1b2c19189710cfa4e5a474c25918e9239647283230106021c4e1894d0606011c52786c90c0a0c8c4b8920526a22692472c32311d225c452786c9268e269418a988505ca0ef447248e9864625c44c7825123b20b94b638a4e91cf1b0c365899091cb0dcc6c84855a5d21d12255d13108c63e72191c8e5064612ac46c877110aa0c8c52d44ab810e02140418089042a12ac9668a72864723a40248323008a574c527865111ce253e9a7871e91d30c8c02480452ba62154473c087010a020c04482150956231c8d992cd0956280cc228a6691cb0c8c456c587101d226e0278f0e90ab0c8c25580450092574c40785770b0a161c9d68a3d142e272c224938d0cea29ca420c3bb299120e6022804909be15542864323864617dc52785ff149117de30385fb14cd0c8e19184ab0e16011402488390aee161c51b8a8d08924a1432e89eb1082284426f85550b3a143453686a70d82179c33a87190a7662741db8407119e224c44c85f7049e5c82420c6e309b216449ce86c914a920e61608a11064612ac59e8a370cde11249c6857b12491f4e224857927190c8e25580450086011c0248323138a16143e98a54864712ac41c8323136920fe8d9908e86471cdc0428083008a010c01c80210092021c04485850a12120c16084bb0ba216e42658a4f13fa10641918fbf21c641c48c9919d02ba03b430995fc907312ac0228043008e01243e485850fa7142424182c10ba216e426592d9058f1cdc16347c98bf626f23d2c7a515211d9e28485d1090512ae25587670f772a4454387a5810a020c04380890c0e298a3b3c4ab0ece290a3c6c5e526191d9e2558049008a574c50e84d9101e1c1c2bb85850b0e1af449a89cf15321d9c3b6c77311a24fb23b3c4ab2ff25c04acf89a88c0b195c3288a4e8ac316c42e38750895712acb8c85b5116912ae25597188a6f011402486d9310a12de35e850e8957011402485090b7622d2252c045009211f635386b30a1d11d681c8f7d21210d167ac902f0332409216cc09b01ca38d4c204215842a025c16c858d2e320d1452f42d9842a025c16c94d101be00842c683d1083a12c423a847d0b2263bc515447d941211e650185ff142111d6375880f0aba1b441f5c5cb0df90f464fe85911449) (ReplayFast.packedGroup 6 0x3fca3840498cce0994060829e808f056c0a24045a2825bec7de4043902e4b543b988d30ae6188438f4039a18a3f4c24990c28043006402b931a803f2bf42be8cea80370104231842d27150066191801b12d2006c19186c10031006e15480190c0a4ce400d801f167a615c48e81851461007e00f801b80324ce400d89a5134e181c4d1401f85d20ee415482590032181400f871f0e3615dc34b981723ea20841ef83730a6d007e00c88c711a647d43ba838f07be0c1c1b9988480370aa400c86d900720c8c0428083008a011c0438089062a479cc4283a706e64cbc00d897d12b224d432f82e504a2290c2be8a630d921c8446788d30fd61dd413f827b30220e2200dc0190dde1b64022804723ce0e9c1548709064602140418087011253d400d88ef11d6247447f890b04a219cc22586a11225006e2d380210086006418a86ef29ea09d41e38323003e021cb82822b06e206c400d4043803209d437783230db2011402391e7074e4cbc02180491ee6612c2e785d50a11008604480210dde53d4a688419003209d419186d9008a011c8f383a7265e010c02481e705563e447aa8dc31f2606949d883e9084a3e647ce84e90b963e5c2d38f952d5e3e6a155c1e50dde53d413a83c70646007c043822b003509d600c86d9008a011c8f383a706465884318894c8037006c041832301c2006436c8045008e479c1d3932f04ea0aac0d190b11fa20adc85542c78ebe612a155cfc3208a0adc824427580320c8c36c8045008e479c1d3932f062a62141b982a90e1225c44b0893b12ce19c4225857d110a233c46989690eea493c1f28275034640fa154c347055100661a3801905532a0452d85f914e5006600c82a9136a006415489c30646257c1748083010e0c0c3d280470092181cc3c875f13890aa61918083010e0c0c3d2804700920aa4155894d12762514174860730f21d7c4a942ab8646020c04383030f4a011c02482ab12e225a4b10860730f21d7c4b942ab8ece0aac33986cb0f4a010c02494832cba231cb6484bb23ea122caef89a3056b0f342d391aa85570aa41918083010e0c0c3b38347008e293cb1083b521d90aa61918083010e0c0c1a382c711d100661548925003227a43d2875f13d6181c4f242a98646020c0218049010e0aa4155830309550aae492801913d20c8c17489608553249400c89e90646258417480830646021c18189250106022422d84d52271006619182a912e212f4338834712ee111c0418089124a116c26a8767003e011c04380190b1a0d4415a88cf10961264155822b12da17d48744351924a0c8c00f80210092021c044822b083625b488285f523150ad632e948085570c8c155401986460aa44b884bd01060224492845b09aa006c070801f00420124043822b083625b400c82b506a2125c2fa910886a30c8c1548971097a020c044892508b6135400d80e10bea3f8a15ac323008e43d4155c5f112d10aa63d28767068e0aa454086cb05560ad41a887d30b3e2824c138a308fa7020c044892508b6135400d832301c2010c0108049083600642318f4b09223d121a8c7a5124a0c8c00f8021010e022424a8493056e169c115841b220d0ad615482ab068e2a0432e87a50ece010c02496c5134a0ad424a85a7079a3ebc231917a856b006c0418323124a038415a83cd0f490ad602180491ff6118c7a142ab868e0aa4540865d0ece1b2c384867f01060224492845b09aa1e9400d832301c2021c15a8df306a24b7c46788c72ed25f9418189a51fd60f1c1558ffc856b0aa41a38a810cba1d9c365870901060224492845b09aa1f4c15982b5101e5f44463989d1461203e1918083010e0c0c75d47d3868e2a0432e80830112249422d84d50f4a1d9c02280432d8a26941e6891d1f56460c832857f034646042e790d48553020c044892508b613543d2801b0646038402384bd05521f4c7458e8f1fba203c1e990f2901f194c15982b525725f4445347d3901e0d1c3e9480f8646020c024808706060ba489642a98ca61d9c38486cb05521c6a1a8c0430092401c2338f46855312f4329867f01060224492845b09aa006c19180e10ece007c04388cf118e225c34783511be65f44154822b1fc50d4625e8653008a011c15982ad05625f447518f051c323a2c1a883291da91e9601c8a87124a27c449688c7255600e43d28577148660b441c47a58072203c3d2492d80722a1c1a38a9929061d9a492c03928be2a1c1a38a99064625f43b39483118e47d4aef89a9078a517c01c8925139e2a1c3b38a5f00720c8c4be83471532520c46391f52bbe26a446792ab0fd6011402486072da22a444ac82630e0e24d426b86bd14864e84b80492580721d9c191897d068e2a645439483118e47d4aef89a9119e1fac0428083010e02241638a632da22562482c329214523e637391de91cf1bbca7a47678072265ca2f89830036020c19180e1131e256c1748087060600e44cb80210112169c3b38fed2286125c20d91348ecf0d1c4ca8039132e011402180490ebe239c47c85850ecd23e64c1898f0646256c1748083010e0c0c1a389950ca2010c02480891302135425e912d1f2a119c64c48e987625c6a456c4d90ae520e6a688a1c8f771bbc1e393228c630c8cb1082e9127517de3968665075d129636693d6868f22b41a340198032401c80484912009))) (q (ReplayFast.packedGroup 6 0x2714a688b170db60c6c36789a529e2351c4e792a50e761a74348869b077a2fec1e189cb075226ca4e7c57b2cee33724e5c17d076e4c3c2b7886d0ffa2624133822903fa4d34c4a49c58e761b8c37094d11abe0ef45fd940f02fa351c58b89718d221a6c2be89709387191449d8315261e265a4e0c71f0e3a186c34892bc937704ac28549b3a9a231424d0c86f10e64b5449a498d862653824c5c3cd27792506072974f128125ae1df9402929311242bd856c9287061444f49158d460e42471c2550cde0bb4be296e0911b222c246859329a25b9a445c88b111a163c4718911a9a2356a471d4d11187181c6a8488d9116517c69886071a4d222e2c6949528be222c2c7875f1a65222e3af8889a9a23572443c3b911892126224989d0af253e2421c1850afa210a423c2432ea9210eb9d92d50086234c4e7469993121afa247c69904b21c24328867305d21c7c46788c711a61fd444b889923ea1dd4b3782bb2f265cec1f183df01d6123c11a9748884703341ef82b906e6086c21144538e1a608a1fac45307e91ffe01a87bd93120fd209ec655027911be224938c86630cc4471846f0f7a293448d87ff0afa60aa3ffc03f0082195c4e247ef8cea423a3f6c58f25791ef632887bd110e231c4e589110f7f15f438f47bd84fa4f4c8d9866d0f7a423c3df47bd8f7a1efe4448a5c8f7b46cc020800525220eec2fc89a129d227ea3c2c03b007e0bb413c446f88de0cc23a3c10509a91c1601d803f1f0e3e2428e8f648b1715fc1ca44ab887e1352237c88914450e561dd925f11b2474c3b8871d0d2e230a198c27d06621e141ca8761247e199425585f912850e56237855d0ec259dc367858b149a161caf48705111a211c1ca4705808247244c685f38dfa1c1419f94908b1700ec01f82ed04f21fb442385f90cc200ec0208a2327e62442237d677138217e44d94395807601044e0891b145e19849f9433184fa29642fc8a7e84fb28a413e89c314e20cc4a7589bb0af62452198c9c314e209f42bb833113160ea42568ae7122a25240c2857b1376544c3ae8a7514ca0eecb9343318e8e09f44e18a71007e00f41ca8331122a15ec1bc89bb2cee29aa1cac7ff1116291c1ca864f14c909f613e8914872b00fc02086cd0be50a062c384ac84fb00ec01e827d0c4618841408ae7030a06bc3de92ab23ea15cc3518394850309f414089490cb6291a140c27d0c42186c1408a75271a28044e18a71008200149f8428193865e74538427d84fa1a5401d8041050226ec224846f1086212495587ef0ae65fe40be8ae70b16262c3a3c6cd148d162e4e18a71007e0ea4b85831512920e8c12791ce85031a444e18a7129d6162ca898a470d9a1b144c58a6b075212b43ad8ae71292299453a82550cde539213ec03b007e010401e8281035e09f43df428193ba279c140945f14e90a060be818515ce270c538803b007e503c950926f29a225ac1d5824f140219f41de894905021b8c2c897c10e8d27764ee982d29a228024eec03f008221bc13ec88b04f927562be871f246e60b24e7c6950e39222632b934b1112272a4e1ca291386010401f9665148d272e01f8041138b1b242f949c38afa245213ec5f3148d04f601d803f04f9006600c813c937b006497549b5803257024d7c01925d926ae00c8d80935300648f149a780324db24d2c0192f09134600c84d09347006497c499d803259fa18bc019062d265e00c93a889cb0064272499580324d722b2c0190ac9228e00c88a29323006494a498f803249f24c4c019253d261e00c9210806f006401b40978032025a4acc67d12b123964c388e5226e118c89748e588ce23924c3cf991f2a11847c84983930615fc2bd82e51819260e2bf857b174d260688d911909263fa24bec397076125de38997c692e7492493a97f0815700640554971a5b615ba4b7d251312125b6341822a92d3006422192d692cf056c28e84931bdd0afe1dc82be92c71694a0e492d8ce624b24b0c0ed1d0d257e2c7923492bb1c24b8146a18e121a824adc03f3101256637196b892a70ee4995494f8e1a61a213ac4bd04e9253638a93b481b3013406c44a98d0a12a2006c15500190b1e37382c692971624b3449458cde611a4a0c0e5308124ee36c93b086971b641a5455789be155a49ac70f2e2524b632a96ca898319c426049258e1a5d9a48ec65527b9244e86c973c92170104afe48ff80b256fa477c6ad2d3523ae329974680375d3caf9400d822204c2004c463001a1e2405c80090026006a474c6d924590a36146969490770554088851f081a562241cd0d307b2451a40bc77123a60c24a408623071d203e37196be8fab0ea41e147d3a44a02fa2a0c6a70d5a15022abc05b00ae155c37485408df305940b186f88f4b0ecc1da839906931b641a4476786261bc49f0401580760052360c0e70fa918c65988607167d181600f8b431b0e15ec683401f803e15fc2bc8b24881b1e5c41d80d30026103229bc03b01e21dea149d6b3018e0a4c05244ab94fe19944a5448b8de21acc3539417083e10f4283438989be1ba4990435181be1a1499843478dba1b846bd43238da2142a155c03d00763d42154c4d90b1e15f4a7b4275888e19c424c40ff89aa10fc28440c18dd21b4499340898caa0944173827a810f00bc0198194810b021486e83d7219902161ee98368107) (q (ReplayFast.packedGroup 6 0x367a6d2cdbf1b7924168158905215936669a595dd18d5363e6cc8da51b1d31d60298051009a3f825dbcc751b9d2aae0298aaa8cd3181c5db43ed87ee00141f686689ba7430485285051ee931d60798c749b9f31d407b80ef1ef5373601e803f00763d4a6c6c6090c2218046c644b78d5e12da6e5c63b30f52a1e1e981e081f303e40508a868e9703e405080e10e9661fa5c9c2e905da2e4a6e2c4b108ae10726e1c0f52ee5370624b915297cb03cc5f24b6b96d62f926dfc3dd07b641526ded04907b2411a6ddc3f7000a0a6414483ed0c9536e63a4947296d703dc5b5442b886210ac8954db78d1a42b26dac03f0be210c4aa14d9f9ee2429c07880089b23016412280969b03072484c4d519aa240cc1f490349aab03c4072901497df03d45f74d51a06e3d448198fc1013610b4a4c4cfd885a0ff2665c6130c16180c6c645058be21412523c055148d33260718c3900aa025a655c1f331e9326608a95ce991f3d5c1ec8f5a98eb31d407680f51f2931d67b980f1216931164c891f6975b2eb47e880e51ee530e661c8c4501e203ac79f4c459ef603947eb4c3981da03d40738f46983344341ec91208b03159c2c0474b8ec61d343a581dc9283055c4a04bef81ce40525f2d42d284e3faa5d9c5a717630f4c0ef4baf849209341a44bad81da039c7a04bab85da0ba45a7410d815204325aac2e916a92d2e17682e916952e7e1748b4897272d545a48b4f16f31b0c4244b6b81d23f5a5afc2ed0e312d4602d8439012d2be61c18762955701347e54a9981d203bc79f4a91a7261064546c3f30a1d2a1ebc780e0927b0bb4174893c854b014c1524a81813e062253fc6ef06260da253bc78714eb501ca364a7380824e2a538c7a92b650cee36c833b0d7d29be11f8241046a43ea536d0ff0462445241dc2412ee10d167b583448eb7109c248883a8ea7056ca2547018b0e1d6c37386cf0e5a1cc431986650ea61d442de870107060f1c1d74a6b9fda124c89a4a67af421254248901094cb10b40044a63880200da19ac3352419298626c9381305925364d7894c866f1b6419b49bd80aa26f243ac24905160c12009c58110ee21d441787b507f2004c0c44a5f8d5e1af428344b38c8618f42594a5d82be0ca4b234001809e0b7406980010edd296e23b963d005e552252cc165260d1e0e3848782901f0c24365880e94af1b649db49c1a732231c4e04a55b11e4a22529c68d28dd293e97083e102ae05942914a4d897a323a524c6350e59200636785870aba2002523c0fd012d290ec438194947b19bcbfa4a37946e3eec7b0819f1edd28de51b90a1035240a251bc19d034241ba49ac05700b20d9a344c86f10e621143f592d508da433c3448934946319cc338866d17dd28be26784cd012d28ae31c863300aa016c25c4a298b22164c5814a259f4e417c0d190d094471ba49724a1d832a542a501c63b0c66633a4fec041007e00ec7c249f7830a5af24f8d6052c0e06521e8c2550cc20f424a3c6d9062a0ea48e54719928e2dac1e287188dff1bac37f47198e322dac4a3ca0313ee2eca38cc71913e22ebc36186c717622d7c1d4894693e32e7c4f88aab14062eccb3b8b79175a15ec224866f271a27f24f8c71931e62d7c4d3c55d0da51c664f88baf1556280c5d98719134e1b3c1de8b51134a2874a0794f111b205f45cf84d724fe5c045114a1d94062ecca688b93173e1fbc5d549a79556269c5d8471993e22ebc5558a03176628745d88b9f0afa2eac9ea8718943b28743678b9f1556280c5d994f109ae53445c986e30b221d0c46c927f1292288eb3b8b78943b18d4a2649a794062ecca688b93142e2e7a4a3ca0317661b7418d89470786475c1cf8b5102fa19f41de97b911c21dd450e86d92cd6269c5c98b9f0aee5f8250ec6f315562d7c1bc914507c222e4906965f1f46416a50bc57d311928468e381d8941351fc91089e6940752fc3af8baf13e327c45d646ff8db20e0c37f4a0184b20efc1c949f793fa2e7c5d6866f13ee423a4fed4d1172527de46c927f13ed27ee184838e93ef4a2455549f18bfe2eaa4f5c2e110a927a635f850707ee00124f3c31307060d2222fc66f04aa0bb41dd947b11c6510c453845e93cb0954a1e49dd885e0ff24e7d41d079e19244e5c99104525b0a4e2d399118d270e1dd925f23aa4dea4d9c6750cde4f324b8c33d042124463789416911303c4b174739822a0622211c2ed05ca2f9215dc6dd0dc61b8444494d1134a281415d8d5f0d9e53c4211869d932e49ba211c6e10dc61b7444494d10576357c58b8d47139e1d842c389c485771b8c37094d1078a0c6c4d2869d0e2a1b6c348869b0846098c9d58b17074a26cc6a3817d0afa25c42c988490e3a1ce46888cdd119e231ca5a87f5255624445fd857305d25b0431782bb06e6086cc4a44238dc21b8ca6883c50d3a0c6c36d8691172a4e7c46788c711a61fd48d987751386503c5fd867d30e20b943a281e508465f5a4e1c69129a21b843718b95273e233c3fa86db0dba1a744e183c50e2e222434d817d1a8e2c5c1da89710b262124a3f87391a22337410d96fd26522fea4e1d4d1078a0c6c4449353073e490c1e196cf03222fec5ca89c3162e61c4b95813f0346416a4e2c6dd0dc61b8444486cf0d3a1cc41cb91868d3b1b8c37094d1077a1a74a078bfa8d3b1b8437186dd1112) (ReplayFast.packedGroup 6 0x11cc85e4a6794ce465cbd04dbb81d603dc7f64db9a8ae076a6d5c5850bbd367e2ad985a9b3303bc07891389b1b17dc36a83b08bef17dc1d84d518ca2194c57f4cf79a6a112c6be4bad8ca259e4c484a9995322eb2678c49720252b1656290b48013169c00494949997039c0768f4c9993068c7ce4c8f832e427261ec6670512192a60cd0bd07b24452457c8af08ea066c0d38f4e953303cc54c4be5a1fa17d489a4bb18c6660325b5cbe516d52e4e03f8c4292171b3c9f248238d9e1cc200fc4fd003d1d6614796fa8e934b0c0c4460585d259ba23ac90b08e911fe1d083b288e7414c0cb909885930b241b34009a8be002219bd11d215e069c7c6431988a2083e3318486823b53bc19b8c188013002408e95e5041e13b42dd847308fe5984051811b096e0652107c5bb08fe047410785d5063111fe2ea85bb00120474af28bb087db0c54c17420f8b8e03543ae85bb023a1744004871307660ed418a83ed0c0a30f41cd820f08fe1d62107c7130c6618fc3a4820e8c0b1d7400483b30b765c121f6c75d00120ecc2dd811d2db25c1208ec605023a0fb427685bb31050fb62ae85c70baa208c2e3875d0b76156c004871307662e4c3a4847d07da0e6cb824b938012157408e86d90b761d742e380d507660c542ea83cd0e2661fc94d86bf0c82135c1d0817d05320bf46c78b9305470a8c64781a7034a3d5208ec55d0e26332427b8175027e04742ea8ccb0dde02fa665d5312ab518162e385d10b761812664c5c70baa00243ae83b50aba208e4118298991f3e640d1904e98d718d43218480989318d432184889887263c53182ac987b0e5c1d94bb38626487a555c04f15552b167ca81a320992a1e1ed914c948f07dc4b6428585220a12485c8af204e06647af40098b8e0022482c1631215007e05f8339003d00262dd80090d025e8a3a7cf7b035243823a6d5a51cd514ae29584b28e973d740d3906c8013157400442a3a172354481540f98c6a191415140098b761754482800901f213f46b184ed02ea11cc389874f0e9a1d2c14d82a10dde047a150c6350c8a0a8208fc175023e519c05f474da41e02a456a897d04c648a43a6893a92fb046c0ca49058ab6175407c84ed02ea11cc3a78a4705ee0f4c81d474f81f213b44828473b106018a202d65b018d03e620280f912fa17543a740f981aa1c4cb0980f9238e1d2423e847329191d3ebd1874f03bd28c623296928eb311f43ac497d80121754202831986325e8a482c5d5150d0c6605186410e921d3c07c81e102420c640ca4823904641740d281a71eb1208e7bb970d205d10162e884050c0b523cbd144058baa1d740048405053112de1e681e0880b363c82e86050afe0cce30385ff19e100262dd800885332cacaa2410d887a107a00fc17526ed00263ae8009003e13b4c41401f8abe04fc90783b1023a0f34bbc400981aa002414c801f080a0ccc1d380d50ab61c4c25b8db9021912de36c85d508fa143c07c8bb3014657e2202c5d10e260ec445c86ef253a5c1418d863f28ae083ea398480803f002414a820d0ab6002406a87130762007c27584f9021a1d248ee410d851211fc6dd401f80120ec414a8299051e5c142ad841f08fa03e425b80d50baa174408680a30eb218fc24080c701c6007c107868d066f0f741ed9148841f410c60c8ccb2eea36940d28d9e803f53bc346801e83af1184485401fa16642ec7e88905092e30f2004c0090abe007c0eb833d041d0a5e3338486841f5e8c31b932c83af0ec41c58263253a092c0eb401f80120dcc06a85d50ab617442af871305c24b24126828b05221b641d3833308f21bbcb8c8a47199237345489473090636341078bb309c6035438995f92fb200b404c896d18ea33dc5188d8f052e1a3c00f88a8852f363c665829716562cbc57582bf15890a5e7bf81e70ef21dbc3c895f3052e3f147e394d31e790a5e0d181a51e91083e2418cf71b1e0f94411801f8ee2577400f871e841b0c4c1a4400987a600220ebc633053d00260eb84eb01aa11e400497050761075e00484b708fa1d6432083a507620d24106820f12da0da2004c55b001218cc14b8667235625f41cb8349010e101425b400981aa323c25b847d00120436389897d0e9e0e5c1a483372d0657e2004cc8f08fa174425b85d50ab6157c13887130eb2107c320866b0d060434145834905c2151c81d81c51886120c67b8d8f0012520c6cc40099b1e30e42418cf7119e233444b88830d1e075c25e8c3d001215fc0f38c4907b23eb2624cff320b236ac7d04c3d8a0a31220ebcc39090630f40048fad03ce0f640eb8ff320b23e848ab84931b55075e0eb91bb0c09310e2418d8f18861b0c36486cb18d5310e67b8d8f3122233c46988970eea1a3c1f28dbd097a310c2bc854b1609310e81c90df21520ca46214dbd987a0de400f90df19e930f62828c3c821b11f425b80d5053e04341d3922d06d104361d88337041e5bbcafc810d012d323e27580d50e26323c1cc86ef28e535460d48f72991f035423c83b098d329c43ce4c6798ce0f5c1ee90da98cf449c1ec90ba96ab0bb45aa43878cde0e1a3dec3c727f91e363c688128a0b31a43038c66855b1ef401b427384e60ab416c40099b1a410c6658d511b3e323c00490570a0a4102004c3d902c600248314d9f82ba48ac0058dc29aa3374c6a883770652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c46c927f0ee20bcc2fc97d319410bce3df8c8c82ff05fc179855d08120f3c7a385950cf635e420597eb101e3c5c62f44098b2a1b8c70b97f111b249fcbe98c0908ea1b4c62f42f39d42347a0bfc3870ca23a2437983310dc63d242ca926d29da236c46c88e10d2a1b2c42c87710eea530c1dd881111aa293c0bf819b0c5e0f841f1823d06fe573c52982f310121494516840925813d267448d1d07764d0c68d4f478afa22ea7a2c65117d64a1c5fc469f8b1e1b0c34f47ed8fda19443378f4311b21dc43df95dd194d3d0e847926d19191fb664887ed19493d069a594c30afa328279fc6c3142d3cf6328866f24c24e5c46c86972a753cce371857d030a16448ff4f318b1e3b42797c65124c20b0446c877129893c8e3038d769e3f13640c2858f0c5a3b4278dc6c31b0a15f478cd2db2fa528460318a108fdb1b8c33d87ec9e2f1b94a3f985f29793c4e89f913b0a3244ca787c3cd0dde269418d92a523ba4c3c4c44f0d8b1e3db234ec31b261e269434e86d92ef11a7e2be92db0d3d245648a97328d3f06142be869f0c4215c2783c4d90b1e3c1c8ed49bb89ae26ec196469f8e36231c95581850afa15c42b7862f0d461a7a784c57d091f0ee42474a01877e2802783c7732f993c1617e8ec7125922c6c2488b124d53c0e225924530593bd610c82669dbb236493f8edb8aea3b660be926e94f703ac53d4ed7adea0dc273fc3c50636269473f86eb261d3b561de85910af64702769d173210e146c8bc48b3915222cc8e987e90eea5b4a74fc56d033615d265ec1851d3d18b618486c70c59308e0c28c23197918b6387862c9da30614b844ecfa5ba1062764c4d92ff13afe2fb882293970f3c12f89cb27b127a635889e89d77086c9244ea1830a16447504eb98ee24d2c38d865f0e311e0e36587829d1306147444eb786260dc2757c44b10d53aae36184d91091323e30886132ded25ae96a973a914b418464790d288eb0efc4b588a4868b11d439383449d4f15ec23742f781be0bda6b1c3ab1ac53a961dd953d0e893a8ec4497c12f013a8637192bd2ffe186c46387be9d3f308c4a142f78d0a0bdc9ed4e998ee62344a614e958ee2530a3b7cfa90ede45da4acc3bd12b128967bf872714492806bd991d514013a4e66490bc9d2342748698c8f0336418427b9176859302a407e81c505920382747d1f125113a366e292ae89131afca3984e90911200e31e8803097107de0fb89889d172624a784e898afa5f82546ccb7282e2a32743d07520e60f5c83b4e81846608f487e4ccb999603947ec4e7f8da253c473ec31b054129be11f8a6e9cf305cc8d48e6c8677262495142a1932e0e9214dc2a106760a6a4f4c6ab0d761ae44f44e718d561ac43814e6f9fa20f5c7e94e6da296431c86b83dd224504c60b081309ccf014c0268fd49b27364c88f47398e72540ca144e6593124ee401b4e63affe22f2730d17521a2069c7d34e5d82224c6272dd30928511dbe0d390d280030b74000876f0f2a000ca1243ef87de552272cc1052d664e9c35a4e55a346422428e919a9ca71364728c44b29f5382628e8e089c971acc2834e49820a515a723c6d928d1391616e87c494e329c43e24e43889215ecc264e418cde5f7c2ba4e3faf722f5266cccd908be2e4271ec66f2fc1193e224864e93cb197c4f24e3b8d5a5362130c261006d38e636494ec9c6f21acbf94e35ae16073c9d5464f8bca193c46b4e2f8d8e0c241dd86a48093012462140a7abca0324b5980a7096938b68388fbf0346439a543c3bd26825ee2489c913150e43226e8c00508ce11846e84e2b879e0d9a714c6dd07760c24c0391b89c4b05ec9644a8792262a1cbba4e238de2489a710d2d52ccd387e02a805b09613876af28e1b83c20e5c0ed4e198772605a45dd2810e3a231c95591b31175385e1dd83bd17b125ae8ea896a94973ab452545458de2151435e989503b5384e8d493d927ed38462e981e085671944b3c94c2855f400c15782b31fc9006e04f801a9c1b0fa42128410999333248294e0babca597c0f14e098f0e10343d74a6f84760904537922d21d5381e3e287c70f524c04b0081449c0b039c0f54a6581e2299200dc0f5003525be337896e9c07091493c4e018e1a5e1a22fc65308bd37ee1de94c0948f0554a57452b8a56378a2d1c5a32e391ef637787bc845f08bcb524971849625c2121c243148d26d602a89b49bef013cabd4df582b660a26f9c25f2675005607680149be3015cc5942779f7e09dc87c4de995ce17e46584de7a15a057c8154de5875a5792524c6ab14913066043841a810b021460c91289bc7190c31e84b48e73027c39c4de181ea48aa6e9cdd3233e3eec23191909bbf363c2bf8332901b0f3c4064ddd877a0eec5e84c6798ce444c8a783db219536f66de8a29160a16545894dbd963e2ca42c78b1086670ccc6de4ddbadd6376c2c985911a29376e69085951a95375e03181dc997317b4321863d197136b6b098dad2bc9374e6e98fb308c23eda6e9c46508ce463a6e7c6330c760b5a6dbc15d026522be6db90c48e9f0ba41768b4c85ef0be417b809688eb11d4457874f1ece06a480f474f8342067c7a8469d8d3a47723a5c74b0e9e40da3a5c74b034606947da4dcda4ce1a3a6dfc64f0caa1c626ded5ad19e925f6051897c931f122432481fb131d33c6678919488e7) (ReplayFast.packedGroup 6 0x5a8c25897d50c8e115c6e29417095232dcb7f89cf012a0074182922d1be529062d2981d25ba258a34fc3cf01be5bbc0ef869f03c127064e08c2d183e30046068e8f0fdd27064cf89c1142f36a46ce85f91b5d270612c931f23d253924cfcd751b0617e46be483f8dba5392021c17f28be010a302c2590772181240ccd091b1230acba184d910325fe22b2c5650df912fe36e86e31939010e021817f097e20fc4afccc100ba331241fc95f142e20fc573495f967a326c79f8ca4907f19bc7a085ff118e20fc65344bf897e32cc66048d5adba089c65144bf897e326c65286998dc615f42c884d9138112fe36886eb0b4a19443378ae70bce1b847a088cf118e224c8d99291259a0edc17b96fd07a212fc2c8899f18fa0c74229824f2d86614c11486470c86116434c44bf95ce17e465042f785ee5ee45e942f78dc6423c71f404385ee05fc25f80428b17132c6d540438b162a146b38b3d1b0a010c361818509b2309c42496fd1a09162e2c588439ad6209e2ff8d608b17210c3619891118e4aac2c596fd0bfe35fc680857d030a1124456458b8b161db62ff8c208b171b0cc4888c723ea010cba18a40897f05fc17b84bf167a1b742c58c8b1a91162e4af80df2dfa1a141e7858a897f05fc413876d01be5bf434283cf097d209e37188d501be1a141e7882692bf385c4af48d58ca20b04a6288c7236619bc37183bb24bd210e6d385f91b351db632882c114c22ffa34fc0870242273a2bfcc070bfe302a17bc2f707a31bac368932485ef1bcc0bf857f06621a7c06f96fd0d0a0f3c25f8d671442353c6b08ce5063a15f42f3866d27da0f449a988cf118e2e7444992ab05ee1a6cbfc44bfafd612fc34886e119ba1db46a344bf904e356c6a48675097d209e1dd8f3d030a209a34fc8430d3e23546018a1f1e12353a46ac3bb0dc23cba2bfc17f179e5bf42bf869b0d221b8c3728d7f1a021db60c288488aff0f3c34296fd01be162c2bf8d850eda34122bfc5a50ca215fc2be81850f7e231c95588ad088a1b442ae981d255e258c2e592dc8aff0f3cb7e8d7f148a33bc336831d0afe4fb49a988cf0fd6224c17b977f17510bde06f85a505ee097c26696c30962086cbae458b87763ccc4138d7919d219d42c548278776194433797af1e7a23541ca86c90336093c6b7986b104d2f3e3798331179e1b8c372804318412f3e3798331198e010c6138c0f184219442ae84d90bce1e0c3698bce857f086ca3f404384b20ee40218d85057e35da663c9b307763a247978d7919874d0c6b8495f9e66302416086571ae11db62be84d90eda5fe218ec3cf0b4a0c7c18e89cf1322021c95785d72db9010e2be84d9030a010c1c948439a8e210c5fd42df8816179c26c91db12be3c0c43780cd049e224c75d82de992f112c648d88f30fa3a92645c57d030a5fac1dd8043118248dc48a4a978dd649a2508c44b09b21b8cbf897ad11b249fc2ba8e9f02fa067c0d0903114223de24bad743185523166bb85fb1afd205632b8d1a84bb205470c417f82fe097446294bf197e1d7c02e8cc2918b169c4628d3b1aca360c798887325aa5d0cb8c8c24918b169cb8c93d3118a345c6b48d4d180219c4bca974304b20ba41dc8c5706260f4c377971e918b23146068bf512ea034460f48c584b20ee454b85ff11892a5e69f8d8709b2061478648c59a6a33dc6be8c1f09b206142c793e684bb05fc12e88c527a62a2664d8a17993a181c64b48c58b4e4f4c4628d4910865c645fe48c58b4e5c6413e8a17118a29862ff8bfa918b194436183b9118a28b62ff8d46942f284c5078bff1e12352a34fcd4910862ff213ecd150bfe344212ec17f04ba4f4c13e8ca5167a2a24648427d8ca22b9c13e89d50bfe329a13ec5ff192509760bf85a72e324f4c13e8b3d04ba1a7c529494fa42e107a12ecd1f04ba2fc213ec5a7129e5c6413e8a172f4509f6361989111a61dd432889d50bfe28b413e8c0707720ba424792b730ad285e3619891118e47d417997430bfe59b24a7c5a72e321944198894f13aa302c15f8d72929f34845f9825d89b215f40c280432e8505fe0bf825d10db359c345cd610bf2356212ec17f04ba3594292cd5f0bf2355a12ec17f04b913067a383878bfe352a12ec25d1936322c64a8651250d097612e8d491a26356c2be867b0dc20e5212ec38704ba1b842608f4707764d0c6a244c19a1a12fe2be839484bb351c7a38d1082ff05fc50b8da91a862a5c6638daf1b16034620586770dca179c26c858f08963cc4437886d1096216424e849909821484292868b097e180cb55894f1c021e5412e80d0942f05fc50b8d3d14c23c6c59e4a898afa5f4c3b988d127d5298669e8da3081619dc3728a8515121bcc6c284d90afa163c22597d312be2984437886d0ee6212c449885911a212649248525275a10d4075823502b65082659cae70bf232ca6f4cd370bfe350250bc651142e27546bf865113aa17e46bb4a179a6e17e469747eda2d645a428d908082ff05fc3f68d3b0cf632fc6c197df1e611fb60bf87ec85af08a416b82c905bd1fb66f4838725c61b8c39f88d924fe4a246be85f91ae905fe0bf87ed167a1b0c50b8a539af2203e2fd8d708fdb0e1c3f686510dc63a2420485952c1653b43648d7288133484179c5ff1a3905fe0bf8ae70cea0bcc6528c910afa5cd2179c6750ca2)) (q (ReplayFast.packedGroup 6 0xc243998c272bbe1e346cb4733af2a1db2316c62d31351b362ff8c728c5b1b7c26c81850c5a3b24335cd050a2b17fc680445982fe1d8426c870f0b0e12b463c830908b25bf44ba8d9b10261b34b918da688b3161c2568761152a169440c80df27b2272c34f83cf08b200c40a681ed0baa0cec90781e28307010c06885150305145ec0f83af0e6514560bf85a50a2a145c33587fb8cc616244a597152bca505cc00466b8dba06141dd8a010cd62ff466f8b970d3e15ec0f28d388cd70eec36e81850cde37fca7288d904aa49fc8e98b750af6245228bc4db02fd14560bf84db0a2a162425686652e2a1144b7e86f50dba05fc0c28711304230f4500866b13862f2a28ac17f09b61b740bf81850b0e12b428a8c53138619d46ad451587761b740c2866f138637fc61b88d90af649fc8e9891489b7164452a4183808603440bf818309b6145459e85171732544c22f8ce08a2f19bc6634515808603440bf818312ae136e2468761167a19bc6638b991426283c1dd82550caa0bb422f88e31166511c1ef83e30d1e03b412084350723058cb7b418382fe199491f81850ec22cf43378587095a331c62a89c30dc235720bfc1831b0a0e440c185a50daa161c1dd817f167a145428b866329d6252cb8a840309b5145e1dd8ba304aa16946748661016a145c60486850d3e0f3c0538d792f6e11147d885d51481145e33e97c52f0114565d18c5f156e35c21c8c25b0b4a1b542c384ad1a922cf462f86e3061238a436383bb0f921a942a38c09079e135c28b85150a0e505c8be425b8cca51320c1c1830b0e353c66c8665095a51346278d4b06121b7412d41838b4a161c0c19513247e18cc33280a7063a18e42d2981d255e10ec267834781be18ec31c880d079e384c5e7431d97560bf48a091431f3a06840d39099217a06d40d881b320f25a8c28d8e112279060e2c38761068e060c2568a9c83070d1c0c187610b0e1b542d2871114a6135c1c880c3148a36246329795181e037c34f831d0baa175c35f850709bb244425843918d461a6c33783bb287e497ca5d88d90fce20848e996d3071e0e44127819b07c60b8426e80df0d0a0f3c16d44dd8d461a6c3b08c0b04b62d3a1a3c7610b0e169438896fd0cc653ac4a5971507ee100c200834709b737948e69800868f001422883af187a19ac20e9801019a0d1c6c48c652f2a303a1a3c3470776497c46e87f50c0a15fa0c1c7610b0e2a742568a530d361a8c0c18f2304b7161c25685a50cde50fc1dd8dff297623643fd882123a632841c88985179a05f44e583cf01be05340f1418389ba136c351869b091a28e46c48a3518c235ec1dd866f287e4a444e18c0b11b2060c06f91d313f6096c3b487931ffd2a7654e85ff153a35fc1dd8dff11ba236447087eb23a61dd4b698ba0953b33ac6c4845f1749294e52986e50bfe362463083bb06121a943668d7294a735ec36f8d7f1c5e3172068c0d10086294c0bf8b3d15ce17ec6564a53808605fc0688a2d80ba32bc2fc8ae693ef25244d0c05d190d255e2ae93e30951034602180d10eba52fa413ca9d2f01208e12a825916a517de1e797448be71b3c75f40d18086161c06885f31a7a359c2fb84ad1782368c33b8d8508963cc43b997db1b2d17de2f98d671a7a31dc2548b3d0dbe3c7c6c245f38b0e17dc25689572a2617cc59e86dd104e294c2c9882330a1255e2c384ad0ec22cf4413867b1962294a413cd1f1a262e241dd8cbc904719ec46e88d924fe208c76889f70af6337a411cce9174635c42f297108bef12a459e86dd0bee19ec1dd925f11b6236447087fd24fe1dd46508c5f1e62314a2fbcd1f1a26311c1dd8c228953161c36a87611d7d034602184a90bee17cc2c384ad1bd2034451645f38b0e1b543b085f31045034633884ad1e46061422580d113423cc441340d1973a255c0688bba945b19c46c48d6b178a061422589a11e6117de2c386d50bee1d844218de9145a33bc36f85ff1e3e31ca677ca8f01a2369a516cf231b1120fe2ff8d368953010c2548a2d2bd2161c256866f0daa20fc2f9c55d0be528b62c384ad0cde1d8441fca2d107e32c466cc66f172233641dd825505da1954471866311663316a6b868f01621114999483f9706343468a8255107d28b6516859524da237446c88e10fd649fc8e987751da20eecb698ba5192f17fc5d04a2d8dc619bc663866f170a0954a3d83bb288e1f9c92f91d52da512a602185870daa12a42fbc5f72bd112a602187610cde33142548c97196228b2648c44b0b26324264bcd4b1bb6061464b44a99a1a345461f8185095133163378cc50b2a49b446d88d911c21ff493f87751da233bc2ff8ca118b933be2ca926d11b249fc7688cdd9ae617e46bd4cc58cde33141798cc79d1e423a662cddb14aa3482660ccd12f022e2265fcb8f2f02335a659c67b1963112c2c98185192132861dd86dd06121b1c1bc9741138532763038c5a89531b744e1417f8b0e1b543b0855d27c63afa021c04302fe2b9c65885f9197d05fe0bf945f0951322ea478483282e4bf2610cdb11b5217fc6d74a859b1e3652254c17f008612a24e0c1b5036253fa254c5a51382037cb7e8685079e1a7c0f781ed095213342e685d3150a192416d8bcf9b225b0a542c0df0b4a60744b18a41282e021c36c850900c6078a254c3cf0d0a037c70f92af1bc6) (q (ReplayFast.packedGroup 6 0x490c1e1824f185a19fc17282231b391cce1da92e30f1a315c3998c4a8f1b4b8c1da878d0e662e6c1e283c318020ef417282fd222d1e361da8b8d13da0f144d292a5078654445fa97c3097e34fa399c4d924da112c46c927f256a15d20bfc32b076a011424e873302fe2d8c6268c590cbe27520bfc7330afa1b2c9e088cd118e234446987fd11064aac3e087750f1a112cbe9817f1436287c06183c5254a4a84a88817d097e04bc6b5478d971e15f49e088cf0fd60f0c5fb96d11a5d1cce2be8f470e662d6c61f888509b21b8c2c889c48e673d1c2be86cb311a2e0c2be8f470d9662341e18beb05764e8a195c0450656285c24e92e30e661e340bf87630f87098c937817d134a112c368845929e2300426b83bd0aea47c4954478d8896098c26c8edd24d91cce24e92e31a2e1ccc69f8d2d0bf634d2399c4d91a765f7446c927f12923354343c4d913da098c4d2926f02fa15d422284590d0e4992316d26d08963b72195c045093a18b41958c4d18b20cb64ea865718d90cae2be93c1118e4aac39997d310d904be1bc85730d361a8c8dc832b065a10dc11d812f132607a40d680ef07c91cce68c876313ea098c69e825b08b22fda12dc6510afa4f04467889705d25e4c25d855d0da213642be93c111a61dd446392ab0d9649bc94c817d06e6096c2b783e50b0a1634ab4462d808a12747a3862d187e1b8c2c88a3d257918b6022849d0afa1b2cc46817f0ec615f47a386cb311a274c4eb82631a2649bc0be837508b23d121bac6510afa4f044698775119e225c3658f47077a503417497932d820f8c34d843501ea058c1ba88492ded127624e83b50c5a362c5d38d8305da0f141e18c0d0e570bf41de91168c5b18b46328ba926ae476446787eb2da235da316c5170cf618b45ae8c4f0cbe1b8c2ca94ed0e531b2462d462d8c5a1ca41e186588e531b2c75c88d88c5b18b41e182b88c5b1b2c9cf94831745145e6868b850dc64e8c1e18bec893b145c4cf4459879226bc1318458856319ec20589730562127228bc5170c5a19aa344c8c51b1119ae28a8d848cb349b46a597bf17f118b631688c7236649b46a48d470bf23512316d34b1ae2520c62d42b9919e231c3fa8897236649b46278d4917f21b2c32883bd05d25e4c4b796c1092a0f1418d83730572086ca1b45179a4a310468685170ec5187e365867d077a20541a345178dc61b2c4f082631a3e5ebc1db83bd17da26bc22cc31b254a1bac1e1845924dd14566bb85f91afd116622c84bf8da23a2a22cc26704520a2c8f982d4868f1b8c9cb431d9a26228469e42f791be5f8a12dc4d90afa2754c46884919ad060e031920f01165ea20bfc9d914323d1c510404581a2517c021c17f01a2010c0c1831d008603440bf825b03060bdc5b3851718fa02d438585a50e22326c1768c95089215ec022851501be1a140538f9d1bb23ea4394872b08b20d1c25f869e8a2b326c5b382ed1e0a2f4a22cc6610c9612d412784bb2dc221c4236431d9952096c5b885a50b0e544c91f8c890c6602d42bd80a71f790bde0c1804301a205fc12d85170b4a1b542c3923f0c6618e405385150dc60bdc18e8bd916da3b54652431d8cde3a9c18e42f785fa31fc5b284230b22450a0c1c04301a205fc12d8183193e326c5b382ed0e16169436a85870ff6325463e84490af602d417b80df0d0a029c7cc83470c3e1a7a17bcc9b16ce0bb417b8bd28307010c3b0817f0306257a17bc2fd1d8224b20c1c04301a205fc12d84590db2010c3b0817f01a216942c387fb05ee1a1405381830b2218b46428b6d0af64aea316c1830b2213643b0862d11b249fc4fb41838ec2060a316c66f01be1b8c2d2925f076e0d1c335869e8c3f4abc25fc62d1b890bde371848d030613642c882f717b232147518b6c85ef19bc17b88dd11b21fac3fa889724fe25246ee89991336321c5e88b6508464ca445f865504a21a3c119837d2e9a5b8222cc25b075e1d842d286d50b0e46c4a7586390a2a1b8c22c84bf09b2164430f8bd918665f0c5b6461f8cde0bdc46c927f1292187a25fcc3116d25f0c5ea44598e16321c5b78b3d186a329c6578bdb089219bc32c425b88b2096c544445984b6116425f895f27b21114b7e8689190a320c33a8ae68d1319bc64189a0897f16944af84d90b2212fc2c384ad145a2cf45ec8c332f720de446d88d9150e220c93f81e5237225242a3977d1909187e3378c87185e2f446ee837905d2215222cc25b0307329c02e8ca482ff0344a2f8183008603440bf84591ace1a24ab88517173a3394176861e8d131d84421461f84aa433c3f392ab23ea187a335d2af1b8a5f54316c095194514569578347899a133c2d2869f068e561222cc1830086034422c817f030a55c428b89570d1219ac764857b10de21cc3f587c325aa5cdc28a8bc088b3060c06885a5008611643fd804301a205fc0c1876108b21a240c285a5091a1ccc28a8d0517821a7c1e7857b04aa198405a81e50bae5f5417097288a2b145431687778bfe2eea399c7331a0a309c5e08ec90edb5e64bc04733830a1ccc764862d10e625ac5ac4733970227444e68be90caa0ee44a988b303d2079c64797928d132f1459e858704aa0bb43168d092dfa198cb8a897501621dda316c65504aa0614764857b089202d4344445982fe116414086df09b218b4b7e989b0e1e) (ReplayFast.packedGroup 6 0x254c46e88d9112e49fc34796bd097615dc9aa8d570aba181c6b44205862a4fd40be92e309b239444f68733150904ee0f382b125c60114062826902fe04ec50c8d171aca08142bd8ce3044635a43038d56840b112c50c8045281e0f0c0be83b50ae21f0c3b982f71ad104ee0f382b1008a031409d986d09b24b8c102844b29fa503a102c54b1a760ae41028d3e857334ecbee88d924fe1a1a09dc2b103ce0114062984f1a7619bc93b97e0818b079c158817f008a031415c8d6d185a619c09d8bc685734b8c15c8c011aca0ef417483c507a10ae626c86e30572112c15f937305fa0c746128b570caa49b488f8ec711b2238446b927f0eea093c2ba8e9f02fa0f8c1db847e863b136437182b9057e4dcc22583bd31122364470927f0eea3a7c1f142bf88964eacb8583b702fa38da15cc8a1171a38d41d39178818b079c0628a1684b7181c6ce4223878a0c6c15c40c583ce0ac4386817f008a4b8cbf7825b18ae345c600844b057e088c1de8263078a031215fc44b18ae1c3415f82239736094417282231aad0afe1de8263057e1a6cbf988d924fe3b64b5e42bfa3d25eb2062d2a52d9e0314937425b8562079c0bf804504b64dcc260425b89b24b8c131862d04b50ae69a982b924dd096e69d8d2d0bf234d2102c6071a59079e158817f008a096c10282bf03ce15f418a93f51a320f249d58b9d1ace05f4225867129860bb446382b3255612ec25e857119ca163424a8585203606cc2ef41e7862a4fd40be83c92756079cbe9877311a215f41e493ab0603530c4428bc083cf27bc4f98b8f1a7a06ae32f84d90afa0bb444288cf118e234446987eb112e4aac3e08775115a5c043178627123a09fc347823b016610d4b7b81e70356057c1f242bf808a1a647a3831527ea05f41e493ab0afa2e0c44288c725560c7437f827c840b011412d986d008a0ac412d82050afa0afc62c8d19143e286c365844b060235ac9f588cd118e234446987fd11064aac3e0877524ee04ba180ca2108b10afe18082be865b4f0463b8c790d865fa2180d7d30ee623442be832d31d24f2a15fc40913ea1162102c04504b60ac4c368f47008a15f434c8c3f2782231c955940f02fa49cc15f8ddb040a344215fc04513b2116212dc2b102fe011412d82bf0916112c1a3830118062e7433f82510d423562180c48b2fa61dcc468857d060222145ac430189165f4c3b988d10b1e15f418093ad0e31122e37f84099a8220fc69e42bf8d323d1c15f4301889615f4386865f279e102434a886f23b50afe2be8beb30ce2e0c4428301057d096e022817f0562122c436825b065a313212dc57d1e0e1b2c4f789f317ee34f44a282e9175a12746a0825b09830ed4bd2449da906234c3ba88c72556233444184bb086a1b7c1bc91b90c260f942a3854903ca07a42f096f70b1a47f212dc26304b5122e158857d0d323d1c61f8beb0d9650343708d1088134f3c34991a485630ac44cf43d1a7560bf48944387a6a60ae637585850aba49a49aa838509a10ac615882b910250cae8aa8c271a0a5d6c5e042b9808a05fc15882b930ce0cac46c877126961bfc42a432ba4da0cac37f8658865727e439982df9a8e0e1c6a442b99a1a1b8c3c693ab076e0f2419542b1856205fc1e88688856305fc02283c505620b7c15c83b522ca0f0c1de8bf88573313c15c94831a910ae64fc82b908b235242608d468573231c8d982b90cb10b7e158926d11b21dc49a58c5b24da23643b8934b290635c2062d189036e43740d381a51f6241ac06295f701090ac615883b50a2d0ac66208d0d0c3e2fb468f89e108b210220bfc04502fe127443882b11ada2a6cc338bc7027622cc61642a18b1e1c3433b82de8277350c225858f09b21c343b68d0b0b0a04ec43798591b3904ee26c8d430b1e1db4685844b153615d40be8315078a4a9434e848b06420a84621813b316d1db63b6894885634b8cc3388c5056228645cd894b116630024a9d1e930a1252e33d844b0e1a0ef43a288dd30b2355a158c44b062a136493688d911c249fc3ba85751d3e05f49fa82b1122a0c549fa8979078a26949528321097e24b66148c170bf6307a48ac3bd258d0ac693688e10eea23744258b57077a0f8c1588bb8918b4b8c68b89ed171a2284459c7330ec5228626c97ef17ea423c1de825105ca237446c88e10fd649fc3ba83e31d3e188413f81a703325f82438c49d008a05fc4389867114221b44ea865f0ca22f02450c57d062a2e3c68c888509b2231c95588a127ea05f42b78d3d1a5e17e4b7348a18afa2e3c44288cf0fd62fdc1728cbf0b0a1d8c439c3c5062a39fc1c182fd13825dd2438c49d0afa01140bf8f4730ce1a645c18885119e1fd415f8beb0ec6276439942bfa74619f41de86dd1a2a4ca41e282be893b12744cf48198aba507a24ec17f093a204e4d38688893b01140bf849d1026206443886e11a8d21c624e804502fe204c40c876317224e8c5fc89f90e65206693688d90ee24d2c40c88558e3262646b948198dc649b446c877126962064513873290331c649d194c51811205644293eb27da2df2409cd0d0dc61e363c6880d9a4234742fd8d1a8f1b27845c293a317da1cce18a93f5032626bc2fb84be893b05fc1a3d86700890cae6868bed1a3619f432b86c9068d05fe022849d0e1a0cac1da817f0e66350c2258bc718f6)))) (q (q (ReplayFast.packedGroup 6 0x30ac4bd897f16b20f0426c81ab0d861b7c40d817d030222dc9378311049e07d49e4403f891a0bf42d29155228606bc2be8301119e1fac8a08ec703d200fc2c2832a807f197c3f5825104fe02cc9e4803f2f02225c3fa87090ce65e4c44c84350ad6130c42787910ff258742cd82bd00a206aa0f4cbc10eee2f120d7cc0f1b0a2ea46c485990ce61b0c43f965d2e5620f430880b50166130a091c3c52756269418a86d90b4a1c5437594f128fe0e0c987812304b60aec14881af0afa1a641588b4d17fa0bb40f442b1af724e8c46c8e95172d06be0d78c09057e301a12dc6d9078a1c541c189a50dd6048c18a930f29e2169412d829181be273c2fb83f31889096e1e293ab28fe4554335857d03d3488436c89a529e20f149d589e709e221ca0d7d7b927462364a838718835b4e8ca0686c3173104be2be94f9102904b609680c50b4a011409781af078a096c50c8291035a359462b8d6906f207a46004291825e1d8a12dc5a50ec60f1412d859123120ef4496826924b21a1447f81ac84b70f1451f81ad18c6361c1bc8d83181a07a61de82e922a25bcc89441af825a3084097c12d018a16940228715078a269418d86eb26a65de498795ff02fa285c8f481ad025e30946b28d83077a25642c8857b20d2340c0d284cb10322a1c1b989c0825f16941e2831b0dd64c3c0d6812f0a4906b61e2831b2ef206444d292590d0a0f0c4e783b508ae0a4490a412f878a0c6cbbc817d0e2a1bac4d293532bfe16944cf85911c7a04bc60f85f9182d04be1de96cd034a41a2096c1ad05ee04b402280c5035e1a6409783c506365de40be819103d2314c62a85ff18a107a62be871d119e224c1e285a503d22cf450686dd281a2ff46ad8269066107a62be871d119a220c4678893134a169438a81e90dba46e42ff940d0a8e223c5fd8a0524b20d4434283c3139e09141a3830483d30f1450a8a0f14260dd45ff8269139e357422b9852835f0f1418d977905be06bc6308c9d18bd06be0c885a50dc606bc0f4934b1ae107a651983c5119e231c44991b32f7230244e7826908ae614c6bc41af8dc606441e289a50b4a1c54a4188cf119a224c44182b1035e46e42a3888f0afe09a492c83510d0a0f0c47f8245060a08a44c88284835f0f1451d8c0b04d20d441148d7b1322614a096c045018a0bdc0d686890afa169419688cd110604b46b38c77167a136436586df2372151c1e2831b2ef205f442493871a0904b60d6812d0d9a31e2096c045035a031434488430d960f1418d977902fa15f419688c72556030c38a84d9115a212422286270c56113c226812d24b21a141e18285076904b636588cd0e1207a445b830b061a23443e0812d06f20ddc1938a8f152630ac6d381af0eca0ba412d41e98dca1b7c6d3412d919a1b2c384848d116e0c2c0968607221d04b646687fd0d9604b432888d30eea233c44b8a8f152630ac3b582e92f26214c21a83e503d2130a1a3c45705090cc614b9852863b15fc60442f78ec606b606285a5008a1c540d689af04d204e41e492590d0a23fc18d937d076a0a1414bc457139d06b60628045035a0a5c17b857d0d322ff46298d5b0d961b84a0642f7981235e41de8cc2852f16940618c771ace2a2c3658d850afa136438e88c711a24aac3e083c5254a1bac25f869d2a2205f41da8849115a0a5c68241ad818a16940228651078a269418d92a50dd64c3cbbc817d035a0aec17b831d0afa1efc46388d1255646cc3e097b9097e1b44a8891dd076a135cb80857317be0a5e22284cb1032161414b81e52f050c761588bf885ef011415d86990562301c34c82bf8bf23012158c3bd2f5e1b2c394425b8566180430194a2835b0c6cbbc817d0dd64c3c28a868b0afa530c46887c1118e4aac24684d92e0206b412d8c730bf231b20d6c1ad17d1096e365857d09b2530c46392ab0ae61134227970111a61dd446687fd119e225c37586510de60cc41749793086a12fc2ae86d103e21c0c12d83730259096e25d855d0da21c0c1b983e503ca07a440c84c313a25e220d6c4cb103216140f281ad0162322a111c6c327d61c6c2be865f174504be36186cb18a9031602280c5025e0b1c54241e7a5ba1082097c0c50b4e5c640628045079a079c09786d9062a4eac2be8709058e088c12d8bfd1a262cf46ad8b9708964fac2f3865f2f9d096e2be827d08960afc328870917fe35745cc94c30bce5f3a111c2fd0afa1c242d382c70e2a088c59e86c327d6233c46387eb25565f4c5f88d31171233042f386790cbe0944172972b0b0a22640588ec3088a1bbc31b8489129e3c4a111c57d04461b0c15897e8844719444ea8222825f011406281e70afa169c163825b05ee344c6298b3d140e282c22586cb2782233446388d111a61ff444192ab0f821dd4ba5812e85ef522c15fc5ff1185096e2be82c704b62cf43618f19058e2cf469882b98bf634a212dc57d0b4e194412d86c30e420ac646392ab09b25c140be856f04eb17fc445425b8ca2275416382239a6608162fc8d2a83cf0b1c0bf8cdd0bfe181c6b7417f9af2203c59e413b8bfe339a062c04502fe0ac40f380c5027636bc6b68d43040a342c54d83c90636503c12d83871b6108162c784d9129221bc4258275081636a209dc045018a079c158817f02760c549fa817d07924eac1028d171aca2e6c33d865505da) (q (ReplayFast.packedGroup 6 0x244c15e83db1cde3a1c01c80008333064c17083c90e4e06640ec8a250b76073416a805904520cea0ecc1d90b26164468941d99a3e16546a441998ec20bb41988ddb0bfe2e844468b868307031439387250ec2011417e82df03320e5c0c195e52db24574b2f808f011622e49078913044e04741888fd1216242cc1de849317e60de45e44183808a0e5c06282fd0e4e1c8c15180632bee483ca8681830656244c0498e790b7e07345db811d05563dcc8398fd108ca259c76790b283330b7c06282fd0e4e01140cc90212bca018c1e281d885bf03143b08045061605f41cb831d05be0ef41728ba317122e5c2c98a10857b3eb4afb82bc85bf04b416f83011ca62fc218ec2e916961d3c5d58b55025a112c2a184d910d50c2e06282fd0e4e1d840228347167a0c74af283c5254a07640ef920300c616ec45c830b0dee39b218ec34500c60f14952831c868f2d543038b5e86631c9c51285bf0d1a1d2a196c4d91d5d089e113911086573e2c85681a72221023e9c9848108aa48740479202864f0bf48d498bc83330c9c0cc81a703363da20ccd09503323e62193d08b217206847b9430b86160c9c0d2819b20450c9e84d905886174234864819f205905ee02280c501661c9c3b083c506360c9c0bd81ef03da17540d8920f057f5244186417b808a0314059832703224a941e292ad0ec21c8c393817b2bca5a54b6c915d2cbe116c5b5808f00f6022c45c920f1226047415f832d06220b5c8aa82d515220bde1148c4285af09047e8902b009a00f421a80792dee219c24a958318ce16ec73642bf8ec222e417b822722aa0f6c16a95150615089e85681a5208d05ee02280c501660c9c0c892a506360f1495687230e4e05ec03195f7241e54341b3836b126a024c0458153235239e4a8a841f0d66141c11385bf0956060c1148e64844f29bc4898bb7023a176c21981cd1556089c13383dd05570f640d38f8e84cf3a1c6fa87051c29089e18582bf057905ee1cd819102fa4a9418d83c50e461c9c392838d1f5a05ec49a818107ae0f6415182fd05920a9c1e0881b0556089c08596df291e0b5a113c2fd0e4e1c941828875044e099c531898e85571d8419682ab0e4e1c8c195808f01c6042c548874b1cce20ea196c37706fa31e2195c2fd0e4e1c8c1828095045a089cc2d8a9118ea627c3a58c3906ee5dc20bdc761071a22e49658ea9054645541ed82a70782107c40e883d065605ec77a8b93071505ee0bd807d1dea3992195c2a309aa2edc3a584350d1a2f046c28d671a0a131c2c791ae864f4a941e28727281e0c8419381ef0b861754070950b03c6018c19d4327a55a503c8aa82fd254a0f143b087272042018c18ec1d901c2023404588b9027e58cc1b34311834a3692185c8af3146429217bd055034a42fa15fc3db034e3e2a15ecf9f034e42fa0c0c18120b243240d18fa0830360c40d281a71ead04b6c3a85910b262faa059c0c5008a02cc1e285872cd502ce02280c5025a02cc2d283c505ee06042d2831b078a0afc15e82bf02fa0bf42d287fb254a03241e28085241a3a4c7168f8124b60ef439e82df2fc20c0217bc3c5025a16940c0831b078a169405982bf05ee0af60f781ed036606c4907830b061a161c91f82bd08f90c361b8836b1d52261a185c1ef063626941e286cf13824dd43758385043e159217bc0b30b4a0afc17b950d0b0e177217bc5a5016604b43fd82fd22aa4a940648e92857f49bc31d923e857b505c8cc42b188462dea148c2e5172d04b609680b3816607d6921863b0b0e46c2059c3c5255a169439281f524b2253410e80b283eb1c9c39185a5255a1fec95280c9078a0afc0fa86410c920e6ca8582f703ba018c1a241f585761c9c39285a50ff64a9406489a5078a1d8493782bd13660bf42d282b105220b7c1808ea703e90c063a78bfc85bf2eac6044291877a06bc17282e91f5a0f741488ba32bee16448a742bfa55a0bf439387230b4a1fec95280c9078a455415f86410c920e6ca8582df05ef17542eb84af282e265c28342df9bae0a8a15fc7270e4a169495687fb254a03244d2926f05620af60f685d50bae06cc9079863282e1422158c5a50e2a0a8c031950d1c36127c2ed4291972e2e542ff8b9884ff06e425a425ba13e06847d741f588462d220d7d7b911c21dd41de8a8707c624541748b3d06f22d82096c3ab2bd1048ea2f803e818b00fca2f80c4807f0314022812d007e048a0d5c6610bce094433c882682470f149d585a50356048c3b1818127564dcc1e882fd077a450c60085911819048e1e293ab134a0c5436c85a50dd653c4a3f8383297a4c3c26b821b028202cc92c89b305764dcc09181af183e3004606859110b6319c20381b9300106be1de81ad224e2e6c2c88ba68247048c0d68be718023a9c60641ad877a5ecc91993288357269c61040b385fa04e41a88227045202ca091cba717363a9c5bf403f825a0314022803f02460f149d585a50ec606041e293ab05fa06ac0d6831d0d322ffc5308bfc835b0ef453e41ab835615f434c8b99169a1b740d641ab974a2d3c5d186c30dba0ef4bd7403f808a03140968123078a4eac2d28763007e0606134813924b20d443428227045223fc059d1a9145e2644957403f8b4a0f149d58709064a12341c6915505fa0f447639143035e15f418088cf119a1fac01f8c271806) (ReplayFast.packedGroup 6 0x3e632286352a961152064c011021e173c20d4011b1b2115c064801108fe16d407c874d049b0294aad40f9936a00141fb8eed1b9262e46f696931df1004623f85b5021e115c06480f91de217b435c86b10a7e2b546f18421002103e61f580f88023004400283f71dda62e46f68ee912ce38ca064c45731b217bc087951f08fe16d4126801900c616140508325053a504cb7d8df104e20d5c064429d9d660064050835303bd093623f85b5053a29e412683d4853b115c087951f08fe16d41f986450c6a0a749c28eb287e757940ed40c9819239ac00383f288ff115c77e43d5814a1ac431e876307aa491a22bc4570b6a029431e97a30ec511f623c8a7888af02942f08457021e116423c847d039229e223ec0a508ae043c22c84790bc229e432186450032074c0574479849a50aa22cc45503ff0cfc0ff4457821e106e2c2841a88ab0294762954f1679106e05287591d8a2cf4aa7833f1172558a204c4611e5902962ae86b713d24da42e780a4819f01f406743dd800a0fdc74b8a4a842f17bc14a8343042d02962ae80a48783165458542d79b7a3cea0ffc6450c6a54ac97740a5814a1adc9b485cb13d102960528e7081f300141fb8e6b31723724ab98e4e814b18d41e083dd270a029407c800507ee190c24282d731723bb46e48e8501922bdc55181ff14c902960c383c107ba1b4c05240c9881239aa052d385000a0fdc31e86b90c8a18d4ab18103014a161414e80c887e73a144ad8e9c878339c41ee93690ec20f021f5cd0f07e50f0619f89a507610b5e2ae86b713d20b5c35886ab07d50b5e35b89e905ae173c9b442d787ba0f0420d86d305ad106e1e085e10ebe1d8401f440982ca3bc21f9ce7502b6389a1ebc29512e10f061eb85b107810f5e35583d726cd0f7600283f70d721c1a1ebc6b70b6a16ec4f443d18b4201121e0c6b70aba27a21dfc27f0e690e6e5d7983284df0ecc23f832104dd0d26a038a4683ef0c4c23c8a7f126a07dc1a4439982c6059c85b43879312142a1c2ce8114d90dae76b836a86ef109c207939b098d0d9ea89836686eb00b410843678daa4e3a1a3c6f106d90d1690b841a814b00ac9bf80a4867715640a886e9057a536429f4331ac2636e2196c23505490caec64839c864f06d41b3431d84c64e9a188d09d20c2067c8bb430ba0a642f40d29140855f0abc89490fd056e3fb2180c6fb1c4907e60fc978c85ef08ec6da42df89be141c917853c85af018c51142ad88c637ba137c26f05590296087850d0d520292164cb5516790afe24196e91b5a5c1a15ec6a70d5a14fa155c49528510a860278df484ff199433196d884fb14bc29341e999e2124424a900e80a71bdc2a8404d80a601340f4900d1fb6547480242278de2089a000d4d10001099e2a78e0303f5089e0a8941b24a508661bc8b3c840717fc3038c1083eb137cbfd979083d3014c0268fee83cf5444c2141afa2e214748424199a7d201120c1c6dd06f20c241dd94bb291105ee03f807d071624d2096c3bd122a46d4bd940c59b1a579a000c001008a03142d3875d079a1d5c31994c681c31a0c15040b3877e3884c0b4093821a079a047c5af008a03141e6875d2c19022e28c851f210500e60de827e80030114062800101664ab401c9513247e18cc31d864d0116023c04980e1025a2cf49e181d902f6150c46d88d90ffa49fc0c18cdf18a6354c4a483790d4612920c1c4d91db505ee6688d29188e15ec101837922be086487b412d85da60d4096844b0b2605ec08e818199c205fe3038cda82f719bc9c680ff033e06847b183271f3904b613e866f1d4e33343038cd281c31c64070844b0cf6164c937817d025a2dec7538b96825b03fc3038b9881ff13647204093812605fc40682ed306a04b405a84bd1f3a3ee4193810b1b3e03fa096c13b19d5024e5d287190c0e2e8a047c68903d2102404784d90b1e024c0968d050af61db461383c90542368a096ca4d0c0e342208ec57b116103865c48b831c862dca049ccf9149a365a047c8431acd022e524880111de4dd201cc58701890006062804503ea03143b08045016605ec00081ef03da175401c8397073206c49078727057d00e62e181e50e4e1d8495680390116023c6ed86dd035e503c096408f946e0c9c84b8f9b034244fa01cd2ad0072022e95296288073170c0f681ef0ec24ab401c8a3703b2503c1a3403980c604fc015813901c20f140f1400182f6011406280b30e4e1d84956818307920004a0780392bca5a54b6c915d2cbe116c5b5808b1172483c4898227023a0c446f382d68073011406280b3255a1c9c0bd81830002503c0c983c902721c8c01c80632bee483ca8683270656024c03e808b02a639e448982ab20e6013c1b381e72a2a08a4120843704ce399426a8bb6807305f4393876105464b2c0c08039167a076436e8379147a317c6238c53065a1cfa01cc76125960f24164872703020e6401c81c9144a376c1bc850480730f243b092cb0e4e0dac70d86b30b764a8a000c04501660314956817b03060f2409c87270e4a0b84a07819300025794b6c915d2cbe0b54047807b05ed000602280c501664ab4393817b0306503c0c982e1079204e4391819900c657dc907950d012601f404581531cf20d9c0f395150452310c26a8a6f176e04742ed8433039a2aac00083dd04cd000655582e1176e))) (q (ReplayFast.packedGroup 6 0x26c44d68c7f091e2f8214dc4bd088e4ae423682e105362eaa179cc8d13be276c2478bec855328d451c8c0b091e329a09dc001008a023c1e693ab05521b0cbf488cf108a04ec179926b192d0aa66758d2111622e92135c001003a15dc1ea85a704d6534436180010ca2011404783cd062a4eac0ef817d073e0e84154817e874317fc667439f8d865fa446392ab089222b41cf41df879a077a1cfc6c32fd2233c42285ff1a2249ac5ca426b87aa194410b857704d61efc46392ab29a2023c670982d19a509ae1ea85a70002007410b857729a209aa14dc0b1053509be34095e1133a074425a426b8002011404783cd062a4eac135817d03bf4ac41cf81df07425754324826e84d7112413583f30b1e04745cc43f39a2a136409743dd957a123c57142b995fa00a45a2426b8ca211241358570842f085c1ee8b2315f62cfc15c85e10ebe2d041cd83eda9a22c621cdc59125161b2459642b9967e16942d38b0b250a2d02135d2370f7d085e13583dd29a2001427893d30da215dc1f685b5042e19bc15982b916261b8c1ca839a8573001433782b31aa253c41bb82b91b7a1644160869f1575085e9e98b1f12662d1c5948937053a13646de821702fa39fc577848f0d3e2b221f6cd5126c617842c685a5053a19bc15983eb16262bd45829845088e12f446e88d91e5621144258897113a11b424d827325710fae941802915e10f769e983d5a9a200fa1cdd4f106ed09ae13583458ebe0b5e2d385e084d71b4483382bf0e0e138c27084d70aee0d142da82d71b7a0e6c0be826b042f2d1c5808b29042e2122135c66f0566273c56094c3077a0ba4469877504d60f7a1cdc2bf09c6138473f839b12662d1c49b8aef091e273c564439b9aa219bc1598377072a0b0437189cf15750b5e6a8829d0cde0acc15c837705ae05f44348b13308a3a5446c42b9853a0eec15c437795c62b742378ae0868b1b44a6c870685af39f41db82b8857f00fc163804485730a74337874511b21dc4a6182b3964e2bfc2378b1c853b2d1c126cb01163e2ca494582178d922cca0ffc6dd30dd06b6b8583ec830f00141ae410f800a53c207fc66f0cf62c2a07cc48f15bd036e26582be81ab164407f40b38cfa02ca064c67d0359030e8d6894e802300bc00840af8162332a052c1511c4500a62bc926311921a44224869b247a15b200cc51b1bed004601487fe800f08e452e40058032001c008800507ee036c63540198032001c00280af0baa174c20481fe803302bc00385d50191001e008800507ee006402c805b014a02bc2e880d50186116c6248e7b13c6001c9c283dc8187029400c80af0c7a01ec02d864300aa16e425c808109a9029600c8011000a0fdc63580af01860294ab28dd0814b02944e489bf0bf626e2061c01900aa016c259805700221ac435c80f91e6e45840f4924113b1006600886b7021e292400c85d113d10066087801114921d7406186ab0c6a1cd437a800507ee31ac05785bb030e07fc00c8dd108c2584c794852b0aaa07643ac82ed1d79061e0088a490b7600141fb8c6b0d5618d439a86b90bda3c9c79b81ff08c63754b098df90a5612540c398ad042e603a0c3c0a51a4e34ac2ff8d28821f02bc08785d11cf6061c057810f002200141fb86430c6a17b412692c5068a0934269800507ee0044624845b0ba216e422180d50abe547c268822d000e4e144c38f3b1d5a397c74b82b2849b17442dc8643088600142aa81ff08ce37643a396131005001e00380051e42241476f4187815e043c2e880c8821f02bc2f68187021e004400283f718d60934739846103ff029419981fe849b043c008800507ee31ac05786b90bda1aac14e8555301e0294002824d1ba21184a8f8e570336556a126c6430c7a12bc008800507ee31ac052824d1e520ccc66f8cd10b1e33a2126c0a504990ace2b38d6e853b043c00280af0b76102400283f7002231ac0528f2d049b0ccc052800508c207fe67998ef19f5043e00880af0bda39dc00380f90bbe043c0c3c555196d043e0088f370c8618f478e84af00223c9c248810f014a15540048762821f00141f480a5167a0ae41bb40f9802216ec79c40c980223ce2057c1870023161c008805b00b2015c35886b9015e490406485c50b963b9426240c98022016c05786b90d62490405280570192171c7728a1513fe17ec50240c98c7a004402a864300b602bc25c86b90d6249043a88dfd1e2a00fc48140af8b6a3bf42d980110b6a02bc762805b00b262bc1ee40af814a2944c778a688033029438c98ef0cd22ed2008c0110b963bf42c38011015e172c2e280a5003211e4aa782e10c7a1ac42d98751097615dc06180a5167a19bc1598a84815f004400c85cb1dfa17342e580af0b0e07fca9340af9dfa564401595fb2a4d006600885c5021d004600884f7003200442e385c93126093200cc0190022171c77e4019802213dc35d80190eb20a3c2c4839b076900662e3863d1d8a1ac42b080c30b62155479d8cb903b100462c38011019203e408781b10032190c32281b9015d03e600885cf0192043c77e80a508fa1162064c63d0022173c35885b70ea2032408780190142378ca68803f05ad032600885b70d721ac429f80c90c7a173c3a886430d761adc2f686ab021e0a7407c803f05ae258c25796ad26e10b5e31e86b10ea20b5a14ec5852815) (q (ReplayFast.packedGroup 6 0x109c216913d226a44c448882d6811f132c2c2808f300a544c0918ac0811f534404782650406036c5ee88e70ec5099606d9677080209945ec44018cc6161452b8001065d09965eb860717b5023e38b808f040723e401f8ac0811f1c5c3b1808f158106fe10198ef1836181c60e40db871a036c20e832e81b709942d284cb08a232ec2d1858501b6100c20081be84cb09941c694d1008a2b1c55f8ac315922aeca6d86570cde1b8c2c894ec84cb0e34132441da9a20112132d4d1008a2af2101cc150406304a0dfc5a504ca06fc2ed8555011e002456142658b521072130c26504c1108e26f85a10aaa524429d440d81d6124c20643d582b60444a35439b8a3a146c8ac42b38b620072158c0df1d190a7637484e506ed0a6e5d5975e852f169414b41af88462e7c158401d8b0e00720d5c379025f4ba46ff401d803a172ca5f812e815302a4b42408b8fda022c0d7412fa9a204bc00e85cb007e2c8c1d086d10dd61bf2097c3d5025e2d1c2bb801d167e19bc0d585cb167e030419c41f58bfe2d0a0d5cb1d0566613c2658b0e825f53441ea801d0b9615dc2c281ab053a07d409781f705361644154429db0260e6a0d5c29d1b7a133426781ab20790e6e6de839a84fb60645a24005800a09f223fc00526ed11f600284be88f300143e9446f800a3962236c0051c8d007e002801e88b30014b7f4285800a0a1208fc005023d115e0028766852700141494455800a518205fc005017d106e002960e881300144d443f3800a4fc21f6c00525650fae00294b487bb00142794377800a24ea1aec005093d0b1600282c4859f0014167434d800a0d321a2c0050a690bce00293e085af0014a3942b9800a1ad2135c0050c95085e00286be83eb133426781ab932a2a5a00ec585003900a607a96f6803b00140148713003a140427784ff0356167c37681f506ba48020d5c02907da15dc0d5821705ae16d41358631168509ae58a82b905e609ac361928f304e517c13a8b0a85e70bcc59e42b9921a24245918ae3091e5c6455e426b95f65c641f94217868a00a20d5c01d09fe13bc014800529e504ee39f92cd01c31b8c58b4029a9a204ec00e83ed0aee09ac10b801d07da04ec135857701c200a46de82b90d3e06ac32e82c129c50ae6574866f06ed00a61fb82b90d3e06ac014890d12120f7459141ab87e62bea014c029035503861f6813b0aee0382135c3f70aee2d1c4998b01126e2bbc1358b412986123c4678ac9108a23ac34f8b1084d72d1c580865d16522c7c2bb858d299e47f209dc01d07da04ec1359897000a13fc27785770b1a504420481ff07d62bfc5938b1d09b247ec3b988df2f72503c56043eb881204be0ff81f7025e236446442b987d62bd45918b13160a0ae4c2243eb81fe0e6c3108651271a2c621cdd28307d62c2a0d5c39b163104ee00e84ff09de0fb42bb817d0356043ca68841b0276085a20dcb1f168e2c045948eab168907de5918b3d167e4ebc58c412f8ee249fc09781f70d864b7a0d5c3ed0aee16342d285a104d60a740d58b27163a613c5874409963e2d1c5808b29251e2d121f6c3d5003a13bc00083cd8b4e620a0fac5a903e90ae691d88ea84df168401f426b800a007427f84ef29e1085e15986751671077e1dd8ae28277085c6de813b03bd085e0ff8217049a1b0c0fb92df118e46ccbdc8ac1255e04e414b424d84de2c9210bc1ff042e1b0c0fb91c525be231c8d992cd0e7e189c33e8ac12eda05f42b88b20842f2bf45928b1b24c61fbc59b413b8d8604ec2a188d90ee24b7c0fbc2b915e9077e57e8b25250a2c320d5d8130e3e231c95591b3025e150c09dcb0516064a3c578412f95fa2c948fe8b1a81c31634c09824d0e3e231c8d991f5259a539c573401d842e04ec59e826b003a2c8c57d8b3f29a21b0c58c98272f3500762bb801d1b06340ca6884490e1a00040228d65011e0f349d58d3b177e368433081ab01c2309200ed4d1000a2cf43618001003a1b642d38577008a023c1e6831527564f1c0ef872102fa064c467889331065b8c78784d709e2265c0fb833d03f6086c0978d491a3e49246bc412fa78604ba135c21702762cf42bb83d516462cfc5a093af07d904ee10b813b04d60ce65a185ff167109ae135813b042e000400e94d10002169c2bb8045011e0f3418a93ab2f6a077c0be833919da348c4588ba68673023c0008045079a4eac19c85a70812620cb8c84d709e24dcc17e9701158a21bc25e87eb17ea5fb45c644098bfe33fa19ccd871a0e34fc08e8bc284d704ec2bb83d5168e19bca6882b28277085c2bb813b04d6534419c43f391ee23ec56e848f15710ce619c83a1964a0e7e2ff8b2086730bcc36197e9118e4aac19c8af3305a517c5784339855209d494742f38b4e2bf4491892716360bcc575848f2eb10bce26c86510e120f3459b85e70cda0bcc56c94830d962334424972302fa0c1cbbc42f388920c549d58ab1110a233c46384532556093c9d088ac84d704ec10b857704d62c9459486c32fd2231c8d997e30b1a625a135d4d1042e04ec2bb826b312d0ae658093af15e50aa62ff8b1685372d1415c826f8b222c6a135c6510b1a169415c83eb0d862c049458b1e8277001432882170aee000436c826b07aa1c4c2d3813b09be1bb42d6906712ee480449d833904de0aa436197e9119e211444b82f30536) (ReplayFast.packedGroup 6 0xdd483c913d02ca0b740e5836f039e07347f680e703d61f1c3cf800d20a657dc6c9448f86a60d5c0e2848f22510b7619281cb06de0b74894834920f20d5c0e2848fa1fa3fb416a848b856e2b021bac1e5039217721a4c1cb241a0d2216ec1cb064a4834829836f06a641e453a832503960d4c83c920d05b90d26829836f2b610b76ad9905283970d2488a816306de072c0e381cf1fda41e40738e050f8a52543d4914305ba051c24685131b790dbe0f2830b2282066c84c911f2bee069c7ce8349072e25f21a4c1e501090ca6073817983a63fb2048c177222a05ac83c8179227a05c4829809102020dbc89c85c12286146c1a4878706521eac877879f06e90dbe048816b02f205c40bb815302020dba244d13514d638221b7d13d20a610cc6dd911520f20dbc8778c6906eb291c192911f24120a541ba436f82220dbc194968688130554088889b026608b43d187a716a220c4433913107fe183c98942ab8236049e051966127560652043d053010e4264089819f091245048a185cd0b9244e489e800102c210cc192813504161e7483c879103723fb46dd82aa810f0404b15966101463b2c88f937900021b649028045032a021c0128127081112260cf85b72281121e2438ff522b6124c8ac4487890e3fbc2488ff0890f12546e0439b873641f2235c46b247247f2240c34f0a7d11d61de83b915dd06660cc8264880f15640044401803a17721bec6f906fa0f821a4c3490f0d0e7e02b9360802b117c00a425d84b2221c3498697124a0972158c2e905da2d24158976b17010ac61768aa305da0e7c5b282b102fe0ba45a4893f16ee32cc0558b72873f0ac40bf82ed05d22d241cf986d0e2a115a1cfc2b107e605fa158c2ed15460bb45bb84d905622dcc2ca926d11b249fc225857502fa613c2bb851305cf1cdc132c265007d0ac61768b7705da2a8c1748b4905c2136c92c8b64802b19bc32a825511c60bb444f891d07be1a3c1f18239086a058c00a41819c52151c18497ab0ffa1b1c1bc89bb0d4905fe0bf8ce30562337c3b0818085630ac4173817f19c60e7c3ea8c36877f0c94000439f864a000457942e795e6000466f8bdf02fe338c9ef8b7505ce2bcc17e911f07520112197c6c30dba5eba0bfc71702fe00fc57942c7803a176a0bfc2b1058e05fa158c04515e509fe000804306264bfa101cadd15fa2b2c7148b00819b031436a8587019a1cc4101824d87520002101c0c50aaa0112062c5870daa033439686332d76161c36a80cd0e5a199432687312a2615742aa903d018a0ea41018b2315f62abc574844904aa0eecbdb8b348407080c303871915ee117c5724203967a2c6c5588afd165e2c9457582550c9d03162ae8547019a544c36a85870e5a1554091903d0c7603141018b3d16362bf459284491db20352101d54d0cde0e7c15483bf211d048e0ff8b1f0dbe2d12066c1230aba080c15881230baa16ec2c387170aba15542a3840103fe101c1268b19167a0334574894715ae0de445f940f29bd03362c883bb0e86237446d87f510b24afc0a081dd03b60f3c066832f05ca5ec2126c4070aba1554091840103fe0ac42ea85bb0e2e151c337827f049a2c6c39f88dd11b61fd442c92bf028207740ed83b7019a4b4c23a427f880e15742aa8123080207fc15885bb0ba2161c2ad85470902121c1df97e32f7209fc5604487928e181c572448185da195433783bb28f6095422f8821114e510c30883df07c61a3c225837d0f99101e2ae8555024610040ff82b10baa16ec2c387170a8e101c5578ab1154e1644bee88dd11b61fd442c8883257e46e40a08a9f03ba076c4a380cd1542181423ac3cf29bd101e20081230b0e15742a384ad3076101c56b8b3d1c522ba2203c5870a8e15542ae85bb0baa048c20084ad307607fc15887170cde101c56c824d16362bac23a873f29be236c42c92bf02825cba203c587307612b42ae8555024607fc2a384072fba0efe30383be880f2b3c7148ae08563048c3ae85bb0ba2161c2ae855504060ac481e817d0e22151c2038b19062613642c884890aea1114224844b15f62c2c33194eb090e12046f284dd05ad12263b988df0fde2cd2203c1ff080e12161548b1a889b0f14b35440782fa1c5c26c859101aa5f7471e84450892113422588db0b06216443b85211052101c24285f90c12103a242caf70cc653ac2438b071bca12c2158c5470aaa15742ad85870ba216ec091817d0406175415884018aba048c3ae903c863360645a042b183fe0ac456c8b3d049a2c6c337873f01aa270c46d844908962bac42c8afd161a60ec95f94eb0632050470e42b185622b5c58c8e6323710ac615886071bfe0efe46d888323722b4a158c3bd158209fcbf188db110646e456780d50562112c566427f856228a2101c3a11645048e3ae85d50daa161c2aa81230002010c13284ad07520efcb7c82fd05360cda091c75d0b0e155413281230eba17542dd85870aaa000402184ad14ae0ea413f96f905fa0cdc8aa85911cc1048e3ae86d50b0e15540918203077e00041d4804284071d742c3855504c9048e3ae85d50b7617442c3855d0aaa080c09182658002251c02142039efe13ec2418dd302ff33840bf8cde82471d742ea85bb0ba2161c2aa8001008612b452b83a92cd60f24319863903960bf425a83370e9e07648aa40db8866))))) (q (q (q (ReplayFast.packedGroup 6 0x7240ea81d3213244a47f686c1056e43f41ab80848037151c00c800520f204ac00d90bd0bba0c2c194922b0226360200dc075228600648a0800520f206c484c819f2d3e044c2b3879d0f6a06e400d4075800a06f483c401b95023fb200cc019227a155400c913d0b9216c42e29139000a41e427b905300363fb40e28473217a03d42099098803742f48a1800520f2006c84c81c7292a01d4043c045007e54040004075800a41e40e3848f0109006e0ae819700350066002907900ae3b2c2a3801d0b9a16dc89c91430866006428c81b1226a426403a850300c606e4189850109e201847f68dbb2262085c22a8495285201041b291150f2a0e14b4b4075800a41e40d89099227210cc8a1905302c2044c03a8f9d03723fb46dd849528521e543d08087026501d601e800520f206c484c9143227205ac6cc819d03de06e40308fed092a50a4b0f879522621df41168b508033001483c80570a8e00740d89099000a41e402b8547003a173489c84330b6e450c0dc8fed1b76125404f80d30f2a218400c905302c2153200cc00520f2015c2a3801d0b9a44e42198ecb03723fb484c85b72286125404f8dbb01a61e54430850300c613c42a6831302ce085c1ad9114800b050400c82d1000a44e42d985c500ea007402a839f012101d600c82d1000a44e42e2913d0b66450c28d801d073e241a002c005227a10cc03a8fed00320b4400e805b226a1474a599318800b001400c84f705a101d602a800500320b4427b801c800b006485e80f502ae414c0028cc914e207aa002d053003242f407a8075227a58dc00c82d1000a1614b09400580320b442d89143213242f407a81571fda12540028e4503d5001600c82d10b62001428981410123447c70d8044800b006416885b1228642f407a81571d961e1c3d787b30f5220f43cb881f0f8a07ac88f8091226a10f40508fed092a035c2cd83bd225204941cb8001008a1b6400240a1abca584cc8086670512000490282cf183102463ad83752c0501d68298019217a03d425d82d10a8e10cc2f080752132073400e8fed00b6122203ad053022203d40cb922a8033006489c81292132045403a85b70b92450c89e851b270501d600c8129228201d489e85d90122414c050913908660b4a050d1390a3a44d484c81c11fda36ec050845b08c2063a050c51d226a144c219815b009e29ec246939322620bdc87780a1048208d488a90fd068248b2050c04f02b6010421996ab00f21dfc42988350992181c1ff40758122414c8a081292132045400c91390b7a450c2b3834d1f3a04041a49135087a051403a851305ce0284b0942e7a28242642b38fed1b7651641738738814310f490e80a109f610120a2c1012272123424a8fed0142584c91783f12cb501d608a965110fa21fc3d6883d0f2e051403a806d2852130c1bacfed08b6584a1a4c115084e124428f965110fa21fc3d6883d081a05147f6806d2c82584a048c129213245040cf8155022a006489c81330f3a1e8c3c8878b069244f42ec8433262a144c28e913506ea44c423088891f3a04040e08dbb012210221bad5c727263fb46dd964a869305540949099022a067c09987a710f2006489c85bd228657442c0851f08b6118489a818f842644c2094c0192272063c89881b31fda36ec1a4812906ea414c0db91430bb21d6c89a855527250dd61a4818f226200641ba4129869200640c791310252414c1bac4fb26a904a61a49141003244e40d98fed031e44c40aa811105063e74b1581b7300204a42ec4349831e44c400c91390b6e17242809143227a414c16fc51b08663972141c1a928ba59520c7c18f036e450a0c7c0192272063c21681b31fda36ec24a9610831f116c231818e803317042e985cd228644f48a0815b0a360064898842f0416426498c80172a36116c233818fac563e7200cc5c12286174c89e851b0b9a450400c90532ba242641ba8f9d03520f5200cc349050617048a185d3227a146c0ad85cd228205047f68019213204542b3809f008e1ee43d587b300021edc40f86d9031e165c1c6848d05be011200cc349021205c45a8822d0ba644f42e0914306ea3e7401d80e5086e00621bac4772c550d262e091430ba644f428d815b226a10a41a481b31fda4c642a68497002e500442e43498b82450c2e9913d226a10a428d82d3817a4262168d0bd05a20b4c2dc8375227a44c42d0834886eb0b4485e836f0b7244f421783751fda039c0e595d721310dd616885b9227a073484c80bd0a261474a4b913485a342f42ee85df03960b42169d0bd066a42f41b7913901ea575a168d099022a42f41b791410b72450c2b382d11f3a258404e874885a316e40a08ecb06ea132c0ee81db238e0b4416982b886eb42f41b790992bae42f407396131fd90d366cc81a1013a1194a2480b88693072c84c82dd226a10a428e80bc866b072c84c42dd89424e4a0e5c37505ba072c1b79141069207240e785b9039a41e489c8fed02ae644c3e393010f3e31bc0068f9d20a613ec4be95f7066a4ecc1ce8dcb305d0d260e583751d960d2482984fd2bee13b41a68d92869307941b781cb0bbe450c2218349091e41e2221c15d02560dd422181cb05ba0dbc36c849d091e41e42fe800d0a3e1e7c89a87c71c0a3fb42518a90893b1b6476585130bfa41e429485330626085a1bac1e50bba) (ReplayFast.packedGroup 6 0x2040129513247e031451584d50bb1009605085871261008e0118025014224c402587611215012e0508931124201ec03f88ed060a0bb43b08004804b24a448c85ff1241008e00683b7014224c4025802311ea0f4c1e78939158219f412c802512521b74a2387410f925ee43f388a711e623641d691d311da005449040258dd6248401188f5001a0f3c560825907a624e433e83b700b6016402a805705d2511c1ef837306da0c1ca1f80b30dc616342a2890680470f14006c10f004a008c00681952db500360bd810f11ea016c02a819d0b82170c2d2893912060eec8bf9183092600320bdc10f004a008c50e410f82f607442db810e83a305ec03d80a11262016402a807f03a20b54182810f0b9e4b3a0e8c90f02f601ec0ce893915820ef402d805500fe248418182e92252449c2eb859303b9067605089310b4e51f20bdd6ef2db605f4487810f0aee05ec2d3893882f716340bd89030cf65af43b988df0e7e1b8ca68890682f701641a885ab15822564483410f814224c40bd89290d9e087c087417b814224c4b3586f302f502860ce893912421c5c02d8057121e075c56080a10ec607442c685912d42241a0e8c19d0e2e248449c81d7158202843b183bd05d207440be890f0cde194402d805530ba237446c8557112e49fc483868f2a1212ec22581ddb0c6240a0ebc1d102fa075c47a890f124219440ce893900fa01ec02d8059004a015403f83510792240c16a844b25060c1406a85772756241c09f842283af2484328819d127201f403d807f01020b04408821511e107460ce8939124219bc328807d00f6016402a805700fe02040e888f507760b0447883cf1c56085416a837313d507460ce89390e2e0f14a07977b2db64eac56081e51bf623b20e5c555073d0676490819d125217fc48c419d8dce1d7c050987f11e1028603d807f054e0ba4050418fa9221424109853a831707a480c418185ca2aba0bcc29117f905ae52181dc82d30ba4560414591d2085a09ac65104b904ae2db82b2825319bc32a82ed04aa51ec47188a71989049629e82bd245e4e42086c2e50009036e17e800481b31b740c040d7892a3fe200ac3bb0029033e22480d4815f0d1494b40618336588a013c6a71c9500367fc800d1fee015c7e680252bf63f24ad880591fca009c030800d1fee0f5c7ef81f300ae3f3401295fb1f920554088807d010201fc03d98c7051e00141388023018e000419292050a2201143e7851328a901867a6807d004a02bc192813f1f92018402b95b11f9902be0068ff7004a02bc7e4937f067e3fe2057c06100ae50247e6406180b6404402b8fcd0352068c80d8fd90b6e40742e698630b92147c533853d13b1003602c80571f9a0dcc06c80d700c23f243c387ab0f3e00340578f4d034606747ec83271f9d02be06b80611f92015c7e680d900b21e1c7f287b10fae01f403d802300fe0204c638271282a3f7c9048ff880c3036402b8fcd02b201843d8814680c3033c03d806100fa020403f98c704e2035c02c8fe50fae50547ef83431ff1018606c805900ae3f941198fcd00b640440308f4d0076036c057810d1aaa036402b8fcd02b2174c17d9016821b056408640af8076036402c80571fca08cc7e6815900c202bc086d2c10f5e051a06dc4250852402c27d901681af009c03f832501ae3f7c10880db052a3fe206dc07f064a009c06b8fdf0422036402c80571fca08cc7e6815900b640447a6803b01b63f243c387af1ff20a2c00280ef0549035e19280d681b70c9406740d980ae3f3402d90110a3e407428e901700b23f94119815900c2036480a84270b6216f480d8fd917de036c7e484fb03ae402a06dc111034a4d6a06cc0571f9a016c808851f203a14742dc901681af01f4012853881430c0c002407582ae50ba00dc0011581006609983bf0269001600290790032006c03a80d7227a05940b390bd222a0d4c89480a106ae06e4a5f90fd1fda0b54132848a81af006c06b90bd02c64454002907902ba414c765841a81af01d484c801b00da00648a0800520f2174c2de91392286159c0dc81bb1fda44a4a2c849528521cdc3c9879b0f6e207cb28851304ca02161dd818a80eb001483c80190362072c85e401b803201d485e833500ea42f400c836f010a024400d8fec8123039c72d8e04810b035c00dc00520f2006400d913d012216e48a191410ace572c0b789bd03a23b2c042834f06ae0d6c1258be505ae61e46b7408580ea021206bc48d003644f404885b92286001483c8fed092e44d4298810c8123006403a90bd06de006c89e9141000a41e489c85df01ea644c29687c70f9620b441e8091091a074c7f68a6b2c2e4e4c1f3913108c2036421683fb0c161322048c01900ea42f41b7913932261f143c880f50bbe001483c942902f101d600d913d0aaa006c89e85bd2286174c89c800520f200648a081b12132159c03a9053033e044c0dc8fed1b76027c24a8f1101a501d600c9141003644f42de9143000a41e40d890990ace174c89c816f1d9652540dc80611fda36ec132809f092a034c23c92250f2a0d6c1b280db070a24243be401b8032450400290790036414c0b480750362426404891430ace0284a4a81bb04ca44a49128b2907760ef457193f515810286002815120f102460029079037a01d685e801906de001483c85470bba)) (q (ReplayFast.packedGroup 6 0x4b842c685950b2204f409c82911609063617686551656043c0bf86e30fd21dc4a41888526961e1447087750cde237444b925d1126087c05c84bb11b621642bb939f0d2a1c5c39b81e502ca055c291858d0bb662842ef40b984a601bc11d824104f609e41f2825708ca02e40c6991284a710d46e183e506fe2014404880b0fa24b0429b987304f2094c10441ff87be0f8c1208163100e644a0bfd4d116562c6c145810f0e2e0bb413883c502fe269c1da417f87861cac560410fa9a209c4087828b02fe22ac45488a703fe224493f91b3079204e413482d5162e2c0c06885a530a505fea68810f163a2cac58d828b0cde497425d9677052e05fc09c84bd16061694148426b8d0a09aa09ecae3121a0052087c2f529a22cac138866f021e2b0406d81ff24ba04f45928761164d04f633783bd0dc65ee446e87f525a603ac3f5813d086a032411a805109b2164437197b911b621641de96cd149e55e2087c30b0dc62cac32a82ed281e05f418b83210b225ffc08787e706390c8659286eb0ec21b3c06686fc863b195433797e101aa18bc22e844f08965b84c399302862f2ce42fc8b3086170c2c46e88d90fd6224c44b91d305ea550410f801486171b8c33782ffafba077c92f42f5a9a219bc4128821112e46cca3d925d09760bd43718191afba064457142f58cde209444b925d097620848d994d105160b9e15d819085af0a5c58e42d5a4da123433787370516503c0be8dbd16261cfc225862885a719bc1a89259048a5bb40c841ff914e46cc56097b90dc6225c0ff42d18c76490a167c75d0ec240f20d4c1a928d90aa658c848505524f4c58f42b38cfa2b02154cb1905170a2c5678ae105522c6c15984a916390b1e2c385f285670eec32886cb25262c5a152d6fd1b790a761dd82552f750a5e102876101b62a9a0c8c7370e7e5ee42c68ac1281e064414acdbd05231a1406f80d1096907fe46e88cf154e2b0406d97b90d2207fc9cf876116390a3ec33828b85162c7457083bb065e269c58d428b95c20a04553845f02fe198c2c48128831f137c0928063031d09ce2e6801c843f615448b41ab83564a841e283210752000436a8f0f1cfe40f20d5d2a1281e0a2c1398001075605a417e8ac107e639fc1e280050e4e087c54f8ab1077a06aa10fc737024619541de88bf21263ad4892821f0ad246fa145c3ab04e6000456b8aaf1cfe503c59e8289af862b02139d3ff03ae251a137c53f0d7a0d1a132c50b11de1422130d4d1008a2b0206dc2ed01b5010e5ed804317a6156456086d30001010e5ed93d30a26010c560420385020004101421f95a20de45924203acee0a620c1c1830e220facb3b82810b12132c10180010b4a2b041de8259043e079406685da84b337fc9488b36843f23843ba841684071c44a7583ab050259dc1f5800115922bbc5a2979515b5060e0c1828100022b2a0c1d2ad043e19940c183bf289a2bf20c1c6f3064a0efc56e820303060eec2a381e5003a1b5406c421f96020a04000421d8ca6232c95c827308a5085635386af06190846378846c840b1d849f742018ab206720f4c6c50dba0eec1848379030638a455b87c9297607a40b2882104020f7c079860d05e907ce3b8989083d30c241dd97cb2679077634b869129a9076e0408ac0828f055c982814683af16d40e8c5cb0b9e171c0ce412b85d20012006c00d0255073e00682b283970034200419d801a0b1a0bdc00d04c103460068296818b003414e401d801a0072059c00d070d02ae006847c809300340244097801a25a2045c00d2c69020600680aa80ff0034268407d801a0c5a03dc00d094d016e006899480b300344514057801a264202ac00d131100de00680368097003404b4025863a5282011c75d28be00041e684d70ebe008c6998d350d865344c4880451a3a231cb82857d11164aacbb04023a8be17fc102400d80ae0034a68800100aa016c012804b09622764506805900f601fc06883a92df20c0c011898080af0034000805900aa016c012804b0962534402b80d100fa0ea4045407d819a0166006800129a2016401f404b801a012c000819d07a2073cb3585b52a01012ea68800d000206741e885a704ca16d49ff402580960094062807d010202cc2e2839e8103012c062802500f6016c02b80810b7216742a0920b09a901f602585c10ba60e7a025c02502f6003400080452a02172cb354025809605ec006807d00f6016c02b807f010200040ce96ef2a16174c2eb853d13e200fc9d5802505fe24f4002404b801a012c0cec5a704dd012e0068a8302f6016c02b96ef0ba617342eb853d146628342be804a82f7075c0e8800d00fa01ec03f80810002073c36c89f102f60e5c0e584d52d6206720e5c00d00021b6402d80571456076c2e585c50e5e072a0edc00d1456000436c87350339075e0da81d1801a016c02b81d10b82174c2e685d70a7a06620e8c3c5001a015402b83d103b5072e29e803e833b072c01f417b80fa01ec02a805700fe020425b89f0821f19bc6e640c58ba216fc1cf40b3819a1772050c6c305d22eb202cc05900ae1bbc1e98eb6804b0f2c012404b80b6015c72a4025843a280c1f6402385d22592006c05b00aa015c0508931001a008c0f281c3004a175c2ea875d30c614f449089391206241c2ca83cf2d9a2b02012c00d004601ec0e180a11262) (q (ReplayFast.packedGroup 6 0x1f1cc898eea801714a4039800109d21ab40368e6900ce383c01e805f0bd2179406583fd105a20d43d3949b1b6e393400581c50ef2039c6f540cb884a2a3477340c180e600040368e6900ce383c2f585e90bce17941a983571dc23a6c06082210fba1f7c3cf882d0f2a526c6db83fd1c9a003c03881c52be237aa060c2311d620c0477d407380da39a40338e0f00be36cc2f585e90bce179419286d917660d5c22a8e9b09d23bcc0d281370f3a1e8c3ed8831044201dc1fe406d80e6019c70780c11dc601b441a87a7019606c472640cb80be044c099819f0b923bca060cdb30bd6179c27c84eb08aa3b3412080bf84423a6c1af8365042d01ce0338e0f00be1f743cf882d00da3b8c27a8ef303623934089969c80db17a42f28cfd0ba63baa033c06700da39a42f585e90bce17940398e9b04421f7441684fb0ba63b8c67e8eea80e736cc05f406780ce3b340b78db3046601ca036c06d00c502fe1af8365017d01ce74d836508f101b603386d91d9a36cc1ec8ee109da061a033cdb30835017e6d9805f1cd205740b2816302ae383c7778ecd083638c202fc0730bd6179c2f2805f1dde05840ad81671c1e38c476683571d3608843ee87d100c60c941a080ca80bf030471881591d9a055470781531b66017c74d835908f1017e0ac8ecd00ce017c03981530bd617a42f385e504421f743ef87e30fa21e543d8806d1bd603ec0e081b31dee393408a87690292026404e851f1b8e3b9cb1489ab04e2092c1178e8280db1f440ac8ecd02aa383c03985eb0bca01b404f809b1c9a371cc1c9207064a032e1048e8280db01b4033805f0bd617a4af887691dc204540da8e4c818301b403985eb0bce06c40dd81b91c9a3b846f5809f01823a6c11087992be103060a98db306ae0d94766815f08f2383a056cbaf06090286065813b014202b419c827d250a0e82056c0a1015a03e40eb80c11b7a063a07cc13b014203e45a3855d0da2032c2238671015a06340c893910a0e2c7c5948dbd09ae15e48fe8f35030506465a383f729a22c7c5948dbd08d5063609d80a101f2032c056818d0b1a2d1c2ae86d10ca616845948b1f0af247f443788452cfa0fdc71d8506831b163409d80a101f22d1c06584470ce202b42df85a1163e2ca42bc91fd09b23c940c1c86f1096225c10e849a81f302b407c818d031e16840c1418f827200340eb91a0831b03e42c6818303ae0cea0c1c0f90712116c2ae86d104264e4207cc13b019602b407c8b1d2ea22ce207cc0cb015a4a1458992852ea22c82050d3d30b4e02b4065813b01425c6456081f50ca6179c65a88a72fca22a43b884470ce22574a4185ff15d62ac4ba98c70814303e43388b3701422ce20bfc0b9156104ee09d8298827b181c38c413b8b0e04f436787610aba09942f18171027504f622d981b0d9e15743b0826502771b3c398813b27c617ca09dc3a9241e06aa09cc5c504e5048e55480b9165103e6b8c8ac0815b12f40568b110b4e04e407c84bd024612ec329871f0aee57742ec855d161904e607c84bd015a2c44091875f027103e625e8b05097a04ec58180ad1622231c9558123120223f48fe8579089222b40be813d116a4fa407c8ac0827b2c443af8275161904ee25e80ad1622048c48088fd08b612ec376859f0aaa2c142bc813b03a216b426f818f15820ddc07c413b8b3e067437687550376480209ccb0d0d866274582410f821e520a056c4bd0246194c07088d90ee202b438f4123897a12ec5878123161a04ec09c8b1082771d843808407003a178a09cc4bd161e048c5868761017255c45524123897a181c583410f918e1dc48d9810e80af0f3c15380e111ba225c33786850102037c091825f30065b0c17082f90452015c9ec96fd1aa21a3c25d973880af0a2c31c864708a2015c22c814d2a821b8c07088d90ee2474c05c866f077616940f1813902fa164446089c3164e0a045684139a0020b647d7412381020a2c06f8685079e02e45548aa10b22048c222864901aa5b0c16d817d11a9048e1dd80b9079e169406f8685054e3c2c80092af05b211bc7d740e1a9a204f40bf8ac129a20384337818302761cec3428715078604e40919258830705fc56094d1021e49fc07082d507761cdc56f818d03050386337929101c2497a0bfd4d12f721b8c1de8dff021e1dc405c82a916362a9c1478205159e520c58e410f82fe1c540c894d1021e1a141e1813924b20aec091c0d1050a0b4a087c17f0e6e534408788a915825ee4bc986e30246194416b419182fe060c39b818da9a236f20c1c66f05761cfa0bfc17f027a0634948810f115202e439b8aad01022b04bc986530ca2060c59c413d8cde0642087c7f30cde043c09e819185521b8c17f413d82fe04f40c6c3bd03b504f609e858d02fe12ec337929124be096457386db0102054456082e92496156410096a1043607bc20a805b04dd05fe09e817f25222c24c308b2082ff0eec39d8adf30a22b8a09ed85d259a0b32087c4bb0cde534417340b98cde02e445488d924ba12ec09e40b9821e05fc371866f13ca534413880b92fba49b4bdc8ac115c60b4c582413d8cde043c4f2817f0dc653440c840b9821e1dc49cf86950fd21e149a588852906474c0bf86e329a22cac32a82ed0cde237446d88e11126225c42c877524ba12ec0ff83bd1582087c05c818d07ca) (ReplayFast.packedGroup 6 0x17e869803d22e605940ea81c903a6459484e8ff90d820adc88083571071015613880da80a720e48b2405181ce074c7fc403d807a018c0e481d5278a0f4201ec1c91149007678080f501e6039c8b7911f1ff2584caf2866708e20a1c1ae82c5238d002e3769200800f11dcb09400380163bbc02880071c62014c7078111007a000c00e8ee3009e17ac2f480470f561da402a80992c7a371a02ac00b000e38c40298e0f00061e7c0d482731de5002e005801d1dc613d4779800300a6383c0038e310ba616e47348ef70a3e585477380e72882128c6f5400b80a6383c00180071c62174c734800b14ed014e00e8ee309f63bbc028801d1dc6001c71885011de601546e380531cd203b40d3814680a7007477180551b8e019c7268051000610fc02f85eb0bca04240b8983900960c9411680531d0608243ec8867086e1532029c22d00a200f40038e31009e017c12582491d9a3ac4077805280cf014401e80071c62013c2f585e9022a02743b487ab008d015600e8ee314b6000a028c51300060074771800700a238c201ec003003a3b8c0038e31007a01a403580651c1e13ec77782a10a26014628d851d1dee0b74773400380aa383c00180511de5000e0018eef003a13d47714051800e38c408880511cd23bac07a95c880ab000c777801d09f63b8a028c0031dde0074771805109f6383a028c01d1dc6000c77785c91de6001c71880511c9a045402f819f02661e9c43c80550b7a3bdc28f85811dce116c1094055800e5744718405180063bbc02a8dc70aaa014202ac0031dde007477184f51de6001c71884fb1c1e0444775805f050606cc6f5405180063bbc00e8ee309f6383c01e84411dd6001c718804f00be022c0d9822d1bd603aca0b8ee7084e58fc036400380ce39a4775801d1dc601cc707850100ce39a477580731c1e05c421980071c62017c7798075000604547269839064a0154028854c80ab10cc00e8ee3000e38c4027805f10ba217c4318837260220f402a8ee7087201dc03d8b511b8e038c08380fb08ca4b047588deb09920bac05d407790ca1f5c43380071c62013c02f85eb0bca08b403c820901ee3a0c1248eb080eb3bac21980071c624c640338e69000e38c4028c51b00a101ce00e8ee3000e38c4027803d022201dc77b80750a2614740398ee71bd64e4c075848d012e027c0db8e4c812f17ac2f491bc80eb001c718843300e901de00382df1c6101d63c387b300be58c2039c01d1dc6001c71885130a3a571c77340679dd607942a3819d0866007477180071c62019c289851d1dce16949c94067800e38c402f82fa80ab17a42f3851d08210086a3b87f700e5007600e85e90bca10c41fe401d88620084734882b0f5220cc3eb80071c620074071805500e9007603b8e0f008220d400e8eef000e38c4027805f1b6601e40338eb1047a08c411b8ecd1d363a0c4748359023d019e0038e31009e017c41a804100f208b400e8eef00ee383c0ba80211cd220ac3d48837012e3bac0338deb01fa26ac77383551dee073403ac0751c99019e00e8eef00ee383c0ba80211cd220bc3c4882b106e01040368ee700ce040c6e3809b2c4e13dc0d38ef280db17a42f3806c80ef20ac3d480072b6638c2036c493081d00760108e69106a1e9c0038e310a8e007470781111b6e069405f401d906621ec00e817300da3b32039c51d1c1901562f585e500de03cc0768eb11b8e597c1468271040e3a0a00ec82b004201cc726882d10be0fdc03b8dc7003a028c2a380071c62017c52f967100aa57e42a6826d0a360cac77b401d8a8e007203bc0211cd2151c41687c700be01dc05fc01d1de501de07681a703d501ce3d480071c62017ca17402188620082033c8351066001c718804f00be179c21e89ab045a01e407b8eb11b22092474d814f1d05008601080671ddd008601080519dee170c77d4021905a217c0038e3100be146c2a6400b8346065c0d28dc71c9a5a2c7794007800e3a6c11a80bf1c1e00f40398ee300ee001c74d805100163bbc02f85eb0bce08843f180c10496032c75880211dd610cc3bd80f501d639a40dc8dea804310fc0858020819701dc060824b0bd6179c0038e9b04421f6c05f8e0f007a01cc77183531dc201440058eef00be5ad4775843f13460f6c73440c180163bbc21b85eb0bce001c74d82210fba1f442f28e83045e01dc1a780bf06961f9444087e31c1e00f4028805f0ef6185c30a86f305de05b475840bf80e63b8c03b835b069e36cc1ee4073800e3a6c11a807280ef002c7778ecd0bd6179c0038e9b046608843f2888100d901ce2f585e7000e3a6c11087dd105a002c77785e90bca2772003c00b1dde36cc2f485e506ae0d7c1b28ecd000e0f74771842f07fa20cc43d806c800f0d5c766800b1dde2ecc003889500db179c2f286f7048210dc30b40079c1e3b342f2879f0fa2001c9168e8280cf175477d400b9b6601b4734800b09f213ac22a8187017e3b32005cee301823b8c005806d1cd2019c70785eb0bce3b3403980770d4e1abc0658e9b06d208843ee879f2936071c72640cb86c202fe1ec8ee080ef3b8c005807300ce36cc2f585e70a1e02fc2f485e50fba20b467e85c51dd501ce6d9823304723a6c741835f06ca0512005c07300da39a40b7805f0bd2179400080c11d9a002c1168077047a0ff4758882d012e)))) (q (q (ReplayFast.packedGroup 6 0x3b4c0da9165002601144c5808680270aa44c596f915820ef458f4007801e421c08a8017001a45bc00385d3002e00348b7800f210e45cc02385c11da5001e0039173002e00342e9916e800f1eac3db80131ff2001c8b3842f001a45bc00b800f210e170401e4007801e421c08a800d22de005c0038fa9013a00848bb81a10312159c2e09178804300348b785cd002d004e0079087022a00348b7809f002601bc038806501ca03a47d4911f0042296c8b34021801a45bc00b81710a8e1ec443d87d70fc61eac084800f210e0094880802122da10ec02580590492451cbe490f1195617c4b5382a700aa1862010c5f50041009600b800d22de04240b8800f210e013c7808d91048a10ec8b683e90ed207c411582cb05860ae41494013813e003c843815b0f5e1e5c3d58115002e00348b7810902e2013cae182a70026447c9fd90f10492012c21f843b22ce45b402083e9065a1da488081f10455004e007908702b600348b7804f086e08fcae280dd22ce296c7d4400d803a005c0079087005e427400680e3020e03ec08080051ff23ea4009917302b610cc012848d092645b49c9916700561eac3d793010f2e0374af582e32b8500ae017909d002645cc007908702b650ba012c00f0ea6421a006c00d0027005c2e485bd22ee45e4017909d0ace003c8438115003a13ec8b3842d08c20664009400d804a45cc219800f210e00bc84e800d007900968b98433001e421c0ad802f213a013c8bb80251f5200ec0d0846501e258943c4878f10c21df442b84c90c26154a012c4bb002e17640b8800f004a1b6436881c30429009625d801d002e17648b98433005e42740b88f01004a04fc23f80330056009c0638403001e421c2d280bd0832598a012c4bb003a005c2ec9177001e421c8b9815b005e42740278325004a01142d281c105523fe428e80eb22da4e4c8b3846105ee43c41a091472f92090464c4025835a0c5401283a2805f005c0db802f22ee45e408d8017307212ec0da81b326aa3fe427d9167085a28c40938fa8805f003c843801709ee45cc0ad850122ce16dc0d9858522f23b4c7fc962b00a63ea200ec017001e421c289801d22ce15548b9815b005e60e436c939100a23ea42e6916f01e216dc0d982ad01ae45e2029c0e5092a0ab2028d839036a0aaa017c01d22ce15548b9842f001e421c84e802f007b082c8bc402f803a459c2aa9173085e00ba00ec4fb001e007429e803d0a0204942658212807b14042ec401da2e60074017c513002e003c84380bd036e427200ec0170866014200bc02f001e421c8698157003a073c8bb80171f521dbc01e84fb0b72459c8b7842d29a658e201ed17721a600742c6800f210e055c8b985e3097600f40e6909d00c255cc289851d08ce45b416e9166807b003c84390d302ae3bfc0018ff91282026c0f587c50f8e1e4498080d32ca602dc223867f08d209443c0884d093210a428e8a58802f005c8b791770bc613ec8b384610aaa156c0ba90d3003a00bc007908702ae013c01e83e707d259248b6403d885a0fe4539882d045a214402584c902060bc40024017a2ee434c00e802f001e421c0ab85b922e600f4030909d01463924b1e845b22ce546c2178017263100f601785b922e645dc869801d001e421c0ab804f0a2614748b682dd094210ec8b38419085e0f9c96e86d9007a4274724920d08b6451c1208a72807b434c00e800f210e066caeb402f8396155486981cb001e421c0ab84f70bbe00f401780330236590cb0b909d1d223fe42468090805f072c01e84f70bbe13ec8b384fd02ea003c09f802f2c86585c7fc848d0b16133c19891771f521dbcb3d402f8bbe45dc007908721a6055c01780531f521dbc4b084670f8e55cc980909d2ca606547fc96f90105014e01785df020a031c2c58092807b072c27b85df22ee13ec8b384ed21a600748bc800f210e45b428f8061213a046ca8680531c920fd4051807d0079014e8bb800f210e434c0ab8fa90ede25842338e06807b177c051810522ba392401b866702f6079c13393a4801f019c02f800f06c60d6c029400f80be434c00e816f007a3c0403581eb00d21f1c3cf87c50f2200f4031805f21a648aca4d800f213a034c0e28ff880d705bc02f90d31e020574034c47920c100f6034805f007a3a440e39495010d0076076801d1f5101a602f803d0aaa072a031c151091a00f48bc8063038a3fe424a849722de45b421d841e80c7017c869806920c2123484e88a5022601ac031922a80d701a4830909d0226017c45290d31bc245ba034c06709fa13b402f8f0108aa061c029406780be00f40e540639e0203cc07680e7223e3ea47fc9613238e11c423d82c480bf05440d8805f007a45e40dc81bb00c645cc84e8ff9013e01a42e6806680d34274830811322ee0c44b4f85672cb1019e84e9061022645cc0b08ff922de03ac24a94290f2a1e8403380010265019e19293c5008a04c2031c1bb22ca06e47fc81b1007a45e47808119292a4a8403191772a1e13c4236836522020adc2e68045052a2b02031d2a122ca42742b3804503be2ca202fc03d22f2174c2e4916f22ee15540d8909d0ace06e40dd81991ff2459404f80eb092a516406987930f6e0212028c5c122dd00f60de805f0392427403190610226434c028803d2455018e0b78f0103aa459441c835b08f1) (q (ReplayFast.packedGroup 6 0x6200ec3a900450056303802f00461954337870b03ae00cc00e8dff11ba236447085ff0fd6225c8e9877524ba12ec57388e304aa5ddc00a80b1088a083c4db401d84e2075c38883b70776320405c804507a20844273801c8067117c02e402f80460bb40eb966b076e04bc33781d7004659ac1db8dff11ba225c92e87eb05da181c13887d505fa1b641d496b106e626340fe911d011209e42328be28047000405c401fadfa023a00ec15102d601442ea85d703da07bc1c0853d1c162d442414013800a1d8a008c587005d003e1408058801719ec64840098d861c3c30e91f92bb9001637780050ebe169c1e9863730fe00240228053000a1d7c022800b05322cd2005c75d03ae00142d3945f0ebe0114560800f0552004400580130bfe2c2a009c40b0025002e59e81350015004e1dc858f04ba45f4061981280232c8c2ff8b24801f0aa459c8033161e2bb420580c307722c9c2c7917c80131bbcc3f85a707a6517c002871302a200242ea81ef0a7a089c15e8065015e0dac0a1984303c500260a880550fe100162d381d7000a0dcca6887bb0f7a5c64b8296e30362003c17e8245074e0c0c02c810b002600242ed400f800a0dcc3de83c70dde1eec3ae94d12e325c140a5875f038a06c494e8633108e5b8c473831b0e26003c4b68035084200441d381f900b2004c004819d00fe3922009c75f043100460be83730f4a007c1ee819d22ba01fc54c89fd00260904026839908563854736400f878e1bbc00283730f761d74a6897192e0a4a9494e863f108e003cb7188e706361c4c04a8225083e00dc00e87a507ba004200ec3c7000a0dcca6888e7012a107c3dd8225011a1bbcb8c9705253a19043198847001e0a7c024945680270074164400b967a008c5864005878e00143af81ed03de004c0d8800b0dde0c6c186400b800a004c0d981b102fa002c0f7875d28be0f1c2e185d703ca075c3af93ab062a02b4705806f0dde4a741b594d1291e00d4210955b00da2cf400e8a8500d2088a037c68324a9004e00285c32e09002e00285c32e0a0014a2f85c30baa175c0eb81b1036660e436c800b0126004cafb96e2803b4dcc00e829b1d5606ba036c0231bbe062a009c013090e344c0118b02800b00143af80198002556a009c01920fa41fc28c907a800b169cb8c94d10b4e01bc18a80052f4601ccb71400580de0f1c9d585a700e20784009819d22ba0bf40c9875d28be0c5436c81d70e261bbcbd196e30c8201d410683dd01262ec4489806d000a3f9c8898497221501d636c81d70ebe0d5c1c0942b03f602ca009c3c727561d742d383150db21c4cbd186ef2dc6004c32080730f4a0d5c0fd8f0e80e71bbc19e8243312901c63ae83c70ebe01bca2f85a703ae02a42ed93ab2bca0bf40be87130dde5e8c1e694d10026523c26b84eb00122cf403882a326e60a6c5bc81ae80e30bf401288e515f501be18a83c7074a190415a40058a960014587857915e101b60128983035d01ae06685870bb217740b8802680b759ac0da894680ab003c0b54043849e1c440218b7d16de2e2c3318055234d010e127871104aa094464380431926198c02a400595ea028459140038e6e000c0f2837307c220848d98dff25222cd2001c00300b600141c183bb00a70a64574400580060edc9d5800507062ac455685fb0e31001600183b72756014c00183b700d601b4b6b83a9067e0cf400289e70ec501b6036805a80d7016c035806d877a2b02035c003076e4eac1898269074a5984b6b833d07520b8402d9259036e02e45918b0b0b262be413b4069a54e0f92033c3b3000d016e00183832079000e001805b076e503c18d8177254a06cc0d880670dd60dc411480aa80cf0e2c964972480b72b041de8ac100060edc033805b259e5c3c0868ab480b7019c0f78ac1063605dcbbc81b300b60e2c9648247055d016e560805b0ac6524c0958b4080cf534458f8b2909b207bc18d953f02ee075c2ea82cf168e5de4365817d241a06c4424850929222c04186840300b5000e00184751581000ea9f83b706e6019c577830900d2075c2ea82cf29a20ec45a3876316762d0415480030d961944a4186e50f06233426b87fd2f160c8a034c17700c60b1c1c592c9048e373c91f4067aa7e0eec574810f00ae028405c8aed15ba080c55040658d7a1202031c3b1000d018658c8d490afa359202fc3ef0a110166000953e80a75aa402c405182a253740004047955e011c55a871927a60142023c05315661c643648aaf008e038202ac45104d5014e55787192cee01463038ab0809f196c71c404b8dc613649cc88c70e3e186c310938c808f07cc46c404180ae2b02019caff01422cfa013c6d5005e1c4423f8033087e009a019c02f027e00cc2718366805f00bcc0483a9007b1c44018c457008900be36b84ad005600bc0188aa3017222d458040318dae1b643968639095a00ac017813b019a1b642d2981d04264b749c88962805f12b4015980907521b5c57d8aaf116a2c8c2248ae916820eec5de8b3480570bf40028025958205a40c040218dd64f8c0098a08803b1d3c0bc401982820e6a00bc08101a1004e0ba8478801f0c7c018812106d5002e2cf800a801b01f41794007801a003c843800718d24182006c00f210e001c830811102aa0062003c017001a45bc003909d0b8260e400e800f0ba6) (ReplayFast.packedGroup 6 0x2005c0150046164c33d8f471176014c59686c929da1b8ca68800a8007008c00a80291e8e000a014d4d1000a01145a0401b8052006c002801329a200fc5a0401b8052006c019804180862d02019c6ef3095006e138801a8053008c2c9867b29a2005432f8f472506005400586e3009e2cb2011c04700862c8a00ad4d1002a011c01140158e6e00f4014400d802a1ba400640198006007400180290bf200c2001c0030012000ca5f8b41297e000c0244009800a0132001c00900660eec001953f021e01542c98b22801300cc00483bb000654fc08783090d965adc3708b348007269c00140098006002447c804c80132c2c5888407000a0062001c03300b6015c36e83bb2fd6002418380410d8601641e7805f0cf6017492f93972e7e2364311800323a65d8c1c9405f96124d0c583405d855201641e7803300b6015c36e83bb065e010433d85952c160e5432685773026030c009979f22fd015e02d8033002601745a085ff00ad017645a80588083016c02c8041002622d418c404180b200cc02d83bb065e5bf4040800f0081016e0238b45167a038446c877126962cba02cc047207a2b0401982c100a7195c3288b2c8067014c0028aef15d2038446c877100b200ca029c05300b600669f1801880b715740294059a6962b9202bcb3b0dba19bc32886c330ed015640b88d928624b448e8400f964600a42bc8afa800f003c0034051889215e474c88ac801b1c54006404d9682012659985f91675011e00294be8087534401e400b80160182020c00b03ed00fe00582be807b002c01f403b801624aa009c00b002500e60058b26806f002c559403580162c72019c00b15d900c60058b38805f002c587402d80162bfa014c00b167d009e005892e804b002c5a34023801636ba00ec00b1661006e00580668033002c0314017808e2a8a00ad70b03260312006c035005a0032008c011163d003e1da800b801648fc33295e9001e0ebc00a800b0b0e03349aa81aa802b1b54005920b0272033400a805f0a150056066800b0272482c03580270b4a606a008c0b9154d003e008800b80160b3c20e800b059e09340eb800f05a2295a007c00b00020b3a005c00b001e00f4000400f8ec2003c59e801502fd002e3b0800f167a002c00e80168017002c00b80150ec2003c5b783a900022ac2005c3bb002e1c943b0800f167a19bc0eb801900160954471947b08be04a4a23803b0fce271c67a83e307be4d94304860b02c603b4aca400b802a003c3b0800b1749006600580150ec2003c59e82ed1749002e00c800f002a1d841648b3d05da006c005802517165bf4158401b801e1d8459e8015004500660078761167a005c00a8dbf07761c9433781d70032006c2249443234e008c012c0cf00162e640408b8a804706140bf401b8e3225544a88dbf071a006c0218cb302fd006e1dd866f288e1d04a6b83e307be229c225824102c61a3c304802880330eec337825511c651ec22f8129288e535c01d88a7138e33d41f183df08964974304860b01da0e4200bc761001e2cf400a817f002e00543b0800f167a075c6df80010b4a1b64b5887350c66029c00d8019066611242bd8fa5016a2dbc1dd94d722c60f3c8d340198032000200dc001167a2e9467582ed08be02d46538f8d2df20bf200bd4eb002d0066b7c805b05fa0b2419b40178e22005c1c680310001005e00a8761001e2cf40eb83bf18e21b6439a863b24862dbc6498c87023a329a00ac1d7095a000400a83ab0ec2003c59e820301c22c9457e8aeb11ba194c09d844907761894c058040802b075cc10400f83ae003cc1080152f2e075c0079821002a04f2007c00f050200540eb872514ae005c01e8aa0802f003c0eb872514ae0a0400a8711002e00c45574017877637fc470877511b2474c46e87f50cde003c0eb872514ae0a04388801700622b04012841707be17fc0b18ac1004a605c302841724960f7c18780e703d60dec3f08220802f003c0eb872514ae0a0400a8017008e2a8c02b813a802f075c392800f14ae00f2007c72303ae005c1dd801901b2003a00cd7f7002f0004391801503ae005c5748d63155d005e02e8723002a075c6b1813c802b09c436e8005002a006400b8023104600bc4d994e500363022017c0170566006400a80171c2e008c138882315821b7492f88d923a60e3c187889f022e210446e87f5288e51ec45e81dd06fa1f9c31282e5283222fc096809f06f6039c0f587c50f8e1e443da87d12852062414e89252ae6196c10482788047006400a80170dba00141308ae90037032410d88bf06e609fa00bc01b0032005400b871108ae011457440178032005436e83bb002e008c698867b24be23648e98b35128635e2011c081008a2cd200bc2550776006c00c80150cea4a44a2388d923a6227c0be8023079e163400b802f0fe20762017c1e507c20dcc052804507820aa200bc3cf0d0a037cb6e81e30bae053400b803880470eec94888d923a6227c0be801b062609c40eb8023079e168492987f1230a47bc00195e504b5008e00c8015008a30ea00dc019002a000402c891f15d2246c0f48b2c803300540eb801900361f540008b348037113400d844d2f86016200cc0150dba075c3b086750032008c52b966b0cc60edc92f955b11ba1facc7781bf2f0233ca011c00105122b5a00cc7610faa))) (q (ReplayFast.packedGroup 3 0x2c42003d4d1003200249fa817d0006011c38a80050022001c09180510016008413e400b8172005a001c0190636534400c8047004a0384470877511b6216446e88970006098c01a86e30076009c38a83a502fa00e42c884d901aa033c310844b005a00bc1f580311582180c30083bd2d9a5e4c527986480130c6c00c40058026269c00280310bf20072002d53f021e0022001c0b9006d000600a8003008e000401194d100862c2c58c85910dc6012c007801f165a014c33e8e388007011c0204001800252fc2468023002a534401e8b4101fe2c6484788d90ee24d2c59640018006001400d801300162f045a0803f001a) (q (ReplayFast.packedGroup 1 0x14001800700564eaca9f810f0091001e004800329a20064023871527ea05f400393ab2a7e520c08788c7163e2ca4955805116020a941f595090896) (ReplayFast.packedGroup 0 0x2011c0214001800200641e28019008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37681 : (runProg 6 (evenMask 217) (s37681,get4 s37681 0) p37681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h52 h64 h78 h79 h91 h96 h106 h109 h112 h114 h115 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z7006,(R u1 Z4 1)⟩,⟨Z879,(R Z4601 u115 115),Z879,Z879⟩,⟨(R u106 Z1743 106),Z5283,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2672 52),Z6102,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z163 68),Z3756,(R Z7250 u30 30),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R Z4714 u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,(R Z5526 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2846 117),Z6358,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4007 u78 78),(R (R Z7596 u30 30) u64 64),(R u68 Z371 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4848 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2180 106),(R Z5701 u115 115),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3101,(R (R Z6568 u30 30) u64 64),Z3101,Z3101⟩⟩,⟨⟨Z606,Z4266,Z7783,Z606⟩,⟨(R u91 Z1422 91),Z5137,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z5832 u109 109) u120 120),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3357,(R Z6792 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3614,Z7056,(R u65 Z23 65)⟩,⟨(R Z941 u27 27),Z4620,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1817 u115 115),(R Z5306 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2724 53),Z6158,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3808,Z7392,(R u65 Z202 65)⟩,⟨Z1126,(R Z4754 u78 78),Z1126,Z1126⟩,⟨Z2008,(R (R Z5560 u109 109) u114 114),Z2008,Z2008⟩,⟨(R u57 Z2927 57),Z6422,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4036 u78 78) u120 120),Z7654,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4878 u78 78) u109 109) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5729 u109 109),Z2210,Z2210⟩,⟨(R Z3183 u30 30),(R Z6650 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z661,(R Z4397 u114 114),(R Z7841 u64 64),Z661⟩,⟨Z1497,(R (R Z5167 u109 109) u115 115),Z1497,Z1497⟩,⟨(R u112 (R u79 Z2434 79) 112),(R (R Z5864 u115 115) u120 120),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3415,Z6835,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,Z7084,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4645 u109 109),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u68 Z1859 68),(R Z5365 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z6230 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3861,Z7436,Z264⟩,⟨Z1154,(R (R Z4779 u78 78) u115 115),Z1154,Z1154⟩,⟨Z2040,(R Z5583 u120 120),Z2040,Z2040⟩,⟨Z2946,Z6477,Z2946,Z2946⟩⟩,⟨⟨Z493,Z4154,(R Z7684 u64 64),Z493⟩,⟨Z1328,(R (R Z4900 u78 78) u120 120),Z1328,Z1328⟩,⟨Z2239,Z5751,Z2239,Z2239⟩,⟨(R Z3233 u64 64),Z6719,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4497 u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5189 u120 120),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u112 Z2489 112),Z5978,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3456,Z6886,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R (R Z7136 u30 30) u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z4691 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R Z5394 u109 109),Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z6294,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,Z3886,Z7475,Z330⟩,⟨Z1182,(R Z4817 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5677,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),(R Z6533 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4210,(R Z7731 u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1384 91),(R Z5084 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2282 106),(R Z5810 u115 115),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u112 Z3302 112),Z6745,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4524 u109 109),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5250 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2505 112),Z6042,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3503,Z6964,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7013,(R u1 Z8 1)⟩,⟨Z888,(R Z4606 u120 120),Z888,Z888⟩,⟨Z1770,(R (R Z5288 u109 109) u120 120),Z1770,Z1770⟩,⟨(R u52 Z2678 52),Z6118,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u68 Z167 68),Z3778,(R Z7289 u64 64),(R u68 Z167 68)⟩,⟨Z1110,(R Z4719 u120 120),Z1110,Z1110⟩,⟨Z1975,Z5531,Z1975,Z1975⟩,⟨Z2869,Z6374,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4017 u78 78) u109 109),Z7620,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z4854 u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),Z5706,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6590,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4291 u114 114),(R Z7795 u64 64),(R Z621 u15 15)⟩,⟨Z1435,(R Z5144 u120 120),Z1435,Z1435⟩,⟨(R u112 Z2388 112),(R Z5836 u109 109),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,Z6801,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7065,(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R (R Z4629 u109 109) u115 115),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),Z5310,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6178,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7407,(R u65 Z212 65)⟩,⟨Z1130,(R (R Z4760 u78 78) u109 109),Z1130,Z1130⟩,⟨Z2016,(R Z5565 u109 109),Z2016,Z2016⟩,⟨(R u121 Z2931 121),Z6434,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z436,(R Z4040 u78 78),(R Z7659 u64 64),Z436⟩,⟨Z1302,(R (R Z4882 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2219,(R (R Z5739 u114 114) u120 120),Z2219,Z2219⟩,⟨Z3203,Z6662,Z3203,Z3203⟩⟩,⟨⟨Z670,Z4418,Z670,Z670⟩,⟨Z1533,(R Z5171 u109 109),Z1533,Z1533⟩,⟨Z2444,(R Z5868 u115 115),Z2444,Z2444⟩,⟨Z3422,(R (R Z6847 u30 30) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3679,Z7109,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4674 u114 114) u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5370,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z6246,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3874,Z7440,(R Z279 u78 78)⟩,⟨Z1161,(R Z4783 u78 78),Z1161,Z1161⟩,⟨(R Z2056 u48 48),Z5654,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2951 57),(R Z6490 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4169 u115 115),Z7699,(R (R Z519 u15 15) u27 27)⟩,⟨Z1338,Z5061,Z1338,Z1338⟩,⟨Z2252,(R (R Z5792 u109 109) u120 120),Z2252,Z2252⟩,⟨Z3242,Z6727,Z3242,Z3242⟩⟩,⟨⟨(R u79 Z744 79),Z4504,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1593 79),Z5197,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 Z2493 112),(R Z5990 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3471,(R Z6900 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,Z7142,(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R (R Z4696 u115 115) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1944,(R (R Z5404 u114 114) u120 120),Z1944,Z1944⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6309 u30 30),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3958 u120 120),Z7495,(R u4 Z340 4)⟩,⟨(R u32 Z1191 32),(R (R Z4822 u78 78) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2163 106),(R (R Z5683 u109 109) u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3028 121),(R Z6542 u30 30),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4230 u114 114),(R Z7749 u30 30),(R u68 Z574 68)⟩,⟨(R u91 Z1389 91),(R Z5107 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2304,Z5814,Z2304,Z2304⟩,⟨Z3319,Z6767,Z3319,Z3319⟩⟩,⟨⟨(R u32 Z772 32),(R Z4538 u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u1 Z1663 1),Z5257,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6058,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3528,(R Z6972 u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R Z7021 u64 64),(R u1 Z13 1)⟩,⟨Z911,Z4610,Z911,Z911⟩,⟨Z1789,(R (R Z5298 u114 114) u115 115),Z1789,Z1789⟩,⟨(R u52 Z2683 52),(R Z6130 u30 30),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u68 Z171 68),Z3787,Z7303,(R u68 Z171 68)⟩,⟨Z1117,Z4726,Z1117,Z1117⟩,⟨Z1982,(R Z5538 u120 120),Z1982,Z1982⟩,⟨(R u57 Z2914 57),Z6382,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4025 u78 78) u114 114),Z7639,(R u1 Z389 1)⟩,⟨(R Z1256 u27 27),(R Z4858 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u106 Z2188 106),(R Z5720 u115 115),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6610,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4302,Z7812,(R u79 Z637 79)⟩,⟨(R Z1470 u30 30),(R Z5157 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R (R Z5856 u114 114) u115 115),Z2413,Z2413⟩,⟨Z3382,Z6821,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7073,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4634 u109 109) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5332 u109 109),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2736 53),(R Z6193 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z3831,Z7425,Z228⟩,⟨Z1135,(R Z4765 u78 78),Z1135,Z1135⟩,⟨Z2025,(R Z5575 u114 114),Z2025,Z2025⟩,⟨(R u121 Z2936 121),(R Z6453 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,(R Z4044 u78 78),(R Z7666 u64 64),Z461⟩,⟨(R Z1314 u30 30),(R (R Z4892 u78 78) u114 114),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2224,(R (R Z5743 u115 115) u120 120),Z2224,Z2224⟩,⟨Z3207,Z6678,Z3207,Z3207⟩⟩,⟨⟨(R u79 Z732 79),(R Z4483 u109 109),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5181 u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2481 112),Z5872,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,(R Z6855 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,Z7115,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4680 u114 114) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R Z5385 u115 115),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6258,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3878,(R Z7450 u30 30),(R Z302 u15 15)⟩,⟨Z1169,(R (R Z4791 u78 78) u109 109),Z1169,Z1169⟩,⟨(R u112 Z2067 112),(R Z5659 u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6502,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4177,(R Z7704 u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1372 91),(R Z5067 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2266 u42 42),(R (R Z5802 u114 114) u115 115),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3258,Z6733,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z748 79),Z4511,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 Z1597 91),Z5223,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2497 112),Z6006,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R Z7171 u64 64),(R u4 Z154 4)⟩,⟨Z1076,(R Z4701 u115 115),Z1076,Z1076⟩,⟨Z1954,(R Z5409 u115 115),Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6322,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3984 u78 78),(R (R Z7530 u30 30) u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R Z4838 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2169 106),(R (R Z5693 u114 114) u115 115),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6550 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4238 u120 120),(R Z7760 u30 30),(R u68 Z583 68)⟩,⟨(R u91 Z1393 91),Z5114,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2319,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2319,Z2319⟩,⟨Z3331,Z6779,Z3331,Z3331⟩⟩,⟨⟨Z811,Z4550,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5264 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2576 52),Z6074,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3536,Z6986,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7031,(R u1 Z18 1)⟩,⟨(R Z916 u114 114),Z4616,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1813,(R Z5302 u114 114),Z1813,Z1813⟩,⟨(R u52 Z2692 52),Z6145,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨Z175,Z3800,(R Z7342 u64 64),Z175⟩,⟨Z1122,Z4730,Z1122,Z1122⟩,⟨Z1998,(R Z5554 u115 115),Z1998,Z1998⟩,⟨(R u57 Z2920 57),Z6402,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4032 u78 78) u115 115),(R Z7645 u30 30),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z4872 u78 78) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z5724,Z2194,Z2194⟩,⟨(R Z3179 u64 64),Z6630,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z654,Z4373,Z7827,Z654⟩,⟨Z1479,Z5162,Z1479,Z1479⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5860 u114 114),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7078,Z35⟩,⟨(R u4 Z984 4),(R Z4639 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5357 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3841,Z7430,Z250⟩,⟨Z1150,(R Z4772 u78 78),Z1150,Z1150⟩,⟨Z2029,(R Z5579 u115 115),Z2029,Z2029⟩,⟨(R u121 Z2942 121),Z6466,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4048 u78 78),(R Z7677 u64 64),(R u106 Z470 106)⟩,⟨Z1320,(R (R Z4896 u78 78) u115 115),Z1320,Z1320⟩,⟨Z2235,(R Z5747 u120 120),Z2235,Z2235⟩,⟨Z3228,(R Z6698 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z736 79),(R Z4492 u114 114),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1555 32),(R Z5185 u115 115),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2485 112),Z5962,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,(R Z6873 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,Z7124,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4685 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z5389,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6274,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3882,Z7457,(R Z307 u15 15)⟩,⟨Z1178,(R Z4796 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z5672 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6514,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4186,Z7715,(R u4 Z554 4)⟩,⟨(R u91 Z1376 91),Z5072,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2274 112),(R Z5806 u114 114),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3263,(R Z6738 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z752 79),Z4520,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1612 32),(R Z5231 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2501 112),(R Z6026 u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3496,(R Z6945 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3749,(R Z7237 u64 64),(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),(R Z4708 u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,Z5416,Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z6338,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4002 u78 78),(R Z7565 u64 64),(R u68 Z361 68)⟩,⟨Z1211,(R (R Z4844 u78 78) u115 115),Z1211,Z1211⟩,⟨(R u106 Z2176 106),(R Z5697 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3075 u64 64),(R Z6558 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4248,(R (R Z7767 u30 30) u64 64),(R u68 Z590 68)⟩,⟨(R u32 Z1407 32),(R Z5132 u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2356,(R (R (R Z5828 u109 109) u115 115) u120 120),Z2356,Z2356⟩,⟨Z3351,Z6784,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),(R Z4592 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),(R Z5277 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u52 Z2667 52),Z6086,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3557,(R (R Z7000 u30 30) u64 64),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7008 u64 64),(R u1 Z5 1)⟩,⟨Z882,(R Z4602 u115 115),Z882,Z882⟩,⟨(R u106 Z1749 106),Z5284,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u52 Z2673 52),Z6106,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z164 68),Z3757,(R Z7252 u30 30),(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R Z4716 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,(R Z5527 u115 115),Z1972,Z1972⟩,⟨(R u117 Z2847 117),(R Z6361 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4008 u78 78),(R Z7604 u64 64),(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4850 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2181 106),(R Z5703 u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3102 u116 116),Z6570,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z607,Z4270,(R Z7786 u64 64),Z607⟩,⟨(R u91 Z1424 91),Z5139,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R Z5833 u109 109) u120 120),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,Z7057,(R u65 Z24 65)⟩,⟨(R Z942 u27 27),(R (R Z4625 u109 109) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R Z5307 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6166 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3809,Z7399,(R u65 Z206 65)⟩,⟨Z1127,(R Z4756 u78 78),Z1127,Z1127⟩,⟨Z2010,(R (R Z5561 u109 109) u115 115),Z2010,Z2010⟩,⟨(R u57 Z2928 57),Z6425,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4037 u78 78),Z7655,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5730 u109 109),Z2212,Z2212⟩,⟨Z3197,Z6654,Z3197,Z3197⟩⟩,⟨⟨Z663,(R Z4398 u114 114),(R Z7845 u64 64),Z663⟩,⟨Z1498,(R (R Z5168 u109 109) u120 120),Z1498,Z1498⟩,⟨(R u112 Z2435 112),(R (R Z5865 u115 115) u120 120),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z6839 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,Z7087,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4646 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5367 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z6234,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3866,Z7437,Z270⟩,⟨Z1156,(R (R Z4780 u78 78) u120 120),Z1156,Z1156⟩,⟨(R Z2052 u48 48),Z5584,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2947 57),Z6478,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4165 u114 114),(R Z7686 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨Z1331,(R Z4901 u78 78),Z1331,Z1331⟩,⟨Z2240,Z5752,Z2240,Z2240⟩,⟨(R Z3234 u64 64),Z6722,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4498 u120 120),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u91 Z1590 91),Z5190,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2490 112),Z5982,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,Z7137,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R Z4692 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5395 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6298,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z3930,Z7476,Z334⟩,⟨Z1183,(R (R Z4818 u78 78) u109 109),Z1183,Z1183⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5678,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),(R Z6537 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4218,(R Z7737 u30 30),(R u4 Z563 4)⟩,⟨(R u91 Z1386 91),Z5087,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2285 112),(R Z5811 u120 120),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6747 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4529 u114 114),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5252 u114 114),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2506 112),Z6046,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R Z7015 u64 64),(R u1 Z9 1)⟩,⟨Z890,(R Z4607 u120 120),Z890,Z890⟩,⟨Z1782,(R Z5289 u109 109),Z1782,Z1782⟩,⟨(R u52 Z2679 52),Z6122,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u68 Z168 68),Z3780,Z7295,(R u68 Z168 68)⟩,⟨Z1113,(R Z4720 u120 120),Z1113,Z1113⟩,⟨Z1976,Z5533,Z1976,Z1976⟩,⟨(R u52 Z2871 52),Z6377,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4018 u78 78) u109 109),Z7636,(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R (R Z4855 u78 78) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2185 106),Z5707,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6592,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4293 u115 115),Z7797,(R Z622 u15 15)⟩,⟨(R Z1446 u96 96),Z5145,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2391 106),(R Z5837 u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7070,(R u65 Z28 65)⟩,⟨(R Z966 u115 115),(R (R Z4630 u109 109) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5311,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2731 53),Z6182,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3828,Z7411,(R u65 Z218 65)⟩,⟨Z1131,(R (R Z4762 u78 78) u114 114),Z1131,Z1131⟩,⟨Z2021,(R (R Z5572 u114 114) u115 115),Z2021,Z2021⟩,⟨(R u121 Z2932 121),Z6438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,(R Z4041 u78 78),Z7660,Z440⟩,⟨(R Z1310 u30 30),(R (R (R Z4889 u78 78) u114 114) u115 115),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2220,(R Z5740 u114 114),Z2220,Z2220⟩,⟨Z3204,(R Z6669 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z675 u30 30),Z4478,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1535,(R (R Z5178 u114 114) u115 115),Z1535,Z1535⟩,⟨(R u79 Z2445 79),(R Z5869 u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3424,Z6850,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7110,Z88⟩,⟨(R u68 Z1010 68),(R (R Z4676 u114 114) u115 115),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5371,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z6250,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3875,Z7441,(R Z280 u78 78)⟩,⟨Z1162,(R Z4787 u78 78),Z1162,Z1162⟩,⟨(R u112 Z2058 112),(R Z5655 u109 109),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),(R Z6492 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4173 u120 120),Z7700,(R u91 (R u79 Z525 79) 91)⟩,⟨Z1339,Z5062,Z1339,Z1339⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5793 u109 109),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3243,Z6728,Z3243,Z3243⟩⟩,⟨⟨(R u79 Z745 79),Z4506,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1594,Z5199,Z1594,Z1594⟩,⟨(R u112 Z2494 112),Z5994,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3472,Z6910,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3735,(R Z7144 u64 64),(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),(R Z4697 u115 115),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,(R Z5405 u114 114),Z1945,Z1945⟩,⟨Z2806,(R Z6310 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),Z7501,(R u4 Z341 4)⟩,⟨Z1195,(R Z4823 u78 78),Z1195,Z1195⟩,⟨(R u106 Z2164 106),(R Z5684 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6545 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4233 u115 115),(R Z7751 u30 30),(R u68 Z577 68)⟩,⟨(R u91 Z1390 91),(R Z5109 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2310,Z5815,Z2310,Z2310⟩,⟨Z3321,(R Z6769 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4542,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1689 65),Z5259,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6061 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,Z7023,(R u1 Z14 1)⟩,⟨(R Z913 u114 114),Z4611,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1790,(R (R Z5299 u114 114) u120 120),Z1790,Z1790⟩,⟨(R u52 Z2684 52),Z6134,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u68 Z172 68),Z3789,Z7334,(R u68 Z172 68)⟩,⟨Z1118,Z4727,Z1118,Z1118⟩,⟨Z1984,Z5539,Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z6386,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4026 u78 78) u114 114),Z7640,(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4868 u78 78) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,(R Z5721 u120 120),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6614,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4303,(R Z7816 u64 64),(R u79 Z639 79)⟩,⟨(R Z1471 u30 30),(R Z5159 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,(R (R Z5857 u114 114) u120 120),Z2415,Z2415⟩,⟨Z3384,Z6822,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7074,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4636 u109 109) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5336 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6194 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z242,Z3832,Z7427,Z242⟩,⟨Z1137,(R Z4766 u78 78),Z1137,Z1137⟩,⟨Z2026,(R Z5576 u114 114),Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z6454 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4045 u78 78),Z7669,(R Z462 u42 42)⟩,⟨Z1315,(R (R Z4893 u78 78) u114 114),Z1315,Z1315⟩,⟨Z2225,(R Z5744 u115 115),Z2225,Z2225⟩,⟨Z3208,(R Z6686 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z733 79),(R Z4489 u114 114),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5182 u114 114),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2482 112),(R Z5914 u30 30),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3430,Z6860,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R Z7117 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4681 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1903 117),(R Z5386 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6262,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3879,(R (R Z7452 u30 30) u64 64),(R Z303 u15 15)⟩,⟨Z1175,(R (R Z4793 u78 78) u114 114),Z1175,Z1175⟩,⟨(R u112 Z2071 112),Z5660,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2976 121),Z6506,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z546,Z4178,Z7712,Z546⟩,⟨(R u91 Z1373 91),(R Z5069 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z5803 u114 114) u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3259,Z6734,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z749 79),Z4517,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5226,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2498 112),Z6010,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3491,Z6935,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,Z7190,(R u4 Z155 4)⟩,⟨Z1079,(R Z4702 u115 115),Z1079,Z1079⟩,⟨Z1957,(R Z5411 u115 115),Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z6326,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3988 u78 78),Z7533,(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z4840 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2171 106),(R (R Z5694 u114 114) u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3052,(R Z6553 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),Z4242,(R (R Z7762 u30 30) u64 64),(R u68 Z586 68)⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨Z2320,(R (R Z5825 u109 109) u114 114),Z2320,Z2320⟩,⟨Z3337,Z6781,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4551,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5265,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6077,Z2585,Z2585⟩,⟨Z3538,Z6988,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R Z7033 u64 64),(R u65 Z20 65)⟩,⟨Z917,Z4617,Z917,Z917⟩,⟨(R Z1814 u115 115),(R (R Z5303 u115 115) u120 120),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2721 53),Z6146,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3801,Z7349,(R u1 Z176 1)⟩,⟨Z1123,Z4732,Z1123,Z1123⟩,⟨Z2001,(R Z5555 u120 120),Z2001,Z2001⟩,⟨(R u57 Z2921 57),(R Z6409 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4033 u78 78) u120 120),(R Z7646 u30 30),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4873 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,(R (R Z5726 u109 109) u114 114),Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),Z6634,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z656,Z4375,(R Z7829 u64 64),Z656⟩,⟨Z1481,Z5163,Z1481,Z1481⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5861 u114 114),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7079,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4640 u109 109),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u68 Z1851 68),(R Z5358 u115 115),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6214,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z3854,Z7431,Z251⟩,⟨Z1151,(R Z4775 u78 78),Z1151,Z1151⟩,⟨Z2030,(R Z5580 u115 115),Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z6469,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4122,Z7678,(R u106 Z476 106)⟩,⟨Z1322,(R (R Z4897 u78 78) u115 115),Z1322,Z1322⟩,⟨Z2236,(R Z5748 u120 120),Z2236,Z2236⟩,⟨Z3230,(R Z6706 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z737 79),(R Z4493 u115 115),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1557 32),(R Z5186 u115 115),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2486 112),Z5966,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3446,Z6878,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3721,(R Z7128 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4686 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,(R (R Z5391 u109 109) u114 114),Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z6278,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3883,Z7458,(R u79 Z321 79)⟩,⟨Z1179,(R Z4798 u78 78),Z1179,Z1179⟩,⟨(R u57 Z2097 57),(R Z5674 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),Z4190,Z7720,(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),Z5077,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z5807 u115 115) u120 120),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3291,Z6739,Z3291,Z3291⟩⟩,⟨⟨(R u79 Z753 79),(R Z4521 u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1614 32),Z5232,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2502 112),Z6030,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3498,Z6952,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3750,Z7241,(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R Z4710 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z5417,Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z6346 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4003 u78 78),Z7567,(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R (R Z4845 u78 78) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2177 106),(R (R Z5698 u115 115) u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3097,(R (R Z6565 u30 30) u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z592 68),Z4249,Z7773,(R u68 Z592 68)⟩,⟨(R u32 Z1412 32),(R Z5134 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2357,(R (R Z5829 u109 109) u115 115),Z2357,Z2357⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨Z859,(R Z4597 u114 114),Z859,Z859⟩,⟨Z1735,(R Z5280 u115 115),Z1735,Z1735⟩,⟨(R u52 Z2668 52),Z6090,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3563,Z7001,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,Z7009,(R u1 Z6 1)⟩,⟨Z885,(R Z4604 u115 115),Z885,Z885⟩,⟨(R Z1761 u114 114),(R (R Z5286 u109 109) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u52 Z2675 52),Z6110,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u68 Z165 68),Z3763,(R Z7254 u30 30),(R u68 Z165 68)⟩,⟨Z1104,(R Z4717 u120 120),Z1104,Z1104⟩,⟨Z1973,(R Z5528 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2848 117),(R Z6362 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4014 u78 78),Z7606,(R u68 Z373 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4851 u78 78) u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2182 106),(R Z5704 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3103 u116 116),Z6577,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z609,(R Z4284 u109 109),Z7791,Z609⟩,⟨(R u91 Z1429 91),(R Z5140 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R Z5834 u109 109) u120 120),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3372,Z6798,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7058 u30 30),(R u65 Z25 65)⟩,⟨(R u91 Z945 91),(R (R Z4626 u109 109) u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1822 4),(R Z5308 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6170,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,Z7400,(R u65 Z207 65)⟩,⟨Z1128,(R Z4757 u78 78),Z1128,Z1128⟩,⟨Z2012,(R (R Z5562 u109 109) u120 120),Z2012,Z2012⟩,⟨(R u57 Z2929 57),Z6426,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4038 u78 78),Z7656,(R u65 Z430 65)⟩,⟨Z1288,(R (R Z4880 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2215,(R Z5731 u109 109),Z2215,Z2215⟩,⟨Z3199,Z6657,Z3199,Z3199⟩⟩,⟨⟨Z665,(R Z4406 u120 120),(R Z7847 u64 64),Z665⟩,⟨Z1499,(R Z5169 u109 109),Z1499,Z1499⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z5866 u115 115),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3418,(R Z6844 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,Z7095,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4648 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5368 u115 115),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6238,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3868,Z7438,(R Z275 u78 78)⟩,⟨Z1158,(R Z4781 u78 78),Z1158,Z1158⟩,⟨Z2053,Z5585,Z2053,Z2053⟩,⟨(R u57 Z2948 57),Z6482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4166 u114 114),(R Z7688 u30 30),(R Z515 u15 15)⟩,⟨Z1336,(R Z4902 u78 78),Z1336,Z1336⟩,⟨Z2241,(R (R Z5790 u109 109) u114 114),Z2241,Z2241⟩,⟨(R Z3235 u64 64),Z6724,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5191,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2491 112),Z5986,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3469,Z6893,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3730,Z7139,(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),(R (R Z4693 u115 115) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,(R Z5396 u109 109),Z1939,Z1939⟩,⟨(R u117 Z2788 117),Z6302,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3950 u114 114),Z7483,(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),(R (R Z4820 u78 78) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z5679,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z6538 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4220,(R (R Z7740 u30 30) u64 64),(R u4 Z564 4)⟩,⟨(R u91 Z1387 91),Z5103,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2287 112),(R Z5812 u120 120),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3317,Z6750,Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4530 u114 114),Z758,Z758⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5254 u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6050,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3506,(R Z6970 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3587,Z7017,(R u1 Z11 1)⟩,⟨Z895,(R Z4608 u120 120),Z895,Z895⟩,⟨Z1787,(R Z5290 u109 109),Z1787,Z1787⟩,⟨(R u52 Z2680 52),Z6126,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u68 Z169 68),Z3782,Z7296,(R u68 Z169 68)⟩,⟨Z1114,Z4722,Z1114,Z1114⟩,⟨Z1977,(R Z5534 u109 109),Z1977,Z1977⟩,⟨(R u52 Z2878 52),Z6378,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z384,(R (R Z4019 u78 78) u109 109),Z7637,Z384⟩,⟨(R u57 Z1245 57),(R Z4856 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2186 106),(R Z5717 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6602,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4297 u120 120),Z7800,(R Z623 u15 15)⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨Z2401,(R (R Z5854 u114 114) u115 115),Z2401,Z2401⟩,⟨Z3378,(R Z6819 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7071,(R u65 Z29 65)⟩,⟨Z970,(R (R Z4631 u109 109) u115 115),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5312,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6186,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3829,Z7423,(R u65 Z219 65)⟩,⟨Z1132,(R (R Z4763 u78 78) u115 115),Z1132,Z1132⟩,⟨Z2022,(R (R Z5573 u114 114) u120 120),Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z6446 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z446,(R Z4042 u78 78),Z7661,Z446⟩,⟨(R Z1311 u30 30),(R (R (R Z4890 u78 78) u114 114) u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2222,(R Z5741 u114 114),Z2222,Z2222⟩,⟨Z3205,(R Z6670 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z676 u30 30),(R Z4481 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1544,(R (R Z5179 u114 114) u120 120),Z1544,Z1544⟩,⟨(R u79 Z2446 79),(R Z5870 u120 120),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3425,Z6852,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3686,Z7112,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4677 u114 114) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z5372,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R Z6253 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z281,Z3876,(R Z7443 u64 64),Z281⟩,⟨Z1163,(R Z4788 u78 78),Z1163,Z1163⟩,⟨(R u112 Z2061 112),(R Z5657 u114 114),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2955 57),(R Z6493 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4174 u120 120),Z7701,(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1368 91),Z5064,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5794 u109 109),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3244,(R Z6730 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z746 79),Z4509,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1595 79),(R Z5200 u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u112 Z2495 112),Z5998,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3475,(R Z6916 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,Z7159,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4698 u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z5407 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z6314,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3980 u78 78),(R Z7502 u30 30),(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),(R Z4824 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2166 106),(R Z5685 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),(R Z6546 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4234 u115 115),(R (R Z7753 u30 30) u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1391 91),(R Z5111 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2316,Z5816,Z2316,Z2316⟩,⟨Z3323,Z6775,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4548,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u65 Z1692 65),(R Z5260 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6062 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,(R Z6981 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7026 u64 64),(R u1 Z15 1)⟩,⟨(R Z914 u114 114),Z4612,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1796,(R Z5300 u114 114),Z1796,Z1796⟩,⟨(R u52 Z2689 52),Z6138,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3794,Z7339,(R u68 Z173 68)⟩,⟨Z1119,Z4728,Z1119,Z1119⟩,⟨Z1986,(R Z5551 u109 109),Z1986,Z1986⟩,⟨(R u57 Z2917 57),Z6390,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4029 u78 78) u115 115),(R Z7642 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R (R Z4870 u78 78) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2190,Z5722,Z2190,Z2190⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6618,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4306,Z7819,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1472 u30 30),(R Z5160 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2418,(R (R Z5858 u114 114) u120 120),Z2418,Z2418⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7075,(R u65 Z33 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4637 u109 109),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5337,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z248,Z3833,Z7428,Z248⟩,⟨Z1143,(R Z4767 u78 78),Z1143,Z1143⟩,⟨Z2027,(R (R Z5577 u115 115) u120 120),Z2027,Z2027⟩,⟨(R u121 Z2938 121),Z6457,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4046 u78 78),(R Z7672 u64 64),(R Z464 u42 42)⟩,⟨Z1317,(R (R (R Z4894 u78 78) u115 115) u120 120),Z1317,Z1317⟩,⟨Z2230,(R Z5745 u115 115),Z2230,Z2230⟩,⟨Z3209,Z6689,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z734 79),(R Z4490 u114 114),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5183 u115 115) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2483 112),Z5954,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3441,Z6870,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z7119,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4682 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z5387,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z6266,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z3880,Z7455,Z304⟩,⟨Z1176,(R (R Z4794 u78 78) u115 115),Z1176,Z1176⟩,⟨(R Z2079 u120 120),Z5661,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6509,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4179,Z7713,(R u4 Z548 4)⟩,⟨(R u91 Z1374 91),Z5070,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5804 u114 114),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3260,Z6736,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z750 79),Z4518,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u79 Z1599 79),(R Z5227 u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u112 Z2499 112),Z6014,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3493,Z6939,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3742,Z7191,(R u4 Z156 4)⟩,⟨Z1082,(R Z4705 u115 115),Z1082,Z1082⟩,⟨Z1961,(R Z5412 u120 120),Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6330,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3996 u78 78),Z7546,(R u4 Z352 4)⟩,⟨Z1205,(R (R Z4841 u78 78) u109 109),Z1205,Z1205⟩,⟨(R u106 Z2173 106),(R Z5695 u114 114),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u52 Z3066 52),(R Z6554 u30 30),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,(R Z7763 u30 30),(R u68 Z587 68)⟩,⟨(R u32 Z1405 32),Z5129,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2321,(R (R Z5826 u109 109) u114 114),Z2321,Z2321⟩,⟨Z3339,Z6782,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z819 1),Z4552,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨(R u52 Z2623 52),Z6078,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3540,Z6989,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R Z7035 u64 64),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),Z4618,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1815 u115 115),(R Z5304 u115 115),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2722 53),Z6150,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R (R Z7361 u30 30) u64 64),(R u1 Z180 1)⟩,⟨Z1124,(R Z4751 u78 78),Z1124,Z1124⟩,⟨Z2003,Z5556,Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R Z6410 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4034 u78 78) u120 120),(R Z7648 u30 30),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4874 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R (R Z5727 u109 109) u115 115),Z2198,Z2198⟩,⟨(R (R Z3181 u30 30) u64 64),Z6638,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z657,Z4386,(R Z7831 u64 64),Z657⟩,⟨Z1495,Z5164,Z1495,Z1495⟩,⟨(R u112 Z2432 112),(R Z5862 u114 114),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,(R Z6828 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R Z7081 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4642 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5360,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6218,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z253,Z3858,(R Z7433 u64 64),Z253⟩,⟨Z1152,(R (R Z4776 u78 78) u109 109),Z1152,Z1152⟩,⟨Z2033,(R Z5581 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2944 121),Z6470,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4124,(R Z7681 u64 64),(R u106 Z482 106)⟩,⟨Z1325,(R (R Z4898 u78 78) u120 120),Z1325,Z1325⟩,⟨Z2237,(R Z5749 u120 120),Z2237,Z2237⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨(R u79 Z738 79),(R Z4494 u115 115),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1562 32),(R Z5187 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2487 112),Z5970,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,(R Z6880 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,(R Z7133 u30 30),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4689 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1926,(R (R Z5392 u109 109) u115 115),Z1926,Z1926⟩,⟨(R u53 Z2761 53),Z6282,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3884,(R Z7460 u64 64),(R u79 Z322 79)⟩,⟨Z1180,(R Z4814 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2099 57),(R Z5675 u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3000 57),Z6522,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4198,Z7724,(R u4 Z557 4)⟩,⟨(R u91 Z1379 91),(R Z5080 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5808 u115 115),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u112 Z3293 112),Z6742,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4522 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1623 32),Z5233,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2503 112),Z6034,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3500,Z6953,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3753,Z7243,(R u68 Z161 68)⟩,⟨Z1099,(R Z4712 u120 120),Z1099,Z1099⟩,⟨Z1968,Z5523,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6350,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4005 u78 78),(R Z7577 u64 64),(R u68 Z366 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4846 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2178 106),(R Z5699 u115 115),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3099 u116 116),(R (R Z6566 u30 30) u64 64),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z599,Z4250,Z7779,Z599⟩,⟨(R u32 Z1413 32),Z5135,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2358,(R (R Z5830 u109 109) u115 115),Z2358,Z2358⟩,⟨Z3353,Z6789,Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4598 u114 114),Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5281 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2670 52),(R Z6098 u64 64),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3566,Z7003,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3583,Z7010,(R u1 Z7 1)⟩,⟨Z887,(R Z4605 u120 120),Z887,Z887⟩,⟨Z1765,(R (R Z5287 u109 109) u115 115),Z1765,Z1765⟩,⟨(R u52 Z2677 52),Z6114,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z166 68),Z3775,(R (R Z7256 u30 30) u64 64),(R u68 Z166 68)⟩,⟨Z1105,(R Z4718 u120 120),Z1105,Z1105⟩,⟨Z1974,Z5529,Z1974,Z1974⟩,⟨(R (R Z2857 u115 115) u120 120),Z6370,(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4016 u78 78),Z7615,(R u68 Z377 68)⟩,⟨Z1235,(R (R Z4853 u78 78) u114 114),Z1235,Z1235⟩,⟨(R u106 Z2183 106),Z5705,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3104 u116 116),Z6586,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z619,(R Z4290 u114 114),(R Z7793 u64 64),Z619⟩,⟨(R u91 Z1430 91),(R Z5143 u115 115),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5835 u109 109),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3373,Z6799,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7064,(R u65 Z26 65)⟩,⟨(R u91 Z948 91),(R (R Z4628 u109 109) u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),(R Z5309 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6174,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,Z7403,(R u65 Z208 65)⟩,⟨Z1129,(R Z4759 u78 78),Z1129,Z1129⟩,⟨Z2013,(R Z5563 u109 109),Z2013,Z2013⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4039 u78 78),Z7657,(R u65 Z431 65)⟩,⟨Z1291,(R (R Z4881 u78 78) u109 109),Z1291,Z1291⟩,⟨Z2217,(R (R Z5738 u114 114) u115 115),Z2217,Z2217⟩,⟨Z3200,Z6658,Z3200,Z3200⟩⟩,⟨⟨Z667,Z4410,Z667,Z667⟩,⟨Z1531,(R Z5170 u109 109),Z1531,Z1531⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z5867 u115 115),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3420,(R Z6845 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,Z7107,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4673 u114 114) u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5369 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6242,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3873,Z7439,(R Z276 u78 78)⟩,⟨Z1160,(R Z4782 u78 78),Z1160,Z1160⟩,⟨(R Z2055 u48 48),Z5586,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2950 57),(R Z6489 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4168 u114 114),(R (R Z7696 u30 30) u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1337,(R Z4903 u78 78),Z1337,Z1337⟩,⟨Z2242,(R (R Z5791 u109 109) u115 115),Z2242,Z2242⟩,⟨Z3237,Z6725,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z743 79),Z4503,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 Z1592 91),Z5192,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2492 112),(R Z5989 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3732,Z7141,(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R (R Z4694 u115 115) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,(R (R Z5403 u114 114) u115 115),Z1942,Z1942⟩,⟨(R u117 Z2789 117),Z6306,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3954 u115 115),(R Z7487 u64 64),(R u4 Z339 4)⟩,⟨Z1186,(R (R Z4821 u78 78) u115 115),Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R (R Z5682 u109 109) u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3026 121),(R Z6541 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4222 u109 109),(R (R Z7747 u30 30) u64 64),(R u4 Z566 4)⟩,⟨(R u91 Z1388 91),Z5106,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2299,(R Z5813 u120 120),Z2299,Z2299⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨(R u32 Z770 32),(R Z4533 u115 115),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1659,Z5256,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z6971,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7018,(R u1 Z12 1)⟩,⟨Z901,Z4609,Z901,Z901⟩,⟨Z1788,(R Z5291 u109 109),Z1788,Z1788⟩,⟨(R u52 Z2681 52),(R Z6129 u30 30),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u68 Z170 68),Z3783,(R Z7297 u30 30),(R u68 Z170 68)⟩,⟨Z1116,Z4725,Z1116,Z1116⟩,⟨Z1981,(R Z5537 u115 115),Z1981,Z1981⟩,⟨(R Z2883 u64 64),Z6379,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4020 u78 78) u109 109),Z7638,Z387⟩,⟨(R u57 Z1253 57),(R Z4857 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2187 106),(R Z5719 u114 114),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6606,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4298 u120 120),Z7805,(R Z625 u15 15)⟩,⟨(R Z1469 u30 30),Z5147,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2412,(R (R Z5855 u114 114) u115 115),Z2412,Z2412⟩,⟨Z3380,Z6820,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7072 u30 30),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4633 u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5328,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6190,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z3830,(R Z7424 u30 30),Z225⟩,⟨Z1134,(R (R Z4764 u78 78) u120 120),Z1134,Z1134⟩,⟨Z2024,(R Z5574 u114 114),Z2024,Z2024⟩,⟨(R u121 Z2934 121),Z6450,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z452,(R Z4043 u78 78),Z7663,Z452⟩,⟨(R Z1313 u30 30),(R (R Z4891 u78 78) u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2223,(R Z5742 u114 114),Z2223,Z2223⟩,⟨Z3206,Z6674,Z3206,Z3206⟩⟩,⟨⟨(R Z677 u30 30),(R Z4482 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5180 u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u79 Z2447 79),(R Z5871 u120 120),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3427,Z6853,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,Z7114,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z4678 u114 114) u120 120),Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z5382 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),(R Z6254 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z291,Z3877,(R Z7449 u30 30),Z291⟩,⟨Z1165,(R Z4790 u78 78),Z1165,Z1165⟩,⟨(R u112 Z2065 112),(R Z5658 u115 115),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2973 121),(R Z6494 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4175 u120 120),Z7702,(R u79 Z532 79)⟩,⟨(R u91 Z1370 91),(R Z5065 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z5795 u109 109),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3246,Z6732,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z747 79),Z4510,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5207,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u112 Z2496 112),Z6002,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3488,(R Z6931 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,Z7167,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4699 u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R (R Z5408 u115 115) u120 120),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6318,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3982 u78 78),(R Z7511 u64 64),(R u4 Z346 4)⟩,⟨Z1198,(R Z4825 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2167 106),(R Z5686 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6549 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4236 u115 115),(R (R Z7758 u30 30) u64 64),(R u68 Z581 68)⟩,⟨(R u91 Z1392 91),Z5112,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2318,(R (R (R Z5823 u109 109) u114 114) u115 115),Z2318,Z2318⟩,⟨Z3327,Z6776,Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4549,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u65 Z1694 65),(R Z5263 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z6985,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R Z7030 u64 64),(R u1 Z16 1)⟩,⟨(R Z915 u114 114),Z4614,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1802,(R Z5301 u114 114),Z1802,Z1802⟩,⟨(R u52 Z2690 52),Z6142,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3799,Z7340,(R u68 Z174 68)⟩,⟨Z1120,Z4729,Z1120,Z1120⟩,⟨Z1995,(R Z5553 u114 114),Z1995,Z1995⟩,⟨(R u57 Z2918 57),(R Z6398 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4031 u78 78) u115 115),(R Z7643 u30 30),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R (R Z4871 u78 78) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z5723,Z2191,Z2191⟩,⟨Z3158,(R Z6626 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z653,Z4310,(R Z7822 u64 64),Z653⟩,⟨Z1476,(R Z5161 u120 120),Z1476,Z1476⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5859 u114 114) u120 120),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7076,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4638 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5354,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z249,Z3837,Z7429,Z249⟩,⟨Z1146,(R Z4768 u78 78),Z1146,Z1146⟩,⟨Z2028,(R Z5578 u115 115),Z2028,Z2028⟩,⟨(R u121 Z2939 121),Z6462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4047 u78 78),Z7674,(R Z466 u42 42)⟩,⟨Z1319,(R (R Z4895 u78 78) u115 115),Z1319,Z1319⟩,⟨Z2233,(R Z5746 u115 115),Z2233,Z2233⟩,⟨Z3211,Z6690,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z735 79),(R Z4491 u114 114),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1553,(R Z5184 u115 115),Z1553,Z1553⟩,⟨(R u112 Z2484 112),Z5958,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,Z6871,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z7120,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4683 u114 114),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1909 117),Z5388,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6270,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3881,Z7456,(R Z306 u15 15)⟩,⟨Z1177,(R (R Z4795 u78 78) u120 120),Z1177,Z1177⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z6510,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4185,Z7714,(R u4 Z551 4)⟩,⟨(R u91 Z1375 91),Z5071,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2271 106),(R Z5805 u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3261,Z6737,Z3261,Z3261⟩⟩,⟨⟨(R u79 Z751 79),Z4519,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1611 32),(R Z5229 u114 114),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2500 112),Z6018,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3495,Z6940,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3745,Z7193,(R u4 Z157 4)⟩,⟨Z1088,(R Z4706 u115 115),Z1088,Z1088⟩,⟨Z1963,(R Z5414 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6334,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4001 u78 78),(R Z7563 u64 64),(R u4 Z353 4)⟩,⟨Z1209,(R (R Z4843 u78 78) u114 114),Z1209,Z1209⟩,⟨(R u106 Z2175 106),(R Z5696 u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u52 Z3072 52),(R Z6557 u30 30),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u68 Z589 68),Z4246,(R (R Z7765 u30 30) u64 64),(R u68 Z589 68)⟩,⟨(R u32 Z1406 32),(R Z5130 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2348,(R (R Z5827 u109 109) u114 114),Z2348,Z2348⟩,⟨Z3341,(R Z6783 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R Z4590 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨Z2639,Z6082,Z2639,Z2639⟩,⟨Z3550,(R Z6991 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7053,(R u65 Z22 65)⟩,⟨Z940,Z4619,Z940,Z940⟩,⟨(R Z1816 u115 115),(R Z5305 u115 115),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2723 53),Z6154,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,Z7367,(R u1 Z186 1)⟩,⟨Z1125,(R Z4752 u78 78),Z1125,Z1125⟩,⟨Z2007,Z5558,Z2007,Z2007⟩,⟨(R u57 Z2926 57),Z6418,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4035 u78 78) u120 120),(R (R Z7651 u30 30) u64 64),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4875 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R (R Z5728 u109 109) u120 120),Z2207,Z2207⟩,⟨(R (R Z3182 u30 30) u64 64),Z6642,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z659,Z4388,Z7837,Z659⟩,⟨Z1496,(R (R Z5166 u109 109) u114 114),Z1496,Z1496⟩,⟨(R u112 Z2433 112),(R (R Z5863 u115 115) u120 120),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3413,Z6830,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,Z7083,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4644 u109 109),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u68 Z1857 68),Z5364,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6222,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z254,Z3860,Z7435,Z254⟩,⟨Z1153,(R (R Z4778 u78 78) u114 114),Z1153,Z1153⟩,⟨Z2036,(R Z5582 u120 120),Z2036,Z2036⟩,⟨(R u121 Z2945 121),Z6474,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4144,Z7682,(R Z487 u78 78)⟩,⟨Z1326,(R (R Z4899 u78 78) u120 120),Z1326,Z1326⟩,⟨Z2238,Z5750,Z2238,Z2238⟩,⟨(R Z3232 u64 64),Z6716,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4496 u115 115),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1568,(R Z5188 u120 120),Z1568,Z1568⟩,⟨(R u112 Z2488 112),Z5974,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3455,(R Z6882 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,(R Z7134 u30 30),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4690 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R (R Z5393 u109 109) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R Z6290 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3885,Z7464,(R u79 Z327 79)⟩,⟨Z1181,(R Z4815 u78 78),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5676 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3002 57),(R Z6530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,(R Z7729 u64 64),(R u4 Z560 4)⟩,⟨(R u91 Z1381 91),(R Z5082 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5809 u115 115),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u112 Z3296 112),Z6744,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4523 u109 109),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5249,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u112 Z2504 112),Z6038,(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3501,(R Z6958 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3754,Z7245,(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),(R Z4713 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1969,(R Z5524 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z6354,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4006 u78 78),(R Z7587 u64 64),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R Z4847 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2179 106),(R Z5700 u115 115),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3100 u116 116),(R (R Z6567 u30 30) u64 64),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z605,Z4251,(R Z7781 u64 64),Z605⟩,⟨(R Z1418 u27 27),Z5136,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2368,(R (R Z5831 u109 109) u115 115),Z2368,Z2368⟩,⟨Z3355,Z6790,Z3355,Z3355⟩⟩,⟨⟨Z877,(R Z4600 u114 114),Z877,Z877⟩,⟨(R Z1738 u42 42),Z5282,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u52 Z2671 52),(R Z6100 u64 64),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3568,Z7005,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37681 ok37681)
