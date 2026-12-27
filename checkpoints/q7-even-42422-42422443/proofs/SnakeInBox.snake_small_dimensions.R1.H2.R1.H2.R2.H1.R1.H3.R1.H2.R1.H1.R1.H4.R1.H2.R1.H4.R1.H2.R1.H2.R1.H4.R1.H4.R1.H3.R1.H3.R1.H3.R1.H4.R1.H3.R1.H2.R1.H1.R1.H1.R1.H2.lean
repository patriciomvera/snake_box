import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s21514 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656670568534) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 9371765743541136310324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965257) (lf 1022439175700070488) (lf 7583965257) (lf 7583965257)) (lf 113643491687329514818043960)) (node (node (lf 11476770955) (lf 927843783054671900) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 8043699252721969889338) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 999887087736700942) (lf 16711884953) (lf 16711884953)) (lf 3326245)) (node (node (lf 12147925139) (lf 1026922976333217822) (lf 12147925139) (lf 12147925139)) (node (lf 1548461) (lf 9371972930014716657754) (lf 1548461) (lf 1548461)) (node (lf 827491) (lf 8560081968405024210970) (lf 827491) (lf 827491)) (lf 3490135)) (node (node (lf 1288081172555055126) (lf 8412634126500250615852) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15638012103) (lf 124806919094328) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 8191291208715307974694) (lf 7315693645) (lf 7315693645)) (lf 8926396444))) (node (node (node (lf 1597579) (lf 136348502524016) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 9371864822732938641460) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 8117261023746805940236) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 918828891447050372) (lf 113257214492700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 9371927876426256826426) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 747685509006147604) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506479)) (node (node (lf 963870385950048390) (lf 1117012562409111582) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515681) (lf 1022401787203895308) (lf 1515681) (lf 1515681)) (node (lf 1062975421309026468) (lf 828753601639153702) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381)) (node (node (lf 88255274414894044227608580) (lf 981879284283686956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13893197963) (lf 1022425978070679588) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7969930297422576746566) (lf 7449927727) (lf 7449927727)) (lf 783720902088310828))) (node (node (node (lf 581639) (lf 810742494416699420) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9372062981116543303732) (lf 11879702695) (lf 11879702695)) (node (lf 120960373522580) (lf 7969732107153134878732) (lf 120960373522580) (lf 120960373522580)) (lf 3211529)) (node (node (lf 5436219409) (lf 136347495825436) (lf 5436219409) (lf 5436219409)) (node (lf 94300641405253634983526424) (lf 9150548943038434689100) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523604055) (lf 7674692292762348781588) (lf 8523604055) (lf 8523604055)) (lf 3277113)) (node (node (lf 14563942553) (lf 8043564137036567134252) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 891790799799894030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1044938478381236284) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 9150395804158429397038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 1022435874480783408) (lf 121510062301381) (lf 121510062301381)) (lf 111225344864161882050265136) (lf 1116988374025961518))) (node (node (node (lf 1253509) (lf 1144009971319816220) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 9150512902146787754038) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 8560226075896518934540) (lf 118211661586583) (lf 118211661586583)) (lf 3293461)) (node (node (lf 10134659219) (lf 927837185984806942) (lf 10134659219) (lf 10134659219)) (node (lf 12685107379) (lf 8043744299713359953998) (lf 12685107379) (lf 12685107379)) (node (lf 140202699612367) (lf 8191291199919214952470) (lf 140202699612367) (lf 140202699612367)) (lf 3227975)) (node (node (lf 33537051025429) (lf 8412535047308448284716) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489772093574) (lf 1022425977131155478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 1044957170078908510) (lf 811051) (lf 811051)) (lf 3473791)) (node (node (lf 11879653543) (lf 8412634127599762243630) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945543) (lf 999902478013808700) (lf 122609573945543) (lf 122609573945543)) (lf 8121131061) (lf 1116992772072472630)))) (node (node (node (node (lf 286731) (lf 119855693824090) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 8043618184630142189620) (lf 33538393350157) (lf 33538393350157)) (node (lf 941365585509941392) (lf 8190993956846249820172) (lf 941365585509941392) (lf 941365585509941392)) (lf 16711876792)) (node (node (lf 13624270987) (lf 1035930175722176540) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 9150503897146556252218) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 7674737325460087685134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260711)) (node (node (lf 30238650343447) (lf 1144016568389681182) (lf 30238650343447) (lf 30238650343447)) (node (lf 2089147) (lf 9372063002007264231514) (lf 2089147) (lf 2089147)) (node (lf 1876195) (lf 7969840201240773361690) (lf 1876195) (lf 1876195)) (lf 3359067)) (node (node (lf 2617548835) (lf 9371864818334892130348) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 124807858618438) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 8117504237917893689392) (lf 15906676941) (lf 15906676941)) (lf 139647037456412))) (node (node (node (lf 7158066364012550996100) (lf 94560953024540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 9150512901047276126260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 792721504743063564) (lf 14564352197) (lf 14564352197)) (lf 17114710238)) (node (node (lf 81604190059559036492267526) (lf 117655261069340) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11437512780695877238806) (lf 1035930176393625658) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398229021) (lf 891800697082265620) (lf 51133398229021) (lf 51133398229021)) (lf 3309873)) (node (node (lf 5972893719) (lf 1117018059967332382) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1022413881831981068) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 828759099197292592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 8412526037914533249156) (lf 1026915280557473836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1022413883576811558) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 8191327260602071187536) (lf 17114718439) (lf 17114718439)) (lf 918828890909671468))) (node (node (node (lf 1630343) (lf 981879282806915100) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 837769593765707830) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7674638245168773726220) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 14026940559) (lf 810742494416699422) (lf 14026940559) (lf 14026940559)) (node (lf 16711622839) (lf 981896876469731404) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 8560226080294565445652) (lf 8523603999) (lf 8523603999)) (lf 3440955)) (node (node (lf 50029859676187) (lf 9371729710346070769708) (lf 50029859676187) (lf 50029859676187)) (node (lf 98530627489893313900199942) (lf 1022407285298987028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 999906880153960516) (lf 136904835915945) (lf 136904835915945)) (lf 3473779)) (node (node (lf 1384489) (lf 8412535048407959912494) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1022424879901212728) (lf 130305886822541) (lf 130305886822541)) (lf 974947) (lf 981883683739484212))) (node (node (node (lf 1384593) (lf 927840484519739420) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 981884781841825846) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 720657313769357326) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277079)) (node (node (lf 10403111059) (lf 1144009971319816222) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 9371927887421373104206) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139652943790286) (lf 792721505682587674) (lf 139652943790286) (lf 139652943790286)) (lf 3375437)) (node (node (lf 51131384569883) (lf 7527109346167288709164) (lf 51131384569883) (lf 51131384569883)) (node (lf 5436416071) (lf 1022439171270885398) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 7674638258362913259556) (lf 1941731) (lf 1941731)) (lf 94566925828124)) (node (node (lf 12416524453) (lf 9371864819434403758126) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 1022431477776384068) (lf 122609439695047) (lf 122609439695047)) (lf 8121147447) (lf 1026922978548154426)))) (node (node (node (node (lf 1138821) (lf 1035953267547095140) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 9371783757939645825076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912656949392) (lf 6936642381429482881036) (lf 114912656949392) (lf 114912656949392)) (lf 1007707)) (node (node (lf 42334217805837) (lf 927853678659469340) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 9150512904345811009594) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350227) (lf 8191327224318187470862) (lf 122610379350227) (lf 122610379350227)) (lf 3391789)) (node (node (lf 47832447049751) (lf 1117004865827602462) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856879) (lf 1144039658134306916) (lf 12550856879) (lf 12550856879)) (node (lf 1876069) (lf 8560262112390119358490) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 11476983971) (lf 9371873825534146887724) (lf 11476983971) (lf 11476983971)) (node (lf 5167996995) (lf 124809335013468) (lf 5167996995) (lf 5167996995)) (node (lf 15906480301) (lf 7969885253729721565240) (lf 15906480301) (lf 15906480301)) (lf 113258757996574))) (node (node (node (lf 565253) (lf 102258473943068) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 891800696545394700) (lf 14161584277) (lf 14161584277)) (lf 991345)) (node (node (lf 927820697673220230) (lf 1144034160575987740) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388647) (lf 9372062984415078187066) (lf 12282388647) (lf 12282388647)) (node (lf 14832853197) (lf 999887088139354132) (lf 14832853197) (lf 14832853197)) (lf 3506485)) (node (node (lf 10268893333) (lf 136347495825438) (lf 10268893333) (lf 10268893333)) (node (lf 14161600707) (lf 1022424876948422668) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999206) (lf 936849888300892216) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3342697)) (node (node (lf 56628003282983) (lf 1116987273641852972) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140365) (lf 1022425978204897318) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718383) (lf 8560289163674697580624) (lf 17114718383) (lf 17114718383)) (lf 1035922481221517356))) (node (node (node (lf 598041) (lf 1144008871808172060) (lf 598041) (lf 598041)) (node (lf 11215841098488869093392) (lf 7896125297933001785398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 6936804511016068513804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 11879587985) (lf 963864884028997662) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 1026932872743518284) (lf 16711622809) (lf 16711622809)) (node (lf 52232909873183) (lf 747685509140365334) (lf 52232909873183) (lf 52232909873183)) (lf 3350935)) (node (node (lf 50031738740763) (lf 7896017206044386557996) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 1022420479438716948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 972891879459455056) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3449251)) (node (node (lf 7046766631) (lf 7527109347266800336942) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 882808887701962812) (lf 44535523106831) (lf 44535523106831)) (lf 811059) (lf 837769595174993974))) (node (node (node (lf 1646761) (lf 98963563118620) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 9371972910223507357750) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 8191029986742780477454) (lf 8120901719) (lf 8120901719)) (lf 3408159)) (node (node (lf 14161240211) (lf 98963563118622) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 9371927891819419615318) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376071249) (lf 936836693758705690) (lf 6376071249) (lf 6376071249)) (lf 3359055)) (node (node (lf 51131384569869) (lf 8412553061706957799468) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286981) (lf 846761398985261082) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 8560118002699601379364) (lf 1958091) (lf 1958091)) (lf 98965106622492)) (node (node (lf 15637881001) (lf 1026916380069101614) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 1022435875957178438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798679) (lf 112159112429644)))) (node (node (node (node (lf 1204359) (lf 126452763590758) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 8412634130898297126964) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794259) (lf 720660612170072076) (lf 1794259) (lf 1794259)) (lf 1933500)) (node (node (lf 81000834017453136196747268) (lf 963883575726948380) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 846777897163571348) (lf 8412697184591615311930) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610245001371) (lf 720658413683654676) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 819738705199775878) (lf 1144031961552699422) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548473) (lf 9372063008604333998182) (lf 1548473) (lf 1548473)) (node (lf 128108474179749) (lf 936838893184614436) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 55528894341157) (lf 9150548925446248644652) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 1022418281489170468) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 8560289150480558047288) (lf 7584211023) (lf 7584211023)) (lf 126452897726494))) (node (node (node (lf 1613957) (lf 7516438556) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457958) (lf 9371972909123995729972) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14832672917) (lf 999887087602483212) (lf 14832672917) (lf 14832672917)) (lf 3514795)) (node (node (lf 3288473615) (lf 1144039658134208540) (lf 3288473615) (lf 3288473615)) (node (lf 828762948696850582) (lf 9150512914241415659596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6376087631) (lf 6936768486617095995412) (lf 6376087631) (lf 6376087631)) (lf 3506487)) (node (node (lf 10805780629) (lf 6715398563727063498796) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 124805308334094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 936852087324147772) (lf 66527500755045) (lf 66527500755045)) (lf 3506539)) (node (node (lf 88859811084653856798556166) (lf 6862999539014284247086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 846773493613166640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584161873) (lf 810743599364210734))) (node (node (node (lf 1253511) (lf 927837185984806940) (lf 1253511) (lf 1253511)) (node (lf 11879702697) (lf 918834387058524214) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 8191201122429109239820) (lf 119311441748119) (lf 119311441748119)) (lf 3178773)) (node (node (lf 1204243) (lf 94565516541982) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281242) (lf 9371981929517390020684) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825364418591) (lf 990879889018814486) (lf 69825364418591) (lf 69825364418591)) (lf 3293509)) (node (node (lf 119859250946186) (lf 9371756731943835041836) (lf 119859250946186) (lf 119859250946186)) (node (lf 127008023109831) (lf 1022401787874983958) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 990910676015480920) (lf 892971) (lf 892971)) (lf 3359103)) (node (node (lf 3825606697) (lf 9150422825756193669166) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465358) (lf 936852083230507068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1859763) (lf 100063074762757))) (node (node (node (lf 1812045835) (lf 981884780365135900) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579237) (lf 1144014369366868022) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384921) (lf 828750301896310798) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 83417800140907063963435012) (lf 981884780365135902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107381) (lf 1144031961552912470) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 1044923084815794202) (lf 761945) (lf 761945)) (lf 3490127)) (node (node (lf 17044242358287) (lf 9371783753541599313964) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047159881) (lf 1022439171539320858) (lf 7047159881) (lf 7047159881)) (node (lf 1071986468854513834) (lf 6789194543922755797030) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 113258757996572)) (node (node (lf 11745468587) (lf 7527091336166825705524) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1022438075651555408) (lf 1712209) (lf 1712209)) (lf 8121032793) (lf 963883579015348302))))) (node (node (node (node (node (lf 548869) (lf 117656804786262) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 7527109350565335220276) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 1044959922616074328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 136904835801273)) (node (node (lf 13624254603) (lf 963872580610506780) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 8412634134196832010298) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117012018962432152) (lf 1044923084010487822) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162407)) (node (node (lf 12147957909) (lf 1035930175722176542) (lf 12147957909) (lf 12147957909)) (node (lf 12685058221) (lf 1035947768579670106) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 6936804518712649908250) (lf 843875) (lf 843875)) (lf 3227993)) (node (node (lf 1288081172555055118) (lf 8486421102795223040044) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14027399365) (lf 103364831240252) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 8560118009296671146032) (lf 7315693613) (lf 7315693613)) (lf 136348368306204))) (node (node (node (lf 1335443) (lf 139646903238768) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 7896134304032744914996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 8191048000041778364428) (lf 14698569923) (lf 14698569923)) (lf 8523800687)) (node (node (lf 918828891648401540) (lf 1117005965339246620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 1026922977138868282) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 792721505279934484) (lf 1810525) (lf 1810525)) (lf 3522863)) (node (node (lf 1253401) (lf 1144034160575987742) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 124805308317708) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 936839992696242214) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 125905692598437) (lf 9150566939844758159404) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 1022435873675477028) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 8191291226307494019142) (lf 8523735119) (lf 8523735119)) (lf 810742499852582956))) (node (node (node (lf 1171591) (lf 837764092583575580) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 7527109351664846848054) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960776175764) (lf 8117306059743079727116) (lf 120960776175764) (lf 120960776175764)) (lf 3227913)) (node (node (lf 9731956877) (lf 139646433361948) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 9371909871923351961676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376054815) (lf 7969840197942238478356) (lf 6376054815) (lf 6376054815)) (lf 3309881)) (node (node (lf 14564139161) (lf 8412499018511429255212) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 1022439170734014478) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 891820489096872004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 9371756733043346669614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 1044959919931719728) (lf 114912724033677) (lf 114912724033677)) (lf 974965) (lf 1144009971790233646))) (node (node (node (lf 1384581) (lf 819754091852234780) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 963870383332311094) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 8117540246923703418892) (lf 122609976533143) (lf 122609976533143)) (lf 3326229)) (node (node (lf 10403094675) (lf 963865983540641822) (lf 10403094675) (lf 10403094675)) (node (lf 12685107355) (lf 963883577471844430) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579599) (lf 8560262110191096102934) (lf 140202699579599) (lf 140202699579599)) (lf 3260743)) (node (node (lf 51129237069845) (lf 819749697698054188) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 1022431474689376278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 7969741127546529169444) (lf 614443) (lf 614443)) (lf 3506559)) (node (node (lf 12416524455) (lf 8486421103894734667822) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 1044938474623098940) (lf 114912858267791) (lf 114912858267791)) (lf 7852564533) (lf 1144014369836744758)))) (node (node (node (node (lf 286739) (lf 1117012563281772634) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 8412553066105004310580) (lf 33538124849165) (lf 33538124849165)) (node (lf 941365585509941392) (lf 720657313635139596) (lf 941365585509941392) (lf 941365585509941392)) (lf 136904768684216)) (node (node (lf 13624369291) (lf 102262098051100) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995749) (lf 9371864826031473524794) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357895706) (lf 7969885230639977381902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863)) (node (node (lf 47830836387863) (lf 1026932871938015262) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499311) (lf 1035953266137808996) (lf 1499311) (lf 1499311)) (node (lf 1892579) (lf 8191201130125690634266) (lf 1892579) (lf 1892579)) (lf 3391835)) (node (node (lf 11208532131) (lf 8043708252224643252268) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 124808529707088) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 8191291214212866113584) (lf 15906676909) (lf 15906676909)) (lf 94566925828126))) (node (node (node (lf 106501) (lf 95660598870044) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 963869283820683316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352149) (lf 828750301762093068) (lf 14564352149) (lf 14564352149)) (lf 8523817073)) (node (node (lf 81605370651179753903570950) (lf 1117010363385823260) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416639143) (lf 9371981919621785370682) (lf 12416639143) (lf 12416639143)) (node (lf 6241755165) (lf 936836693356052500) (lf 6241755165) (lf 6241755165)) (lf 3375413)) (node (node (lf 3825410069) (lf 126451354222622) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1022418279878557708) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 936845490254381104) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 9371972904725949218860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1022418281623388198) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 8560262142076933308496) (lf 16040911055) (lf 16040911055)) (lf 963864887183458348))) (node (node (node (lf 204807) (lf 1035922479140667420) (lf 204807) (lf 204807)) (node (lf 26941189365777) (lf 9150422830154240180278) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 8117360102938608271372) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 10805715085) (lf 819749693805658142) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 9150566957436944203852) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 8191345242015231868948) (lf 69825364451415) (lf 69825364451415)) (lf 3473723)) (node (node (lf 32437539397643) (lf 6715425585324827770924) (lf 32437539397643) (lf 32437539397643)) (node (lf 98531217785703672605851654) (lf 1022413882368851988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 936857584882286662) (lf 136904835899593) (lf 136904835899593)) (lf 3506547)) (node (node (lf 2751782949) (lf 819750797209681966) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1022435875017654328) (lf 130306960629901) (lf 130306960629901)) (lf 974931) (lf 98964972896308))) (node (node (node (lf 1646737) (lf 981883680853491740) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 9150566945342316298294) (lf 12148170915) (lf 12148170915)) (node (lf 999917878962077846) (lf 720658413281001486) (lf 999917878962077846) (lf 999917878962077846)) (lf 3375389)) (node (node (lf 12013723795) (lf 837768490630152222) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1117005965339525198) (lf 1548349) (lf 1548349)) (node (lf 139652943757518) (lf 828750302701617178) (lf 139652943757518) (lf 139652943757518)) (lf 3457357)) (node (node (lf 33537050976269) (lf 7600896322462261133356) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286983) (lf 124805308432410) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 7969786163542802956324) (lf 1941707) (lf 1941707)) (lf 95666437472284)) (node (node (lf 15637749925) (lf 7896134300734210031662) (lf 15637749925) (lf 15637749925)) (node (lf 122609439662223) (lf 1022435875822960708) (lf 122609439662223) (lf 122609439662223)) (lf 8523800679) (lf 102263507779642)))) (node (node (node (node (lf 1204357) (lf 125353251962980) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 7600977391653600460852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 8117234002149041668108) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 80999653353768227677749252) (lf 112157702848540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 8486466146488078221370) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 8560262105793049591822) (lf 122610379350171) (lf 122610379350171)) (lf 3440941)) (node (node (lf 84023517438318590189256710) (lf 981902372551442462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114292407) (lf 9372063007504822370404) (lf 17114292407) (lf 17114292407)) (node (lf 57731139018789) (lf 8191345245313766752282) (lf 57731139018789) (lf 57731139018789)) (lf 3539291)) (node (node (lf 12013854883) (lf 8043744281021662281772) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 124809469231198) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 8191246182614638837816) (lf 1957999) (lf 1957999)) (lf 117656804573214))) (node (node (node (lf 1155205) (lf 112155286552604) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 8486529193584326639668) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 936836692819181580) (lf 14832836805) (lf 14832836805)) (lf 3162371)) (node (node (lf 927837190414786694) (lf 1035953265466703900) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12282388631) (lf 8412643151291691417676) (lf 12282388631) (lf 12282388631)) (node (lf 1810637) (lf 1044923084413141012) (lf 1810637) (lf 1810637)) (lf 3408183)) (node (node (lf 10805780631) (lf 139646433361950) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 972878685319921720) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)) (node (node (lf 56628003266595) (lf 1144008871808729132) (lf 56628003266595) (lf 56628003266595)) (node (lf 59928820162573) (lf 1022431475763118118) (lf 59928820162573) (lf 59928820162573)) (lf 16040714415) (lf 94566926385196))) (node (node (node (lf 598057) (lf 810743593928343580) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 8043699250522946633782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215052822) (lf 8117396131735627300876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162383)) (node (node (lf 14027071633) (lf 981879282806915102) (lf 14027071633) (lf 14027071633)) (node (lf 9150418326558640242840) (lf 9371972922318135263308) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 69825364451359) (lf 792721505414152214) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 102264984453258) (lf 8043591158634331406380) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393167559) (lf 1022424877485293588) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 990906277968969808) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3187075)) (node (node (lf 3288670245) (lf 8412553062806469427246) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 1022424880169648188) (lf 52232238784527) (lf 52232238784527)) (lf 679987) (lf 918834388467810358))) (node (node (node (lf 7379454317793767374980) (lf 1116991671687872540) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 1035927977370370102) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 720660612304289806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3440927)) (node (node (lf 7748434236364146507923) (lf 1116991671687872542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 9150611998930776129622) (lf 33538661785629) (lf 33538661785629)) (node (lf 778329) (lf 972865490777735194) (lf 778329) (lf 778329)) (lf 3408207)) (node (node (lf 10478164980977407000588) (lf 8486340038001930223660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7047028805) (lf 1022420479841370138) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 8191201135623248773156) (lf 1859787) (lf 1859787)) (lf 102263507337244)) (node (node (lf 3154485291) (lf 9371972905825460846638) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 1022439174492110918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798647) (lf 1117004866700378188)))) (node (node (node (node (lf 1335431) (lf 126452897808486) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 8486421107193269551156) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 6051225687487578062860) (lf 1728707) (lf 1728707)) (lf 1802428)) (node (node (lf 81000834017453136398098436) (lf 981897974504865820) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 828761849185206420) (lf 8486484160886587736122) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 999920078253867210) (lf 720660612706942996) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408175)) (node (node (lf 963853893275631750) (lf 1026940568519524382) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548465) (lf 1144050653250650224) (lf 1548465) (lf 1548465)) (node (lf 1062977070778040516) (lf 990882088713158692) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375461)) (node (node (lf 88253503491431971867082756) (lf 9371909854331165917228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 846766896543399972) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 7969930296323065118788) (lf 7584210991) (lf 7584210991)) (lf 9060614174))) (node (node (node (lf 122887) (lf 136347495153692) (lf 122887) (lf 122887)) (node (lf 11142328842871013457934) (lf 1035926877858742324) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120960776290500) (lf 1044923083876270092) (lf 120960776290500) (lf 120960776290500)) (lf 3547567)) (node (node (lf 5435957263) (lf 126451354222620) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 9371873843126332932172) (lf 1515577) (lf 1515577)) (node (lf 8523604059) (lf 7674638249566820237332) (lf 8523604059) (lf 8523604059)) (lf 3522871)) (node (node (lf 12416393365) (lf 6862972516317008347180) (lf 12416393365) (lf 12416393365)) (node (lf 11953940559313576148996) (lf 846754801915494414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 972880884343177276) (lf 57731273498697) (lf 57731273498697)) (lf 3539307)) (node (node (lf 88859811120682653817520134) (lf 7527082325669036064814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 1022424879364341808) (lf 121510062301387) (lf 121510062301387)) (lf 7584161841) (lf 1026916381478387758))) (node (node (node (lf 1384583) (lf 981880382318559260) (lf 1384583) (lf 1384583)) (node (lf 11879702673) (lf 9150503894947532996662) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 8560136003903971360780) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 1543675923) (lf 1116987273641295902) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446215706) (lf 1117004865827897420) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825364353055) (lf 999887088273571862) (lf 69825364353055) (lf 69825364353055)) (lf 3342661)) (node (node (lf 981886983751221386) (lf 6863008545114027376684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7896134315035445444742) (lf 124805308399638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 999917875270238296) (lf 909387) (lf 909387)) (lf 3383707)) (node (node (lf 7046832169) (lf 7600977388355065577518) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929432590) (lf 1022431477239513148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1728691) (lf 100064484524086))) (node (node (node (lf 1812062219) (lf 100063074762780) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 9372062982216054931510) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043081) (lf 891800696679612430) (lf 136903762043081) (lf 136903762043081)) (lf 3178789)) (node (node (lf 10182728842672787832836) (lf 100063074762782) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 8486529214475047567450) (lf 12685107373) (lf 12685107373)) (node (lf 761937) (lf 6936714446720102334490) (lf 761937) (lf 761937)) (lf 3244369)) (node (node (lf 52228882915351) (lf 7600977387255553949740) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512069) (lf 124805576917028) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 8560081975002093977638) (lf 1941613) (lf 1941613)) (lf 117656670355484)) (node (node (lf 11745452171) (lf 8043600170231632674868) (lf 11745452171) (lf 11745452171)) (node (lf 5436465229) (lf 1022439175163199568) (lf 5436465229) (lf 5436465229)) (lf 8121032761) (lf 981897977524863054))))) (node (node (node (node (node (lf 155655) (lf 1144031962022789206) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 7600896326860307644468) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858316945) (lf 1044959922884509788) (lf 114912858316945) (lf 114912858316945)) (lf 16712007896)) (node (node (lf 10403045515) (lf 981886979388424220) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 8486421110491804434490) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 7969732108252646506510) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 810731505810817156) (lf 102262098051102) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532087) (lf 1117012562409291866) (lf 1532087) (lf 1532087)) (node (lf 811075) (lf 8191183115727181119514) (lf 811075) (lf 811075)) (lf 3277145)) (node (node (lf 1288081172555022350) (lf 918828889500385324) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14564270277) (lf 124807187529788) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 8191201142220318539824) (lf 7315497005) (lf 7315497005)) (lf 136348502523932))) (node (node (node (lf 1597587) (lf 139647037456496) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 8043708256622689763380) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 738678309214519308) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529118)) (node (node (lf 1171471) (lf 981902372551442460) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695334) (lf 9150611983537613340730) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6241869901) (lf 828750302298963988) (lf 6241869901) (lf 6241869901)) (lf 3178801)) (node (node (lf 1677910037) (lf 1035953265466703902) (lf 1677910037) (lf 1677910037)) (node (lf 12685025441) (lf 1022407284762116108) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 972868789715271718) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 6641602578041397330052) (lf 9371927868729675431980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 999889283874275364) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 8191327255104513048646) (lf 8523735087) (lf 8523735087)) (lf 819749699107340332))) (node (node (node (lf 1237127) (lf 918828887084204060) (lf 1237127) (lf 1237127)) (node (lf 11879702671) (lf 8043618185729653817398) (lf 11879702671) (lf 11879702671)) (node (lf 1761367) (lf 8191093036038052151308) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 10805715087) (lf 1144050653250650140) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 8412697194487219961932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604047) (lf 8560136008302017871892) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 1269787) (lf 783720900679024684) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1022401787740766228) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 936856485370658884) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 8486322024707362447494) (lf 6863008546213539004462) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121510062301325) (lf 846777891659677752) (lf 121510062301325) (lf 121510062301325)) (lf 958547) (lf 837768495663366196))) (node (node (node (lf 1646725) (lf 837768490630152220) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962176198) (lf 8191345237617185357836) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162391)) (node (node (lf 12013707411) (lf 981880382318559262) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 9371909873022863589454) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610177982670) (lf 738678310154043418) (lf 122610177982670) (lf 122610177982670)) (lf 3293511)) (node (node (lf 33537051025421) (lf 9150404810258172526636) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 6789194542823244169252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539327)) (node (node (lf 15637749927) (lf 918829989012013102) (lf 15637749927) (lf 15637749927)) (node (lf 131406606508239) (lf 1044959920737026108) (lf 131406606508239) (lf 131406606508239)) (lf 8121147495) (lf 918836587491065914)))) (node (node (node (node (lf 548883) (lf 1144034161046044762) (lf 548883) (lf 548883)) (node (lf 90671650296583557193433100) (lf 837768494254080052) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912791199888) (lf 6051198665889813790732) (lf 114912791199888) (lf 114912791199888)) (lf 136904768684216)) (node (node (lf 7453250302387237781643) (lf 1116994970222805020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 8486430117691059191866) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584816600607743361050) (lf 8191246159524894654478) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326247)) (node (node (lf 30238650327059) (lf 1035940071326973982) (lf 30238650327059) (lf 30238650327059)) (node (lf 2089143) (lf 9371981942711529554020) (lf 2089143) (lf 2089143)) (node (lf 1859779) (lf 8560136011600552755226) (lf 1859779) (lf 1859779)) (lf 3440987)) (node (node (lf 11476967587) (lf 8412643133699505373228) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 124809066578008) (lf 15638143177) (lf 15638143177)) (node (lf 1941709) (lf 8560280138883256778800) (lf 1941709) (lf 1941709)) (lf 98964972404766))) (node (node (node (lf 172037) (lf 98959536406556) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 981883682330198068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832787653) (lf 846764700271607820) (lf 14832787653) (lf 14832787653)) (lf 1040505)) (node (node (lf 81605370723237347941498886) (lf 119854284357660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639127) (lf 1116994970223247418) (lf 12416639127) (lf 12416639127)) (node (lf 14832853197) (lf 972865490375082004) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 5972893717) (lf 1117019159478976542) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 846753702403866636) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 990888685782925360) (lf 131407143297191) (lf 131407143297191)) (lf 3506535)) (node (node (lf 8412526040113757855876) (lf 1035922479812231212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51132458688581) (lf 846767996055027750) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 8191345275000580702288) (lf 16040911023) (lf 16040911023)) (lf 981879285692973100))) (node (node (node (lf 204805) (lf 94565516541980) (lf 204805) (lf 204805)) (node (lf 62125695688749) (lf 9371783759039157452854) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 8191147079233580695564) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 11879456909) (lf 837764092583575582) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 9371927886321861476428) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938719) (lf 720660612841160726) (lf 52232909938719) (lf 52232909938719)) (lf 3506491)) (node (node (lf 50029725442059) (lf 6862999537914772619308) (lf 50029725442059) (lf 50029725442059)) (node (lf 98531217821732469624815622) (lf 1022418280415428628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 972886381901316166) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3252619)) (node (node (lf 3288670247) (lf 9150404811357684154414) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 999900278990553144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899) (lf 1116991672560844852))) (node (node (node (lf 1384601) (lf 1026919677798285340) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 1026920778115612726) (lf 12282388643) (lf 12282388643)) (node (lf 999917328870719638) (lf 6124994650483552600078) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490077)) (node (node (lf 14161207443) (lf 918833285130780702) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 1144027563506401358) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376104025) (lf 846764701211131930) (lf 6376104025) (lf 6376104025)) (lf 3490125)) (node (node (lf 51129237020685) (lf 7896044227642150830124) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 1022408385213284378) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 8191147092427720228900) (lf 1941675) (lf 1941675)) (lf 98964972404764)) (node (node (lf 12416589993) (lf 8412697177994545545262) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297862) (lf 1044959921273897028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800663) (lf 981896877879017548)))) (node (node (node (node (lf 1335429) (lf 1117018060839911524) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 7896125296833490157620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 15906611389)) (node (node (lf 81000833945388945089052676) (lf 1117004865827602460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915996881045) (lf 963872582355566650) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 8191345238716696985614) (lf 121510733439131) (lf 121510733439131)) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 117655261069342) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114292399) (lf 1117019159479058534) (lf 17114292399) (lf 17114292399)) (node (lf 107598678076773038304280644) (lf 828752502127525924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3318163)) (node (node (lf 12013887651) (lf 8412679162496524402732) (lf 12013887651) (lf 12013887651)) (node (lf 5167996939) (lf 127558583844968) (lf 5167996939) (lf 5167996939)) (node (lf 7584211047) (lf 8191291218610912624696) (lf 7584211047) (lf 7584211047)) (lf 119855827861534))) (node (node (node (lf 1220741) (lf 119852807471132) (lf 1220741) (lf 1220741)) (node (lf 61026184060943) (lf 1026919678603984948) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832836757) (lf 972865489838211084) (lf 14832836757) (lf 14832836757)) (lf 3195139)) (node (node (lf 1187857) (lf 125351842578460) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8486430127586663841868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 6936714443421567451156) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 12416393367) (lf 1144050653250650142) (lf 12416393367) (lf 12416393367)) (node (lf 55530505150531) (lf 1022431474018287628) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 990893083829436472) (lf 1908841) (lf 1908841)) (lf 3391851)) (node (node (lf 56628540203047) (lf 9372062976718496792620) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 1022435873809694758) (lf 51132458639373) (lf 51132458639373)) (lf 7584210993) (lf 1116987274514333740))) (node (node (node (lf 79791760605869320014184452) (lf 837765192095219740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 8412634131997808754742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 8191183108030599725068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211535)) (node (node (lf 14027202705) (lf 1026915279751708702) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1035940071998275660) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 828750302433181718) (lf 69825364418639) (lf 69825364418639)) (lf 3178821)) (node (node (lf 119857170497674) (lf 810742498443296812) (lf 119857170497674) (lf 119857170497674)) (node (lf 127007486189767) (lf 1022425976996937748) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129196200) (lf 999913477223727184) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3219847)) (node (node (lf 3825541157) (lf 8486340039101441851438) (lf 3825541157) (lf 3825541157)) (node (lf 52232104501263) (lf 891816086956720188) (lf 52232104501263) (lf 52232104501263)) (lf 111830139851395718072385586) (lf 963870384741597238))) (node (node (node (lf 1138699) (lf 1144013269854748700) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 9150620988537844842550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384969) (lf 747685508603494414) (lf 14564384969) (lf 14564384969)) (lf 3473695)) (node (node (lf 1220629) (lf 1144013269854748702) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 9150621006130030886998) (lf 12685107381) (lf 12685107381)) (node (lf 778321) (lf 990879889287249946) (lf 778321) (lf 778321)) (lf 3440975)) (node (node (lf 10478164998020038606868) (lf 837764096207568940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5973352521) (lf 1022424877887946778) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 8191291207615796346916) (lf 1859755) (lf 1859755)) (lf 112159112134684)) (node (node (lf 3959791659) (lf 1116988373153480750) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 1044959921408114758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 1144026464464650316)))) (node (node (node (node (lf 1204363) (lf 1117019160351539302) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 918833287546896436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 6789095450437302304780) (lf 1728659) (lf 1728659)) (lf 15839494332)) (node (node (lf 774698310208405636) (lf 1026933971449659420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846776247694688404) (lf 981886980865081402) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999920078253801626) (lf 6789095454835348815892) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440943)) (node (node (lf 7896026202252887867526) (lf 1035947767908483102) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548449) (lf 1022398488668962828) (lf 1548449) (lf 1548449)) (node (lf 1062977070778040484) (lf 999889287967916068) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391845)) (node (node (lf 88255274378863047984037892) (lf 8412697176895033917484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1022420480512458788) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 8560226106682844512324) (lf 8523735143) (lf 8523735143)) (lf 139646903238686))) (node (node (node (lf 188423) (lf 139646432690204) (lf 188423) (lf 188423)) (node (lf 11142328842320922066958) (lf 1116991671688364084) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 120960776290452) (lf 6936714439023520940044) (lf 120960776290452) (lf 120960776290452)) (lf 3383707)) (node (node (lf 3288473613) (lf 1117019159478976540) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 8412679180088710447180) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087583) (lf 8560081965106489327636) (lf 6376087583) (lf 6376087583)) (lf 3178809)) (node (node (lf 14563877013) (lf 7527055302971760164908) (lf 14563877013) (lf 14563877013)) (node (lf 13758963909) (lf 1022424877082640398) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 990895282852692028) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)) (node (node (lf 127005875364007) (lf 8043591159733843034158) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1022425978875985968) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665) (lf 95666438012974))) (node (node (node (lf 1646727) (lf 95665028186140) (lf 1646727) (lf 1646727)) (node (lf 797232803100295312) (lf 9371864823832450269238) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 8117450174931155845132) (lf 122610110881943) (lf 122610110881943)) (lf 3227925)) (node (node (lf 1812111379) (lf 1144008871808172062) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 1144026463994773580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099727) (lf 1044923084547358742) (lf 122610245099727) (lf 122610245099727)) (lf 3162439)) (node (node (lf 981886983751221386) (lf 7527091331768779194412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486430125394151096454) (lf 846759199962005526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 999920074293493852) (lf 909355) (lf 909355)) (lf 3408255)) (node (node (lf 7046897705) (lf 7896125293534955274286) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644899552838074382) (lf 972880880249536572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 15168323762) (lf 100063074762759))) (node (node (node (lf 9597722763) (lf 1116992771199516700) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 7600977394952135344186) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043033) (lf 936836692953399310) (lf 136903762043033) (lf 136903762043033)) (lf 3195173)) (node (node (lf 10182836929063844724740) (lf 1116992771199516702) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685058221) (lf 1026940569324912730) (lf 12685058221) (lf 12685058221)) (node (lf 729169) (lf 7969732114849716273178) (lf 729169) (lf 729169)) (lf 3424599)) (node (node (lf 52228882915343) (lf 7896125292435443646508) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399367) (lf 124805711134758) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7969822193439333613606) (lf 7584194661) (lf 7584194661)) (lf 119855693643804)) (node (node (lf 12550758563) (lf 819754095744565300) (lf 12550758563) (lf 12550758563)) (node (lf 7583965263) (lf 1044959922079203408) (lf 7583965263) (lf 7583965263)) (lf 8120901689) (lf 113258758275150))))) (node (node (node (node (node (lf 155659) (lf 1026940570734198874) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 7896044232040197341236) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199944) (lf 720654015100207116) (lf 114912791199944) (lf 114912791199944)) (lf 16712007864)) (node (node (lf 11476787339) (lf 1026922976333217820) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447603) (lf 918836586081779770) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961290) (lf 8191183109130111352846) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227943)) (node (node (lf 1237015) (lf 1116994970222805022) (lf 1237015) (lf 1237015)) (node (lf 1532079) (lf 1144034160576168026) (lf 1532079) (lf 1532079)) (node (lf 811043) (lf 7674692296060883664922) (lf 811043) (lf 811043)) (lf 3342681)) (node (node (lf 10805772432) (lf 9150503889449974857772) (lf 10805772432) (lf 10805772432)) (node (lf 15638012101) (lf 124807724400708) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 8560136023695180660784) (lf 1941733) (lf 1941733)) (lf 139646903238684))) (node (node (node (lf 1597603) (lf 1144050653720461432) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 927840486801653812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832836819) (lf 747685508469276684) (lf 14832836819) (lf 14832836819)) (lf 17114718431)) (node (node (lf 43433863667727) (lf 1035945568885194780) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437512781245968695318) (lf 9371972912422530613306) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6241869853) (lf 846764700808478740) (lf 6241869853) (lf 6241869853)) (lf 3211569)) (node (node (lf 3825410071) (lf 125351842578462) (lf 3825410071) (lf 3825410071)) (node (lf 103366442483872) (lf 1022408384273760268) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798918) (lf 1044926383753330726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 8412490009117514285188) (lf 8486529189186280128556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043708269824413548682) (lf 1044959919126413348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 8191345269503022563398) (lf 7449731119) (lf 7449731119)) (lf 837764097616855084))) (node (node (node (lf 1368199) (lf 927836086473162780) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 8486340043499488362550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 8191102043237306908684) (lf 52232775721031) (lf 52232775721031)) (lf 3293449)) (node (node (lf 11879456911) (lf 783720896249823262) (lf 11879456911) (lf 11879456911)) (node (lf 12416639157) (lf 8486484170782192386124) (lf 12416639157) (lf 12416639157)) (node (lf 6375989279) (lf 8191291198819703324692) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 32437673631771) (lf 9150368781461153497132) (lf 32437673631771) (lf 32437673631771)) (node (lf 56630687948871) (lf 124805308383252) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 990899680899203140) (lf 136904835915977) (lf 136904835915977)) (lf 3424627)) (node (node (lf 8486322024707295297670) (lf 7527091332868290822190) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 1022420481854636088) (lf 121509793800333) (lf 121509793800333)) (lf 958515) (lf 918833288956182580))) (node (node (node (lf 1253521) (lf 918833285130780700) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 8412697182392592056374) (lf 12282405043) (lf 12282405043)) (node (lf 999917878962176150) (lf 8560280119092047478796) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211543)) (node (node (lf 14161191059) (lf 95665028186142) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 981897975981359182) (lf 12550824091) (lf 12550824091)) (node (lf 139652943790294) (lf 747685509408800794) (lf 139652943790294) (lf 139652943790294)) (lf 3342663)) (node (node (lf 51129237069837) (lf 9371765739143089799212) (lf 51129237069837) (lf 51129237069837)) (node (lf 4899528773) (lf 1022438071759241238) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 6936768495413189017636) (lf 1958125) (lf 1958125)) (lf 8925724700)) (node (node (lf 11879653541) (lf 9150503890549486485550) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 1022425980218163268) (lf 122609573945487) (lf 122609573945487)) (lf 8121147479) (lf 981886982274367546)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144034161180262490) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 9150422829054728552500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912791167120) (lf 6789068428839538032652) (lf 114912791167120) (lf 114912791167120)) (lf 1040507)) (node (node (lf 1155085) (lf 1144016568389681180) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 927843785336537146) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 8191291195521168441358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375405)) (node (node (lf 47830836371475) (lf 112157702848542) (lf 47830836371475) (lf 47830836371475)) (node (lf 2089135) (lf 1117018059967430756) (lf 2089135) (lf 2089135)) (node (lf 1859747) (lf 8560226083593100328986) (lf 1859747) (lf 1859747)) (lf 3473755)) (node (node (lf 12013838499) (lf 927836088755142700) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 120957017284700) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 8560289146082511536176) (lf 1941677) (lf 1941677)) (lf 102263507337246))) (node (node (node (lf 303109) (lf 100059182252060) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 9150566944242804670516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832787605) (lf 882793497290637324) (lf 14832787605) (lf 14832787605)) (lf 1040497)) (node (node (lf 783705509597364358) (lf 1117012562409111580) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 1144016568390123578) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 990879888884596756) (lf 1810651) (lf 1810651)) (lf 3473717)) (node (node (lf 5973155865) (lf 1144040757645852702) (lf 5973155865) (lf 5973155865)) (node (lf 13624729795) (lf 1022420478901846028) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999238) (lf 1044931881311469616) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539303)) (node (node (lf 1368103) (lf 9371981911925203976236) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1022424878693253158) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718415) (lf 8560280156475442823248) (lf 17114718415) (lf 17114718415)) (lf 1026915281966759980))) (node (node (node (lf 335897) (lf 1116987273641295900) (lf 335897) (lf 335897)) (node (lf 62125695672361) (lf 7600977392753112088630) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 8560081960708442816524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 14026940557) (lf 918828887084204062) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 8486529206778466173004) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451407) (lf 738678309885607958) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768226848774) (lf 846758100450377748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425576) (lf 999907979665588294) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424633)) (node (node (lf 3825541159) (lf 9371765740242601426990) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1044959920468590648) (lf 1695823) (lf 1695823)) (lf 811091) (lf 1144013270325116980))) (node (node (node (lf 1646745) (lf 1035926877187244060) (lf 1646745) (lf 1646745)) (node (lf 12282388627) (lf 9150611981338590085174) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 7305586271203111387150) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 12013756563) (lf 981883680853491742) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 9150566962934502342742) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376104017) (lf 891800697484918810) (lf 6376104017) (lf 6376104017)) (lf 3539277)) (node (node (lf 51131384569877) (lf 8043618180232095678508) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436416069) (lf 1022418280818081818) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 8560081973902582349860) (lf 1958115) (lf 1958115)) (lf 98959536390151)) (node (node (lf 15637815465) (lf 9150566940944269787182) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 1022431477910601798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800631) (lf 1026932874152804428)))) (node (node (node (node (lf 1138823) (lf 1144039658604183652) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 8043699249423435006004) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761491) (lf 720658413146783756) (lf 1761491) (lf 1761491)) (lf 1933532)) (node (node (lf 81000834017446539126980612) (lf 1144026463994478620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846777897163571364) (lf 9150548933142830039098) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245066907) (lf 8560289127390813863950) (lf 122610245066907) (lf 122610245066907)) (lf 3506477)) (node (node (lf 118209782145171) (lf 1117010363385823262) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650460467374) (lf 1144040757645934694) (lf 139650460467374) (lf 139650460467374)) (node (lf 107598678076773038304280612) (lf 846766900637040676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375457)) (node (node (lf 1351717) (lf 963864885774172204) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1022413883442593828) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 8191345261806441168952) (lf 8523751535) (lf 8523751535)) (lf 125353251864606))) (node (node (node (lf 1351813) (lf 125351036698652) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 9150611980239078457396) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564237461) (lf 990879888347725836) (lf 14564237461) (lf 14564237461)) (lf 3260675)) (node (node (lf 1140973581) (lf 1117018059967332380) (lf 1140973581) (lf 1140973581)) (node (lf 12282290327) (lf 927853680941187148) (lf 12282290327) (lf 12282290327)) (node (lf 6376087639) (lf 7969732111551181389844) (lf 6376087639) (lf 6376087639)) (lf 3473719)) (node (node (lf 14563877015) (lf 6641611587432091074604) (lf 14563877015) (lf 14563877015)) (node (lf 55530505183301) (lf 1022435872064864268) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 999900283084193848) (lf 62129454243941) (lf 62129454243941)) (lf 3457387)) (node (node (lf 88858040197222780681601030) (lf 6715425586424339398702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 1022418282294476848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856716849) (lf 1144008872278605868))) (node (node (node (lf 1187975) (lf 918829986595848220) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 8486421108292781178934) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 7969840193544191967244) (lf 122610110882003) (lf 122610110882003)) (lf 3244303)) (node (node (lf 7674638256168252850316) (lf 1035922479140667422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446281258) (lf 9150621000632472748108) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232641437727) (lf 936836693490270230) (lf 52232641437727) (lf 52232641437727)) (lf 3195205)) (node (node (lf 119859250946194) (lf 9150395803058917769260) (lf 119859250946194) (lf 119859250946194)) (node (lf 127008023060679) (lf 1022431474555158548) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 1044949473497514064) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3416479)) (node (node (lf 7046766629) (lf 837765195719196718) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465414) (lf 1022425979681292348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1859795) (lf 981884783251111990))) (node (node (node (lf 1006739467) (lf 837769590141796380) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1116992771199991862) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 792721504877281294) (lf 16711885015) (lf 16711885015)) (lf 3490079)) (node (node (lf 29139004465171) (lf 918834384642424862) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548475) (lf 1117010363386036310) (lf 1548475) (lf 1548475)) (node (lf 6241853521) (lf 999887088542007322) (lf 6241853521) (lf 6241853521)) (lf 3457359)) (node (node (lf 10478164998020038606860) (lf 9150422824656682041388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7047094345) (lf 1022431474957811738) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8191345250811324891172) (lf 1663147) (lf 1663147)) (lf 113258623778844)) (node (node (lf 3959808043) (lf 1144009971320356910) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 1044943973456347206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 1144026464598868044)))) (node (node (node (node (lf 1335435) (lf 136348368306288) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 9150503893848021368884) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 7969687071156861091852) (lf 14698602707) (lf 14698602707)) (lf 15839494332)) (node (node (lf 918813498284261508) (lf 1035941170838618140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777897163456660) (lf 9150566947541339553850) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990912328639266970) (lf 8191048004439824875540) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457327)) (node (node (lf 963870386017198214) (lf 119854284357662) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515697) (lf 693631315072991244) (lf 1515697) (lf 1515697)) (node (lf 1044961022799544484) (lf 792724804620124198) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424613)) (node (node (lf 88255274414891845003001860) (lf 8486484153190006341676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 1022424878559035428) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 8560262135479863541828) (lf 7449927759) (lf 7449927759)) (lf 139647037456414))) (node (node (node (lf 319495) (lf 783720896249823260) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 1144013269855240244) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761350267028) (lf 7231862344203410636812) (lf 118761350267028) (lf 118761350267028)) (lf 3178761)) (node (node (lf 5435957261) (lf 1144040757645852700) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 963882477960216652) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376054863) (lf 6936804515414115024916) (lf 6376054863) (lf 6376054863)) (lf 3211577)) (node (node (lf 12416458905) (lf 7600842279266732589100) (lf 12416458905) (lf 12416458905)) (node (lf 15369609413) (lf 1022425976594284558) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 999902482107449404) (lf 66527500754985) (lf 66527500754985)) (lf 3408241)) (node (node (lf 6715398561535624495238) (lf 810743597954924590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121509793849485) (lf 1022431476434206768) (lf 121509793849485) (lf 121509793849485)) (lf 7583965233) (lf 95666572230702))) (node (node (node (lf 1187973) (lf 1116988373152940060) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 927841586313281590) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8117504218126684389388) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 1812127763) (lf 918829986595848222) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 9372062994310682837068) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612375) (lf 8191246163922941165590) (lf 140202699612375) (lf 140202699612375)) (lf 3211591)) (node (node (lf 15944730714125) (lf 8043600165833586163756) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 1022424877619511318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1044956070567280732) (lf 811083) (lf 811083)) (lf 3441023)) (node (node (lf 11342766245) (lf 8043699246124900122670) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 990895278759051324) (lf 122609573945547) (lf 122609573945547)) (lf 8121131109) (lf 100064618741814))) (node (node (node (lf 10403029131) (lf 1144014369366392860) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 7896125300132025040954) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 990879888481943566) (lf 16711885001) (lf 16711885001)) (lf 3260709)) (node (node (lf 10182836931263069331460) (lf 918836583665713182) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1548469) (lf 9150612001129799385178) (lf 1548469) (lf 1548469)) (node (lf 1585318752055656528) (lf 7674638252865355120666) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3473751)) (node (node (lf 52228882882575) (lf 8043699245025388494892) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 124806382223408) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 8560118003799113007142) (lf 7584194605) (lf 7584194605)) (lf 125353251864604)) (node (node (lf 12550758539) (lf 9150404814656219037748) (lf 12550758539) (lf 12550758539)) (node (lf 7583965261) (lf 1022438076188426328) (lf 7583965261) (lf 7583965261)) (lf 66527500640313) (lf 1144027564110495822))))))
set_option maxRecDepth 524288 in
private def p21514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124c0ab433186be143419885dc9cdf305c64c815f199939b62ee80f3011934e669c84fd1a7502362ba8573011a3882735c5830332083a312c5a10bd61892734c38f07f60f62733c4770c1110b621685dc9ccb10642ee4e639a3a32c413f8d368037016c00d81a898d331cc603815f18d1398667a8cd902f231fa72fc0170032055272ec47f0c093946166829e8d8b140c2d085f30d891ec63d887a50f421e9c28185a10be606d40fb8e508d8b06d4294463d8c7a1b1272dc69d04711aae28086aa8d2b1d0c34a4e5982be2daa72bcce91946057c6144dc783ee371a355c71b0d56145c14185350576181a72ac4150996122237bc7430ded394e616815f19d91c8613a85dc85af184c0fb82d68e3f0a0c357c7210e861aba349c71f0ea21a4a728c5291c5e0b5a727c69f0d95377e6ef85d49c9b183c3124e4b8592181a723c47708c937a63a187208c871d3432180548df71bec02a4a4180aa29040cd4241890218220e0c241038136ce6f48db30c1119963a986649b6704fc6d947f987a2112c3fc465b8eaa196a574c0db02252b9625b84b909762b92570cae115e212fc5744ae1898213145704e3b826e046235ac7510d6938e62f187478ea21d1c2ea47038e9a1c0a329c7530ca5388e2f5859d07e60fc425a83430c4a388c2934e2f8e561b2a37fc5f1089e1bfc293464d8eaa19326f4c1411b6703440394a418cfa1902359cdc30d651bee321874d0df528de0a1807282b311dc233415782b200740ab46fd85b619cc24746758c2209940a88dd7091219ce36786d30e25114e33a83db09fa114c0c286fd0ea219ca33ac6f70e8619d40c24a298bea38ea50fc7510df91cde39b83a1141d270620c8db28df31c6437c47378ace1cdc71786291481255e309814f095237a239bca3d0e6e18bc52047378e6e28bc25a858f12ae07d42c38a370a02163450f8a3d0c2615ec4e084e111e628a41fd838f0aca1ce438c86f91c8d1cde2c68a1f1c721cda724c6d30d9d1cde2c68a1f072612d42c7895703ea161c51b8501147a184c2bd8e491482165c39b4e498b1a287c1c984b50b1e255c0fa8587146e140451e86130af6270439bc5650e6e1d0c387848b02a223ca4e0c59b1381391e1ec80a713830c3c4e04e458d6e1cae3a1872a9c37159470d86ca9c87184c16b4e41882a12dc2434e3f8c26054425e848a8de31d6c3784e3d8ae6175c24f4e3b82220aa2713c3470a4d37162558585012237126dcc39b083212b424f4db59b6a0ba46dc827104e6389a322c64500a936d62bb81fd03fe36d271cc4a910e51cd639a87570de51b0e38a86c29c6f1054228463d8c7a1a3a71ac7370ac938962ed827104e6389425047098eb61c221d0ce2f074138ce2d28de29c6301ac0378186837b0d640de412181d20482717c62f14790e861848a40873b0e841ce80289c5b142c2d583590a6538ae285850f038136ee71585648e6718f439985648e231c446dd8de29c571ce424386398c721c42714c7570e15389e1d28e25874600a2711c7290ebd3886286850f00511bae3a186ea9c3f16242bc46a38a12161c28e463b8c761a8a34ec69d0e531d443944e1d83e6093411c4dbf9b7e159237fc72b0e861bfa70dc7430e6d38660fb826505bd385e25786169c2b121c709c3b70e121d6c3744d8f8b7e16e46c7469f8e861a7a708c2c300aa1b04322c73d0c89383e195835c9c1b00dc0ef818b0351087e02381e1048206fa04ec033043e0272073c0e701ca1772705c03504ce09bc0824e098bb6119222bc4570bb9381e01a813b00e514b6285852d0af138160c581a69c07142428683409a87350c1b483671a89350e6a5836f1a850cbe1f4832f06b5380602381e300e537fe07181049bfb038c09d81049bf701241c080729bf316ec2df8d569bef03c420c81549beb142c2ee4df381c60a4c0824df18066027233ec7550cf937be0ef80470316070a6f6c241008e07840e246dd8ea61b72363c6c70eae19c26f5c0a70305379e3098393029e379c31e86c50e1237a616e85d30919379e33581769bcb161c30c4de38c1e17bc3124de1871601ca6efc7470ea21b226eec60f1ba6372431249ad935a24aa6e5c75b0d89103620c849a880f101c035840c9b8b0fec1c783b6884b10942504dc18b0a372a58ac58f06021862585c2690539146e284851a8c3f163430f49ad962e13246e28b151616186c30c858d15aa26b431e87090946183c45d84af160605246e04dd38c1e051c17881f505b526b630c858f135a163456a861b094619ac45d80911ba605242578b029ba705dc0b98dd305e603d45548a3b1bb709a46ecc2cd0531375e0a882de9bab04440c04dd385e226b46e8c58f0c31373e20f84dd073e126a6e6c41f09ba0e7c250433f8a120cfc2904b0b962e2c2c17b8aa89b931d746e1c7570d8d2c2e175860f1b861b1431e866b0d1e0c0417f89ad147622ec0fa81471b92185c2bd85870b1a2c2c56a81991b9702441094dc9894605dc04884b315a9370e6e181471175371e13182d69b8b18b458b4dc385d60b6c16c81f504c626b41818a3a9b830e4c2454dbf8eae1cd26dec26505b91d663ad87589b7718e43b14db9893e176c1744db7812205da6dac49f084b108c2128028837b142c2d681bd0a6536ce257849a87af12fc1c7834707ad153e0fb81f5128d15362a680710a9d) (ReplayFast.packedGroup 6 0x338c0bc8e7d1a21366622d848292af163c4b1410f9cce042c53989cb0b4223ec531810f0be229e43ab858d0822034c06a8957064d364e2038d918b1a12cc30b47558726121a085c8fb0eaa042c25a86290b5e131c52f475b8bba1d6c2344d7d83ce06b25a0c1ef0aa1042e4e5810b0eaa23ec5a08bf78fba06162b38309149218a42c68a5909c6137c52f8a690c220e5c0c2870f094a38fa3eec7dd0c312d06733810a95d337942c387dd8c2e0bac17f82f713fa29243a486cd0c721c5a3ecc70f0e261bdc33c8e6914b212c4534887b0292060a3adc0eb02311d562f0810a8e2f128c70b84b310f629a452c86ff82920e4c24542578c821aa412b462588d6119421081188bc329e427fce6707df18b453b43b383ee0b7a1d6c1ef0aa908de11b8a78872b16bc314424b818e02ca0d9c57107dd042e53188fb0986042c0878a7714e6272c2d0824b0ace15ac2bd85870b1a163c2a68a6d14b2258c29c81f3072a298c539850306c2297c1a3874d071e2fdc0d9439594c6140c0d88d9907da17f41a186ff138239da125c10b021e29dc539824b0a6a14e4536851b0c2e14746f78433068a17e42fd8d7d0a4a36421a2c32b06bd092e53989cb0b4223ec1a28a5f014e092a1a2c10b068a043c53b8a7314c617c44e5850311f618a42708a69082a18641c8c61105d60c0417b82ff12c621ec52489fd03e6052413182db0bc2377a1a2c10f14ee29cc4e585a10fbe23ec2d78a5f014e092c2fd8d92849729cc53183470a061d3439686f907ba0e5c70b8a68821f298c47d86090c0e043c25a84d7046f18a42d78a5e821f14d45318a731396168428188fb021e159c2bd85870b1a163c314855114b2258c03481f303620d8452f80b3068e029c3a6838f168206ce6df8726836313845348611082a0e4c2528dba821f11bc53185f10b42140c30c861705d6128c08786ff068e297c2d7862909c229a4259861114b221ec1c98149090e1c3c38987090e5619bc33c87170a5205dc0c184ff076608dc39d410f882a043a085ca7314c6272c2d088fb14f2183c26c86250ec2042c3ad818594ee37a453985a10a0615ec2c3858d0b1e15345368a5912c6177c29c81f30a2a1cec1d683ab072636bc087c4af14d1042e57489cb11f629e45398a6309b218943b0860f0be2168428187570ad615ec2c6858f14b2258c0f9873b072a0e441c78a5f1cea07cc26c86250ec619dc3b0872b0d3e17c42d085030fb21f7429485270eaa06cc0d88345014a08ec12581850216043c31bc6330c6d2ba64e588fb14f229cc2d085670eb5255e17b83168eb7298c26c8a730be21d5e30c82f7060221ec5248ddd12c51aae2f186aa88a7131c22947558c1e388a3a9c4a91bcd1bf630986fc8ea3184470a40878086021a37fc5030dfd1d3e1c989568e9b17c4713474b8c26375a1ebc59f07ad189630786248e93184c6e34745807a2ba20e0c04703811d0e3078e548e831844720473d8b36387238ec13b1be50b6e30982da8a2b140428a40f9805a03e2293c5030a4d0676017819c833f00bc0cf419b805e066a19cc03106710cee018833a812f00ac04b409980560262049c02b012502560158094813700ac04d4115807a0452089c03d022503f601680fc815300ec05440ad807602b2055c03b015506e601f81b8837700fc0dd41b7807e06da07fc02d01fd068601781a081f700b407d47198c2636f21a5c04106950d36020834c869301041a4435180820d421a7c041069d14a628185288d231d5c34846e38eae1c72324c75b0c91003e39e800e8d131cf4344467f8e7a19fa328c73d0ca11b8639e86e28d0f1d34343465d8e9a1972369c74d0dc11aee36986ba8d331b4c34c46798da619e2337c6d30cdd1c0638c87008ddb1c6437646778e3219da336c7190cd91cee3a18e348e631d0c3a046db8ea21d3a356c7510d591b4636886da8e2b1b4439847078da21c1a373c6d10dcd1aa638a86a88d171c5434546358eaa18d236bc7550dad18ce3a986328d071d4c34145d58e96175239cc7490ba919263a285d48acb1cec2b246478e72159202ac64900a9190632380548c7f190402a46378c7e0152007c637001d18d631a800e8d9f1b3c36987651c991c2e269815105b2174c30782db0ac617342ae8e4d0eba1d5c385848e85bf184c16f42d98c260b6216ec61305b9122e308848a891f184424744878c22121a244c61109111236308848c8a2f140428b4e3b808a38ea04ec0cd0139383e0248e0e82430114090432f80920cba702c1df1c0937f601a8dfc9bff00d46ff41bf808e06fa0e1c0470385071e02381c686bf01241af436380920d8a1aec04906b90d6e024835a86c301241b041c5808e07120d3c037034d187e258861e814300cc050409f8066027a082c035020914ce28585328237011408d411d808a047208fc045023d02ce02180b2815f010c05740b1808602c2051c0330145046602281188a3b142428e451f8a12147a298c50b0a6114be285852e834b00dc0d241ad806e06b20d4c037035106ae01b81aa868300e41a045218a12148200dc037003538ae0238e2a9c0700e470147358e6a15926c9ca6314e616bc52f834711f6135c1b086271b2539f618481569cf71c2c3ab8e798ce2060a73bc41514d118ce319800e9ceb14d43034e739c9e08f2043c0af010e022604485789ce3)) (q (ReplayFast.packedGroup 6 0x10ea1a9c4e914d2297c1a988fa87af07940df4353896a0c3c18489cb1492169c05381f715d229b428087dd072e18442bd858d0c8e296437c8e6884f3064c0df425b9b220d0421f813b01ce0a2408241b18bba11a407581b0830b152c3a1410b94e609e40c2839514f217ac2ce825b11f608dc085806f00d612c43ab8a590b1e258c43d81870146024461c425b94d2061413c825b14ee18b41ca8a7884b7061447d823704f2042c539839514f216742f5825b14c6152c643425b80de11ec1a98624830b096c53b8a5f11f608dc13c810b00d629cc6dd89cb0166029c0c28a63068e11c4646837f1921061653b862d14f208dc0c2425b88aa29a45398a5f0b3e23ec11b8279089e298c2f883d704b629e21ebca7314be0d1c47d823704f2042c03585b1139602cc05383d7191911565398a5f0b3e23ec11b844f14c60d1c2f884550a4e14d472e810a87df161c30b43d786fe0e04302427984f229e41eb83ee8a9718e43b18e4c87af0f5c539827914f217ac2ce84b50216140c47d854b1a22139a300c4af0c35152e23f82cd13fa183c25a847b09ba181453485350a961d5c536857b0b1a163c2f18a5912c612941c981990a2e1c6c38487331c7e07cc524830713950f5e539827914f217ac2ce810b14f212d4038806f00d61f6c47d84eb09d211ec20f87570c0a15a46fd875a84f329cc28188fb1912298c2f883d714ee11c437984e114d2184420a8d9114b21d04387870d0e2637a436d866f19c615ec2c38a6d0bbe14e43a386010a2e097c0cb827913fa0bfc15d8296991718e42ea46f389ca297c53b810b00de01ac5398e171b22161c52c840714da15341fd8539030e355a1ebcc8914c6042c1eb84e114d211fc6c886f314b11ca604280ae8deb0e3430443d794e6298c085850314be13942cf84b114b20fec1eb86f50e521d3429a8e5c88ff11fc3044c89896a23ec2718185089f042c038806f00d61f6c23d86051bf60e1c20b843f08d2038408c41b1826a0462085c1b111f6042c53b82370c5a36ec53c89cb0fba159c314410b91f608dc0d88a730216298c2f8844f14f216746498a730b3a298c2f88237190e18e43b18c88889f042c53188fb046e06c453983950b62297c1b089cb068e029c64680b3018a353a085c8fb046e06c40858c8b089e29e2649ca6904b7096c3ab444f889e29ca645c6290ace0c6430c472d83e2154238bc4770c0911561cb84150e4e1cb471486f90e02123c1ee817908a91bc650f870c8d9f04ec08242878d9e1c2a0d8c10b050e1bc41688a770c5a29e427181b08de3042c1438143027e019c25a8a7314be103c1688a770de2298c1b0834708e2324c6d046f1991623ea143c10b057629cc14386f114ee18b453c84e309c2298c53484710bca23ec6c88a590e821c3438986db0cde338c2c38a6d0bbe14e430046f1850e042c47d86f114c61c5c273839f0832385c25785690c36127c1668e6505ee03bc3ecc275003e054a38bcd9114b2138453486f38e821c4c72482cd061e0c244fe89cb149221ec17787488de312d453984e314f2113e2ce85eb059e1d5c2c384770aa21812143c4b514e6297c3ec8a6306c213941a3828714ee120c23884b114be101c52c83fb1b410a1e5398a5f14c60d1c2f883610b3e042c28188fb0962101c52c83fb07ae2fbc37a86f30de2287c3948e290e9a14d4302846f089e385c2578e650e2e174c2bd858f0c360a1c536896305d627f46a6c1990d55325e29a8604992713f46a647d9896a23ec3ec8c8b94ee18b453c8185861e272c3ee8d9303091f665398a5f0b3e12d408588fb08ee18140f885511bca161c30b87d914d2137c53c85eb0ead1f6652f84b511f61214274839709460c3c17b89cb1492029c3ec8e3e8bc3039c08244ff8c821aa412a447d85d60bdc649410b88fa298c47d8237021629cc27f85e10be208dc1ca8a790b3a36f4644c59d0be23932643c2370e821d5c2c68a588bc3298c0338a7314be0d8420783471b4613f46a781411b4913fe2f08a770c5a29e4085847d03630c3c53b862d14f229cc53188fb046e140c4e584ff0b421f746c8857b0b1e29644b181f303612fde31a86548bc3090408544ff9396298c0338a7311f6297c1b0840f01660d1c0538c8909fa31ec0a08c8a88fb042c036847d0aaa29dc47d823700ce13fc3168dbb14f2272c1ca8a5f0166029c64385fb192d13fe47d82370216019c2f0840f09fe29e418789cb17ee11f623e860899271c2c5244391810a02c212dc56b1381096612d825900e5042e08588fb0722324a38bc5870e2e185a3a0c4a507261d026e3c4ad0819324e11b8a7319260e5453c859d0bd613fc5318e4d1b7b1d7471487570ad6163452c89c114d210543aac4a50ea936ee3168dba992729cc52f82371926298c1b083471b22101c52c83fb1b4536ee1878a78992713fc53c85b18b6218a21c8cc9311f608dc53985e114c617c41c88a7909ce1674688c7570b1e258c257861b05ee21ec6ee8a4899c7364452c84a50c3221ec1758301029205dc04889628bc3138c2f04c93872229e427f84ea89631634258861687230c3c085c8fb021608de25a84c9098e08da087c58d0c31042e085810f1b2629dc4e5862d14f216bc3148a770c5a29e453985e50a0623ec1f384e309c2047c531848314d211c420a83911bca29b42a685391926) (q (ReplayFast.packedGroup 6 0x3bb63898e4905b13bae1cb848a9dd30e2c06a840e9dcf064c13a4ee59c1a062c2c5851a88c311842ee4ee383c6070a0c5c18b03493b860668df09dbf04e408243d78a660f5c2974edd8a4207ac28d4edb99f630f40af8cb49b0b04f46ff4d7398b235cc1038d849c4b032c1e64577818a1ca2212c5db1c4907f62bb81fd03fe109276cc43f078e10f276bc4170bb92186430885c8e9b140c3a64ed58266046a769c11119b52186317830910c1389625083a51c491a9e257861c84a302f412880930c9a1a9a768c7330d1d3b3e0f581ac9d9b1b3c30445c785fe186a20dc41b0c0a170e1c3834088a3138420342a78b8e170c2e286b5143e0a9c22882bb08de1822765c2670bb93b260fa8e429d8f163473e4ec583ea20fa761c18b037d3b061c5840e9d7f105c24145498d8a06d439786bb055109e62a482790a653af622c8ebb8566177275cc407082203241fb4eb781a6061a2d9c27f033503ae07680eb0bb9164603e80c31be2027c74780af073216cc2c84eb58262046470585dc9d6704dc22f811a9d63036c07e4eaf8a6615421dfc3cb077e15e2138c27103fa0ba2354c0f9057e1b0c33043f5871610420d9c1b307e9094e32086a904a53ab62aa88e380da120a470c8e1098e238425f88e29d57109c2ee4ea981aa104272ac067090527ae1e2841091c327ac26188e09b8f0e6c6e345918b223952753c14109052bd629b8af49d4b01c4034840e9d470db43214ea183aa00bc01e81270c893a7e07785dc9b77036c07d474581f636ec3a24e9d831e06a274dc5190aad3a6607c80070125364e6c980fa9d2f03740af80fa9d2b01fc04f4e93854606240dd4e9180ee02ac04a864d0ca93a3e03e80c301613a362ec82b8873b079c0d44287873a0a1a006c64500aa19a43738115001a0d22745c0bb18ed3a2625983cc9d0f0ab408f434586f60d12742c18903353a0e10e81a6836312bc0d84de78196028a6ddc65b0ccd0a1e2d5857883630a1c1848b0709ce13a417b83051b76379430c85690361375e2d28e4c85f30be41348dd38c3215b41744dbb8c5a2c126c9c6510cbd29ce3228a728cd71c243354a738e0a11ca385c0e902351bfe13082a6877307cc11d42c7951e0fec543428794e60ee424284a309ce13a42598dbb162a0b1c37f8de70916172c2ad8393150e224c4c282f1050d0b1e58a87130cde392474282c705d61c2c4458a870de625d2163c7131c9219bc58a84171bca18642b482c71bae042c73a85dd1b26099c7418dd312a90b1e6dd888b150e25d4379809105e605cc50680f5058e06c43168aac9d0b2abc56e88c313660bc43794e8385de1c2a6c9c62d11810ee624284e709d20ee417b84a31bca0c1425986190ad206c46c9862d0dff2b7437f88c29cff16ac1ac852e877318e43b1848509d2139c17b84a31bca0c1408584b30c3215a42bd858f03620ee46f185a5060e39fa1dcc48509ce105c389866f0e1e1bac4d98add11860e4c0a486f301220bcc1dc8173147e0ccc07a826908ae10fa0d8c4170e8611dc733860503620e043964e81871a155a73fc62d13e939de0cc85e30a2d0b1e1638d5784ce0a62539ce77061229cc6dd8d5694e718443898e4914e609940a88e1905b21d2c17581f5061e37444a24a7386121c4c33c84a3061e275c6dd8a729aaf128c2598d569cfb0bfc30c4e7b83ee1d2a73bc30d021539d61648e669cab07e42bc4e4583320a0a720c2c90c11364e46086ff15b5289e50e83fb144d355e6c9848b09c6355a1eec3970b4e0f7271ac5a90a65375e1328dd69c4f0e4c71f4e23836a28a270ec63b0ac938566858df3863a33da6f3c4a31b7612226efc5ef0bd22c6a6eec2cd0c11376e09881189baf1c4c31c8e490ec61d2c2ae8de29b8b17cc0da86c51b7b39141524dbb82a205244454da18a6a14c26c9c48b09120e4c20a8abe9aaf0e5c1c98ab69a9f19cc71f423b814e169c11d4d1184ca28a2671c0a70b4e39a2649c52708a13226339848a990f04442fa8e3687b30e5c05385a707b129ce5398181151e04442718a9495d304dc08f4a73872e029c73d848a94c701a403681869397105c21e495780ce104247dc14705b11f7617181568fb704cc08c47d983ea098c16e475b83ea0b6a37dc2690bb9100e37d840288fb02046f842e18952122a11bc66d02ed042e47d82e1046e042c534839f1381042e08582e10be229e43168a7711f636443a18a5914c612943a087130cde3924671847d0b1e258c43d86f3012205246e982f302e629244fe80f51bb508de11b8a690eaf27042b58e16846f297c11b83971b222964252887b0292122c38787130dd619bc6e2895719c517c62d4862885c323ec08582e10a1617c453c862d14ee1d0c273839f083212bc732849f0c3603bc17282ff0fb11d0e2858359082e399c23b81b08be3364452c84e309c2298c53487410e2619bc72485f08de712940a48db68db7161c2a286258c2e1814219851a8be30c241878ce31492272c2c7815103ee258c16d82f110f516c631c84888a97106421d451d8a8a161c6f286070a3a0c0417f82cf0963063c0d2435386560d6a170c3530216297c28584b114b2385c2578e650b1e186c12f896305d60b8452481f51c861b2c3758dc510f511ee2a3847b0c09149e38085d488f716a41bf838d0a5d11562d485330a5e07942ab444f8682) (ReplayFast.packedGroup 6 0xd642d583d69f570e042354fa989c20e527d3c4df0c513e960b58c189f4716a42974fa18b0e14827cfc3590a653e7601c80370a410e961d280a087370e6c1e64421822e10840794d5d9aba0b727cdc151028e22c27ccc15f186d3e5e2d3873a9f2b011c02485328bcb06d439e45298b2a14f42f285288e43009401387208e031c04366459f8a06167c39d4f93883e17727c8c26f00513e3e037806d0aad1d1e33686968abf157c3a34f8d829e248a7c5c5a90a610b7e309870d0e261d1c724856105bd3e26010802502a53e1e012815c9abb174439d4211812216141084cd981d23d3a212c16b02da34f21e4cc7f19b205fc6ae41fd83fa109417443bd877a0f242bc448d872612327c2c083013d3e0e06680a29f0334b4651816319d13dfe09b811a961b14f4586408b811601fc1e64f7d9dba155428d4f7b8afe08427bcc5211dba06923a7c3930aca1cec724870f0e9d3dde31c848a9eeb01fc05046b78d3e1ada70ec02900923c7a11dc3971c3a08ea7b7cf6f04e1396e0da8e5b1ed53c3e0fb85a10c263c3a7b9c1f31cd53dc62c08501033207cc17987330d1e37027a9c5a509b6029c7a98e4c9edf007c01181548b27184c1c9814f0e76122c2c984b50c513b4612681f31da2084261ec09105e630f2371c57d0a6e1b8c7b54dbd8be606d46de8f6b8a6e1b127b4c26305de23ea764c26305da3b2228bc5e30d961b246f486ad0a2e17ec14142878a160a1a000c03d00010cfe0f7833e883710a420d46a982561aa27b1c383082136de2558db686630124198475187261d423b2c3791ed1136626c87649bab13646ea4eb581c23ad2756c38d1d5915262f985489d1316347444f2d84ca3b2278fc5a907ad108e0958f62842b04ac10a4097817a025a1d1c3a308453c6e0e58f1a9d2302dc7484ec382723ada2d9c1d50b6506c625a81b099c7131c6714e8b83d63daa743c1311e591d160f587449d0b0e1c78f4e8383963a12116c56904591d362cf874c9c33079c741471d81823a2a09ac1351d0d07060f081c08d4b184c70c4255806a1c72054c0b904aa02a4352485590c221526f0c07d1bc1077e0ef8ec286a70dec1a94e0f86f6383a702c0371c090f6626883d8946f053c24546fd882a1bf2339c67305b919a60f68a36801b07bc2ab4003819e028a000c00d0006000433481149edb00f409486429ed714640d44f6983ba3d9e09786429ecb031c394433f9d520cfc2ab4f6384fe03fa7b0c067081d3a5606783c51d293d7e0a08eb69ebb05040c34f5b88aa153206ac1ef01a910c621885dc9eb3034c2084f2f819e3cba7abc027034d10261f380c9081139560358e54893b127424f841f09d51d966ea86790eca378a7a9cf5303050e4606283909eab107c26f849a9ea719dc3b14423804200942118153093d3d4617782d89b53032c6d2c07f1be132466488da907a236926ddc1251b753d3e09a82ad02313a7e13f8e9f01f93d3629c82c49e97298c1934f2186b63c841af4f49876205b42c4c0771e910cfe2c4833e9e9302dc04a4f4780620dbc32247558ce61d527a2c139030d3a3e1f58e8e9e8717fc2394f4182823cfe065818687c70f8c0584e9f8cc21b0c162422f854217dc1604227844e15b411740f181e23a7a79ec38106bd3cee1c684829e73032c04f4f3783e201ca79ac419093d3cce2b583f69e6303ac08d40c380fa030c04f4f2f8786027a796c0e102353cae0f58dfa8f3f1e7c3ce80729e530e242414ea380823a8a793c013003201ca792c011002e01ca74cc64d1d313c8e033806b1d7d0cb619683409e4316ac2984291852237f2041c081010615e274dc45d1d353c7e28c83408317077c0c54f19805a3c6274dc1370e1537860618df0978f105c2364b998066032c039455989c60e5210ac0dd04fe03e204bc207012d0836106855904291d161c38e9a8c8304dc22e811a857f190436182be8e4f0fac1c846e1882e11dc21f4349824a036c0bd81630e89000e370864500060d2206ac0d51bc11b8e28b86e30e4d2d360428e20845b15d41164b4996922e645e38281169908b6116839d04553c762eb8333087d3c5678a8bed06de2ff278dc2811d093c663228f178cbe03ea5cec037006608b257ac07901250e76284850f07392bce284850b15ee2bd45794b49973a2d4413d8b48973b09f413f8b9c9e2b0ddc1b98be8948306245204e998cb63a62789c01700ae027a601c2931805094e2de825288b70dfc22d4f11971a2e4c2788b8a9e1f1cec36582dc9dfb14242858efc82eb05d4786c66d0d993bf677e8f0d116714f42a088b2947728d429c8a3a9de704c477940a98ca602a2779c0e10209300e284850f1de50d761f1835c8a27144c5c34bcb803a0412233c5d70a161434234846707c20d722fccc030bf217ec5e54c03979e17f46014f0d8a12142c45d853911693c2e284850f03d606a2784c4b7082a1222701cd911c053c1e5c584fd1719116e285850d08b60d7a129c23304a51dc63b6877100e53c161e08f0387060d02780c58f0c2d3bfe1518b5a9de300d47784efd8a12142c77dc8b7118214dc45e4ef98706033c1e1841093d7033c4f54ef597fa16fc5e14143828601cc0f68ef49def2d043034ef583d208a2779c1e9035130065c08b7b04fe2d1a5b4cbf31802112c5b44ef181c601fc7104eef8a12142c037806d0aa1)))) (q (q (ReplayFast.packedGroup 6 0xe342a88069161e1904074811715f23cf41b18aed07e20fdc2738411095a38f2320c9330ade15cc759864107ee2bb405384c716852c3e49980b3015e1ca400e811b0c82373458384bd02a22de2575c31915d52c160748b4c95ef0c2c7154aeb95d61424588850b162e181c0fe853917292bae18e8aac8deb1424285854d03ca1bd256dc38d0aa11bd637a8550955b15a430c4a7780d215421b1c50b0a1a0f3c053834706c62cfa51ec389081d27d60f98fb693630e2c36249319ab213f46a948c18c5a208631781fc8d231a4434d426d84da177240fc5671e651f666d68c9507a2369a236c41f08d918962c386248e2316a47ca46a7859211fc77b44d9806e3caa0f1c1e3037d03f609582c50d7e196c33e80fd0016067a236c045009211b2055cbf70155128615181ba874b03846ed42fb85f624842648b0885f712ec25e893483fb0bec3888b0503fa371c56d42fb8fb22ab4184893116361f6455681b105f605143888b05060e0c144fa8a770b4a377c26c8f5315ee137457542fb903e1c4458288210fb22ab417b8db483fb1f645568711160a28f40fe8309060e0c1458d89f514ee24c42d281b11bc61d8c33b86a7073e137457b8dd5028a3cd20fec2fb13620e940fe809111810e9617d83a90e222c147ba83a5094107f651e82fb13621f645568711160a208440f8c3906460c741838c4d03fa31644fa8577040a302462282331bca381462346a785f626c4460809109560ea4575840707f6317c6f38d5285f71f6455682fb0e221a9c5824a3d8e222c1449884c9098e2c6c7d48aea846f0bc404882370eb51f663888b05083212bc70b8d9107de186c2b5858f15b62c3c17582ff093e26c44608a3d028a07d40cc8fd70fb11ade51486b704791b1e36381808e2323043888309155a053c72789310d9a12f46e4471191821c44556814f163612ec64987131c92393a3ecc2eb06020bfc4d887d91479393e460814f0eb626c41818a3d1bd7098c7a8475b85e21d6a388cb1b097623041838305126227d453b81490b4a1c446494dc98c72324e46084a709160e4c64942e187260b82542c5a11509324e6c88ada8b9f07d41788611091a16142e7874e9557157472646a78b1e1a9a250c419094117ae2f58e4c955317cc7de44d59d92372426a4a9b8a023eca362c50b0a12154a11cc59b0d8a06d42dd8238951b140430981f51f712a167e881b51c9e08e2523c1f105a525ce0ef81bf03c60a5a31bc1eb034d156e3848759091612242ad85cb8b963932268c07f0051126e01b80350535123e7028533093614c219bc613091d0cd619b83350c6d123e2688151072e25cc365870f091e39ea1d9c4c707651cd628085810e6a39a2247c5d3091d0ece0a883971bd619c47148dc3091e174c1d949d5828e0b724b9c1f71f2d24b625e8cf6920714dc49648898a6e1d32265c61304ca04442fa8c9287b7166c05383b907fa0f6a24dc38103d6155a0c2c4cb030911467188f588307060c54d84af111210646c88e17150a15ac2c784ab093e126c55489731eea0ffc31780911556114462f418383062aac3178aa88307364454284a5061e0c344ea8a471112240c25e81491e6e1c4c33c81830302029c0888a8c9e6f122c2448397082a2a32549c38b1e6d2a36549855915194006254858501221d427ffc1970d45056620b81589ffb007c011815a847f07840c8823f037d29060e58a40892b1774078849502b519a61c280390086031c3344ffb827237fa7fcc0a101463dd47c18de7003a019c0828f809fef30ac0b68ca483ff02847ba81ff05d13fd600e806702093fce3088741082a322a7f8c4ab029e05da7f7c14f1dd7129c25c8eea9fdb036c78c4feb87261cea0c5c6a3031614c2744c5731d1113562f684d49cef160c73b4fe980d2155a7f3c393094a0eda38fc5831cee066438f4fe58a722c427dec2651f7a3f427f1c1f71c363f42452c11111493f866718fdf8df21b32762c1f71d893f760a384c70d4a1b1c6f54fdb898e37aa7ecc1e7064d3e7629e853914693c362c38f9c91f7051c47d8f0d1b6d3f5e31e8dc08c3b0bfc30e48fb84ca23ea39ac38f0e690f6e1ed8fd58df21a82704c5dd08da382409b8fd381d604627e8c26505ad3f3e4d0830314593f362b5861c86570cac1a04fcb8cba36ea7e4c43b087a0cf47e44f51829e3d42141c5df04ca0af40cc8ec905da0a0c3644a1387fe284a7e4c10300e5342e2698d0a9f8f3f1c4aa82ef10993f1e17682f110e13f164d0814f109912360a784a90919145e0cc85830a2d3f0e2d184cf1c9913562d184d51c9908de11b86cc9f8301a403382d2843f087c19343b9849a0ee208ec13102393e4e17981f3049a084237fc2bd0dfd3dee0fb82f101220934721863d1ef51d262858f928d5b372c3a442838d5a0a0a7dfc06704b93ef60da86c90d6a0a927ddc02302a538de29e8e2f8d4a38bc36246f1822213340a48e370de212227dcc5830c8d357617881f50afe35727dbc57d049a39dc735c6931cd53ce603f8f388d5f0bfc6f24285833239dc35782849f6b160c13182ed1d92066428b455f9b961c6a16fc1510c2639ec16f86c90abe123a7cbc3971f2d3ece2be873a9e1f140c7874f91818a02c2136c26d1f210c0e2c783030c310a2e14585dc9f63107c26f84a09eab3d542b88fa69f5f00dc01a829c9f5b) (ReplayFast.packedGroup 6 0xa645af8e8d17d618240d482a30bfa27fa002c007000a05ac5c3831d17a5002e285850f15ee070a003cc47179203d40ec81d51776086c5cf400580362fa46238bc9025600145af80db00162cc401480f90cbe001c33f80c1013a2eec5d781c1162d00a66238bc90a12143c13b827f04fa2e7c5e982230355002e0028b5f01b600f400d8be9188e2f2409580f5005a142428780bf000e03e413b827f173e086c78581ab17762fb478a82030b7a095a003c0db007a2fa46238bc9025600b4285850d0cb2197c332864506ca3c541b48be706be111408a82a105462db45d7400580362fa46238bc9025600b402281a10452197c1218005167a00ec31f867d000e2e7c13f821501f22dd406c800b033600a45988207045d00a6287850d00661342003c01b17d2090c01681a1188e2f240958005167a00ec31f864d0452197c02280f50ade15d4284850f0a1a00dc10d8bbb045a09dc07c80d9000e03740148b7500fe2cc404982030c6e38145f68baf048e16f4119885c845b311c07a821b177600ec5e4812b005a14242878e0d1e1606ac5d78bed0406094a002c01b17d2090c114865f034201146238bc9025600b4284850f064a2eec0028b9f006e2c145ba80dd01f209dc13e8e0d1e1606ac5e98baf17da080c1118c091662193411640058452197c1928bbb00362fa412181a1008a311c5e4812b005a09fc10a80f916ea00140058b050c7e00cc33e8b31040e066a192cc47179203d410d8b9f042a2dd41228f6484870304117cbe5177508a600d8be90cfe08a406080bb013a2eec59e8baf03c2090c7154229805a006c5f481a1188e2f240958645007e2ebc0028c47179214241148e0d173e09fc3b7422981ea1764285827705361aa41508dee83430d941ba8369073a2faa00dcc471ab22e1c1918325173e08a45ba80dd188e2f24095801b01f2197c3288bbb03422cc4103822c834303d42eb81a100060f1422041a1864a2e7c1148b7501ba311c5e4812b003603e433086c30cbe19fc649850b040606847418baf10de0d745f68a71045e2db21aecc47179204ac7a6432584522dd406e8c47179204ac00d80f90cc21b0c6498f0b17da17ec162422d80f202f4049401b84522dd46238bc9192604ac07a802d0bae1764284850b0a1e143413f827d173e2f4c01b821b03523c2c00d81ab1c1a088c5dd807117da080c5d78b31017a00fc57a864f0c863a8c5d38be706ba39b2114cc47179208a413b827f173e3c2c5e74229988e03d42ec8c59166214ec5cf829b04522f4c116820b108108a662380f50bb214ec14d8c59170e0c945cf8b310aea15a45dd8229040e210229dcb8718b22cc464a8c471792324c095802d0a12142c2878da71e1606ac7068bed04062ebc74c803f0c7e21bc29d886c9b4f311c6acc5d901ea0a6418e8b86992b02f41918bba98b303d42eb8c589927142428581c903ba2fb41c5855098b33a542204bcf97da181c77e409d97d2142428780c1017602fc5dd8b3d1662027470c8bcf17a62e7c1018f1a936307c430189b0988f0c845c34c09807e074431f49ff973e0aec2ec8b53053609fc4ff4bf78a12142c5a04be586462e1a5d3c365174e0db41cec36317cd086e2ec821b05320e725e7c07d1dc1027603e809c96df073c15181b696370adc5b64a7183ca26c2526c5390a6e07f213dc5bb03f9023e13d8509011e29c458d8b6f0c0e14d45568b1505fe0bdc4b38a010abe2932200c4011c212dbe2b4861904f6023c53d827b0a12023c5388b1505fe0bdc4b38a011f6a293258bc50b0a1e07840e149f7962e2e0218bcb5b02f22ce20bbcf9b1f1a20f2047caad05fe0c5c58d8aad0ad2185c284808f05ee142c0bb85f70a9a27dc5e7408f955a15a417b808f0c2d0c5e2b48617155a0bdc556808f057a05de18d831d0a1e2c5428481ab163609ec2b78575062e05dc5b682471bc22c644da8609086a30025b6c50b0a1e07940e14177963614243038ab1162626d44fb855e811f2ab42518b1505d628444ac826503ea0c6c18e8e4310ea23d436681470cda2db4047817696db2c544ac850f0a1206ac58c4b5996da2d641518b6e962f3bfc5be45258a4a2e224fbc9f70a12142c0fe8fe5162d2f0e284850d1e0914965be852517292e9e1b9837917d52de6285850f1dc50bf617e8b94969b1424285872c9693142c284854c8abf39dc2af8ec8968707bc36241e78a12143c0f34b3f81221d4a58ccb2316fe081c5bd4b0f9cb22d1a353c133030d144e1e1834086c7142c286845f06bd0706285850f03823a3217ec51316f509ee1b1827b0a6a2c3a13dcb1b0a12143c17e82770d4e2f3c58a81ab174e09ec5f28b0d863a2e52353c2fd04ee2c6c5868f0b0d4e2c645a446a7863a09dc7858ef318010bf659f86a71636176417e8b1905310bf62ec85090a1e0bf431b8b1905351a9e28585090a9a0d8c2b48b1512b21a9c30c830b063a270c1268b7e967f2ab418d8b15155a0bfc4ac83631786093418589c296370c645564b19961a142c284854d1cea3a1a587ce4b13ed2c36746830b15f307947154aeb8a12142c53bc06b14ed27de28589f70a8214dc58c49f78a12142c5868b1284371424287821b03cf079c0d346f58bae19061c2843c86c72ab42858b170ade15cc2ec85090a1a2bac2a68eef05920c2c18289f7155e24cc37a86090572)) (q (ReplayFast.packedGroup 6 0x2fd4284850b044508562b785730bae1424285850d1c1e0dec10a83f2845302942b785730bae1424285850d17de383c1bd834507e60d0422d846307522d8c09a8b571db236ec59a865f0ca2162209ac5730a1214341bd83410ad210e47128290812b000405280050ade15cc284850b068608a409a8095015a0fc45fe8223913e09f444e41a1824a3fb204ac343070e025405b80b9034204545fb8b28812b1424286838706820ea41a180950c9e162405681a18a1214341c38341014a15bc2b983f1166a0f1c1298779173207bc0f28223177e08cc5d940958686029414c81a1012a01dc11180ad97860a5204ac0a50686068414c85090a1a0e1c1a083a9007602b432a864d012a088c08a865d0a120e1c28585510e5a07240f58b2b164a00bc2118313163a10dc59b42238a1214341c383410ade15cc2ba83f1166a0f1c3bc825310b2088c5cc41a1870e00e40d04299870e00e41188af905322ecc11981a1177d0a661188af9070e04545fb829900562c9c1198b2885330a64069823115f200ec5d48321175607641898f5d17690a6632e823305310c4e1b58f66853314241c3850b0aa215343968b4103d62edc5cb8423169610dc30441358a12142c2868b8b07062f0c08a834116460ea40158077016e0254327864b0ca602b4118813515f22df41198b4116fd04d632e86d300762e541b6822d171a10dc5a38dbb16b604d45c0812b03ba190a09ac135055e2de209acb9506da0d0c292834f088a04d2116c36d0076175c2378765087a2e046018b7b03ae3db45ad80e11e9d08a61fc84fb0452001414c8b90845315cc1a1856f014a0fe41f88001000a08a40658291078e22441ff88a08453001400084fb0ae60d0c2b780a507f20fc41898325086608a42498e71061213a2114c5d708ca08a41168898864b142c44f8509113a15cc2b4850d079a0d041c3827d18090c4e2b983430ade02941fc83f1000a1de401c8569011a0c9419e83cd06250cf600283430ae615bc05283f907e21de401c808d064a175c2ec8e6d162a211c21984fd166e04cc284850f030e298c06881a71782081c5d143258686175c21b80e108d2226421c8bff08962d9a189c5d70a121434320834084fb14dc450422383ca091a000c0050002088c5b5827d022a2e2c1898b9102c62d1c21b84f717190c4e08a829988663c1a13ecb6b16462c3c0b384391721088e000800504fa002c21c8223063a0a640b0815f165d0a6658e816516a1088e5908005001610e45a2816b04450a560698291830e094e01c85d70a121434037806d00b2019c0a08253068109f600285090a1a002c1e38e310681094e7e485d7067a10f409c8f27020908be0658b150145088e18e8b72822b142428683830a2500060008115044608bc58a8da8845f00142b985d70a1215a4286822f0dea0d0421e8f5f079908be05280050ade15cc2858bc307e6383c11780f904872fec1e88bf2845f0014219850b1c1e175c2328229045a15bc314808f0c5e2b8a116cb69045a111c2248b60845b2fc42268b64845304cc3854223822a00040028b470382088c2198f1084472d1c0e08b8b172613bc5c841c18a1214341c18bc306822e441e181c0822b000400285d70a12143408a838317860d0421e83c31ebe2d1c5c881c182da2c8a08ac001000a175c284850d022a07041bd821588b60d0476c8e88838302942b785730bae142428683f11c620d040e08097026603a408c843d092639c418984e88383175c284850d1c620d0404b8469087a124c27240978ae615a42198141012d068606881ef168636cc02c8186822b0014045cb8b1e0e10cc27d8b908003029400280390ade15cc28485690a1a10dc0718439022a00040d08b8d17222e2c0e08e211de2022c591834102e20ec41c3837b170a2e541f88b8905220f445c0860b0bfe2ae20e0cb8b171a02942b78573008a012404e8b5b07e21fe45c441a1887215cc28485690a1a04e471881038682025e79f83cc800310e421b85090a1614341c183410786000470783a90076175c7618103171a2c8c5c88b89088a11a40158077016e05c41b58ef3170a0a541488b7b17020754097864300aa193c383809708e62dfc2ff8ee91729040e01d85090a1e3b0c5c68b2317222e2403b80b702e20dac5c28291170204bc0d0806d0262040c0d48b5b16f618242258ea10d8a1c147a18b9483433b0c1488b81025e0dac0158dff0e160a545ad8b7b0896075475086430e0a193c23980970bee17fc5bf833f17290006284850d07060d041e18439086e0f3c20281a107c207047a28b8d16462e445c4802b00ee02dc0b88b8505222e0400081311dde2d6c5ca860b089617fc579400185222e04097836b0076142c2878dff0e160a545ad8b7b0896075432180010cae0a8415180ad16fa08c40e341c18bae11a46e78131030e055c5918b9102e20b8c5c241a19e8a2e4a08ac005087204545c88ec3087210dc5fc84f117fd045600284370229066e2768b8c822b038c27681151dbe2e3208ac4a30ad2187207cc3d307aa2fba04ec5d7000f01140248468800b00145a9800717d2027427e8bea813b00145a98569012710d430b4029824e0a8c5b782c30d121b0200dc3c50005002e2b48616800f3b0c5c34005970e001459880cb188e2f2407a85d90a12143c531818700160c740998141175e) (q (ReplayFast.packedGroup 6 0x46c030805f00c601941298d91042e1dc43dc87c50f461f243e381f7167d085e009803906120044129815b1b223c3414a821704c60d8c1a288150fe60d944054217806600dc0fc87e50fce1e9c0cc8091042e306a1a2c0391e1a00cc131836306d21fbc3d788070b0a02440a78b1f06890da61b1803906d21eb41a787ec86d30d8c131814f05ba0d9428b87a886cb14042c0834486c7046c0fb81f50f410d160a782dd0d961b3431c8592852b00e46c8825306123c3408d876b0efe1e0c3ba877d0ee614042f18263068a1dec2ac82950eed0d162f38ff2852b0ecc3b34039868a0a541a28039050a1f3a01cc34504a620346c887f5007200d437088050e821c3c34a8f0d102e046c3e18b150f0e1edc0f9819905e637021b0c5410a7220621aec6110e9d0d163178345162a1eca1a7c2f103323f5c76443459e1a0d3c1a28812869f36443f843458f02160c2808253068a07cc2d2860f069e20241c9873b0e1e173c3e5829b85361faa1a7cd9104a607cc2d2860f03323dc41798dc107261a3c356834e868b046c3de432b84ca3dea192c7c700be00cc01b806508220ffc624820b1ad10bd63e5824d0f450a6e01a803705ea2c2a0e0c1530939046e14d811b03820a1431787ca8383094c0e0811b00720a6c01a86e106560c2c01980371b220c9428085e303320d143ea87d30fae17b461e8ff305ee098c3e84345823600e414d80350dc20d141ae84150c5e20221aec62f10010d3e01980370fda1f9c17b8c3c868b098408d85ef05360c942c181990bc6140419582f30c1e19243554325823618bc19241c1838200e414d80350dc20c2c08d87a50f563c346c88253050a17bc3d787a90f5a1e8c28085e304c23fca19fc03500660cf67298ca68657046c3178780850b00d401b8284864b3c3440941a1807a068214dc11b05362082189c09103ea1d4a14dc62d02350a6629e881082370c3c08d8295904e18c4411429180c200d401c806508863afc2204253883200d401c8252850b0bfc728427d8a0238e213dc199187908a620a8527190d046e01c80350dc20c3c08d84e700c2017c0c3822882370c3c0098061007200d4370811b0f3a201402f8033083211043c381870452124c737811104f508261048d6c84530c3c01c80350dc220143ce801300c2046c114827b86161f8a129c4af088109466568c3502be33ca0bec17d02f2336a121cc8102f631aa116c5db088108a62618ed28447054410dceed0911085e0a781490f1d08566578f9919e907e678687e883df099c24d41e79cee0bb473541c1860207020e1c2671f5d07060fc858f1739066e0cd84d309b61fea0cdc791099e1e520a1c1e5070214ac2a8413586f60caa099c06900da2f2c6f84115872a17c41b0410381763d1a07fc42b0bb902de317888a815b085c23e408b80020ccc045409d8bae11a41be846681373c74000408b8bae1102004c5e3050900164558aef14ca2a5c0a78b5880030004002809d1672010c0458383178604540648b91016e002407f809b172a00e42ba8569086e050c5c08607043617ec13d8b7e81372e54284850f034e079c0f48b7f1702181c04cc5bb0159002604580b7172a0e0c06481150bb22dec0818437168e07040048b190cd22e043038c01053617ec4394009886e2d1c284850d06820ea459180390266197c328867f0136026405e800916fe16cc3348b8082672d1c02185750ad2142c6dd842316b62e041b1813702863804292884a8207022c5e180ff172102de5e18b91016e03fe27c8b8c81f307c470340b7822a0e0c5fb80b716462dfc05e85090a1a0d041d4843713622d1c5c081c10256026c327865d01fe09dc7858c00816f142428782030c6e2c62056c5fb03f902760028e311c05025e1838156812b16e477a408d840e0942000c0050002025405b80050ae614242b4850d015a023409c84390206142c1e78e0f070e04d472e8efc811b142c1e78e0f01f2090c2eb8097087a14242868e3114c60d0476c84ad09ca13a4234831d0266061c05a80d1011a0c24738408d8a1e14242b485750456069c28583cf1c1e175c234809d014a00e404681170386066c1e88b7717662efc5ed8b35036f01ec0e68209046609420cdc03b16662fc45aa8bb1174208a45eb802b06ea04b4140820b148104d65fe83d117e9025e284850d070a025c1a040ad815a001205bc50b079e383c2eb85090a1a2e241e883d517162e4c1c18bc3022a0d0459183a9005602dc2c4864f0cba1c0c09a8437171a0dac0cd8b5b08d2112c7b68129114e0724239853f0bee1b145ca419b8d0e2c8c05b802b007608b41d28b9505422fdc58d8b7f16fa08cc0e681b7062606245c08c0316f504d62b985d7168e10f46dd8b5b08ba3a6c24f84e4812b00040028095026a2e240cd85090a1a0dec1a0850b068a383c052856f0ae62e2c1f9845b08c62e345ad81ef078e13dc5c841ef875215cc2b48b23079a162421c864f1f962d1a0cdc5090a1a2e241bd83410752142c7078bc3022a0f845c88b2317263a440bf8b5b06c6066a09ac005015a0014284850b026a0e1c0f7834514c6154c5a68e6683df15cc2b780a507e2001409a81ef000a0e1c284850b0aa107be052856f0aea07bc0f28bbd1762091c1198858826b02942b785730a12142c10a813507e2088c5fa4215814a15bc2b9821507e2) (ReplayFast.packedGroup 6 0xf3c0858311037a10ac780899704b622a21f1c14f07c5096e0a7875a84a736442488467118212ec3b184230c5e18844d6850b162a1a5c391825308b60bdc17f8615150e222c12c85450a3a10b428d425992ea2a8c24a81990a6a3704725855d1bc62922129c467118212ec3b184230c5e18844d6850b162a1c8c3078de508e6094c2ee8413082e109c72086050a6a125418384b90936042c2f185010bde09842ea4253918212ec3b184230c5e18844d6850b08e6379458a825f04a6181c767825884a7176c12f88c109761d8c211862f0c4226b428584730c32159c6f2849f0922119c58a86b90d620aec16484cb099a094c4fe85ef054a39340d785a50a6226fc301825a899b2a8c183849a899712ec3b184230c5e18844d686b9135225544c289630a02178c2f782a51f863fcc0d7898f1f3e265a12cc8c109761d8c211862f0c4226b4285848508e618642b38f951bca127c2488467162a1c8c3038e67048214d412c8495060a126c28084b90bc639dc4c289970bda3fca25cca2b137e17b46eb449b93e238cc5364495941a25d473b8aa284b3096419383071bce139c6b9897488e7379458a84728923230425d8763084618bc31089ad0a162c541758de5092211ce1668ddd0c0e109c21a84730bb9124625d862f05d618642c68b1508ce15ec24d84910929096e6f285dd04b60094013830704e9127e2a38e5c892b18bc24a449b8ec6126c4ba8945060a16946f1896289371d8c307849b0b4a07cc72685c90bde191c1c98a87093b0c1452c449b90aa0bcc4df4495860e25d2248c491060e2832248c2f3060e222a233c8c109761d8c211862f0c42128c4d68b1508ca119c6f28b151f8e0b346ee8427086a181c6fa8473853e09ac31b446789761d8c31784a311822c542118621135a142c366848507c6053c2318ddd1f8a109c7968ecb10f51196366848505d60bfc1f1814f08c73f14764887087c71d8c36682d90ba60f8a22dc2f705fe2832226c2ff10e110ae21589d6888f0bac0a782d710b910ae5478a49037a2a52211c59d0bd510864fe830b137d0f8e10d82db0b9a2aaa1edc24d03cd0f561f6838b1d710f4e3a0814f0ce50f363088fea8793041401181a4878f01fc0a943c5868e135c646426d8ba60b72008c01104d90e760088e1c81ab004406a428780220a1a12cc01104b10e060088e2086f70044700436d802237ea039c01100e50da62d2818486cb18dc3064361882e3ad21a7c4c707b50a662cd829880cb0504032433f83ea0d3a014c1cf005106162f68184852b17d414a40098b060022081c03b0205079e0fa81e6812b0fe404a4329899a321a192c0c907c509be13784208387105c0e142f589be11b211dc61104750a6e3098d5c853315fc7684295882a1bc2142c5951cb508ae17888fa842f178c38f420f94160bcc44341f99c1603fa0f7c62f0f35066e02180490336185c0e0c5670ad60fc20cdc19b0032005c30b861b0ad60bdc0e041c38092011423b8468836f112c64841a999be0f44670419b80b2015c0c384e90386066c0db81a90f2106de0218045036e0f220e1c80f0ffe12e40d4c1a9036f13ec6aa41a98092010c3ec415d84ce3b5a08dc01115250196718848280c70ca41b3833a80c307cc126873d0d22084202fc4171c8d00e603580690aa900de2bf81f3049a083a01ac0211f0d00ce2c78227045606340d4401598f234841198d28802709347b94011802a046c00887b903f2017c03187cb0c621f3458a861904ba1e8c17a858d064a0572008c30300221ecc14286310f69004601c81f9006a00dc585829f002600440198321049a0a6c3c0815305e20cfa01cc11b0f7a18c414287c0806707e401c805f0236018c181825d03863c3403281f3050a155c0f78365006607f41b0881280670a642cd88150fc2396c40e401584ee07e401c8013002a018430c861b0ad20c24186803304ea3aac304403384ee018402f806503f218642c684110236018c2c7825d007215a430d8217006a004c008801506120b2419081bf04ea02bc2ee8495084e00cc1408cad09fa32aa019c035006e0a5465b8033006e310467e8c851ac635ac0b581b6852b13f468c406184ee00e40308063052a0c34169429583f218642c7805f0236018c12e8061030e0c9a10bc277042e05760ae8294842f09dc0fc861b0c32128c2c78216852b07e40198035182200dc65a811b00be018c03286190b1e163412e84111972330410385bf0f650576030805f030e00e41848013002207e430c85670c52186c2b48015061a09d42ee849102ba163c0198e5305290d9601980371ade313c1058d8683f30bfc0fc41ef823600540318f8b037e0aac0f74363814e1cd21a2c1f715090a661b0829884a7178c72241f985d600e408d805f006a00cc0098011002a018c184830104a60a5418c831b061a0c7405781530c12181c0df82750a6a07e43c687b906c61f120fcc06100260464008811b00be02bc01a8033006e0d143c781f90f4e06646348e6f02f233921a2c063023600540df801100be02bc786803500660d143dd879706c7051c6348ce90466339a1a2c2630c2611bc01c811b0a02178c2af87b10f4a1e2c28585f11bea115c25a841309961eaa14ac03906123c343bf876d0ee61da41318583052306643558dcb1d91094e18082eb0522128c10bc0390612))))) (q (q (q (ReplayFast.packedGroup 6 0x372c1768263080e15fc11c8d4d00262b4c1f788971fde12bc566401384c60bb47648dcb0afe35341fe85990d9a18e41878e750026278446f8de5098e215c16a8fef13bd0b5626f831d1aa908e62bf8ec90d961cac6e582ed04c608e47258d4d061a14d45618ad30e9a151456c42398afe3b2436586951b9607d417682630c262c5411c8ac3069e2b6416a8d4d13d22b4c01b85451ffd0d3e39588890b3e2b4c1cb85871c2e2b3216ac2770b5a3534569818b8a8a062a11cc3fd0b323b2436486b50d961cac13182d5061e004c4ee89c70472278c2f8847b0b52237c2728a29035e12bc29983a306b508e6444874d13c214d431240138afe3b2436587310e561a7c34a81f505da093439e8037002617040d781970a6a3e2c3518acf047229521a1c4cb093a04045438a8b061e274420f8a7f061a0be452188ff03e616641a780a706860d1c35b8183035e38d220fc30f13a22a1c1fe88ff07720d3c35083430df20f64540841f061a3e9c26f856f1c1112762d184c50c5e393454385ef0939132e55b82d714f90a9e58a8985054e0b7e4b482d78c5e0402153cb1504c60a9c1778844854f2c544c282a712f60b5c317898885af2c54187893d05ae1b3433b8845119e051c7ed42a78c5e262418783951f52156449e84b5119e25fc4be82d7061a1054364895d022217d415382de893f3da4467449584c63fcc4af88d3028e3da426181110d8d114e4c988d10726353c6f5435d90d2289451184b7029e0e4c37e42c58cda0d72081c36f03aa04ac16286c11e8e040c750804118dd10b65728ae087bb0094013827482b73c94793815a86cb054467b435d81223fc219ac1f50b0a0d7217cca4304c2280a0c4c3191ccd00a60c48028859b09844ad42cb9cee1a4c6e042978c5e12ec3ae8e29130a0e4c252848b0c5e21340a488d884db370c714814f05b212242b1826c83ff07fc4d5862f135107fe0ff830f128507fe186896111aa07fc16589a70b520a5c4ce8fa909be26344ca85a7014e17d40888453068614cc0d7830912e207dc13286b6852f0b2c4d388d5052e15644c685a7014e0c24186896112e20b340fb82650e9606bc7394297861a25844ca8309052e25c2165c30d12c223540ff85f3036a0b2c4ca811105f22634270899d061225c40fb82650e961acc68842f98b42029c1a3845285972354186896103fe156426f898d133a029c16581b50b4207dc1328e730e950b364b888d5061a258413281f703fe12d42d4853306860b344ca855909be26344ce80a70e963f7c1ee42cd861a25840ff85f502220b344c684e1133a0a5e0a88296859b169c053845285970c244b841ff83fe17c44d3830f128616840da83950c520c244c6857111aa25c405381f704ca08f435b869b132a370c352874b028a3ec44ce429d891618e40de42978222130c0c086711c521d046c8898083ff0c344b041a78a6e39da080c305034e0404223830905ee29e43188a7b0c363dbc16641a782020c242168305140104363188a3e82030bdc184842d020204340878a20821b0c24080842d088e0bdc6f28b1512b2042651f83ff1462129451c8581072623d425e887502920244709848a8203111c13485c71d8e0c0c17c82f71bca0c247b781ff059a0d94084810d034e0a740808add0c622b7a080c2a1060e09a47b7897309460a5c0488100853b231431888c2852f0a844d984cb1349069e24a8b12821b24cc31889348213069c1658fd882030a5c14e8cd9063e040421c815500ea02146038c271852305c6178c25007602e40c481cb021a0424018833486cb298c19081a7052d0b3617b8de5162a09a41668dd9086a0d9414b442d85ee3794216449b8fee0ffc412442d89362c542238309093e26940cc82f7021e2b3413b8f6f116206ac216449f89360bdc182810f162a0c24308849f12ce29e452e8393060e273c2cd8f7110fd127e24d82f7060a186c251810f162a111c184849f13662624265c39310a20c1c4a48f6f11ba052425e848b0e1e1c4c37b872b0cf2338c7b58181132226bc0888fad1335127e17b86110936178c28086190af6159c0878b1504ee111c1848199060e3dbc0d584cb099a225c430839303e6166c37187331b7e22fc38d849e899b0bcc26689e9049a359c1918d16899b0bcc3088393187a02447ba829908ca23a2265c8c3085a2b7224fce770d36127a25ccde90d3e39dc24fcda1035e1cf224dc2f7021e0c245698b11162a26ac2238b010c3215ec45c83ff01223f9c37786991f260c1c4f944958c622c42248c2f70c3511960a482f319f5118e4d986311369111e17b8600885b0bcc1d482031a2e379c61e442b80de255a13ec3710675089e131827c83db07b40f4822684d7096414b826b037d0b662538a3684cf06f425d85b084b3099c14b41bd8ec612ec129862d0c5e07f430d82eb0c2e16342c783ef0d2e1c8c2e382f7037a28344458259150d06f63b184bb037a094c2e3862f0c360bac30b858f1c9a1574366848508ca0b6c2538462837b18b431781fd04a61b3439185cd0bde06f41f786170c36163c16c845b04ee0bdc52483119c960bdc29a849485b30bac22382d8837b12ec3b186230bda17bc316862f03fa108c31089ad04a61a5c3668723037a0c2c52f83ef0c2e0e5c78085c70c3629b42c6896310f627f417582f714b22a3412c41bd8462) (ReplayFast.packedGroup 6 0x7dc2cd82651c3639ea129c34f0c362c544208467097618e416c4209869e2c540c282d712a906161a78185145a043c58a886b041218bc518830f061a0b42104c34f030a0b5c516418582b20e4c308834f0c3215ec30d84a31bca2c540c282090c5e094c436887510ca1404187830d03ea214c431882d0b36386c17c425387fe0e4c04883b70dd21c246e5874104b6282c5088a070a020c3c2ac89b911d62814126859b03e608ea104ca0d10e23f1c189418582b20e4c1a7861b09460404317887111e212f40a4829c82b3017c1a7810f030a08240098159143a094c16b8a0284a7219c0a782f11a1213f467684511a0d082e17981991db6379c68b4209869e043c1044185869e043c0c282098026285a0c2c18504120d3c08780130c5e2872104c34f021e04040098a0302a223b20c2c18502020d3c30c85670c36128c087801302b22884501830d0c5207d44fc84b511da19d423b8415142906161a7861b0946043c0098477143a28542cb8184831f063c0d5405f8c36055c173805f0c3215a4755418b84c60216176829080bf186c08781450946017c25a80850412004c1c9848b0c72094c0c54209810a017c25a861b069e18246fe81450c3215ec2518de5021e062c2ad871b037a099c31c84130b8a1054245843f07260ccc50c8a150a2a14d438b418b8202055a042c05f0c3639c416b808482b30d3c0878097962a004c4a740858362247a02fc18b02b218642b386291bca0d3c58a8609059e06b430d8dfd021e3dd40a2857b0ad6128c04283f900be0c8404b83f7026a10fc209820904162142104cd3f041208144a7875112a5082e1338848841334fc1028c4505023052102c16b1961017e0878de5069e18246fe805f0c32159c31481a6831718640ac85670c5237941a78b150c120b3c0d6810f1eea081466c818b034d025e06480970e51021630c856b0ace379408783ed07e604d40428df7087d017e370813500bd062e235818b0c0a0d643964205863e35cc104820504163132104c20918890b465048953142e27ec4de832b1459056630483210c32159c314860905a239042b4861b1fa6056408784071aaa13f46ad4103990232c468e8d491a6e398c05d8102869f186c30c856908e50cd63178afc85f309940fa874a8427140410942df8c7a1c6216ac5f51fe50b1e3178838857707fc51a82f311690a9e035807104b90566257815908590a9616383ff07fa29f2127c8cd12de05244214239847216fc2dd8d0e847333fc2dc8d00845316ec6c5421784ca07d417883d284270bc419a41e782022aba0d3c1a70992130c25e8af0834f069c49184b71231069e26084bb1225062e7d58604805336046ca8d750052338201bc031005e00ac61f400983ea0bb42fb819903ce1aac73b8009042e093c6e5872502560b7434c82c304261afc32d8e968027004c3ae8037162a370c764849f108900de00987611bd209dc58a803704c208a40d38a430592062c72541a79bd20bdc18283070c32379452c89c70ace295425c81a714ad08a658a8969060a257201bcb15006e0b7c4c2403780261d846f48277162a00dc1648e4b060a062e29a8e7715060606284834e806f004c0c0818b006e0b5c0c140378026062c16b80130ec2062c34f8a430bca00da0c5ca8705ee3794568875905aa0bcc449418180261d7c35a87611bd21b6c0c58a8715a2040417b83051cee186452c85350ace181c29882bb035e06020c5c18b05ae2a0a0c5c0130ec21a7c6f4875905aa39dc17585350c32159c29881af0e7a00de3178036830317bc152403782022a2c18789d0802709dc58a82a7002600dc080835b0b56062c0c08a8b15060e547d485590a02178c25a88ff150229fc1868611082a0be452185f504521ce42378de9192e39da0c0cb1504ee16ac0c5826305da3b246e582d515a22b4c1868395096a15647d48ec90d9a19dc31c8dcb05da098c2bf8d4d04722b144858abd022205440c0435b806e0a9c13b841f04c60d6a20fc10115162a1c0c1830f13a209340f9830d072e290c1428a8286b70a9c13b82ed1d92372c1ad8ad50afe35341cb8ace86b70a9c76486c90d6a00dc009835b15ba0c3c2ac89e5121e2afc1868e2314b10d6e1538ec90d9a18e436486b51b960bb401b80130afe0d6c20f830d04710d6e2bf808f1d92372c1768277162a35341ad8ad288470c641a7c3ef0b0e0d3a20fc277061e15646a68397157a242c71189e0872f2c54284835b8b0e37941f78319069f18242138433068717747bc818f0a4108e61768a5d072a3ea42ac8d4d096a23dc5298a5114aa054420a83ef0946122201bc013054e00dc7648dcb05da098c3108277162a08e43178ac90976108c4d685ab03162b4416ac5831a9908e63178ec91b960bb41318e170af6161c6a68ad0806f00dc22382d4806f00dc2f78239060a0b563178a86847318bc52c40378c5e2b2425d8a871bae0c1c4f24013854e09dc1a1826305da07d476486cb1b961a540098ab70afe08e455d830f13b6353412680371566065c2c383ef0d4614842a28ab5150a293c2198e40847318bc55b4013854e09dc1a18ec90d9a18e4009862109aa168c262862f1c9a108c16a8abf0bde26b45648a590e92392c28e85350abe2b42009c01304722b7216acfef112508e6487830f13ca0c344498fdd14b1004e76486cd0c72)) (q (ReplayFast.packedGroup 6 0x3f60a78904812f05dc484408580be0c740c4805f05fe392c0008267061a069c273808509462c546c882c90302062c17b853505d617dc04b830b0286079c08485010ac22f345d28a0b10da03f42e8815883cf062402f82ff05d62c5412d82911376285450b814906d104260c4830d00be0bfc58a810912a6256411389508213062418681a70946017c17f8585021218bc5168209137d050e478862f11e9025e0c4805f05fe392c0008267061a39040428435162a0b240c0818b09ce069c7314085962a017c17f8d910592392c00082670302062c72084810542062430b85670ad215ac2f082370882104c2ed82b906360c74186830b0286139c0d383d51cc6017c17f808500be0bdc0ab80130312069c27382ff05d62c547c081e7012e270c317842083cf23244a983651299025e0f381f3049a0d7447883b31459004e02f82ff04b6004c04b8f811376093450e429195ba27a44c48a2113ea2b4a004c5850011099e2578e170ad2099a113c5ed162a07fc307805f05fe10543a0870f0e1a37a43178311044e2552140c0710821025e02f82ff012d09ce70b8569095e0fbc6c8805f05fe0bdc73283dd04ce000472e834084cf10642a5844109021782129c4af1c2e15ac79a423b80460412107c31900bd083602f82eb04b61d54721420b84c60b320f3c2a510ca40045044035812230d2000cd9100be0bfc17b8001083600d416481e6806b017c6c880010b860bdc01a84af074502de02f82ff016d00d602f8d9100020bdc17f841b03ce08ec02f82f71b2200042e1803504a62c5401080a1070e0cb409a82ff041e06247208433086e185c2b384e704163ae412d820d0109096e02f82ff0026219a129cd910002106c02f82ff05ee094a11dcd910002106c02f82ff05ee08ec129c30d03cd08ee0c481a68003017c58a82ff0666000421141a182be068211bc4811e6103f60ea827f01f9083e28c8ece810b0214226420d841a083c11b827f198e0ec466542379b2e0ec46ca420f9aea0ec46bb420d982a315413f8c448417082c6328c1502c6308a105c20b1a2605b464f420b82be059c66540b7802602dc50e41e78666170c0008720837b12ac0a382368313062402f41af873216ac1f84195832a08040ccc01d04e9062e02f82ff162a06b476782cf0c0d061638787130dd61a5472483b7042216dc14d4175808e07940394159828e05d44ea405f8c3612bc02f40b78c5e2882042c62f10e9017e0428de500be2bf40ac83ff016e061430c857b0ace062c54c8ec90d961a7c398819916020c3c18689ed14ce166c126873d0bca17040d78da115f506666f2808500be0cd20c5c0851bca017c16b8afc80bf02dc0c28199010a056402f834f0c3215b46f2810f0c362c540c582f3067e06f454e820d04a6158c16541bd84e20ba40d58273041610d4766418b816e061404286190af622b40c582d7110902de05b8185162a37940ff85e30a0202144d081590c5e04044d2896f061e0c34309894111a607dc2cd81bd132615641b1898a837b2c544af85f5092a212205bc085162a268430c8567096a18a431789a4810b021408084bb162a02140808307016e079c18281bc83cf165c2d28944837b2c540de8e4d0bde18bc4b141bd821e2c5414b40b7816e140402f8619010a2c541a78de504e206ac183810102b206142bd861b094606640de81e708ca2184104c3930b4a07cc1e6870f0ec2172c24341e7810a056405b8307020206140f3862f11cd079e1c986110b4a3dc416341bd810a12ec08040b7810a017c080834f0c36379458a82d7057622d449381490362342a042c15900be0d3c6f28209010a02dc0de8aa715460c3c4e9890107261844443820f012205245b88298837b02dc042820902b20e4c0c286190ace186c2518de505da3b243668639058a22e431484b5106e054424540b78412061430c857b03160614042820902b218642bd80b70332178c280888f11160c3c186885510ee20c4126859b03e61b8c13082d50476060c4418743110102de0ac8393041206140cc808500be2c54179820d03ce0c3c4eb890503e61bcc3a38dc0810b0824042818502b2017c30c857b1bca2c5405b8aa3110e02440de83ff0dda3f9a05bc393016e0bcc10681bd0cda1bcc482420d81220bcc0cc86190af6186c25182531cee1c8c39286ed0d320edc2df820c84a718642b38de5021e186c29a8c970a6e10d40c1820b1c0a14c2042c18502b218642bd8de504c60bb476486cd010a0b1431788b48413186c251818502b20e4c10482530976096c58a862f1099096e0a782ef1eee0f8a129c209162a18bc4ba4209830a2c546f281ff0bc614040ac83930c32159c30d84a3041225e4187830d0c5224ec4ad84b5119a098412782d5091625b438785590dee338c4b5420982b20e4c0c286190ace186c2518b1504c608244d9830f0c52251425a88d91cf605446444209830a2c540ac83930c36128c10488511bd61b3431c8e3f11b9082658a81590726061430c85670c36128c187830d0c5212d4104855d0b361664463893f127219d42ac883f082a114a104cb151bca07fc30d84a30412122c0a7815110510826308870f0e262a6c7248deb1d8906160ac834f0c3215ec6f28b15030a07fc4a989550a020e4c104894d04a6096c4ac42538726094a12dc611061e0c3449b894b1192) (q (ReplayFast.packedGroup 6 0x17e6c8805e841b0a442dd80b39abe02cc659405f8002017c1878b15048d017e02f85f100023ab419e8001041a083a0eaccf1053632aa0dfc07f05ca054a0b7c16f02c633b20c8c191037d017e6c8805e81e70c5c5b5407d8086164403e80f280cb320c67c817919b9017e188805f041a395416680651bca2c540ea820f061e0972032c06500bf0c4402f41db83b6354a119c2c51a79079e11985bb03cd0c4618d8335000210cc166820d0622185419e8427041e075475685211bea0a2c18084b0867b000403243358636000418e83ef041a07541074305906a1294419420d871210ac24141d1841a16ec0e842fd860a0bf20d3c13d0016069a174c2e905cd0cce2df8d52860b16fc182433187121042188c50b0a122b6c04a43058b72363217ecd890b7636ba174c5bf05ad0b9e6748c7702f2334a121c5bf0485076e0ed8caa85b320a44248845094a398216bccd718fa05e46784223882a088a04acef5012a16ec5df420f9bf2083a0c5c831107620a4416818b106d05c60b4817118310b566868cc502be316a121ccf11866057c12140f38bb2175c07942cf82c233d20edc16319e105ee66e8d6102f633e208ec0e10239075e1ff8a02818303040ed8d6503ae360a0c4c33d03123e9464d42cd80e2238a165cb0f16450b260068f8a851b0a3407f42c78b163df2146c28d052d0b1661b816519e90aee619816d1aa50a4669682911945069e0d385e085730ae415d8c0b02e232ba15dc16f084a30da15ccc2d084a329a158cd41196605ac61d42a3996630ec0af8cf8853b22cc77d429b82be30ca14bc13d0bc10a460b68c28816705b461d40898a1601a40f280b1016616b404442798852096c1a042619f3a1504519422787fa284a0eac38d0aae3d6c03682608183076c0ea40bd844e030405e8c3284eb00b4017802b181909ce29b854114e9064e0c982b104e9099e17e8b1903fd097e12f89290a7a2492130c37f1b31097e2a0890282ff05fc63e40f381e60e0212dc50d0e41091e15380290905090601e8240848b15542a681eb1f41082e060820a83b7076c0e981d9034235c2121ccab086a354a0eac1a103a9063e0c781ab0a1e17720d0c1c91dca06820eac1d503ba35ba120c03f007631b211bc36f067508ce62785b91891089e61480bf1a55086e0e084e482ff335c0bf8d54841f34ac2dc8d2e841b32f42dc8cba83f718bc4da408983f60224123420b817231f2104c4111ec60e2421f41e78b7e31820e8c5bf199107361bf845f026e120a0d3c28d01fd069661a816519e5068e27d84f518c906860d081a303b607346bf41a3834235e40e88d828343073c0ee81d91af506662388328832b261c56b8a5b0bca279a0c6c1fd07fe0ff455c418b8a82157a0c4c16102ca302a0acc15919ed05f60c4817d048506266398ccd02fe33da0c0c62d118505de2528e268287222c31880011119047e318885e823704fc069811a822b09141254109831a0692083c12d025e3292081c01d015d02de28c8f571d09025e1b08e86811b0f0c067838302723cbc0018f1300e600840d18f02810b042c15e81fc805301b47df40158bba004e0ca85788013007c0cc4001810a09cc02f80010632181a000cb1500be0bfc6c8820f0302000453b80a3001100060c48029012e189c1078609048211fc187808500be0bfc17b8b150a1617840008615084e177413c8195065e15e2000c05f031200a418e831b096a2c5417f8d91012e083c0c0847f000202dc083830f05ee055c04282eb0882004c209810307fe0054046882b105e20a44188835105a07cc130820c811b023425288a510f1023604681071cc100561ff84b51f0212ac00a8e61011b10246a94015802a232446988cd0416053c10d4015a00209344724009962a017c17f8d91012e083c0c08ecf00020624014831d0636189c120847f016e0c3c17b8157010a29dc2a883f503ca0024057801d020a00540438615002602341ff81038212249c41c809391b2241419f88f0811b354c6a283b5186500560838c0113ee2c644a5400980be0bdc17f8189010a083c23f80151b222c540c08a7707ea00a427286090382024c004401586620f741af4009812e083c23f8b1500be0bfc6c881810aa207940e48a7707ea3b3c0008037031200a4272831d0636189c3048535016e0c3c17b8157010a17dc1f881c10ae6185c21385dd04be040c38e8009002a350c6138ce70342328200ac71d007a005409382a30802042a004c009022a0a8c6758c2b1a5234546528c7900f6057c04641159a421c7401b803d024e350c68f85bf09fd040e08f80091a620a8c6914009821627244db89c7138a002449c4029962a017c17f8d91012e083c0c08ecf048211fc00080b7020e0c3c0c485f70be218a41ca811506360c7453b85510ade101c05981e50bc2050c0818c8f1b16360411980288287101c0a1415989ea33c20a1c8e109ea047e63e8d23046634aa05bc0850312017c17f82f7162a0c6418e83970c0e0904304811f016e10d400585e0816f33547678ccf016e04ac64c40b782ae33340ea85f71932037474f409780be062427381a7012e021418e80b715d2336a05bc05f0632182204bc189034e02146c880b709ce017c17b8157162a37cc04b81090c5e05dc5508149111d04260858111132e2a540de88a8812f025c31782c7123e) (ReplayFast.packedGroup 6 0x48c12082e705ae00241d38257079e100c27e8034802737d4004801301ca3b9c1d383e90a65024e28d820f124e024c48740138a16004c6fa40959e8a00cc779808102ae13a42738417052e02746c8809507de0d842a681c702ce083c2dd806587ce019204ac0331e8a0c9c6c884e71de6105c2748297013a055c30a84390136146c0e3820f07ce025417385b50425025604a82128137153412285211dba01bc1e4403381020c047a58032810308bc0404083829e2482040cb15013637840ed808102ae0c343138d9101460284001806b00ce008400e8009023208a404186150b0e17741a08f23088508a62848aeb01e6083c46c88f1120a249c0fe82830215026e58a81db0102026c1868fc1021e028a04dc3270c4e032c23e8de71eba026c04583688137026c1df41db962a05aa040c22f05560c6419f82ab02d6055c6c88f1301460284001801f003a020414383ef1f020d7c0ed820d0b7e07f411485fb1abd0a1e2748615050e00e410781c6867f0c04155c4e709d2055c1938de5162a05ac0b4801b068638b473f82ab067d0d0e2a68343041e26b452688c1162107460848e1f035905860b081d08503105c04ec35908d1004604e80110501059e2a6825f1abe33e40b38c3a845f3644117439786320ae21b1c1cd038d00ce6f28032867f07c42ab806f05a509ee31887370c5e09ec1b2846306262b7a11dc31b0311084e317863104260d920e2c1c5160d071e0fe862d13662c1c55781c586262b72086ce57067a07542df810d03f901b60e281c700da08ea14bc43500160a5a086c10d0c5a0af453c421185e2084216ccacb15fe2a7c4d1833f145d05ae6c8836282cb033416c413588d204d421d416182c205940b58c9c82c3303c0b08c1c85b302b47c242339a6a04ac65742258276291a0c8c1910a65086610c82250af105c6119817105b10e56045845686eb0dd41ca8dab06e6366a1bac375072d041e0838d33025632b21cbc36f06ee367a1cac37106f236721c3cd0918ae057c661438182ca30ca1a1c3431a81089e1138a2686f728ec0fe40ad819a02b41df4139827217821b4c3bd08850436316810c84db129c136431385e20c4a13dc9a315fe09ec565436582022abc3188ab086c702847fa80a286c333a4696816718510d7e6758d3502c632921aecff71a690a66048839305310b6e28185a1079906560a7854f03fa0b6c36586cd0d3e18e41ae8194830b15fc0fa814f06ba12a41c980910309084e56f89b51626084c58442df831207542df831b1cad08460fa82df04210d7620a848c869f0dcc19d434399f20584659433d994a30ac0af8cea840b34fc1028c38859b12bc16641d198a232fc0af8d02839b07440e681e683c7078c10f43359a6a32bc13f8d1a865b01bc7b04305860a356c27a8d5086230dec790430b870e05d2182c4fd09e6355217ec4f319ed0b9627e8cf08083010401d8c7a85b330b40b38cec853b0a740c042cd9f9a3cd2163c33510710b162c6839a85173f1c4ba82f3141908360358fe8819f033c106428188563f0414082d284f30a9c7544243926213ec27c8d50830306040fe4229894e12ac564420d95ba0fec57641a7857a2aa20d0c043009206ca0c5cfdd128905ee00f8fba819f0ffc1fe8aba81130c6c04440958b2e16544974089811205ec04a80cf096618bc2038559011d05ee0678089086615a428584770589022618e80cf011212bc3ee408982f60e3406780890866105c23b832d03423fa2044c0cf094605ec1c68477086a069c106835f0866105c30a824506020bfc17b81a10aae0d8c0c5808905d108361218e56834f11dc0bd80cf06ca10cc20b81a18c2a0c0417f834282f7068423c8eb708f2033c23b81a1071227ac1068331080e03242ac8e7f045212bc0d382f702ae0d3c17385bb02f5069e06784af086a097c17282f702ae395c0d38cf8845310cc20b851f0516101c73f833100d2105c1c4851f058e12c42ee420d8966033a0f2c62f118907360af823883430c74107417b82f6068403241a78b7630ec0af8cb2819f002c067416f9eaa055a067c477019e105c1c683ef1b22185c2ab854d0ace0794299828d026a1102067c16f1e82083c067832c82df11dc13c81cd08ba11e420b8475034e025c0b78eb70419069e6c88361034e1d5c18882fd04520d741824279863a083c13c841707de36441b08135034e110213cc41704f20a341f782f71b223e24781844083430f9c0d04279882e11d423b83ef1e020bdc6c881a704f2094c2038409067a39fc16c829d1abe0c14173830b049a0b321b0cd91080e0d8419843639d020d8c2a643658a9a3a04752836383ca38b21b0c6170192207a1afc137069d0d7625e84c711350d6e41d862d10790d3e0758ebd02310cf62208ef904290c166c883048397072c74941bf824a3ac2077c0ef037d02de0f580b6800b3a3400243358c5e20f2196cd910602028a18bc58d0af10c461f7861708820cb42b3813507d909e61f785c704f211020d0c0c9147903060d080c085cb20f4315883a8453363c1148db082df05bc17e42cf89ce13ac1cf8f3482df07440b681e682d30b940b78caf02d2326a0b7c2e502de0b3a172cca702de34f2166c857094a216a10ac215059a30640b68c9a859b059c0b18c0a85770aec65542c5871a3df42a6429b87961862123c38d0759)))) (q (q (ReplayFast.packedGroup 6 0x20c44408b1507fa210c1ec8fd50771047e05285a91f4e1564187811f0272059c450411f82860c3c08f88388273050c1878119061a05440b2887b0d4a3f8409c416582860c3c08f4143814a16a47d38001115e18c445640a58002029445e8631117502960a181650149059e08f889a82cb18c40a18001061a21f20b0c11f1091050e0a1830f0231050e0a1813b0002058458a884e82c306d40fb85a104ca057471b85290a7a1cbc6e285490c760af411e8179105a0c0c414415d962a21320a1c5f30a0604ec309800103ea0c3c08c85a1036a36440ae858502c2050c0b2856507260e3c4568fa911410596132863b0d76392411e82a90d4a05e441c4143836a050a0b0c1f503fa09341a2828505d6379445b415d836a224c44a81438a521a742f2413b8612050a09ccd911125047e58a81190c6202b62cd8001109e15fc0568d91112902b600080ad02ee20ea056c0010e1e1c4c72480ad1075046642e8001023d04560ef826a821b06ac00f80a0821317a437f41078002236a07ec14901f902b60fb8e7b0ba20f32043c087015903fe043816481e7021c0fc40f1810e3aea04bc087012d03be043815c81d7021c07f40e7810e10c2072c0870df5035e04380f081a3021c23040cf810e3b5a066c0870b21032604380ea8183021c73240bd810e039a05bc0870bb902ce0a38149153d0296186887a81370c3c4f74099822a0b5a04ac2211f05024e1788184811f124c72f408b8926056a043c0870ade18a400088c1011d021e2b480870c32000401c8efd1619021e0008b48810b016402b8186810706c441c408180ba015c208407f886a0102036c9b515be2ac41898b0880cf1534106855706da0e2c0d7403985fe0012005cceb18f205e466a4005800a23040804005800a094c00580051bfe36147c48e71092e01bc01c4041806634e417284fd070100e66c880408017002c1918039000a019c036849300fd01b60c484930571019e18d800b800a019c00583190599019e002849300ce01b403fc61f1e023dd2036c3190015019e01c800b1bfa00142498321072d002e002800b04a500d604288f080170014036800b1c62137c7538ffb010d002e193817b000a124c24c806d00ce00d403f8627061e0204050820100160c5a033c005092e124c7c4806d09c2020c162830d011636140338dfe81170a441ae82bb0b7e02141134083800a124c03684e1065a37fc049408181160862036c039000a01b40418da909263c02036c083000a01b404a849709263e2471883ef058a0d0421e8e311d4e08b4040409581063d7c002849300da125c21e4087892e124c21e408380da001404184dd00723e242498497010e0a441ae8095058a0fbc04c80b31f1e170c79d843e812b001401c849300da021c049c35d05220fbc04c80b3041a36441fa4087800a00e424b84930106137403680871b4a395421e408380da001401c849301060a441ae809907de02cc1068ec105760b1446080ce8107001401c832700da020a043c301064d020e077849309d602061ca89ca80db00146c880391b0a37fc7c48493092e019e037804187de113a01cc253000900d607183c6802b020c483401381a23d12002c00502ae0c8c18d8015002205a406680130536028a009c005002a055c009801080530c6c30c4015800a0c6c00a803500720c3c0148aad0bc100e66c88de50c3235f413d81c6806b0c6c6e84033834a34ea00ac16b000a004e18d82210c310046191823a800b001418c8011000a02040ab8321031100460028319000a0c84002813b0102055c0b8843900220c3411282d30bc207a40f6850904cd00460ab8171086a1b3c20e801d0032009477984e909ce02746e88de51b2200440e3854d041d001604081570066001401a804100260c7403484b5067a085472b82cb061a189c187861501320a8c01c820d002a019c20383df07c206442bc406787820eec0e88520802b395c17581d501ae16fc052808508b628b4478826d029e39e2009c0330102001401a8041063a139c22284e9006602040028035008202d40348157067a085472b82cb0c2a076400980c9080a0f941ef83e10af2105c08480990546083400a84330a4101060ab832702c2034c0208de5041901060e681fd051617ec16a4035800a019c034806b006602041e48105004a107407280351b2237d401c86a306820c74351826701cd00d619386190ad204e2002c0330102001401a8a631c623d746c8831d0822055c0b08de50aae07340fe828b0bfa0e1a01bc2f305de25da01ac035000a00cc0408157064e0cf472b830d061e364401b8251066207542df808508b60b4450e831312a900de2fe81fd09fa16ec0ea83f5054500d60028033010213a4273803514c638c43538f5d1b2210440ab82810aaa0d8a01ac4e709d2001404081570026364420b8208802b0cf41288107087e17f405b8275008229cc1b58c3119de057c65440138596395c10a833d03aa04342df826f03fa17ec2fe82a304a20e3422b81931c5a10cc12240059e8a0c9c6c8800500160a34121842b0bc100160ab80811e8a0c9c0198095061e36443138ef3061a0bac30a8435087210bc12d801300da026c28d8015080e10ac27183e70bc203cc2fc82d9000a065448340158a36063c01b80c104b63bcc0ab80bd041e0dd404981fd0bf2178404385dd002a) (q (ReplayFast.packedGroup 6 0x1c00c82b104be1e6a00cc61b00b20064082842f01c9001e00b808900ae043c04f86190ad6186c0428081031210bc21a80068103016402b805b00ba056c04589c0808318bc3cf400b80820c2400540418016015c02d8041060e2c5412e40418016016402b81870102010c02280cf033606c4174808f0101002e0008081011200e400c801702a6016402b818700ba002c2418095021e1044020409580b2015c0c380e7014e017478989eb095a0252005c0e70112006400b815300160202073c0810112001401c8019002e054c02180570092017473e810f0ace15ac20883f100ca13aa053c019002e054c02180570102012402e80651b22094c30b84110435025600b801902aa010c0228711023e0c3c18682e90f7e206c3ef81b501dd020604a81a100b2015c0218045030e02040be8dc71cbd025604a805900ae01740c3840f0609025604a8dc700b2015c00c8017008601140aa818702f90256053805900ae0124021804500ba02140be8e5f0822120c0d982f50129029e05380810341029e0228043010a05f472f846d0032005c0a980950e22039c18a881b10061efc05387fc812b017402b840b008a010c0be8017013e025421a817f0212132424d41098112006400b815305c60812077c047008601146688c7502f2339a067c05700ba364420840a7814e012402183c4813b06dc6d1408980121e24000862d0f09020e39b8617095e0e840ab8a2f141e23cc43981470e6e12f40028df30c3101960008065001201b60c081e50c620602032c00100ca12cc0418253000a002c18181c7001b18c4317806c8017000400280ef011201942598083096a094c27186af001606341878b15001a18c404e400b8112019400080050d5e12cc2718407061e2c5400580ef010612d4129800d013a18c4059823919e208347c78186813b042c04e8ae7151e0c4c4c7409d813a275c5518a9d12ea029c2d3861103e61cd204ec1bd03150036187800d0c62042c5438ab71fba2792006c001001a2ae2044c00100ca12cc041825301122c5404e890f0c62244204ec0970c62247c482831311b1025e49089070626236a044c009058d019630d8253019e13a420b80891396185c2c380010072025c04e854d06b60a7418e806504850226067861b08ee022401c8180819f186c0678d9107de042423b8039001104264e5810905660e92041c11104d212440008101000a18bc041411185ee374a084c4170269032606487da81ff00e430040e788ee017a063c0e90fb5026614780e6812b015c02e84110335024e1c58174810f05b46c98f4880ff0f0c79c403387c20d4a014c1f106d900460d48c70801b18840808009061e2a2418689e712223f7452d400b80660c6c005860109c9002e19183090636002c01480110c4e3e9c04380330c3636440048e71001a101c03f82de810f092448f8d910012374448780fd04222362019c01106360c3c184832300663ea40088001010e18c449040878ab2002c0088001063618c448b8d911ba20024488809311b500ce2d78fa9012a374430d8d9102ae20e4006827900810046005831b061e0c241918087002218642b380328023021c18d83090c36186421a81570012159c00840338c36364430c800d02ae00242c78147006609e417240958c36003421a815703120022043c31b0c0101c6088810880df032471d402980020c34085832306120c3c18d831f001600a42be806e805300a4085806f9bca019e3188a6e80531404085861300ce23f44e681f70b3600a42ac8a61066e131c0538a6b0e6a187c52d40298216019c4e6859b11fa092453284c3005201bc52d861f1d8e21f40ab8147000a33da037c3ff0b821cfc71481770c0229aa014c10b0a6a09cc2f88f8b0052001400440678c62042a005c30d0612002c0008a4b0c622922005c001001500a60f081148017002c31485670051002e0058627061a0e941848009002239c40b7812080230c6c19181690022003607f80870129002e18d830f061a0c2419181390306002c6f289070b5207f403785591f4e0034548810f1ffa0ff4033809880df07f454b8111021e2a241ff8cd700cf3aa41c5837d1f45002e1918309061e0c6c18f813903060c3408f800b0c622412005cde50b52002c2ac8fa7001a3ff408782a5080e0262006cf1f03c60d5c164400b8be2002c30f8fa9054a101c04c84930c35002e6f285f10b52031c272800d00de01c41aa82a707ae14bc1818ffd01aa019c005814305ad00362f884e51bca003422a8f8b065e0f840f0821f03be08fc7fe826b0a5a002c16b858d02870af40eb8a0c818f092c06380af07d6007c1eb4139861e0c2409c89d9027718c44eb4139861a148c6f6831b06120c8c09d8de5154a148c2a68a4d027104ee18685231bda0c7c19181b50a4634842fe85fb0272091c6924139836a349a08fc31b061e015c02d8dd104b904662e380050ead035e3098fe2815b098c0fa89d4814b2afc00086311581002605683cf023e02942f884e5061e0c34184841904a612bc6fa8f8902f6035c2e38009073902b600080ad107618c441c40ad8276047c1868001015a07f443d88a1115211c47d4815d115a0be43808328815b00040568631114502b67d480ad162a04ec1878160815b080c318813b061e046400080ad115d047e1878119061215640a1811f1116) (ReplayFast.packedGroup 6 0x46222800b000e2f4400f801116b9004e005800717a200b4017802b169e2e6c596808d17050046224844b17c200cc5ea400b9706001c5e8801317ba0e145ec801f16ba00f400e85070a0a05040128b7101be008c596802b00f218cc32c80111676031400580171d2e2d3a008c01f16ba037c0bc8010802f1414283801f16ba00945b880df00462cb4015803d00f218d43428bd9017e001c5e8801317ba0e1400e8069039218fc00b837717c5008e0098bdd000e2f44011800717a2004c5ee843317be007c5ae802516e2037c5ec803d003a141c282802d02c6003c03a807b167600a4222803109de2f82018c00717a210cc06582cf061e02ba014c01f16ba00f400e850702c6037c0168505001e01ec59d80fb0cb21b7403a850306922f847c88e8f004f0f3c1a88bd4804b004c5ee8141004a004c5ee800717a210cc5ef801f16ba10dc5a780db02820e145ec803d003a141c28180bf02da021c07d8b3b0cb203142bb8683001608c40e481b91e322eb41bb830b17c5004e27e8bd8802302ec0038bd1003e2d7401e801d0a0e141431a80110cce0f3c1e8811317aa11141a940118a0e141405540078a0a1404009800704fa2f72003c0130a0a140419d802917b20e245c1814101a6002c0e48011169e0dcc1b3802717c62f54342800709b219f45e2804f173500a600985050a0208da008c0130a0a1404008834f17c5004600985050a020cec1c6813d0a0e1404029836f06ce2f645ea801117722e0c01380d30d0a002c26c867d1736067c0ce82770406081c0998b2c8027004c5c14017803e2d742838503027a005c0ba8bc509422eb2009c6d90d16004c013c01f16ba140c1b8836f06e60d9c5ee8bd917c62f540a080d30126001c26c8bad178a072c5cd40138da2198c36a86dd0062007c5ae803d0a0e14142818013169e036c6dd863300ea009c5b88029165a01dc59d8391018a0f3c1a58bd50e4e0c945f08bd909e23d745ee402980261b44331801f16ba2d3c6dd850500621b5401e850701b618cc0df802716e200740668da916763cfc09f8bc504fe2e6c10e8bb903b202e402a4027969e007c0a2815f00f62cb403e8b3a80271b54018801f16ba00f4283850500260364071863300b62dc2009c0310da23b7c00f8b5d007a00747a28013016a2ee402a81d903a62f141498b9a803f2e0c00f80c8804b3cfc5964023886e2d3a00fc2ad056e2eb40128bdd0542141c2818bc5039e06ec34286d7003e012c5e8401f85422f1415b8bad039e141c28181bb0d0a196c34186bd004a2f74346871500522f8c0268b4f1aae19f40278b9b00a214647458023003e07ac74e803f003a009c07d80dd00ba2dc2013ce8b004e3a1428c8023003e07ac74e802d0a0e141428080f70c6a01745b882711b7205340a58a9880bb03040aa4051803a0b042fb8744809f141c280827f033d01365e282b7175a073c0708131009a2f44082809904b1013615085070a060adc5d681bb0d0a1b5c0128bdd00971414280827c8053140c28085ff03ba0de42a14025804a10a40784025855a2f145e8804b004a0a842838503005204dc00e85050a021a1434186d70d7a018c19d82c317aa0dcc2fb845f1e762f8a012c1cf0049012e07684591efd00a60dd8025975a0ad405b401d9706014402785050a02007401280c716ba04940938b4f178a00a434086d100bd009600e8025178a04ac0938b4f074a2d72012cb71004a2d3c0928b5d025a2f7400e806e804b007402885050a06019436f802516ba0474779844505120d340688bd4804b01340258051009e141c28285010252037c5ee8073004a19ec34086330da201ec03c8b3b165a030c1d4833900b901ce05e86ce80cb014402785050a0219f436b80251de62d7402fc12906762f7402ec43717a1009628385010049007602785070a061404150801d17ba04b4094812f169e2d745e282af175a06ec342867d1de6009613b82930049016e03d80791676033459640298a0e14047fd82550051007600e8b5d024a2d3c09180f2805309dc012c19f17350076150804d0096013c28385050a06007459d802501b203a40708b71169e01ec0958635178a1a1415781bb175900961508051009e141c28285031daa3acc2228bd5069a1b9434581bb00490076028804f0a0a140c062801d1daa3acc2228bd5069a1b94345805b004b2eb415782b5178a03ac0958b4e803b014402781230a0e14142818025003a045c08180e1016208c45a783cf02562f141578bad03721a34373834b17aa0dfc014831080b7141c28181b9037608c415080af003a38ea02cc16d1b75003e0078f1680af040400088c080930524170404781fe1d5a021c13b0085011626f815700c9010e00089d88083098404140198a820f6a003c0070235005e00380f88023001c06a400b80e6001e0218049019e00640d9800b0f22005c0038045097e010402f8010808b001c0058792802f002c02c805700b6017400b879e802300640678049008601141fe809d00210106005879a8033016402b800b0f36016c02e804100b2015c0c3800b000e1e4c3cd80cf00921c443cc80190f220ff41a38d4a8033022406780490086070430c80010071005e00581ee800f070c0448049008a001c01c8bc6800f0214005808900ae0124023801700b6017430c810f1bca159c04f8eaf1f2a))) (q (ReplayFast.packedGroup 5 0x23dc00cc14f097a37ca008cde50022001a00bc0070d5e3b1c008c63115a1003e080800f000e36443188a86801f040400a8d910012184c00385df0a02000400b830d1cfa171c2b384a3008e0034052801104ca18c4564814f082a003a00bc0090a22001c000830d000a17c41878019162a005a00cc02113f223b44dd8a1b028e38ba00bc01712ba042c00c89c6802f0af41318283130a260c6de893c802b364456e80138c62001a008c63114b1003e2fa8c8b1e11001e6c88001000e002441088c4800f0004023805700022c5400a8007010600140078011002e0c3c00f8977153e0094009401f8002098c2a782dd0d9a18e43368db70002268c0bb8106802f055c00882fb1c29001e0008015162a39f40fe85670af6001c00b82f103f6005458a8001000e07f473e85670af6005c17889a3029e0c344b2800d13321d043898e490d4a0c3c4a3401787fe25dc54f80911fce1ba4384862f0e822ac454b800d808a18a2003c00103fa0bfc00a8b15000e0034186801f12ee2a7c18780170085007e0fe800d095600b44d18965029e09940178559003e12f41118998805f07f41ff840702ae341a016c1fd062629ac195809a802b000458a8acb1512261c0a784a705e207d400a830d14b61c6436686391e123bac0528559157100ae190848f053d00a62318365001a0712013ca6d0002019a012c4bd009219ac3794023942e294c15e8aca804301041bd401f812e2442001cf010956007c001400b80ae002a00fc31d0c35000e2488003000204640ab40038006024467a82530015000e1d485c707de008c0138c37171e009401480cd1eea000c051816b01423fe40cb802f041631fc0b48cf51aa601ac010807503a600ec17581470682007c05483ab075e0dbc11a80d7063208cc19a82bf1a69009e2e380011bce009c62f80050345009e6f385c707de034c5318f45035a304c0138c4280470ea42e383ef004600a46f38323189600042dd85bf18ce317c7c78eb6804f009c75b4029986e000c1998ff8804f04fc0a08c5318c617f413f8082804b30dc0868d1a804712441d480010c36185c2b58023153a00e42064023890a03f40ab8c211bce33d200fcd471bce317200ec2ed0159005e3088298802b00340fe40138002241a008c0b30029003e01b80828017093c0a7814711a5001e0038bd10016005c5a7802317ba00445c1802517be003c596807f00522dc2007c02317ba005c5a7802517be002c5c180d30022007c5ae80db002600f400e85070a0a140c0b68059001e196403a80770dba2cec1928027016100960058b83000e2f441c183c11eb1008e0058f5f1705005e5c18ec30015) (q (ReplayFast.packedGroup 4 0x404003800502ae17c418780150122005c00c801b8c6203f200cc0050be200640ac82fd080e10ac00d8c1f0ab23ca200cc323064238c45318de7183a3d642aa81e70069005e0a484bd125a379c6114015890a001c0058015097a24b419086311a0a042c15e8954802b236446688d7118e38dc46540118012003c001830d002212bc003863114d1004600386310022005400e85f1003e005c58a800f1342157c00c401f800e150429c8b02803b005c00780150002001413b80070c6200667e7822b123d005e00a8101000e18c454e4015801e12bc00140118022171c25786af000e18c457e4011801e0044004800f02020c3400a8b15095e291447c81bd12bd00560008005061e17c400a8de5162a0bac257800f0202001c00b8183008625bc0da80611539005e00b822b11de23940d3891c802f254c4cf81a7128100560078101095e2c5454c891b045607fa008c0030011003e080800f002a3644004801700222a0c6f2858711fe000470b80051502055c25e81491be5004600b800700220c0400f8a19121607fc00e86c90d6a006430b8567061a003401380710149006600b8011003e242c00084af158a055c0028018803f0bac00380010b0e385c186800502ae17c4187801f00420064476890d034e237a010cac700462aa44ef401f94a6) (ReplayFast.packedGroup 3 0x70c5a000c002800100d9000e002800300262c544d94003801e000c2578101000a080c00783a9000200a2002c101000a39f42b3800d0af61abc17f80010012003c1868b150022121400380150016005c31888d8802f12a41c984bd09161c3450f8631021606644cb4015890a055c2548393012200540128149097a0bc4245830f00861c3c38981f30dd619bc16d83b702e6060c1fc83ff01ea00ac0858a9505ca0a5200ac09109520e4c00d8015096a122c38786eb076e0ffc0858905042e245200ac01b072617c418786310216241449588e704ca0bc47874005800200240078003061a2c5400884850752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21514 : (runProg 6 (evenMask 217) (s21514,get4 s21514 0) p21514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h79 h95 h96 h106 h112 h120 h122 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21514 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4606 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,Z5326,Z1070,Z1070⟩,⟨(R u48 Z2047 48),Z6678,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3076⟩,⟨⟨(R u65 Z207 65),(R Z4815 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,Z5524,Z1305,Z1305⟩,⟨(R u106 Z2284 106),(R Z6943 u16 16),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3496⟩,⟨⟨(R u106 Z476 106),(R Z4973 u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5827,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7341,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3722⟩,⟨⟨(R (R Z728 u16 16) u31 31),Z5132,(R (R Z728 u16 16) u31 31),(R (R Z728 u16 16) u31 31)⟩,⟨(R u68 Z1854 68),(R Z6306 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7620,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4712 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z5362,Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3211⟩,⟨⟨(R Z279 u78 78),(R (R Z4855 u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1341,Z5565,Z1341,Z1341⟩,⟨(R Z2347 u125 125),(R Z7069 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3542⟩,⟨⟨(R Z545 u79 79),(R Z5033 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5966,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2611 u122 122),(R Z7412 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780⟩,⟨⟨Z890,(R Z5168 u120 120),Z890,Z890⟩,⟨(R u117 Z1913 117),Z6374,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z7818,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4752 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u95 Z1160 95),Z5416,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6801,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3352⟩,⟨⟨(R u4 Z353 4),(R (R Z4898 u78 78) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1418,Z5677,Z1418,Z1418⟩,⟨(R u48 Z2407 48),Z7131,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3585⟩,⟨⟨(R u68 Z590 68),Z5065,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,Z6075,Z1761,Z1761⟩,⟨Z2677,(R Z7451 u16 16),Z2677,Z2677⟩,Z3829⟩,⟨⟨Z966,Z5205,Z966,Z966⟩,⟨Z1961,Z6474,Z1961,Z1961⟩,Z2882,Z4242⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4783 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),Z5461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6872,Z2230,Z2230⟩,Z3418⟩,⟨⟨(R u65 Z415 65),(R Z4926 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1474 95),Z5717,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2441,Z7280,Z2441,Z2441⟩,Z3645⟩,⟨⟨Z658,Z5096,Z658,Z658⟩,⟨Z1816,Z6206,Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R Z7486 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3884⟩,⟨⟨(R u68 Z1002 68),Z5252,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2008,Z6557,Z2008,Z2008⟩,(R u57 Z2950 57),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4634 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,Z5332,Z1090,Z1090⟩,⟨(R Z2078 u112 112),Z6728,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z214 65),(R Z4821 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1317,Z5529,Z1317,Z1317⟩,⟨Z2318,Z7016,Z2318,Z2318⟩,Z3503⟩,⟨⟨Z499,(R Z4978 u79 79),Z499,Z499⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5836,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7357,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),Z5137,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z6322 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z7674,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4733 u78 78) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,Z5370,Z1125,Z1125⟩,⟨(R u106 Z2164 106),(R Z6781 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z302,(R (R Z4872 u78 78) u120 120),Z302,Z302⟩,⟨(R Z1367 u31 31),(R Z5577 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2357,(R Z7075 u16 16),Z2357,Z2357⟩,Z3550⟩,⟨⟨(R u4 Z555 4),(R Z5044 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z7423 u16 16),Z2635,Z2635⟩,Z3787⟩,⟨⟨Z914,(R Z5179 u120 120),Z914,Z914⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨(R u117 Z2843 117),Z7834,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4760 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,(R Z5427 u120 120),Z1182,Z1182⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,Z3359⟩,⟨⟨(R u68 Z367 68),(R Z4905 u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1427 96),(R Z5683 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2411 48),Z7161,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3593⟩,⟨⟨Z603,Z5072,Z603,Z603⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨Z2701,(R Z7465 u16 16),Z2701,Z2701⟩,Z3839⟩,⟨⟨Z970,Z5216,Z970,Z970⟩,⟨Z1969,Z6502,Z1969,Z1969⟩,(R u57 Z2920 57),Z4282⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4788 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R Z5484 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2239 u123 123),(R Z6886 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z4936 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),Z5731,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7295 u16 16),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3671⟩,⟨⟨Z662,Z5103,Z662,Z662⟩,⟨(R u4 Z1825 4),Z6222,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z7506,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z5257,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2014,Z6606,Z2014,Z2014⟩,(R u57 Z3003 57),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,Z5339,Z1100,Z1100⟩,⟨(R (R Z2082 u112 112) u120 120),Z6738,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z248,(R Z4838 u78 78),Z248,Z248⟩,⟨Z1326,Z5539,Z1326,Z1326⟩,⟨Z2322,Z7028,Z2322,Z2322⟩,Z3528⟩,⟨⟨Z512,(R Z4999 u79 79),Z512,Z512⟩,⟨(R u95 Z1590 95),(R Z5859 u120 120),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2560,Z7390,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R u65 Z849 65),Z5147,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1877 53),(R Z6334 u16 16),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2789 117),Z7713,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4737 u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨(R u106 Z2171 106),(R Z6786 u16 16),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R Z329 u79 79),(R Z4882 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u95 Z1378 95),Z5585,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2382 126),(R Z7079 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3569⟩,⟨⟨(R u68 Z574 68),(R (R Z5051 u79 79) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u123 123),(R Z7438 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3800⟩,⟨⟨Z924,(R Z5187 u120 120),Z924,Z924⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u117 Z2847 117),Z7840,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4767 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1203 u32 32),Z5445,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,Z6829,Z2212,Z2212⟩,Z3376⟩,⟨⟨(R u68 Z377 68),(R Z4912 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1439 96),(R Z5694 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2416,(R Z7189 u16 16),Z2416,Z2416⟩,Z3613⟩,⟨⟨Z615,Z5079,Z615,Z615⟩,⟨Z1791,Z6130,Z1791,Z1791⟩,⟨(R Z2715 u120 120),(R Z7474 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3861⟩,⟨⟨(R u4 Z980 4),Z5223,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6537,Z1984,Z1984⟩,(R u57 Z2927 57),Z4314⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4795 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z5498,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2248 48),Z6914,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3462⟩,⟨⟨(R u65 Z431 65),(R (R Z4948 u79 79) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1508,Z5795,Z1508,Z1508⟩,⟨(R u48 Z2459 48),(R Z7301 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3680⟩,⟨⟨Z672,Z5109,Z672,Z672⟩,⟨(R u4 Z1833 4),Z6253,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z7520,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z5299 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,Z6634,Z2026,Z2026⟩,(R u57 Z3013 57),(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4694 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z5357,Z1110,Z1110⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6764 u16 16),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z253,(R Z4850 u78 78),Z253,Z253⟩,⟨(R Z1337 u122 122),Z5560,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2336,(R Z7038 u16 16),Z2336,Z2336⟩,Z3534⟩,⟨⟨(R Z540 u79 79),(R Z5028 u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5867,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2602,(R Z7405 u16 16),Z2602,Z2602⟩,Z3763⟩,⟨⟨Z882,Z5162,Z882,Z882⟩,⟨(R u117 Z1900 117),Z6358,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),Z7730,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1151 u31 31),Z5407,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2180 106),(R Z6790 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3337⟩,⟨⟨(R u4 Z340 4),(R Z4893 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1391 u123 123),Z5660,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u48 Z2403 48),Z7108,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3578⟩,⟨⟨(R u68 Z583 68),Z5058,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1735,(R Z6042 u16 16),Z1735,Z1735⟩,⟨Z2668,(R Z7447 u16 16),Z2668,Z2668⟩,Z3808⟩,⟨⟨Z940,Z5194,Z940,Z940⟩,⟨Z1949,Z6453,Z1949,Z1949⟩,(R u64 Z2876 64),Z4190⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4773 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1213 96),(R Z5450 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,Z6845,Z2219,Z2219⟩,Z3412⟩,⟨⟨Z387,(R (R Z4917 u79 79) u120 120),Z387,Z387⟩,⟨(R Z1470 u31 31),Z5701,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2420,(R Z7198 u16 16),Z2420,Z2420⟩,Z3639⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5087,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1808,Z6170,Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z7479 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3880⟩,⟨⟨(R u4 Z987 4),Z5232,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2001,Z6545,Z2001,Z2001⟩,(R u121 Z2943 121),(R Z4353 u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4805 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1290,(R Z5505 u120 120),Z1290,Z1290⟩,⟨(R u106 Z2272 106),(R Z6935 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3467⟩,⟨⟨Z461,(R Z4958 u79 79),Z461,Z461⟩,⟨(R u126 Z1533 126),(R Z5813 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u64 (R u48 Z2466 48) 64),(R Z7305 u16 16),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3686⟩,⟨⟨Z716,Z5114,Z716,Z716⟩,⟨(R u4 Z1838 4),Z6282,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7567,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u117 Z1053 117),Z5315,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,Z6658,Z2030,Z2030⟩,(R u64 Z3069 64),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4608 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,Z5328,Z1076,Z1076⟩,⟨Z2053,Z6682,Z2053,Z2053⟩,Z3098⟩,⟨⟨(R u65 Z208 65),(R Z4817 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,Z5526,Z1310,Z1310⟩,⟨(R Z2293 u112 112),(R Z6944 u16 16),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3498⟩,⟨⟨(R u106 Z482 106),(R Z4974 u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1544 126),(R Z5828 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7343,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3727⟩,⟨⟨(R (R Z729 u16 16) u31 31),Z5133,(R (R Z729 u16 16) u31 31),(R (R Z729 u16 16) u31 31)⟩,⟨(R u68 Z1857 68),(R Z6309 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z7641,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4718 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5364,Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z280 u78 78),(R Z4856 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1349,(R Z5573 u120 120),Z1349,Z1349⟩,⟨Z2348,(R Z7070 u16 16),Z2348,Z2348⟩,Z3543⟩,⟨⟨Z546,(R Z5035 u79 79),Z546,Z546⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5970 u16 16),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2613,(R Z7417 u16 16),Z2613,Z2613⟩,Z3782⟩,⟨⟨Z903,Z5169,Z903,Z903⟩,⟨(R u117 Z1914 117),Z6382,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z7820,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4754 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z5419,Z1161,Z1161⟩,⟨(R (R u106 Z2188 106) u122 122),Z6802,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3353⟩,⟨⟨(R u68 Z361 68),(R (R Z4900 u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),Z5679,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2408 48),Z7132,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3586⟩,⟨⟨(R u68 Z592 68),Z5067,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨Z2690,(R Z7461 u16 16),Z2690,Z2690⟩,Z3830⟩,⟨⟨Z967,Z5207,Z967,Z967⟩,⟨Z1963,Z6486,Z1963,Z1963⟩,(R u57 Z2914 57),Z4250⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4784 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z5477 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z6874,Z2233,Z2233⟩,Z3420⟩,⟨⟨(R u65 Z418 65),(R Z4928 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1476 95),(R Z5721 u120 120),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2444,Z7285,Z2444,Z2444⟩,Z3647⟩,⟨⟨Z659,(R Z5098 u120 120),Z659,Z659⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7496,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3885⟩,⟨⟨(R u68 Z1004 68),Z5253,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,Z6561,Z2010,Z2010⟩,(R u57 Z2955 57),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4638,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1093,Z5334,Z1093,Z1093⟩,⟨(R Z2079 u120 120),(R Z6733 u16 16),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z219 65),(R (R Z4822 u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1319,Z5531,Z1319,Z1319⟩,⟨Z2319,Z7017,Z2319,Z2319⟩,Z3505⟩,⟨⟨Z500,(R Z4996 u79 79),Z500,Z500⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5853 u120 120),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7359,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3735⟩,⟨⟨(R u65 Z840 65),Z5140,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z6326 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z7675,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4050 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4734 u78 78) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,(R Z5386 u120 120),Z1126,Z1126⟩,⟨(R u106 Z2166 106),(R Z6782 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u64 Z3269 64)⟩,⟨⟨Z303,(R Z4873 u78 78),Z303,Z303⟩,⟨(R u95 Z1372 95),Z5580,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u48 Z2363 48),(R Z7076 u16 16),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3563⟩,⟨⟨(R u4 Z560 4),(R (R Z5047 u79 79) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z7428 u16 16),Z2649,Z2649⟩,Z3789⟩,⟨⟨Z915,Z5182,Z915,Z915⟩,⟨Z1925,Z6406,Z1925,Z1925⟩,⟨(R u117 Z2844 117),Z7835,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4154⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4763 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1185,Z5428,Z1185,Z1185⟩,⟨Z2198,Z6825,Z2198,Z2198⟩,Z3372⟩,⟨⟨(R u68 Z371 68),(R Z4906 u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),Z5684,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2413,Z7167,Z2413,Z2413⟩,Z3594⟩,⟨⟨Z607,Z5073,Z607,Z607⟩,⟨Z1788,Z6122,Z1788,Z1788⟩,⟨Z2706,(R Z7468 u16 16),Z2706,Z2706⟩,Z3840⟩,⟨⟨(R u4 Z973 4),(R Z5218 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,Z6514,Z1970,Z1970⟩,(R u57 Z2921 57),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4791 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),Z5485,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u123 123),(R Z6902 u16 16),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3451⟩,⟨⟨(R u65 Z427 65),(R Z4938 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R Z5747 u120 120),Z1500,Z1500⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7296 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3675⟩,⟨⟨Z669,Z5104,Z669,Z669⟩,⟨(R u4 Z1827 4),(R Z6234 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z7507,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z5259,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2021,Z6610,Z2021,Z2021⟩,(R u57 Z3010 57),(R Z4406 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4678 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,Z5352,Z1101,Z1101⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z249,(R (R Z4845 u78 78) u120 120),Z249,Z249⟩,⟨Z1328,Z5554,Z1328,Z1328⟩,⟨Z2325,Z7029,Z2325,Z2325⟩,Z3530⟩,⟨⟨Z515,(R Z5021 u79 79),Z515,Z515⟩,⟨(R u95 Z1592 95),Z5861,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2576,Z7392,Z2576,Z2576⟩,Z3741⟩,⟨⟨(R u65 Z851 65),Z5157,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R Z6338 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7715,Z2806,Z2806⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4739 u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z5403,Z1135,Z1135⟩,⟨(R u106 Z2173 106),(R Z6787 u16 16),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3317⟩,⟨⟨(R Z332 u79 79),(R Z4889 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u95 Z1379 95),Z5657,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z7080 u16 16),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3574⟩,⟨⟨(R u68 Z577 68),(R (R Z5053 u79 79) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨(R Z2665 u123 123),(R Z7439 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3801⟩,⟨⟨Z930,(R Z5189 u120 120),Z930,Z930⟩,⟨Z1940,Z6426,Z1940,Z1940⟩,(R u117 Z2848 117),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4768 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,Z5446,Z1205,Z1205⟩,⟨Z2214,Z6835,Z2214,Z2214⟩,Z3382⟩,⟨⟨(R u68 Z378 68),(R Z4913 u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1444,Z5697,Z1444,Z1444⟩,⟨Z2417,(R Z7190 u16 16),Z2417,Z2417⟩,Z3620⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5080,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1796,Z6138,Z1796,Z1796⟩,⟨Z2716,(R Z7475 u16 16),Z2716,Z2716⟩,Z3866⟩,⟨⟨(R u4 Z982 4),Z5229,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,Z6538,Z1986,Z1986⟩,(R u57 Z2928 57),Z4322⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4796 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R Z5499 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u42 42),(R Z6917 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3463⟩,⟨⟨Z436,(R Z4949 u79 79),Z436,Z436⟩,⟨Z1517,Z5804,Z1517,Z1517⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z7302 u16 16),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3682⟩,⟨⟨(R Z674 u16 16),Z5110,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u4 Z1834 4),Z6254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z7528,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z5302,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,Z6642,Z2027,Z2027⟩,(R u57 Z3014 57),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z5358,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6765,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z254,(R Z4851 u78 78),Z254,Z254⟩,⟨(R Z1338 u122 122),Z5561,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2342 u125 125),(R Z7053 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3538⟩,⟨⟨(R Z541 u79 79),(R Z5030 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5870 u120 120),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z2607 u122 122),(R Z7407 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3775⟩,⟨⟨Z885,Z5164,Z885,Z885⟩,⟨(R u117 Z1905 117),Z6361,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),Z7803,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4108 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4748 u78 78) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1153 u31 31),(R Z5408 u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6791 u16 16),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3339⟩,⟨⟨(R u4 Z341 4),(R (R Z4894 u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨(R u48 Z2404 48),Z7112,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3579⟩,⟨⟨(R u68 Z586 68),Z5059,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1736 u42 42),Z6061,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,(R Z7448 u16 16),Z2669,Z2669⟩,Z3809⟩,⟨⟨Z941,Z5196,Z941,Z941⟩,⟨Z1952,Z6462,Z1952,Z1952⟩,(R u64 Z2877 64),Z4230⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4776 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1216 96),Z5451,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,Z6846,Z2220,Z2220⟩,Z3413⟩,⟨⟨(R u1 Z389 1),(R Z4918 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u31 31),(R Z5702 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2421,(R Z7199 u16 16),Z2421,Z2421⟩,Z3641⟩,⟨⟨(R Z650 u78 78),Z5088,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1813,(R Z6174 u16 16),Z1813,Z1813⟩,⟨(R u53 Z2728 53),(R Z7480 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3881⟩,⟨⟨(R u4 Z989 4),Z5247,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2002,Z6546,Z2002,Z2002⟩,(R u121 Z2944 121),(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4809 u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,Z5507,Z1299,Z1299⟩,⟨Z2276,(R Z6939 u16 16),Z2276,Z2276⟩,Z3488⟩,⟨⟨(R Z462 u42 42),(R (R Z4962 u79 79) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u126 Z1535 126),Z5823,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7310,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3691⟩,⟨⟨Z718,Z5127,Z718,Z718⟩,⟨(R u68 Z1848 68),(R Z6294 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z7576,Z2753,Z2753⟩,(R Z4014 u78 78)⟩,⟨⟨(R u117 Z1065 117),Z5319,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u48 Z2032 48),Z6662,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u64 Z3070 64),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4618,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,Z5329,Z1087,Z1087⟩,⟨Z2060,Z6694,Z2060,Z2060⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z212 65),(R Z4818 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1313,Z5527,Z1313,Z1313⟩,⟨Z2295,Z6954,Z2295,Z2295⟩,Z3500⟩,⟨⟨(R Z487 u78 78),(R (R Z4975 u79 79) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z5832 u120 120),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3729⟩,⟨⟨(R (R Z730 u16 16) u31 31),(R Z5134 u120 120),(R (R Z730 u16 16) u31 31),(R (R Z730 u16 16) u31 31)⟩,⟨(R u68 Z1859 68),(R Z6310 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7649,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4720 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,Z5365,Z1122,Z1122⟩,⟨(R u121 Z2128 121),(R Z6779 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3237 u31 31)⟩,⟨⟨Z281,(R Z4868 u78 78),Z281,Z281⟩,⟨(R Z1363 u31 31),Z5574,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u48 Z2350 48),(R Z7071 u16 16),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3545⟩,⟨⟨(R u4 Z548 4),(R Z5042 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,(R Z7418 u16 16),Z2623,Z2623⟩,Z3783⟩,⟨⟨Z911,Z5171,Z911,Z911⟩,⟨(R u117 Z1917 117),Z6389,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7824,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4756 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u95 Z1163 95),Z5423,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2189,Z6803,Z2189,Z2189⟩,Z3355⟩,⟨⟨(R u68 Z365 68),(R Z4902 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),Z5681,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2409 48),Z7135,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589⟩,⟨⟨Z599,(R Z5069 u120 120),Z599,Z599⟩,⟨Z1773,Z6106,Z1773,Z1773⟩,⟨Z2694,(R Z7462 u16 16),Z2694,Z2694⟩,Z3833⟩,⟨⟨Z968,Z5208,Z968,Z968⟩,⟨Z1965,Z6493,Z1965,Z1965⟩,(R u57 Z2917 57),Z4258⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4785 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u123 123),Z6878,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R Z4929 u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,Z5724,Z1479,Z1479⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7293 u16 16),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3649⟩,⟨⟨Z660,Z5099,Z660,Z660⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z7501,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3886⟩,⟨⟨(R u68 Z1006 68),(R Z5254 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2011,Z6562,Z2011,Z2011⟩,(R u57 Z3001 57),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4646,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1097,(R Z5336 u120 120),Z1097,Z1097⟩,⟨(R (R Z2080 u112 112) u120 120),Z6734,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z225,(R Z4823 u78 78),Z225,Z225⟩,⟨Z1320,Z5537,Z1320,Z1320⟩,⟨Z2320,Z7019,Z2320,Z2320⟩,Z3506⟩,⟨⟨Z505,(R Z4997 u79 79),Z505,Z505⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5856,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7360,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737⟩,⟨⟨(R u65 Z843 65),Z5142,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R Z6330 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7683,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,(R Z4058 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4735 u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,(R Z5393 u120 120),Z1127,Z1127⟩,⟨(R u106 Z2167 106),(R Z6783 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z304,(R (R Z4879 u78 78) u120 120),Z304,Z304⟩,⟨(R u95 Z1373 95),(R Z5581 u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u106 Z2379 106),(R Z7077 u16 16),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3566⟩,⟨⟨(R u4 Z561 4),(R Z5048 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z5989,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7430 u16 16),Z2658,Z2658⟩,Z3791⟩,⟨⟨Z916,(R Z5183 u120 120),Z916,Z916⟩,⟨Z1929,Z6409,Z1929,Z1929⟩,⟨(R u117 Z2845 117),Z7837,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4158⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4764 u78 78) u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1186,Z5430,Z1186,Z1186⟩,⟨Z2207,Z6826,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u68 Z372 68),(R Z4907 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1433 96),Z5686,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2414,(R Z7173 u16 16),Z2414,Z2414⟩,Z3595⟩,⟨⟨Z608,Z5074,Z608,Z608⟩,⟨Z1789,Z6126,Z1789,Z1789⟩,⟨(R Z2713 u120 120),(R Z7469 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3854⟩,⟨⟨(R u4 Z976 4),Z5219,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,Z6521,Z1974,Z1974⟩,(R u57 Z2922 57),Z4302⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4793 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),(R Z5495 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u123 123),Z6904,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R Z4940 u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R Z5749 u120 120),Z1505,Z1505⟩,⟨(R u48 Z2455 48),(R Z7297 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3677⟩,⟨⟨Z670,Z5106,Z670,Z670⟩,⟨(R u4 Z1828 4),Z6242,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z7509,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5286,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,(R u57 Z3011 57),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,Z5354,Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3204 126)⟩,⟨⟨Z250,(R Z4846 u78 78),Z250,Z250⟩,⟨Z1331,(R Z5555 u120 120),Z1331,Z1331⟩,⟨Z2328,Z7031,Z2328,Z2328⟩,Z3531⟩,⟨⟨Z517,(R (R Z5025 u79 79) u120 120),Z517,Z517⟩,⟨(R u95 Z1594 95),(R Z5863 u120 120),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2581,(R Z7400 u16 16),Z2581,Z2581⟩,Z3756⟩,⟨⟨(R u65 Z854 65),Z5159,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1881 53),(R Z6342 u16 16),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2807 53),Z7720,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4092 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4743 u78 78) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1139,(R Z5404 u120 120),Z1139,Z1139⟩,⟨(R u106 Z2175 106),(R Z6788 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3319⟩,⟨⟨Z334,(R (R Z4890 u78 78) u120 120),Z334,Z334⟩,⟨Z1381,Z5658,Z1381,Z1381⟩,⟨Z2401,Z7085,Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u68 Z580 68),(R Z5055 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1718,Z6006,Z1718,Z1718⟩,⟨Z2666,(R Z7440 u16 16),Z2666,Z2666⟩,Z3803⟩,⟨⟨Z935,Z5191,Z935,Z935⟩,⟨Z1942,Z6430,Z1942,Z1942⟩,(R u64 Z2868 64),Z4178⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4770 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z5448,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,Z6836,Z2215,Z2215⟩,Z3384⟩,⟨⟨(R u68 Z379 68),(R Z4915 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R Z5698 u120 120),Z1447,Z1447⟩,⟨Z2418,(R Z7191 u16 16),Z2418,Z2418⟩,Z3632⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5084 u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1797,Z6142,Z1797,Z1797⟩,⟨(R Z2717 u120 120),(R Z7476 u16 16),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3868⟩,⟨⟨(R u4 Z984 4),Z5230,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1995,Z6541,Z1995,Z1995⟩,(R u57 Z2929 57),Z4334⟩⟩,⟨⟨⟨Z175,(R Z4798 u78 78),Z175,Z175⟩,⟨Z1282,Z5500,Z1282,Z1282⟩,⟨(R u106 Z2270 106),(R Z6933 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3464⟩,⟨⟨Z440,(R Z4951 u79 79),Z440,Z440⟩,⟨(R u96 Z1527 96),Z5808,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z7303 u16 16),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3683⟩,⟨⟨(R Z675 u16 16),(R Z5111 u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u4 Z1836 4),Z6262,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7554,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4002 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5307 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2028,Z6646,Z2028,Z2028⟩,(R u57 Z3015 57),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4698,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5359 u120 120),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6768,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R Z275 u78 78),(R Z4853 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1339 u122 122),(R Z5562 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2345 u125 125),Z7057,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3539⟩,⟨⟨Z543,(R Z5031 u79 79),Z543,Z543⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5958,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R Z2608 u122 122),(R Z7408 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3776⟩,⟨⟨Z887,Z5166,Z887,Z887⟩,⟨(R u117 Z1909 117),Z6362,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z7806,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4750 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1155 u31 31),(R Z5412 u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6796,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3341⟩,⟨⟨(R u4 Z346 4),(R Z4895 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1398,Z5674,Z1398,Z1398⟩,⟨(R u48 Z2405 48),Z7116,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3581⟩,⟨⟨(R u68 Z587 68),Z5061,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1749 106),Z6070,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,(R Z7449 u16 16),Z2671,Z2671⟩,Z3823⟩,⟨⟨Z961,Z5200,Z961,Z961⟩,⟨Z1957,Z6466,Z1957,Z1957⟩,Z2878,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4780 u78 78) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u120 120),Z5453,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2222,Z6859,Z2222,Z2222⟩,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z4920 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,(R Z5704 u120 120),Z1472,Z1472⟩,⟨Z2438,(R Z7200 u16 16),Z2438,Z2438⟩,Z3642⟩,⟨⟨(R Z651 u79 79),Z5090,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1814,Z6193,Z1814,Z1814⟩,⟨(R u53 Z2729 53),(R Z7483 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3882⟩,⟨⟨(R u4 Z990 4),Z5249,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2003,Z6549,Z2003,Z2003⟩,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4355 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4810 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z5521,Z1300,Z1300⟩,⟨Z2278,(R Z6940 u16 16),Z2278,Z2278⟩,Z3489⟩,⟨⟨(R Z464 u42 42),(R Z4963 u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1537 96),(R Z5824 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7315,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3719⟩,⟨⟨Z720,Z5129,Z720,Z720⟩,⟨(R u68 Z1851 68),(R Z6298 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z7583,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4018 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5323 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 Z2038 48),Z6666,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u64 Z3071 64),(R Z4540 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4626,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5331,Z1088,Z1088⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6716 u16 16),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z213 65),(R Z4820 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1315,(R Z5528 u120 120),Z1315,Z1315⟩,⟨Z2316,Z6989,Z2316,Z2316⟩,Z3501⟩,⟨⟨Z493,(R Z4976 u79 79),Z493,Z493⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5834 u120 120),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7356,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3732⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5135,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1860 68),(R Z6318 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7650,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z5369 u120 120),Z1123,Z1123⟩,⟨(R u106 Z2163 106),(R Z6780 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u95 Z3257 95)⟩,⟨⟨Z301,(R Z4871 u78 78),Z301,Z301⟩,⟨(R Z1364 u31 31),Z5576,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u48 Z2352 48),(R Z7072 u16 16),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3546⟩,⟨⟨(R u4 Z554 4),(R (R Z5043 u79 79) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5978,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2634,(R Z7421 u16 16),Z2634,Z2634⟩,Z3786⟩,⟨⟨Z913,Z5178,Z913,Z913⟩,⟨Z1919,Z6394,Z1919,Z1919⟩,⟨(R u53 Z2822 53),Z7827,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4757 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z5426,Z1178,Z1178⟩,⟨Z2194,Z6815,Z2194,Z2194⟩,Z3357⟩,⟨⟨(R u68 Z366 68),(R Z4904 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1421 96),Z5682,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2410 48),Z7160,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591⟩,⟨⟨Z602,Z5070,Z602,Z602⟩,⟨Z1782,(R Z6110 u16 16),Z1782,Z1782⟩,⟨Z2700,(R Z7464 u16 16),Z2700,Z2700⟩,Z3837⟩,⟨⟨Z969,Z5210,Z969,Z969⟩,⟨Z1968,Z6494,Z1968,Z1968⟩,(R u57 Z2918 57),Z4266⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4787 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),Z5482,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u123 123),Z6879,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R (R Z4933 u79 79) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1485 95),(R Z5728 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7294 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3651⟩,⟨⟨Z661,Z5101,Z661,Z661⟩,⟨(R u4 Z1822 4),Z6218,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z7502,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z3974 u78 78) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z5255,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,Z6602,Z2012,Z2012⟩,(R u57 Z3002 57),Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4648,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,Z5337,Z1098,Z1098⟩,⟨(R (R Z2081 u112 112) u120 120),Z6737,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z228,(R Z4825 u78 78),Z228,Z228⟩,⟨Z1322,(R Z5538 u120 120),Z1322,Z1322⟩,⟨Z2321,Z7024,Z2321,Z2321⟩,Z3527⟩,⟨⟨Z506,(R (R Z4998 u79 79) u120 120),Z506,Z506⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5857 u120 120),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7386,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3738⟩,⟨⟨(R u65 Z845 65),(R Z5144 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z6333 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7685,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4736 u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,Z5394,Z1128,Z1128⟩,⟨(R u106 Z2169 106),(R Z6785 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R Z328 u79 79),(R Z4880 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1375,(R Z5583 u120 120),Z1375,Z1375⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7078 u16 16),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3568⟩,⟨⟨(R u4 Z566 4),(R Z5050 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1698 65),Z5990,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u123 123),(R Z7432 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3792⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨Z1936,Z6418,Z1936,Z1936⟩,⟨(R u117 Z2846 117),Z7838,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4765 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1195,Z5443,Z1195,Z1195⟩,⟨Z2210,Z6827,Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u68 Z373 68),(R Z4909 u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),Z5693,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2415,(R Z7188 u16 16),Z2415,Z2415⟩,Z3596⟩,⟨⟨Z609,Z5076,Z609,Z609⟩,⟨Z1790,Z6129,Z1790,Z1790⟩,⟨(R Z2714 u120 120),(R Z7471 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3860⟩,⟨⟨(R u4 Z978 4),Z5221,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6526,Z1977,Z1977⟩,(R u57 Z2926 57),Z4310⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4794 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1277 121),Z5496,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6910,Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u65 Z430 65),(R Z4944 u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,Z5793,Z1506,Z1506⟩,⟨(R u48 Z2456 48),(R Z7300 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3679⟩,⟨⟨Z671,Z5107,Z671,Z671⟩,⟨(R u4 Z1831 4),Z6250,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z7510,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3987 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z5289,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2025,Z6630,Z2025,Z2025⟩,(R u57 Z3012 57),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,Z5355,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6749 u16 16),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z251,(R Z4848 u78 78),Z251,Z251⟩,⟨(R Z1336 u122 122),Z5556,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2334,Z7034,Z2334,Z2334⟩,Z3533⟩,⟨⟨Z535,(R Z5026 u79 79),Z535,Z535⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z5865 u120 120),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2582,(R Z7401 u16 16),Z2582,Z2582⟩,Z3758⟩,⟨⟨Z864,(R Z5161 u120 120),Z864,Z864⟩,⟨(R u53 Z1885 53),Z6354,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z7727,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4098 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4745 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,Z5405,Z1141,Z1141⟩,⟨(R u106 Z2177 106),(R Z6789 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3323⟩,⟨⟨(R u4 Z335 4),(R Z4891 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u95 Z1384 95),(R Z5659 u120 120),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u48 Z2402 48),Z7090,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3577⟩,⟨⟨(R u68 Z581 68),Z5057,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1724,Z6010,Z1724,Z1724⟩,⟨Z2667,(R Z7441 u16 16),Z2667,Z2667⟩,Z3806⟩,⟨⟨Z938,Z5193,Z938,Z938⟩,⟨Z1948,Z6450,Z1948,Z1948⟩,Z2869,Z4186⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4772 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),Z5449,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,Z6843,Z2216,Z2216⟩,Z3385⟩,⟨⟨Z384,(R Z4916 u79 79),Z384,Z384⟩,⟨(R Z1469 u31 31),Z5699,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2419,(R Z7196 u16 16),Z2419,Z2419⟩,Z3633⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5085,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1799,Z6146,Z1799,Z1799⟩,⟨(R Z2718 u120 120),(R Z7477 u16 16),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3875⟩,⟨⟨(R u4 Z986 4),(R Z5231 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1998,Z6542,Z1998,Z1998⟩,(R u121 Z2942 121),Z4338⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4799 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,(R Z5503 u120 120),Z1288,Z1288⟩,⟨(R u106 Z2271 106),(R Z6934 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3465⟩,⟨⟨Z446,(R Z4954 u79 79),Z446,Z446⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5811 u120 120),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u48 Z2465 48),(R Z7304 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3684⟩,⟨⟨(R Z676 u16 16),Z5112,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u4 Z1837 4),Z6270,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7561,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4006 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5309 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2029,Z6647,Z2029,Z2029⟩,Z3052,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4710 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5360,Z1116,Z1116⟩,⟨(R u121 Z2121 121),Z6774,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R Z276 u78 78),(R Z4854 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1340 u122 122),Z5563,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2346 u125 125),Z7065,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3540⟩,⟨⟨(R Z544 u79 79),(R (R Z5032 u79 79) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5965,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2610 u122 122),(R Z7411 u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3778⟩,⟨⟨Z888,Z5167,Z888,Z888⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z7810,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4751 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z5414 u120 120),Z1156,Z1156⟩,⟨(R (R u106 Z2186 106) u122 122),Z6798,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3351⟩,⟨⟨(R u4 Z347 4),(R Z4897 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),(R Z5676 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2406 48),Z7118,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3582⟩,⟨⟨(R u68 Z589 68),Z5062,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1755 106),Z6074,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,(R Z7450 u16 16),Z2675,Z2675⟩,Z3827⟩,⟨⟨Z964,(R Z5204 u120 120),Z964,Z964⟩,⟨Z1959,Z6470,Z1959,Z1959⟩,(R u64 Z2879 64),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4781 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z5460 u120 120),Z1235,Z1235⟩,⟨Z2224,Z6870,Z2224,Z2224⟩,Z3417⟩,⟨⟨(R u1 Z398 1),(R Z4925 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1473 u31 31),Z5706,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2439,Z7275,Z2439,Z2439⟩,Z3644⟩,⟨⟨Z657,Z5094,Z657,Z657⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z7484 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3883⟩,⟨⟨(R u68 Z999 68),Z5250,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z6553,Z2005,Z2005⟩,(R u57 Z2948 57),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4812 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,Z5523,Z1302,Z1302⟩,⟨(R u106 Z2282 106),(R Z6942 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3493⟩,⟨⟨(R Z466 u42 42),(R Z4967 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5825,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u48 (R Z2476 u16 16) 48),Z7337,(R u48 (R Z2476 u16 16) 48),(R u48 (R Z2476 u16 16) 48)⟩,Z3721⟩,⟨⟨Z723,Z5130,Z723,Z723⟩,⟨(R u68 Z1853 68),(R Z6302 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z7586,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u117 Z1069 117),Z5324,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2044 48),Z6674,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3072,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21514 ok21514)
