import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144009971924451374) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 1135002771931398190) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 140752723623998) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 990895283926171696) (lf 2007267) (lf 2007267))) (node (node (lf 1812045835) (lf 837768490630152220) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 7822347340931912024140) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530389) (lf 990895281510252556) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 140753058463838) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 12080889908) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 8486529212276024311894) (lf 105016045559979) (lf 105016045559979)) (node (lf 2105565) (lf 1153022669609173012) (lf 2105565) (lf 2105565)) (lf 3408175)) (node (node (lf 33537319477261) (lf 1135019264605519916) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441185969646010416) (lf 1044959918052671508) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811083) (lf 1153049058291286042) (lf 811083) (lf 811083)) (lf 3457383))) (node (node (node (lf 1335443) (lf 13690830855) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 9298086853637220974644) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 140753059471464) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566549) (lf 1153049059767681072) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000834017446539126980612) (lf 113255738097692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 126457528238156) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1153003977508569102) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 1237015) (lf 1144027565653999694) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 138546787516506) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 7010456384819777716246) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 855771900802154638) (lf 14362001452) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926090784102505085681668) (lf 1044959918455324698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 1153022670414479392) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359091))) (node (node (node (lf 581639) (lf 15301910628) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197967) (lf 6493929530858903093260) (lf 13893197967) (lf 13893197967)) (node (lf 974951) (lf 1044956072177893432) (lf 974951) (lf 974951))) (node (node (lf 6420178585566483398790) (lf 126451354222620) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 113257214591054) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 1153049057485979662) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244301)) (node (node (lf 5972893717) (lf 15302115428) (lf 5972893717) (lf 5972893717)) (node (lf 16912982202) (lf 16912449648) (lf 16912982202) (lf 16912982202)) (node (lf 1892455) (lf 828744801116946454) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 55528894341157) (lf 7822230230848925761582) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 1153049058693939232) (lf 7584211047) (lf 7584211047)) (lf 3359103))) (node (node (node (lf 1253511) (lf 10603937820) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 963872580879171642) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 1153009474932572172) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065690684) (lf 140752253861950) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805715085) (lf 1294380) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544167936022) (lf 9371909876321398472788) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 12765696389844702937114) (lf 7010483405318030360596) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277083)) (node (node (lf 10404368996933625331722) (lf 11677319212) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551768223) (lf 124809334849548) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243881) (lf 990888685379911706) (lf 62129454243881) (lf 62129454243881)) (lf 3359067)) (node (node (lf 127004935774371) (lf 954858784554647598) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286981) (lf 1022435874480783408) (lf 5973286981) (lf 5973286981)) (node (lf 1657386792662171752) (lf 1153022670817132582) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 229381)))) (node (node (node (node (lf 286731) (lf 12080685108) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 9372080992216517935150) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022435875957178438) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 7305766433879904206896) (lf 2023651) (lf 2023651))) (node (node (lf 11476770955) (lf 12080021532) (lf 11476770955) (lf 11476770955)) (node (lf 97318457376912) (lf 113263388508236) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307415701) (lf 1153025967607234572) (lf 119311307415701) (lf 119311307415701)) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 12483543098) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777825) (lf 1153024868632461332) (lf 1777825) (lf 1777825)) (lf 3424565)) (node (node (lf 105014166282395) (lf 113255738097708) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 1022413882503069718) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 1153012774809681952) (lf 1958125) (lf 1958125)) (lf 3359083))) (node (node (node (lf 1089541) (lf 1144027563976278094) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 9298113875234985246772) (lf 11745452195) (lf 11745452195)) (node (lf 15906611405) (lf 990869992742436876) (lf 15906611405) (lf 15906611405)) (node (lf 7852433461) (lf 990895284463042616) (lf 7852433461) (lf 7852433461))) (node (node (lf 112159649513604) (lf 116555749425180) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 138552156323916) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1153011674090078222) (lf 52232641372183) (lf 52232641372183)) (lf 3416479)) (node (node (lf 118208171548823) (lf 14228373588) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 1144052852273938522) (lf 8389107765) (lf 8389107765)) (node (lf 107598382910851810972958756) (lf 7010483406417541988374) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440961)) (node (node (lf 2214830097) (lf 139646433181740) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182403) (lf 1022418281220735008) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584194637) (lf 846764697184600096) (lf 7584194637) (lf 7584194637)) (lf 3506547))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 138550545711156) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 6493947545257412608012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 7969849227131725791292) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574514024582) (lf 139646433361948) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002839869819446395028) (lf 9371972923417646891086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 990874391325884436) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244303)) (node (node (lf 10268893333) (lf 1294448) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 127558583541864) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 140752253534230) (lf 131407277777063) (lf 131407277777063)) (lf 3539277)) (node (node (lf 125905424130211) (lf 9297969756748374245422) (lf 125905424130211) (lf 125905424130211)) (node (lf 118211393151171) (lf 1022421580158320678) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735143) (lf 990888686051000356) (lf 8523735143) (lf 8523735143)) (lf 3473791))) (node (node (node (lf 1253509) (lf 138549069316124) (lf 1253509) (lf 1253509)) (node (lf 131404458762415) (lf 9371909862027747311674) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 6936768482219049484300) (lf 14430150867) (lf 14430150867)) (node (lf 141304224653533) (lf 140752253911108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319057) (lf 918829992099020846) (lf 1319057) (lf 1319057)) (node (lf 466969) (lf 1144030862041104468) (lf 466969) (lf 466969)) (node (lf 16980353237) (lf 1153009475469443092) (lf 16980353237) (lf 16980353237)) (lf 3277089)) (node (node (lf 102265185853586) (lf 963869282075574316) (lf 102265185853586) (lf 102265185853586)) (node (lf 139650795946142) (lf 1022405085873045518) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108541542568) (lf 1153022670011826202) (lf 128108541542568) (lf 128108541542568)) (lf 3490139)) (node (node (lf 8486285992611741450374) (lf 963865985285799982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 140752723509296) (lf 1646791) (lf 1646791)) (node (lf 974965) (lf 140752253665318) (lf 974965) (lf 974965)) (lf 117658348478550)))) (node (node (node (node (lf 1138821) (lf 12482723845) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 7600977391653600460852) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 124809335472216) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 8560145030894435418160) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 12482723868) (lf 13624270987) (lf 13624270987)) (node (lf 97318457376912) (lf 9371900864724097204300) (lf 97318457376912) (lf 97318457376912)) (node (lf 9003002018649834406084) (lf 120955675066380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153061709118619886)) (node (node (lf 83418980840614172431630340) (lf 112160789971020) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 138552827412566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 990900779605344276) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 87421577519247) (lf 1135020364117164076) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 124809334931478) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 990888685782564896) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 565253) (lf 117656670388310) (lf 565253) (lf 565253)) (node (lf 33538124898341) (lf 9371909858729212428340) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 6493920523659648335884) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547861) (lf 990896383974686776) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961448974183116652550) (lf 117655261069340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 116562057658446) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 8560081961807954444302) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 963857191877664902) (lf 14362591318) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661785629) (lf 138553766936676) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 1153009475603660822) (lf 134705812644005) (lf 134705812644005)) (lf 3178821)) (node (node (lf 88521290481808) (lf 15435874348) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 1022435873407041568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 855771896439357472) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 598023) (lf 16912449541) (lf 598023) (lf 598023)) (node (lf 61026049777679) (lf 112162668904506) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695945) (lf 693631314737446924) (lf 1695945) (lf 1695945)) (node (lf 1007675) (lf 990899682778054716) (lf 1007675) (lf 1007675))) (node (node (lf 3288473615) (lf 95668115193900) (lf 3288473615) (lf 3288473615)) (node (lf 3825623079) (lf 1135020364117442638) (lf 3825623079) (lf 3825623079)) (node (lf 14564384969) (lf 6936669407425293664276) (lf 14564384969) (lf 14564384969)) (lf 3227925)) (node (node (lf 10805780629) (lf 17046945918) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 1022401787203895308) (lf 8523341871) (lf 8523341871)) (node (lf 135805189808295) (lf 6936696432321592819738) (lf 135805189808295) (lf 135805189808295)) (lf 3424597)) (node (node (lf 1026913085091496068) (lf 918829989012013102) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 1044959919260631078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 140748494979108) (lf 8523735087) (lf 8523735087)) (lf 112159112134684))) (node (node (node (lf 1384593) (lf 112155286667292) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 990888684440387596) (lf 14430134419) (lf 14430134419)) (node (lf 139104664395965) (lf 1044943972181196870) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1812111379) (lf 95668115554350) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 1144030862041284692) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938767) (lf 1153011674492731412) (lf 52232909938767) (lf 52232909938767)) (lf 3211559)) (node (node (lf 18143888236565) (lf 1144013269854748716) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228325425) (lf 1022425976594284558) (lf 4228325425) (lf 4228325425)) (node (lf 128108407095464) (lf 1153024869035114522) (lf 128108407095464) (lf 128108407095464)) (lf 3514795)) (node (node (lf 1384489) (lf 11677679662) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 124809335210040) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 990893084902883376) (lf 974947) (lf 974947)) (lf 138549069389948)))) (node (node (node (node (lf 1204359) (lf 963882479369502796) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 7896134304032744914996) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 15235514462) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 120958090985520) (lf 1728691) (lf 1728691))) (node (node (lf 24740957921293) (lf 13690830876) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 9371909871923351961676) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1153049057351761932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443678910)) (node (node (lf 810731505810817156) (lf 1144026466142371916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124077) (lf 1144039658134208602) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 1044956069761974292) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 7010483411371519295630) (lf 14227767340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 1022407285701640218) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 6936804522011184791584) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 1613957) (lf 737285) (lf 1613957) (lf 1613957)) (node (lf 59926403915789) (lf 1135006070466101300) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 990873291277369356) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800679) (lf 990900782021263416) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938927759) (lf 737308) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 963883577471844430) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 1153029266276384782) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227913)) (node (node (lf 2214797335) (lf 1294426) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 1135033558256975974) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 990888685111476246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211591)) (node (node (lf 11476983971) (lf 16912449580) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 140752723378208) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 120957017243680) (lf 16980484325) (lf 16980484325)) (lf 3441021))) (node (node (node (lf 335897) (lf 10603560988) (lf 335897) (lf 335897)) (node (lf 91277957943850287122137102) (lf 113262180548666) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113263389507728) (lf 7010483400919983849484) (lf 113263389507728) (lf 113263389507728)) (node (lf 2072701) (lf 140752253845564) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 113260301500460) (lf 9731956877) (lf 9731956877)) (node (lf 7986470969) (lf 9372081009808703979598) (lf 7986470969) (lf 7986470969)) (node (lf 977398781112287384) (lf 1153006176934510612) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211543)) (node (node (lf 14563942553) (lf 954858784151683116) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 1022413881831981068) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1153009475872096282) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 1368103) (lf 8486430111093989425198) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022420481317765168) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 990888686185218086) (lf 16040911023) (lf 16040911023)) (lf 125353386082332))) (node (node (node (lf 1646761) (lf 360476) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1144016568390123578) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345000124) (lf 140752254074968) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013707411) (lf 1135002774213197870) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 117655261102166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576329145188270158) (lf 8560081965106489327636) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3440941)) (node (node (lf 33537051025429) (lf 927853678659469356) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094107681) (lf 140752723230734) (lf 4094107681) (lf 4094107681)) (node (lf 892971) (lf 990910675612794906) (lf 892971) (lf 892971)) (lf 3506533)) (node (node (lf 7046766631) (lf 1035923579323858990) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1022435875286089788) (lf 15638143177) (lf 15638143177)) (node (lf 811059) (lf 7010609521500759752752) (lf 811059) (lf 811059)) (lf 1089580))))) (node (node (node (node (node (lf 155655) (lf 954862082686615559) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 1144009971320356910) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 124809335308356) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 846773493277622320) (lf 2007251) (lf 2007251))) (node (node (lf 1812062219) (lf 918833285130780700) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 7896134317226884448332) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237829) (lf 846753702068322316) (lf 121510599237829) (lf 121510599237829)) (lf 14093884496544902529086)) (node (node (lf 12013756563) (lf 954865386187817018) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 125358687682646) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810593) (lf 7010609506107596963860) (lf 1810593) (lf 1810593)) (lf 3440943)) (node (node (lf 33537050976269) (lf 1144026463994478636) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441185969646010400) (lf 140752723279892) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 811051) (lf 990882088712699936) (lf 811051) (lf 811051)) (lf 3539303))) (node (node (node (lf 1597587) (lf 963883578881130574) (lf 1597587) (lf 1597587)) (node (lf 3154468899) (lf 9371873829932193398836) (lf 3154468899) (lf 3154468899)) (node (lf 14832738501) (lf 5903597691702104670220) (lf 14832738501) (lf 14832738501)) (node (lf 8389566517) (lf 7010609525898806263864) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017453136398098436) (lf 113257214492700) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824099) (lf 13691125836) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 6493974567954688507918) (lf 65427317923927) (lf 65427317923927)) (lf 3227907)) (node (node (lf 10256777027746147745798) (lf 963886879093735508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860061) (lf 139646433362010) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 7305604289999667413014) (lf 59930162274341) (lf 59930162274341)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 1144031961552699436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 1022407286104293408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 7010609512704666730528) (lf 1941613) (lf 1941613)) (lf 3391859))) (node (node (node (lf 1171591) (lf 15301640199) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 9371981916323250487348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 7010438364923710062604) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 140752253812792) (lf 974935) (lf 974935))) (node (node (lf 7600770206283894702214) (lf 15435874332) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6936804533563976614036) (lf 13825163342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 5903633724897170210836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 3825475609) (lf 126454441312358) (lf 3825475609) (lf 3825475609)) (node (lf 16912982196) (lf 17046683760) (lf 16912982196) (lf 16912982196)) (node (lf 57731273252903) (lf 1153022669743390742) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)) (node (node (lf 88253503491431971867082756) (lf 7896017207143898185774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 140752723410980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523751535) (lf 6936768495413189017636) (lf 8523751535) (lf 8523751535)) (lf 3383707))) (node (node (node (lf 1384583) (lf 126454441230364) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 963872582355566650) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151171) (lf 990882087370522636) (lf 5839151171) (lf 5839151171)) (node (lf 14020088513050675347516) (lf 140750239809598) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456909) (lf 138549069316140) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 1035944469373599828) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 7969714097152671875092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178785)) (node (node (lf 102815008776339) (lf 1144009971319816236) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 138003474382860) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282128667113555558440) (lf 1153018271965249562) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835)) (node (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 124809335144496) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 990895283255083046) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1089564)))) (node (node (node (node (lf 548875) (lf 12080021511) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 124809335324742) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 7969849220534656024624) (lf 2023635) (lf 2023635))) (node (node (lf 13624254603) (lf 1135006070465789980) (lf 13624254603) (lf 13624254603)) (node (lf 11879694504) (lf 9298086866831360507980) (lf 11879694504) (lf 11879694504)) (node (lf 134704738771093) (lf 990899679556829196) (lf 134704738771093) (lf 134704738771093)) (lf 141304358953151)) (node (node (lf 46732801187861) (lf 1135009371282964538) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 14362214486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248755873) (lf 990896381558767636) (lf 17248755873) (lf 17248755873)) (lf 3473717)) (node (node (lf 88521357582479) (lf 1035941170838618156) (lf 88521357582479) (lf 88521357582479)) (node (lf 5033730115) (lf 1022420479572934678) (lf 5033730115) (lf 5033730115)) (node (lf 1941731) (lf 6936768493214165762080) (lf 1941731) (lf 1941731)) (lf 3391851))) (node (node (node (lf 106501) (lf 14227767301) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 963869283820683316) (lf 12550791339) (lf 12550791339)) (node (lf 14832738445) (lf 5682263784414951669772) (lf 14832738445) (lf 14832738445)) (node (lf 16980549861) (lf 846777891324133432) (lf 16980549861) (lf 16980549861))) (node (node (lf 112159850864772) (lf 14227767324) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1153012773601722382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 118208171532435) (lf 1144030864188883028) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 9371981942711529554020) (lf 4094009373) (lf 4094009373)) (node (lf 107598678076771388835266596) (lf 7305631311597431685142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 1297054836503805968) (lf 15301640236) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 117111747322053) (lf 1022420480244023328) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584194605) (lf 1153024869437767712) (lf 7584194605) (lf 7584194605)) (lf 3252619))) (node (node (node (lf 139271) (lf 1144040758115811430) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 139650057355316) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 6936669403027247153164) (lf 131405532684431) (lf 131405532684431)) (node (lf 1024123) (lf 990896384243122236) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 16912449564) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 126457662455886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 8559964871516177481748) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260687)) (node (node (lf 10805780631) (lf 138549069316208) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1022395190134030348) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 140747555454998) (lf 135805324288199) (lf 135805324288199)) (lf 3440975)) (node (node (lf 125906229436579) (lf 837765195719196718) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 1022425978204897318) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 1153018272636338212) (lf 7449927759) (lf 7449927759)) (lf 3506559))) (node (node (node (lf 1384581) (lf 139648580960284) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 102262098313274) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916739) (lf 7010555458514021908492) (lf 14295916739) (lf 14295916739)) (node (lf 141304224653501) (lf 140750642462788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1450129) (lf 927837191353778222) (lf 1450129) (lf 1450129)) (node (lf 101716906541208) (lf 125358553464916) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 6936714443421567451156) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 102265185853578) (lf 98962086723628) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228358201) (lf 1022407284896333838) (lf 4228358201) (lf 4228358201)) (node (lf 1049465172316979368) (lf 7010609509406131847194) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)) (node (node (lf 1035920284480454790) (lf 117659421818926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 1022420481854636088) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 6936804530807277813808) (lf 958563) (lf 958563)) (lf 10604306544)))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 7896125296833490157620) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 124809066037336) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 1153025970023153712) (lf 2056371) (lf 2056371))) (node (node (lf 11476885643) (lf 1135009369000722460) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 8486466156383682871372) (lf 11879645328) (lf 11879645328)) (node (lf 8117540287063797563540) (lf 1044956069225103372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445881521099734106302)) (node (node (lf 83418980840616371656237060) (lf 1035940075085283404) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227823600260169882) (lf 139652339056726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 8560181044298291658772) (lf 827491) (lf 827491)) (lf 3473719)) (node (node (lf 105014032031895) (lf 1144027563506122796) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 124804636852246) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 792721501656055840) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 1155205) (lf 117656804786262) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 1035926877187555380) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 6936642381429482881036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443547829) (lf 855785090578890808) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593089371192508422) (lf 14362001436) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995733) (lf 9298113889528636407886) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 1153018271159943182) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 963857191810515078) (lf 125354929586266) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 1153012774138593302) (lf 128108474179749) (lf 128108474179749)) (lf 3260741)) (node (node (lf 1335331) (lf 1144040757645852716) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 124809335013408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501005) (lf 1153025968949411872) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 204817) (lf 16912523388) (lf 204817) (lf 204817)) (node (lf 91276186993368266130636814) (lf 7896134307331279798330) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1695889) (lf 1153006176397639692) (lf 1695889) (lf 1695889)) (node (lf 2072827) (lf 891816086621175868) (lf 2072827) (lf 2072827))) (node (node (lf 2214731789) (lf 98966650126380) (lf 2214731789) (lf 2214731789)) (node (lf 3825623063) (lf 1144027563506401358) (lf 3825623063) (lf 3825623063)) (node (lf 14564384921) (lf 7969687075554907602964) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 12416393365) (lf 1144052854421438588) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 1022405085738827788) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 7969714100451206758426) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749)) (node (node (lf 8412526037914533249156) (lf 112161863598126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 140752723427366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119)) (lf 116553869918215))) (node (node (node (lf 1646737) (lf 116553870049308) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 9371972912422530613306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 963886882651390098) (lf 792710506539778060) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 139104127525053) (lf 140750776680518) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1812127763) (lf 1035923582410866734) (lf 1812127763) (lf 1812127763)) (node (lf 12416516248) (lf 138552693194836) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451415) (lf 6936768486617095995412) (lf 69825364451415) (lf 69825364451415)) (lf 3326247)) (node (node (lf 18143888236557) (lf 102262098051116) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228325409) (lf 1022435872199081998) (lf 4228325409) (lf 4228325409)) (node (lf 909421) (lf 990896381961420826) (lf 909421) (lf 909421)) (lf 3391845)) (node (node (lf 2751782949) (lf 1135002771931217966) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1044959920468590648) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 828759094768107568) (lf 974931) (lf 974931)) (lf 95666571690028)))) (node (node (node (node (lf 1204363) (lf 112159112249420) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 927840485325258804) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980293) (lf 127558584336488) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056518695862450) (lf 1044956071641022512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217805837) (lf 1144026463994478620) (lf 42334217805837) (lf 42334217805837)) (node (lf 483379) (lf 112157702963276) (lf 483379) (lf 483379)) (node (lf 9003002018649834291348) (lf 990873291411587086) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249067261)) (node (node (lf 954846693886673028) (lf 1035941174596911182) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124061) (lf 126451354222682) (lf 4094124061) (lf 4094124061)) (node (lf 1859779) (lf 140752253517844) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 720663361889681550) (lf 1144030862041055276) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 1022413882771505178) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859755) (lf 7969822190140798730272) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 122887) (lf 1089626) (lf 122887) (lf 122887)) (node (lf 90671650296583557193433100) (lf 1144013269855060020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104501263) (lf 666609716973174796) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800663) (lf 891813887597920312) (lf 8523800663) (lf 8523800663))) (node (node (lf 96217938911371) (lf 139646433181724) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 117661569302606) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 1153030365788028942) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260681)) (node (node (lf 3825410071) (lf 138549069316186) (lf 3825410071) (lf 3825410071)) (node (lf 12685099188) (lf 138553901154406) (lf 12685099188) (lf 12685099188)) (node (lf 8707908163813707907236) (lf 7305739397988488773654) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260743)) (node (node (lf 12013854883) (lf 17046683692) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1022408385884373028) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 1044956070567280672) (lf 15906676941) (lf 15906676941)) (lf 3473789))) (node (node (node (lf 598057) (lf 98966650126364) (lf 598057) (lf 598057)) (node (lf 91277957943849737030778894) (lf 9298086856935755857978) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 7969714092754625363980) (lf 1728595) (lf 1728595)) (node (lf 1711436586065756268) (lf 140750105591868) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805715087) (lf 117658348077100) (lf 10805715087) (lf 10805715087)) (node (lf 3825524759) (lf 963886874530332756) (lf 3825524759) (lf 3825524759)) (node (lf 52232909840411) (lf 6493974571253223391252) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 14564139161) (lf 963865983540641836) (lf 14564139161) (lf 14564139161)) (node (lf 105015911243935) (lf 1022421578413490188) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 7010510430214329516058) (lf 62129454243941) (lf 62129454243941)) (lf 3211609)) (node (node (lf 6912598055) (lf 927837188266770478) (lf 6912598055) (lf 6912598055)) (node (lf 4899528773) (lf 846773495223779376) (lf 4899528773) (lf 4899528773)) (node (lf 17114718415) (lf 8560081975002093977638) (lf 17114718415) (lf 17114718415)) (lf 126450682527751))) (node (node (node (lf 7379454317793767374980) (lf 138546786959388) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 138550948364346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623812) (lf 990893082486964236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445872513899808129212) (lf 1153049062452035672) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161191059) (lf 918833290633904180) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 14362034262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810649) (lf 1153018271562596372) (lf 1810649) (lf 1810649)) (lf 3457325)) (node (node (lf 33537051025421) (lf 112156226453548) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094042145) (lf 140754333843470) (lf 4094042145) (lf 4094042145)) (node (lf 909411) (lf 120956614590490) (lf 909411) (lf 909411)) (lf 3359079)) (node (node (lf 3288670245) (lf 126455514972206) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 124809335242812) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7231970450385677025328) (lf 679987) (lf 679987)) (lf 810743599364210734))))) (node (node (node (node (node (lf 548871) (lf 98964972896308) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 138550143057966) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1044959921273897028) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 8560136023695180660784) (lf 2007219) (lf 2007219))) (node (node (lf 9597722763) (lf 954862082686615580) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 927853679464792140) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 1153024868095590412) (lf 121510599237781) (lf 121510599237781)) (lf 14093884496544902398014)) (node (node (lf 14161240211) (lf 102265185321018) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 9371972927815693402198) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788641) (lf 990895282047123476) (lf 17248788641) (lf 17248788641)) (lf 3457327)) (node (node (lf 88521357615255) (lf 954876376337989676) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969645944864) (lf 1022405086409916438) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 614443) (lf 7010510433512864399392) (lf 614443) (lf 614443)) (lf 3260777))) (node (node (node (lf 1597603) (lf 113258623877198) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 954862084565925940) (lf 3959808043) (lf 3959808043)) (node (lf 15906480325) (lf 6493893502061884063756) (lf 15906480325) (lf 15906480325)) (node (lf 7852564565) (lf 7231970454783723536440) (lf 7852564565) (lf 7852564565))) (node (node (lf 79174300680324) (lf 13825064988) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 1135019264605814860) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 990879888481452046) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 87421443301523) (lf 116558836482132) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074925) (lf 16912449626) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 990876590483390486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375425)) (node (node (lf 1318945) (lf 7516930092) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 1022408385615937568) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584194661) (lf 7969840204539308245024) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 12080513076) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 990874390789013516) (lf 13893165199) (lf 13893165199)) (node (lf 17114783975) (lf 140749837156408) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842263877932630150) (lf 1144040757645852700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759972) (lf 1135020364117262414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 7305586274501646270484) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 5972959257) (lf 15436333158) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 1144052852273938544) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1153025968278323222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 88255274414891845003001860) (lf 810743596478529582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 1022413883576811558) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 7010555471708161441828) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 1646727) (lf 10604118044) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 117660227125306) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586627) (lf 7010510422517748121612) (lf 6107586627) (lf 6107586627)) (node (lf 141304224719069) (lf 1153030369411907652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187981) (lf 139648580960300) (lf 1187981) (lf 1187981)) (node (lf 466997) (lf 14227816532) (lf 466997) (lf 466997)) (node (lf 104576584825607806998102042) (lf 990879888884105236) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211553)) (node (node (lf 102815008776331) (lf 837768490630152236) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796044462) (lf 124803965763596) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608659625) (lf 6936804518712649908250) (lf 128108608659625) (lf 128108608659625)) (lf 3440987)) (node (node (lf 127005338427555) (lf 9298113871936450363438) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 1044959919931719728) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510992432) (lf 990896382766727206) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1105948)))) (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 9297996781644673400884) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 124807858077766) (lf 13893197963) (lf 13893197963)) (node (lf 2023603) (lf 990896383437815856) (lf 2023603) (lf 2023603))) (node (node (lf 10403045515) (lf 1144013269854748700) (lf 10403045515) (lf 10403045515)) (node (lf 97318457376912) (lf 9371873843126332932172) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510330671253) (lf 990900779068473356) (lf 121510330671253) (lf 121510330671253)) (lf 141304358887615)) (node (node (lf 83417800140907063963435012) (lf 1144016570537721914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 1135024762163953750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2105505) (lf 990899680093700116) (lf 2105505) (lf 2105505)) (lf 3359031)) (node (node (lf 105014166282391) (lf 113257214492716) (lf 105014166282391) (lf 105014166282391)) (node (lf 97322144410151951708749891) (lf 1022425977131155478) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2056429) (lf 7010555469509138186272) (lf 2056429) (lf 2056429)) (lf 3457387))) (node (node (node (lf 172037) (lf 14228168788) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 117659824472116) (lf 12550758563) (lf 12550758563)) (node (lf 15906480269) (lf 5903624713299868942348) (lf 15906480269) (lf 15906480269)) (node (lf 16980549845) (lf 1153024871048380472) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 1144030862041055260) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 7896161339924160348238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 6936768483318561112078) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 711652314142883974) (lf 1035945572643422294) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107757) (lf 15301738596) (lf 8389107757) (lf 8389107757)) (node (lf 130307766132933) (lf 7969714098252183502870) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 10805829785) (lf 1144039658134208556) (lf 10805829785) (lf 10805829785)) (node (lf 125908377247941) (lf 1022421579755667488) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389501029) (lf 7969849211738563002400) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 204807) (lf 1144040758250029158) (lf 204807) (lf 204807)) (node (lf 25841409253391) (lf 9372080995515052818484) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 7969687071156861091852) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1040507) (lf 855787289602146364) (lf 1040507) (lf 1040507))) (node (node (lf 1140973581) (lf 17046683676) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 9298194954321929224270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205720621080) (lf 5903651739295679725588) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3178773)) (node (node (lf 12416393367) (lf 139648580960368) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 1022398488668962828) (lf 516143) (lf 516143)) (node (lf 135805324288167) (lf 1153049058022850582) (lf 135805324288167) (lf 135805324288167)) (lf 3457359)) (node (node (lf 125906229469349) (lf 102266258800686) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 1022435873809694758) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 7231952429390097743908) (lf 7449927727) (lf 7449927727)) (lf 3539327))) (node (node (node (lf 1646725) (lf 98959536521244) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 12482986042) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916691) (lf 7231916387398939181068) (lf 14295916691) (lf 14295916691)) (node (lf 141304224522429) (lf 1153049061109858372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1204243) (lf 954858789118050350) (lf 1204243) (lf 1204243)) (node (lf 12416614568) (lf 126458065109076) (lf 12416614568) (lf 12416614568)) (node (lf 139103053717709) (lf 990882087907393556) (lf 139103053717709) (lf 139103053717709)) (lf 3260709)) (node (node (lf 102264984453258) (lf 12080021548) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358193) (lf 1022413881966198798) (lf 4228358193) (lf 4228358193)) (node (lf 1049465172316979368) (lf 990895282449776666) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244383)) (node (node (lf 1035923583082487942) (lf 9298122879135705120814) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 1022421581366280248) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 7010591507102250238000) (lf 958547) (lf 958547)) (lf 1294469)))) (node (node (node (node (lf 1597573) (lf 12482723847) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 112162266251316) (lf 12416589993) (lf 12416589993)) (node (lf 1495254455082893380) (lf 1044959922616074328) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1859795) (lf 990899681972748336) (lf 1859795) (lf 1859795))) (node (node (lf 13624369291) (lf 1144016568389681180) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 140752253452300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153061709118619838)) (node (node (lf 117110136283283) (lf 112160790151244) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 990910675210141716) (lf 843875) (lf 843875)) (lf 3522871)) (node (node (lf 105014032031887) (lf 116554273030188) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 1044959918186889238) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 8560081971703559094304) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 98963563429940) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 7010429357724455305228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443416757) (lf 1153025970560024632) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961593105863934074886) (lf 1135024762163740700) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103916265447589) (lf 9371900865823608832078) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 1153022669206519822) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 1253401) (lf 126454441230426) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 9372081021903331885156) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705543946405) (lf 6936768487716607623190) (lf 134705543946405) (lf 134705543946405)) (lf 3342661)) (node (node (lf 2617548835) (lf 917548) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 138003474546720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389500973) (lf 990900780410650656) (lf 8389500973) (lf 8389500973)) (lf 3391869))) (node (node (node (lf 335889) (lf 17046741118) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 927843783860142138) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679561) (lf 6493974566855176880140) (lf 1679561) (lf 1679561)) (node (lf 2089211) (lf 1153040264479834172) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 102265185058860) (lf 3288473613) (lf 3288473613)) (node (lf 4228325415) (lf 138552290541646) (lf 4228325415) (lf 4228325415)) (node (lf 14564368585) (lf 990876590349172756) (lf 14564368585) (lf 14564368585)) (lf 3326229)) (node (node (lf 14563877013) (lf 918829986595848236) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 1022407284762116108) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 990879889286758426) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133)) (node (node (lf 1026919682161262724) (lf 7896134300734210031662) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093574) (lf 1022418282294476848) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718439) (lf 6936768496512700645414) (lf 17114718439) (lf 17114718439)) (lf 117656804573212))) (node (node (node (lf 1384601) (lf 126450682658844) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 1153018271025725452) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131228) (lf 1153049061244076102) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 95668115734574) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 139652204838996) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451407) (lf 7010555462912068419604) (lf 69825364451407) (lf 69825364451407)) (lf 3375405)) (node (node (lf 33537319477275) (lf 12482723884) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228259873) (lf 124809334865934) (lf 4228259873) (lf 4228259873)) (node (lf 893027) (lf 1153025968546758682) (lf 893027) (lf 893027)) (lf 3424613)) (node (node (lf 3288670247) (lf 8486529190285791756334) (lf 3288670247) (lf 3288670247)) (node (lf 1777865) (lf 140752723574840) (lf 1777865) (lf 1777865)) (node (lf 974899) (lf 8560118009296671146032) (lf 974899) (lf 974899)) (lf 98964972404780)))) (node (node (node (node (lf 1335435) (lf 13690830853) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 927840486801653812) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 17181728988) (lf 14832738507) (lf 14832738507)) (node (lf 2007157) (lf 140752253747248) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 954876376337989660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 13690945612) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1153002877996924942) (lf 1761367) (lf 1761367)) (lf 17249059068)) (node (node (lf 954862087049461892) (lf 113260301779022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107771) (lf 15435874394) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 140747421237268) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 855771900802187414) (lf 117653784674348) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505183301) (lf 1022435873004388378) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056363) (lf 990893083829141536) (lf 2056363) (lf 2056363)) (lf 3506545))) (node (node (node (lf 188423) (lf 1035953267547095140) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339946054) (lf 1153002877862707212) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1040503) (lf 972878680890736696) (lf 1040503) (lf 1040503))) (node (node (lf 113810124955787) (lf 15301640220) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025301) (lf 9298122896727891165262) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 1153040261392826382) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326217)) (node (node (lf 5972893719) (lf 139648580960346) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 139653412798566) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 7969822184643240591382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 1144052852273938476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1022418281489170468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484301) (lf 140752253616160) (lf 16980484301) (lf 16980484301)) (lf 3506557))) (node (node (node (lf 79791760605869320014184452) (lf 113260301500444) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 116560715481146) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 990879888347234316) (lf 5839167571) (lf 5839167571)) (node (lf 14020088513050675347516) (lf 1153049060572987452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456911) (lf 10603937836) (lf 11879456911) (lf 11879456911)) (node (lf 4228177943) (lf 117661971955796) (lf 4228177943) (lf 4228177943)) (node (lf 12765696389844703002698) (lf 6789122476433113088020) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277079)) (node (node (lf 1269787) (lf 95663551791148) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 1022425976460066828) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498665) (lf 990883187821690906) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 113261375242286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1130506872374657072) (lf 5973286983) (lf 5973286983)) (node (lf 17114718383) (lf 7010591501604692099110) (lf 17114718383) (lf 17114718383)) (lf 126452897726492))) (node (node (node (lf 1138699) (lf 139646432804892) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 139650460008506) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 1153022669072302092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9335178535360133824700) (lf 17181671518) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10403111059) (lf 98966650437684) (lf 10403111059) (lf 10403111059)) (node (lf 94905178115550791936065562) (lf 1135024762163773526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248788697) (lf 6936804515414115024916) (lf 17248788697) (lf 17248788697)) (lf 3506477)) (node (node (lf 18143888187405) (lf 112157702848556) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825606689) (lf 1022435872601735188) (lf 3825606689) (lf 3825606689)) (node (lf 909387) (lf 140752253567002) (lf 909387) (lf 909387)) (lf 3408231)) (node (node (lf 3825541157) (lf 9298194936729743179822) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1044959920737026108) (lf 5302231115) (lf 5302231115)) (node (lf 111830139851395718072385586) (lf 7305757426680649449520) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11678031918))))) (node (node (node (node (node (lf 155659) (lf 12080021509) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 139649654702126) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 140752723673156) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 1153024870511509552) (lf 2056439) (lf 2056439))) (node (node (lf 10403029131) (lf 98963563118620) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 927853680941187148) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 990896381021896716) (lf 134704738771141) (lf 134704738771141)) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 102265185501242) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1035945569556414550) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105561) (lf 846758100114833428) (lf 2105561) (lf 2105561)) (lf 3522863)) (node (node (lf 88521357615247) (lf 963883575726948396) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 1022408384944848918) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 990883188224344096) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 13825515598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 116560312827956) (lf 3154468875) (lf 3154468875)) (node (lf 13758931085) (lf 6936615359831718608908) (lf 13758931085) (lf 13758931085)) (node (lf 7852564533) (lf 7969840217733447778360) (lf 7852564533) (lf 7852564533))) (node (node (lf 918813498284261508) (lf 1144027563506122780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 1144026463994773580) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1153009475066789902) (lf 48934106488855) (lf 48934106488855)) (lf 3326211)) (node (node (lf 118207768879251) (lf 116558836662356) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 17046683738) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304280612) (lf 6125039690877872898070) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408193)) (node (node (lf 2214830105) (lf 737324) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311491) (lf 1022413883174158368) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389533805) (lf 990895282852429856) (lf 8389533805) (lf 8389533805)) (lf 3473779))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1144013269855240244) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714383) (lf 5903651734897633214476) (lf 16040714383) (lf 16040714383)) (node (lf 17114783959) (lf 1153049060304551992) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600842271574581174406) (lf 917532) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424759956) (lf 125358150811726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 7969669061156398088212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211535)) (node (node (lf 5973155865) (lf 1135033560538775654) (lf 5973155865) (lf 5973155865)) (node (lf 516155) (lf 139654889193596) (lf 516155) (lf 516155)) (node (lf 108203214782563297027211302) (lf 990900779739562006) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490125)) (node (node (lf 99517145063587) (lf 98967723868206) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 1022420480646676518) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 7231916400593078714404) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 1187973) (lf 1294364) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 9298122885732774887482) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 990883186882166796) (lf 6107586579) (lf 6107586579)) (node (lf 141304224719037) (lf 1044956072983199812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11879587985) (lf 810743601041932334) (lf 11879587985) (lf 11879587985)) (node (lf 466985) (lf 1135023662652145748) (lf 466985) (lf 466985)) (node (lf 14832804045) (lf 720657310548230164) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 86871821664394) (lf 918833285130780716) (lf 86871821664394) (lf 86871821664394)) (node (lf 139650796044446) (lf 1044959917515800588) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108541542600) (lf 990893083426488346) (lf 128108541542600) (lf 128108541542600)) (lf 3473755)) (node (node (lf 783718705347707014) (lf 963865983809404974) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 140749300326448) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662171696) (lf 1153025969352065062) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 10604306476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006071070359604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9371783757939645825076) (lf 11879653541) (lf 11879653541)) (node (lf 927853687049044106) (lf 1044959921408114758) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 855780692532379696) (lf 2056419) (lf 2056419))) (node (node (lf 11476787339) (lf 102262098051100) (lf 11476787339) (lf 11476787339)) (node (lf 11879694480) (lf 9298113888429124780108) (lf 11879694480) (lf 11879694480)) (node (lf 134704470204565) (lf 990910674673270796) (lf 134704470204565) (lf 134704470204565)) (lf 140204310388927)) (node (node (lf 83418980732527781374738436) (lf 927853684028194892) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 1144031961552912470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254075040) (lf 8560172037099036901396) (lf 140752254075040) (lf 140752254075040)) (lf 3408183)) (node (node (lf 105014166282383) (lf 13825065004) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 1022435872735952918) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 7231916398394055458848) (lf 1941707) (lf 1941707)) (lf 3539307))) (node (node (node (lf 303109) (lf 14227767303) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 9298122882434240004148) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 6051198665889813790732) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549813) (lf 7969849224932702535736) (lf 16980549813) (lf 16980549813))) (node (node (lf 43433863553039) (lf 117653784674332) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 954876378217087054) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 7010555459613533536270) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 963853893275631750) (lf 117658348290134) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107741) (lf 1144039658134306916) (lf 8389107741) (lf 8389107741)) (node (lf 134705812644037) (lf 990879889018322966) (lf 134705812644037) (lf 134705812644037)) (lf 3424579)) (node (node (lf 10805829777) (lf 126451354222636) (lf 10805829777) (lf 10805829777)) (node (lf 7822338331541218279556) (lf 1022425977802244128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693645) (lf 990896382364074016) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 335879) (lf 138547391594608) (lf 335879) (lf 335879)) (node (lf 34637770711055) (lf 918836586081779770) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695949) (lf 990876589812301836) (lf 1695949) (lf 1695949)) (node (lf 1007707) (lf 1153025970828460092) (lf 1007707) (lf 1007707))) (node (node (lf 2214731791) (lf 1144052852273938460) (lf 2214731791) (lf 2214731791)) (node (lf 4228325427) (lf 13825343566) (lf 4228325427) (lf 4228325427)) (node (lf 14564384981) (lf 6493947549655459119124) (lf 14564384981) (lf 14564384981)) (lf 3195157)) (node (node (lf 14563877015) (lf 16912728188) (lf 14563877015) (lf 14563877015)) (node (lf 1040447) (lf 1022399588180606988) (lf 1040447) (lf 1040447)) (node (lf 128108608413863) (lf 6493974574551758274586) (lf 128108608413863) (lf 128108608413863)) (lf 3375445)) (node (node (lf 810740302977712260) (lf 9371783754641110941742) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7896134315035445444742) (lf 124809335062566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735119) (lf 990893084097576996) (lf 8523735119) (lf 8523735119)) (lf 1089543))) (node (node (node (lf 1253521) (lf 102258474057756) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1135009369000984634) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 7305703363693911605260) (lf 14430134467) (lf 14430134467)) (node (lf 139104664527037) (lf 140752253927494) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1543675923) (lf 963865988372807726) (lf 1543675923) (lf 1543675923)) (node (lf 12416614552) (lf 14227996756) (lf 12416614552) (lf 12416614552)) (node (lf 138553297895628) (lf 8560027921910960783380) (lf 138553297895628) (lf 138553297895628)) (lf 3162407)) (node (node (lf 837756402512576650) (lf 1135006070465789996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228358177) (lf 1022421578547707918) (lf 4228358177) (lf 4228358177)) (node (lf 128108541313192) (lf 846761398649716762) (lf 128108541313192) (lf 128108541313192)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 95665028546606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646789) (lf 1022435875017654328) (lf 1646789) (lf 1646789)) (node (lf 958515) (lf 7231952435987167510576) (lf 958515) (lf 958515)) (lf 1294471)))) (node (node (node (node (lf 1138823) (lf 1135009369605242938) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9371864822732938641460) (lf 15637815465) (lf 15637815465)) (node (lf 1495254455082893324) (lf 140752723837016) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1859763) (lf 1153029268558086192) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 112157702848540) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 9298122895628379537484) (lf 434227) (lf 434227)) (node (lf 9002984002601856041108) (lf 140746884366348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153061709118554302)) (node (node (lf 117110136316053) (lf 13691502668) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 15301640282) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 120956211937300) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 105014031999119) (lf 116555749425196) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 1022405086678351898) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 1153018272367902752) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 1351813) (lf 1144031962022789206) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 12080332852) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 7969660049559096819724) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7969885253729721565240) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105863866925062) (lf 1144031961552699420) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 963883575995449422) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1153025967741452302) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 1677910037) (lf 10604118106) (lf 1677910037) (lf 1677910037)) (node (lf 68723570745373) (lf 15435956326) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229124) (lf 7010555464011580047382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439)) (node (node (lf 11208532131) (lf 139646433361964) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1044959918857977888) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 990910676015448096) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 598033) (lf 17046683655) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 927843785336537146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679505) (lf 6936696424625011425292) (lf 1679505) (lf 1679505)) (node (lf 2056379) (lf 120958896291900) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 112160789856300) (lf 3288604689) (lf 3288604689)) (node (lf 4228325399) (lf 139651802185806) (lf 4228325399) (lf 4228325399)) (node (lf 14564368537) (lf 693635712783958036) (lf 14564368537) (lf 14564368537)) (lf 3162391)) (node (node (lf 12416458905) (lf 927837185984806956) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 1022408384273760268) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 720660609083113498) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 1026919682362613892) (lf 927837186790375470) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 846773493613166640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7010555472807673069606) (lf 16040911055) (lf 16040911055)) (lf 125351036682247))) (node (node (node (lf 1646745) (lf 7516553244) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 12483166266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 6936804511016068513804) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345131196) (lf 1044956074325377112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403094675) (lf 11678236718) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1035945568885227606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 990888684977258516) (lf 69825364418639) (lf 69825364418639)) (lf 3391789)) (node (node (lf 15944730714125) (lf 1144016568389681196) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094107697) (lf 1044959917650018318) (lf 4094107697) (lf 4094107697)) (node (lf 893003) (lf 990900780007997466) (lf 893003) (lf 893003)) (lf 3457381)) (node (node (lf 3825541159) (lf 125356003328046) (lf 3825541159) (lf 3825541159)) (node (lf 1908937) (lf 1022421581634715708) (lf 1908937) (lf 1908937)) (node (lf 811091) (lf 1153022671488221232) (lf 811091) (lf 811091)) (lf 360453)))) (node (node (node (node (lf 1597579) (lf 13691297868) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 113261777895476) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 17181925596) (lf 13758980237) (lf 13758980237)) (node (lf 8389566565) (lf 140749300285488) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000833945388945089052676) (lf 963883575726948380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 1144026463994593356) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 7305586271203111387150) (lf 52232775721043) (lf 52232775721043)) (lf 3162371)) (node (node (lf 954862087250813060) (lf 13825720398) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064438813) (lf 917594) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 6125012669280108625942) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 855771900802187406) (lf 117655261069356) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042086981) (lf 124809334964250) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 828750298675085344) (lf 1663147) (lf 1663147)) (lf 3539313))) (node (node (node (lf 319495) (lf 15301640197) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 9371972909123995729972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 6124994649384040972300) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 120958627856440) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198828687) (lf 1144039658134208540) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 9371909873022863589454) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 140752253468686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 2214797333) (lf 1035953269224816740) (lf 2214797333) (lf 2214797333)) (node (lf 138551150198964) (lf 9372081023002843512934) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 990893083158052886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 1351717) (lf 7527082325669036064814) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1022435873675477028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 140748226543648) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 1187975) (lf 117658348077084) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 9371900854828492554298) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 720652912501719052) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756220) (lf 120959030509630) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1187983) (lf 126454441230380) (lf 1187983) (lf 1187983)) (node (lf 11437512784544570687526) (lf 9298122900026426048596) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12765696389844703002650) (lf 6936696429023057936404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326231)) (node (node (lf 50031738724379) (lf 95665028186156) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866527) (lf 1022435872064864268) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243913) (lf 6936768489915630878746) (lf 62129454243913) (lf 62129454243913)) (lf 3342681)) (node (node (lf 96218610196643) (lf 9298086850338686091310) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 1022421580829409328) (lf 7047028807) (lf 7047028807)) (node (lf 16040714415) (lf 8560118003799113007142) (lf 16040714415) (lf 16040714415)) (lf 7516422151))) (node (node (node (lf 1006739467) (lf 11677319196) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 9372080998813587701818) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 7010609501709550452748) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 140753059414120) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 1035926880945750068) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 1144031961552732246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836769) (lf 990893083023835156) (lf 14832836769) (lf 14832836769)) (lf 3522861)) (node (node (lf 33537319477269) (lf 13690830892) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806195463340117327904) (lf 124809334915092) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 909355) (lf 140747823890458) (lf 909355) (lf 909355)) (lf 3424615)) (node (node (lf 7046766629) (lf 11677859886) (lf 7046766629) (lf 7046766629)) (node (lf 5167996995) (lf 140752723607612) (lf 5167996995) (lf 5167996995)) (node (lf 2023669) (lf 7969840213335401267248) (lf 2023669) (lf 2023669)) (lf 1135002772535476270))))))
set_option maxRecDepth 524288 in
private def p25833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c3db87008d5f1abc3b44f5f8b663d7627a864d1eb6196c3d986b30ec21f047554f5b89ea100c2e7864d0bd217b43408eb509b93d663db87628e0f1c1c0db8809040e073a203c409080e009a7abc6811d6b3ad43b14f558046059a7a9c61b1ea302541cb8105004d1c1e383896c9e8f098414847079e8e1c1a7a7c2870bc53d362ad85449e9717cc3404f498a361474013477f8b7a16ec524877f14793d1e2d585c3050e179c3c986b30f823ca47a04f458c7613dc3404f438f761d163cd87449e8318f43404f3f89d616f433d4f3d8b560ff479dc09b082d3ce62e18f378c9a18f434147078e0e0a1c4b6477f8c3e1972383c1e30cae287c3838a410a321dfc4e3822b1e6219342e1834f0c7a1a0c3e08f358d663cce3c985e69e63168c2d485a1080a28523bfc63d0efd3cbe2f18f278f6a1edc3ca477f86a2170c32681d90efd3c663e286a90ec61f0435987b30cb617b426e4f018b863bd632686828a77163c202840b0a7214ec31883ae9de70a1c2f347078e0e2402749cef50d051c1e7808541101a1c1c74986571de608ac18581e30e3225b42d5827f0c7215042e18293068601cc2b78f170f821acc3c985e30ab628f428b862b0b7214e278bc64d069e1a0a780c541101a1c1c0f64ef386b607b2383c6390b8619340f181d904121c1c38c89c70eff3c643414719817e08ac1ad82788e0f08240f1834506b2271c05f86ab845609e20f1c70714963c9c0f18359138d078e7798707149618f478b8a49040e08342df81d903c6177c5208a1f148a3ca478086810d521f1c3da86ab0efe1c62793cf1714923c9c2da896c9df33be43e04f278b12164c779820d040e3c5c5248f270e0e292c31e864b0b7e1a0c3e086b30f661974796c96d066e2222793c61d0c3e14e451e47198b4e192c2df85930b1214542a2855b147a14e430e865a8e0f3c5c5248ef3041201e403885bf03b220342ed85dd0baa287c52289c71482169c0f7801d004a03141e8834d0e0e282c38c8e0986be240238cca450bba271c2ed8a1f050a32bc704843b1c1d1c1e320864b044a0a6c12d82f708730c844b6425b8a2a1c6438e86a90d5a1c043be878d04b6151c21c85868d631ac43834f17901a3c9c78b8a4b0bba17540f74f179e5a18f41a78f27101a3c5c0f78f290bbe287a796c63d069e175c78b8f219e52287a78bc64d1de6081c1068f07147a144c2df81d90d121f1c3e486ab0d5a1dfc3828f17138e078c5208a451e42151278bcf1714893c9e7938a449e570ddc16f4f2989ea28da793cef303be271c1a681e114821904103820d1e0e28f428985bf03b23c8478b85451e4b1c0c791c7ad0efd3c5e2df81d91e2d3c4e11282549e17087c14182549de7076477981b7146e3c4c4e381e50bbe177450f8a4b080613d47854f218ab2156c7838a3c9e1729145208f010d521d8c31c85150b7e1a0474887c7144e1aac3bf85450ab628f43188f0a9e2720341228f13149617540f64f1b8776151a789c245146e203478984f51e353c7e2df86830f821f2435986ad0f261c1478ec2550af2179a78dca1f0bae07b2789ca370c7a3c4a78cc7c90d5a1c1478bcf1504aa087c4b64f15850625b2789c64f0b7e07644b6821f148a0a141ac86891deb3bd412a4f118b0e1d9c3cd878c9e1f193c26e85ed0cbd3c3614d82f685ff089414d82fe9e17164c2c48f0a9e0f164c2c48f068d0319343404f0b8a723a6429f4ef3901a3bca784c4e90c5a19d2780c6390c9a16fc7804f078c5614e2782c4dd1e07105c3b087c30e813c063e286809dff089414282549dfb137c3308efb8ec23be63e187b29def1e6c3824ef58e0a1e6c3e44ef383ce17640f546bb8f221aea778c38f07a10b3601b8207036e074a161c2c30c0a0b32777c047041209840f34eed8d9e3bae3d886e49dd303ec07c861a9dcf0a741854ee587d2110c22c4ee38c1a186425c4ee1806a054c03d4edf8a9e0fb47684edd836e074276dc2c7058618cc109856c9da3011c7684ed9808e082c03d4ed781ee046276ac3630bba0d9a769c0f702a60462768c1eb004a0f4a767c15703613b3602483ed00f53b2e28c86550c8a186a764c0f705720462052c03301491bae3d886ea9d8f081c02381b703d51cde3d787368cc7192c38b871f0d661abc3d9876909be13842f685770cc53b1617e85fb09c50cc60e0833104813b0e32985b90c5619da760c3f700f53afe75f86630f661acc38b87a105ee160c2fe4ebf8aea15e42fe82f71d7b1e943d6871a9d7703d408e4241873e189404d85130a561dd435586f90e8609042c284189d73177c2264eb78f861c5a75ac6a90f8909062db82409d6716441854eb1853a0b2a757c19d04ce066a29bc5170a6d3ab636d87ab0d913aae32685cf08061a042f984dc9d53042c675472b8d621caa753c6610af20bda1d3c3a7004d3a9628b83ad0a7d3a8e31185b506661972750c64d0c7a1a1274dc2f90bde3a6a74fc7c51d3b1edc38c42418136090214cc29905ed3a6e17d85790cb93a661f9856e9d2f19343b087630d661aa43d987c50cb615cc34042ef8b0e1f143db878a85db0bbc03a82ec9d2b0a6c17e4e93854607aa748c64f1d1f117c26e4e8d850217441a883810d063a2e3928e898f861f02743c62d0cf93a16037807505253a0e112822112c115a618c831b10f1159e2b380790ad1) (q (ReplayFast.packedGroup 6 0x16e451e8513148a194421c85a30b1a16241778a4b0d223c34322871d14821e6c2e08f1885df170c279863b05dd3c364b682210ca210e42c685890d2e0d1414d831905ed3b16328815f1d891f0639687208f1b1c4c3c0c79b0f011dfe32883551e1913061408256887329142608a4b03c6282c32685a31ef21f043e187b30efe3de43e087c30f6610e451e85130f921e6c3c684c11496170c51b81e3141619342d184011e6a161a21cc1e3141616e421c8a489ef313045258f77869e3ce27b9c50709751dfe50a85bd0efe25b41908a488d07193434185f505ed3dc675b87b289831304505869b14923d9e21c87b30f861c5c18e8f351e9719441a38f0c9e6b08844b644398ca2168c21c86609e6316ac7794f1b8a2a3c6a796c0dd01853ca62ad85e29d67085417a467b8cae19e433d86051d653c8635d805c9c13084c2b74761899e38220f1c1e30ec20d0a78fc65706ba1a5a787c54f0ad91ace35986f49d1f1d8c34041e383c6222272dc5c30d01078e3b08a490982078c1978e5a8ec328dc26081e31e1e13ac2748e8f11122854513876108021acc3a08f1f1d8628f42d7839f0832026c4b64f1f83c628dc7878e8f0ec21acc3a086f509d2289c2758a150802222418a86710ce625b404d85b708320e641cf8a3d0a2e14fc0df8243050e291278cc78d0b0d3c3e26081e31cf93a4e32386908f6b192c31d86848983130451b46a98d521ed229dc22b138d1306260853b0d391d8e32787c10f8a1acc35487b30ec63c3c2bb86608983240429d8a4b0c9e078c52285c309821f1435487631d1e3a4c1ad84d09d2729144b682871d253a3e32784eb09d2285451384011d1d3bf632784010b663c6272fc22b0515203611585a08a7714ec34d815d0e0e29240f183431cbd1c1e32b822b06ba177434c860d062514ee32781e30e0e0c5429d8a4b0d36291452485a7101a19843d986b30ec2138426f84011dfa117c7b34efd948a271c14281e31d270a2c70c453b8cfe14ea383c8891202078c383853b149237941af832f138e0d347264e5f948a271c142896d05160cb47014e0988d212f26f2c65704560d742ee830b0c1a1a62406c64f03c6195c115835d0bba1a643068647061628b418a84611df91d3e3e187608a77078c3838a490a76193c525874f0ec21acc3d984c10ae63cb4330474f8c9e138426f857d1e951c1e32781e30d36292c52285c309821f14354876309c210042018a15089e287a260c1e309811a1e32686868e0b173c34346ad8c9616d419682810cc20e14337c7b50f6e1c9a29dc64b0f821f1435986a90f661d8c27084df0aee17b432d413381fa04ca268c34f1cbd13061a78686895b18b424a43c588d611b4013428f8cae0d7c34c41e3946e0a3c52584f3145a13d450f81e312da08ac4e3828106a21744326859b0b2e087431e87051d250a3e0f1822b045a165c32b8e09138e25b440686990c8a29040f781db05020d346eb828b851e01c414541e383c60f14525865712020d7c34c86970c1a1a6c1a1830a83c7078c51683c51496176c50f84f1146d078e48083c51496191c32b835f0d32175452085dd138e1a540f181db069a14046f243c58c9a3ca450f83c50bae177c5208a45138e18e414281db06b23c7a1e2c9011e52287c1e2844f14290f1632b86ad1e420c4c1858f71145a3ca450f84ad02ca058c51b84d1101220347a485a10b4605743268401078a113425d80bf099e271c5228a270ba20a1422f84e31e6a1d821e2c6ad1e423dc45168f29143e12b440686570626058c0b288090792009c1e2830b09a23d242298445148a068438381ad04fa06f4260807a89a320244068f490b42168c0c88129089a0f141e483cd096e12d422980271482186c03d861d0cde077c52489c706b23dba256c6ad1e423ca450f8f71145a240421f84ac83bf077c13e44ad9012203432b831302c6102c2cc8595095a12ec0c8812908a2114c522807b0e0e09f40de84c1938e083c1ac8705050a375a25dc4c10c1612ea256ca370cae0c4c404880d02c6102c1fd815d0c9a131426984d1099e289c22f84e30ec21d8c35986a90e9e1f147b9853b095a3cc405f89c71eeb1744326863d06b21a0a7b9c6490966290479880bf138e0d647b44f318a12068229dca3708be101450a8599101a202430d861d08f60e7c2298a3d00f6072429d81bc9e43203440482a3054a3cc42058f209e633c844808f310c323dc451682a505461834356880d1012059401383c91dc6130c0c88f73089a271c0f185d709f60d6452081db1bc93cc67b88a2d054a0a8c356880d10122404798802707923b8c7ba80bf138e0d6430b84470a0e1c1452287071bcd3dd6284819e9e631ab44808f71145a185c40680bd069e3dcc79889c69ee70a8c2ef8719089a09f410483cd03d5102e206840b004d3dc62798a369edf193432d8f6d9df23da632686390b921a0a798c63d0ba2193432b86830f821acc3c98f310bae2914520828503b63c7a2a3c5150a8d3cc65228f31050a179a382c1d903b63da452046ad92020d141ad89c70ba218f47948a1f0c9a1a0c3e486ad0e0a28dc2798a2d12da087c140825503b2076c5208f6b8a32175c7b4c3cd0c92155a7b3ca2709ce28527b2c35d0d2514ee2cc8079041a081c29d4f638a3214740f442ef85de1a027b0c6b30f12161a3c5c58704aa) (ReplayFast.packedGroup 6 0x174c12d40a38056028a24dc65109350bbe32682ee8f63193c78247af8c963afa3d6c64b1d4d023e021808e881b005c20647ab88023b120b5c65102d51ea63258f088f4f192c74d47a18c9a3a32120c5b704811e6e27a8eaa8f3305fc62542998ca20a623c8c03d1dd5098602382608f1f19347cf47878b8e3c2a0efc22903bd0bfe1a982fe8f0b054c76442fb8ca20bea292c5130a490436016810c838b00bc0e241c3805e070a1d0c03107410e8e01883a2814300ac050409d8056027204fc02b013d048e01e8122822300b408840b1807602c205bc03b016d02d601d80b483bb00fc0ee4113805a044a1d2c0310749043e016810e8ef7194474a43bf80820efa1e0c04107810ef602083bc878701041e146858c9a1a122a2c5150a891bde3db86f68ee71edc3b946b78f861ada3b8c7c30ef51c363e1870c8d4b1e4435247338f221cca376c7910dd91b0e3c886c28e771e443c246cb8f221b2a396c7910e751a8e3d586a28da31eac36847158e5a1c5237fc72d0dfd1d563b887548e8f1dc43a347758f363c623b7c79b0f310e363d6838c8e131eb438447518f5a1d4239ac7ad0ee91c8e39187348ebf1c8c3af473f8e461cfa397c76f0f0d1a863d886a08d3f1ebc34f46ef8f5e1bba2fec7a90bf91af63d385fc8d6f1e842fe45878f1e161a1c6c72f0719017635e805c8d6b1adc02e46a78d6a0172007c6a7001d1a96352800e8d471a8c00746a18d42003a7a6c5c10a2a3d32382c64d0e090bde32882f685f3194417c42fd8ca20bf232dc64b0cb5198632586608d13193434444e18c9e1382272c64f09c9137632784dc89bf193c26f44e38c9e138a294c5130a5114ae289852a866316dc198439380920e4a796c0431e593c7e2ee8f1e9d2719547494fc381c60292743c6531d0d3bc60248ef08e33177c38c4133808a04ca79fc6531e7d3d162e78f449dcf195c7734edd840e3b72769c0351da53b7e1068ede9daf00d476b4fc1810e02920f3c04703cd07a602381e883d7011c0f541ef808e07ba1e9c04907a50f5e02483d687a301241e843cf80920f3a1eac04907a91a5632a86948d27195434946978caa1a5a348c6550d211a6632a869883db011c0f641d1806e0742189c657062519e63298678815300cc05441bd8a3a06f208ec0350239046e01a811a823300d408c40c580860312064c0430191155e28c85569d7700d475d412f808a04ba098c0450261031e02180c68183010c06040c38086030a053c033014d02ae01980aa825b0114096411f806a047a29cc5170a7114f628b853c8aab14642aa45538a32154a0e7c037039d075e01b81d683a700dc0e941d5806e07521d8c03907610ebe01c83ae876b00e41da43b380720eca185c65706150c3632b830c861f195c18743118cae0c42751c64b1d4514fe28b853e8cfb194c33e46778ca619da33ac6530ce93d8e0238f628d3f1a7c007409183b62512047c0c1011e02442d04fbf940a0a145a04fbd8b3608bc116861b1f7711bc23880269f7337546f582db1a693ede6d58e2d06fa381a1c9c43f07260f427dac043008e09da7d9c5b1038208f27c4c0490975103600f840d1f11342e6438d0b02fa36ba7d8c17102fa313a7d7c15b05d53eb668b817d19213eae00b801902cd1c5e28a85cd0c82076c2a246b38d661c5a7d4cf2504a93e9e30f85ad0cbb192c32e46fb8f361bea7d2c4031d213a2e6a78cdb02ee31521c1ce8b07053e8e1128f4a8cbf192c32f4299844a0a627d0cce918c205dc6ac4f9f88c213cc26f474d8f361d326a8c4f30d01315e6258c5702ee3542625c17102fa312a6eec7bf0e560e02293c1c10a4d1dde1728ddc8c4f1e347cc45278b62144c3138325052e0b9429382ab0eee1e6c3854f9d84420c647a54f9b8eea1eb437c4f9185023e427ccc29705ca0b7a7cbcef70e393af675e85fc9f2b07cc5e84f8b9f160172051c05d1f16028a7c9ceb70e493e4610f82549f1f1e6c3bb40b3807602ca35cc7ab0d7201727bfc05d1efe070a7c6c7750f5a1ee2130c26103d11b5e3d786d69e6b1e043b347a38f6e1e8c2fe46db83563cd436d46cf8f621b3a7c5cf850d6d3bae07781228d7f3bac35f4f8987a611327c3c7c70e231eb4388496f864e0cac4b747a58f5a1e942fe46e38dc61b163d786c49e6b1eac3734ac5958a3cd457e4ac589e613dc5624f858f621afa7c1c0e700f53e06074807a9eff1bac35b4f7d9d3a1c3a7bdc4cd0d77017435d875c9ef3010c13e4f6781be01ea7b2ce8b07011da60ad807a82d718ec279846109be1da43b8871f0f960bec2bf868882d305ac00d81689e6b13d455e4f099d2218842bb865a89370bec39084e48927124c301849a94830e541c78490947b0a9415184068f1319542ee8f648e431c84396876a8eaf195432285d50d2510e63298f0883c710e40f18a0a8b1b1eb43ab4439946e3d9c52485bd142a10044b682210b7228f42898a450ca210e42d1858d0b121e242ad8a411e6a28b41778a4b0c8a1a4279acf67149229142dc8a3d0f12156c52085590b7a10e42c6858b0b1220247498649149615542a982cd079a0f2c1e38a1f076213d4786ce6b0a4237423c4cf67149216f450a840112da08842dc8a3d0a26291432884390b4616342c48f0d145a3a4c52585c30b0e1e243e187930bc13c367b38a490b7a2854200896d0442))) (q (q (ReplayFast.packedGroup 6 0x1544871812f025a0f1c0c68cb7096e401465a837119661f3c7c15079807e32ac0208cbb16f62de483c8023004203fc0f584b500f20f4a83cc14b007e32ac0208cbb16f62de4097812d096a06340dd8cb703d612de104820b19660dc465a4395807e32ac0208cbb16f62de477784b5225a154487183950c3512d625a84b70c353bbe01f8cab226206ec777907919693bbe1be837319663bbc65b51318412082c659837d196944be37286cf021944b601f8cab008232ec3e18cb91d8e3b7c654853d1982210e29088429da301dc03a8ed0a257082c0f5512981ea052409751278292053464e82a9196944960db81ce9d2b18b474a5123854608b418551218a7e084c29b511f82aa3b5a88ec0db1f9d446e02280430345446628c86492085445e24b8431092940ee19c903aa08711a4821511589ca1abc3e58f44a227176c14751119c1e0dbc701510f80de04b21e6c3cd0c9212e26a8c63b1aa113b62768e86a21b1f043e68ef49d4b18c4752510b8ab617047a75109850e08f27a7c5ab1e9d441e1438e1ca20b3d8437a46bd8eea1af27c7cf8f0ecd1de63a38778a2073e4c1c0479d8e8e1e72880c287070143fe26e86af0f960d3c34250fd8d3610e287dc60d058943e615f8492a1ef0a7475882c502a6046a87ac5a7200543ce3068310a1e314cc24b47738ee61e52877ce891de914962ad8524a1db150c73f50eb863a1982874c6210cb5439e010801b024e41d2872c12f21c7040407f861aa1c3021406c80a4a1bf11e40778110a1bb0a8c1168310a1b7054408d400181a600ac09f81130da61b0c7908001013d43660a6820b05e11bce2a181dd07861cfc379452d87e611042d0852d084a0ec2257c54b095e0f4a86bc0d3005600f407786b50d9e43560be810ea1a703c40b8810ea1a318cc29f50cf8e7e1b7a866c47907120e82865c5d50d313626122828a9a6336846c48d30a09701d48254d8985b63622864c2151d0a0bca863c5ff0c161252862c285050e2582861c5dd06c21a5a860c423092942fe2ad8b08a17b0fe42b750bb82b60bca85cc6d70f21423e2d3908ea16f0f7c35c50b580f20a42859c5a70c460ca432e441f883e10b42d0447f88fe121c30d50b1826e03bc08786d1016542be21380e5003e029a368c6d10d9142b629983b2a157040c30d50a988a60f3a853c53103a5429610381e6a14711141ea50a1896204ba84fc54b0ad9427607b811aa13703c40bb810ea133021c053452f8a5e15c284bc09302cd425603f80b3013e1b1e7c286c6a127021406c80c28d073a2475b86828e4f1c9c3928e9d1d121a0a848cef51d3e0bda847cf2f0cb5423610881d0a1170d9405f8366a113118422e8ae6a10f17d417b508582a60adc17a5083810602ca840c153059541fe6048bcd0a86305283ec07700f20bca838c07120e141ee038806f05e941e60a682f2a0ef41dc4dc831d12e941de196831914f541d67dd84bca0e7183430c84bca0e301bc179506f80ee0bca3e1c3e70f85070e0da81c2a0db0c5c192832710dd41ae19b90698b6a1982833c155023d419677c8660a0c70a94188506181c202aa82fc14b026141760438166a0b702340b3505981b202aa82ac32720a9415e3178339053a19dc2c88310a0ab1c24829c62905ca0a5c828c10b0559413e1ae822b0f12183418950338b5e40ca826c6c30da5412e037829088e708ac1894395872a11ca824c4010831411e2d98660a07b0cbc81e50458b2e0c4a821c6350c3541062eb8649079a154a81fc3f90ae140f6310865ea07718bc33b50398af2197281bc6330c3540962d99024a06b17741ae8698a0670e7c2954fbd9f7a0c42805c6950d2e183480550318b021372817c085004d40b63208b3693f317444fc502b8646057c0b547238c461c8a814c1490259409e0ed8254a04b16d44be478d8f1a0b7a811c5150c821e92810c29d0619312e2e98c4aa03f08bc187501d8ab2155280dc3350c46197a80cc62115dd405e35b87b2a02b1ae4364501385360be2808c14f0261403e10581eca01b156429c500b8b2e0c2a804c495092618c41d8500788d21252802c15705e5400e1978660a0030a741634fff860605a27fec6470d313fee0a5812c9ff30ce433e4ff78632088417d4ff58f8a1aa432d4ff38b5a187c32d4ff1811202927f7c4e91cf91ea622f87a89fdb19142ea86909fd316d4196865c9d2f18a43d247a98c421ea474b84dd0f8a3fa27f5ce8909ba3fa62be86809fcf3be432e4fe59ee20be23a9c7450ea53f8e2758f089fc3175432285570aa608342b84fdf8b5a3d727eec46909213f6e1d884909fb3054c1754fd7856204627eacf5909b91c8e19a865c80bb0e84391805c9fa716e431586749fa308ac13e4f0b8b723c2a7e7c08d01813f3610882f29f9708642b74fc989d21252114c27904f608a40f54fc782a604627e2c22b0615032604680c89f3f3ba408c4f2d9df619723d4cf590d521ea278cc6310a6d3c2e31585369e1316f433a4f05811a3cb2775c08d01853b262ee8e928eab177434b447b8a4a11ec3aa87789d8b16cc32d4ebf8b7618c41d685369d5716e421c4ea79df6196a063c0df018d3a6e2ed8e929d2b16f427686749d23100426e41d7841e075a746c40309b91d2e10b856e8b1b176c34844ab8e9616342554c4b843e1dd23e1c38f07a51ede2008e9084b7) (ReplayFast.packedGroup 6 0x1f3c6ea518f85da180c2ff8bd917ba0abc3198dc303e607fc6ea82c11c0946360f890baa317016c0f88389078215041fb856ca31305dc8bc518587e60eca81fc431014d0b3616691849f03006400983ef1f010b361028e0503e200840fb8dd503d6153c6fe802303fa370c5ec8bdd0a9a438c1668635215a37ec1c482a70a8203d4679805b00b203b481f8dff08f2044436687370782461e2508e02a07f07f46e182051c0a2f645ee81f1004207dc6ea81eb0a9a438c298903ea30b37ac0a681f105e545be8b78caca30703840525181814e31a28bfc1eb1ba945f623a8479075e37ea8bdc38f07ce0eba8bcc081013d45de32391508db704e436d8122a2eb086403d51738b1e11328b8c07f019a02ca8b7c26f1bf145b68708caca2d703f40975169886e11146fe838909520ef28b3c5071c0d45962ed8696a2c7002c04f516183ee07cc6f582b91b8542de02090b6a2bf004c00c807a8023004400b807a85773ba408d42af85760abc30d515d87220ec202ec041071201722aac5d70aa9434e09f90d2a2b704140b65159856e3b4a045c089011616828abc533076142b61f990aca24b081c8925139805a44e21dfc3890a860efa8aac4e922a718b433c44478066038403d44418882111c2d051518bb61a6214cc31706920a62341c34b04421a0a7b2c63d069e0b947b28ef4899b176c266869684d7097c13585a0a29f0f640398731219a1044053514d894e048a121c0f105520432050c235014108ee11d857904850b3629882cca2970f541eb80732293007c062514783e606d40e251458432084429c514380de01cc26c514183563bb408742f5857a0bd289fc0eb1d8144f601883e11e4112361f78423091a0eba615c08301611e663cc8c2b02ea30ca89dc4a717293e560468f4897432ff40ba8ba097772eec7ca8bc0a2733c84369810ea26f036404280c0a26b42e4353512da25a2fac1bd8bd4a25b0de41be8bd8a17f145c28c8b0b217e2c0a893c14901ea046a5bdcba516f62ea286cc3610d312eae5d48bab06ee2e9a837c5190a2e0864837856ca1af10ac053508185da42041794bbb83fe07e45dd4f7f836a3dfa401c2b91005428610a82f29f2702140624f8785960bb25e8cf8717ca07d45e84f87840607e45e24f838dba048a5bec139027e2e3c0268b7c9e1f143428186749ddf052c0c681b09da3054408f4cbd8a2e14645778cbb95d6156c5764cb981ee047235fc1730d7d01360a4804c8d7f034c040809d0d7e06aa401c5170a3a200a65bc66d183532d600d80a6995704e40914ca9808200f45c64ca78c12185425e4ca18a2e14642b3447b8b5e0e7c23d4c9d980e11e460b4c138a2e146c24183b28c4f19041a6871703b6189a606c42317270fbc1d84b7b85b62e125bcc2e5146d215e45e88c70ab6230a424c153023d210e3e2882f9d3a0be240acb6102fa2dfa405cbb317e20df45f148038422074a3adc13f03f2435a35dcbb917ea0df45f44535981a304c2538b92899b0654226448f890a419a1e3c62b0cf90e561a38f9d1f260e12160c3ed1e1d000e01e80031941014635d84c6809f16242c88278800b0f741c4847907821324396875c8007000c28f803f19562de45bd804119760b042a8800521c6153c660854100a2013c2b1873b0eba0e541e3812e8007000c01f8cab21b232d45bc8b7b008232ec1608551000a438c1668ca91016449c1548119193900160208cbb007e32ac160854f1982000c002863121b20b3465a848f19510b0601f8cab008232ec5bd8b79058207ac01081bb099a12d4768812e899b010465d803f19560b047638ca90006001431890d9196a123c66083ed0ad9123e31888431972202c24782a9193912de0a790a0858300fc6558ec7195200fc655820b196a01d4001880b05523274026c0f50231000e002803f1956010465d812116f62de431a8003096a0a540dd829d009a07bc764881510ae212431e835505c23e1c7b4404d808232ec0018fed16f22dec0028635096a3bbc65384b7196e0d3c42b4003800a0a9c23a8003009a0b0408b83c7193a1d6c367811085830b040028635007e32ac0208cbb16f62de47c143c7800a11d40268051029e133465e4395800a11d40208cbb009a014424e84b1099232f2160c00500f201dc0398635078d00161ca8041197620bc2588cbd225a0b0464e800519720e3c89886330a6900161608c9d008232ec41784b1197a127401f8cab08f244d440180050a3e0b3465482a921b232d289ac479093a000c0268051054e044475dc6d50ebe131a160d12d008232ec1ca803f19563aec1608633195244c465c884319823c3e1068f0ea2630e3c1d9512d80820fa465d4005800a013402884c7074641e6399875c905f010465d9079197a20bc03b83e7025e32e407a912d193920be83c8cbd008232ec898812f029232744178479197232fc1c7913388460eba898c395004603d464e85350c660ecc65c912d88f220ba29ac395007e32ac86c8cb5105e202c23c82a9197232a429a83b2a0f3010465d814f07d613627c1c12f0046438c2a883d28f9f15440f544b782960634098812d01fe12d21e3c03f1956010465d8b7b16f20f1c0f58021037612d409743c7807e32ac0208cbb008a2dec5bc855121c604bc3e783c700f50e561ca8ca7029600fc6558041197601145bd8b7920f2)) (q (ReplayFast.packedGroup 6 0x37ea004ccf30a6231a42a7809919e603b400c80130046043c00480cb01a603346c58cad07ee3ebc03d8dff02960e346fe84451db608e21c6c5511a6908e600c801300461114081d0e7079d0026634854f013203b4679810f0da61b0c36686d7095e00046e1802d000a006c00c80130042008c5eb8bd917ba44e41ec80090822016c1f083dd1bf637f41d783c51dbe438c30d8d350206357c89780811baa02740da82390d4a0ffc20a8743071a118c0914edf97b22f74306854b07a60f4425a8437088a34d4656807f21610e7620883d90a3e0e741d88dfa801312bc076800522720f6408786d30dda1b0c00c801317b22f7404f8009010201fc6af8cad01fa04140818d350c363b7c6ff80df00f6056c6f582a9038a147c2b84edf81da001489c83d9021e008c2a88dfd088a3b6e2a583d08a9f33cc011847522ce37fc23c8dfb1c020fcc899409999e602642a78e011db613fc6ff4edb87ee008c23c917d084637ea760c4311c0103ee1fc80fa8a9f006c6c5854982fa14ce63480e501490e6e23c917d086237ea04cc0011b8633cc00d83f7055e34d404c8d8b02e205f46af8c691c02459c6ff839b0a660f846fd8423015114ce09b803d005a00140768f210da6044415382a9088f0bb46f5439b8196070e215909881330fdc76f8cf300020fdc1578d35073631a47008137007a370c00280ed004205640ab8dff1bd60b0c15481110da61bb404c81c31baa15448978dfc8133001404c809b227a37ec2118a148737006c8c142af803203f46af817102ee362c634814b088d0006679801b055e34d407e8d5f0002362c299839b02ee31a470080e121ad14ce0118475215a37ec23c8dff09fe38021cdccf3055e34d429884af0002362c0a5839b000a03b400c80132272032c76045318282016a257c0210a6100061cd82af1a6a03f46af810119e60014010802302e212bc6fd83f3215a14cc8ab916708ea074c20882a70c6a000488b8c68895f33cc1578d3501fa357c0b8813f0736001407680190026008425783f700f6053c6ff84790a6244e406980cf22da31a2298c041007e37f48978dd4895f33cc1578d350736032c07e8d5f02e204fc00280ed01be32b401d9139074711e402d439b855e34d40118bd917ba0f641738dfd0a9237ec1f08dff029e12c4854915e855f33cc076801300462f645ee8121074637f41f685491bf60abc1f08dff1f5e362c1cd8ecd02b612bc65684450a9e0f42257c3e11bfe004c076802307da3ebc6c5839b1d9a3b6c36e86cb095e015c0108bd917ba14c421b90831abe041408181cf206e0742298c0131d9a0fb401185308737015c09b80df01ca32b4634817d00fe0e6c7ecc6e503550e6e0be80571f0a1b3c04f839b21a93ebe0ac8edf81d2457a157d167055d3b6e0ac8d8b02b61cc607681211956127476f8fb88a63134c1e742af804237fc0e782af0a62147c6798bdd17b20e8c6fe85491bf611e409b803d005a001400d8013054e0a8486f82c70da61ccc79083a50196104476680a702ae31a40698d8a855f2f745ec83a31bfa15246fd83ed19e604dc01e8121005a001401081d3054e0a8486f86d31e420abc76d854f8a9e3ee2157c01301963b3401081d307da008c5ec8bdd02ae362c2b680cf0a9632b4157844508e20f3a2a4c3ed003600640098021004642b429983c503a60a8431a909f0c350e8e679801b0032004c010802305ce459c6ff83a31bf60fcc856853322ae0f140e9863521810e8e09b80ed00420e2423c855121be0a9c0e9851f07461524398455181da1b342a4c6d722990bc6090801900260084065807b02b605646f58fb91b160b5c0f380cf22dd0b9e1ee805a859b10ac70042bda19e0f02002c00505ce37aa07dc159088d01662a4856e800b03ec70281ff1b8600840f881cf03e2008407d8e0503f237540f581ff1b860064009801b000a0f1423a805901da2f645ee82a7022a0abc6798551022237f4366805b0dae0b3469a805901da453207dc0190026008400d8005078a07c40118bd917ba0af467980fb1bfa0fb48978dd503e6370c1788635055e152c25790f10ad90bc67d781d3214e43c215ec1151fb103ee07d82a705d903ee0028475059a34d402c80ed02221b3436b9167229a37fa02dd1671bfd00161668d3503e2008c1788dfd05da0a9c150800501f633cc15e82cb215a37ec8c7838900b601648b190df08f2147c369873307450af607d8cf3000a0bb415382f11bfa0b3469a81f1004618cc8c28dfb22c6463a07dc00505da0a840f8802117b22f7407d82bd22c2186c6ea854d03d5458e253805921be1b3439b918a800b008417881f11c0a07e46ea81eb0a820bb416681ff1b860ae46798dfd1a6a458c6fd8005231f42ec6ff400580b2129c002516383e20bcc01082f103e238140fc8dd503d6150417682cd03fe370c15c8cf3054e37f469a805b00b20154076802300ee01bc0ad8157075e37fc6c58411094e4634634817d021a1b3436987370d86458c1e0518d8036029283cd079098d44be2a781ea85e3016402a81f101da00845ec8bdd231a37fc8c782f119e640141768d8b054e0a8416591911c0a07e46ea81eb0aa2186c0828d5f02e244bc0d55191859a34d402c80ed004642b46fd90df0d9a1b5c65582cd1a6a1f3e2528e0285e307c40108bd917ba054c77482f122c2) (ReplayFast.packedGroup 6 0x4038801b086e10ec65681250185040e2118deb047232b41d280091a6a03d467980fd1abe000408682131b8609b41218177020509b6000810d084637ac11c8cad00e2006c0208125018603042ef843700462f645ee86cd0e6e0ef41c482d51bf637e4136852c821b108c11c8cad000201c400d8041024a030c21b81d9074a002469a80f519e6001407680211c0a086c2a183c30e721cf4367872f0026043415384638ac6147c0ea4013801234d407a8cf301fa357c0bb801318d1108e11c8cad003600040388041024a030412280c3086e001410882191b8638140da86f2824b0e940048d3501ea33cc01680fd1abe00140c58d8b02e238041608d8b000201c400d80d3024908e611c80091a6a01041d280f519e600b40028423001a0ef439b86a7019e0ffa211c041074a002469a80f519e600b407e8d5f000201c4002801b08460f0c1de8543071238146fd82130432370c6f584311e421b4c12180a502ee31a2218c00100e2006c06683b88847002469a80fd1abe020c02083a501ea33cc016800100e20014076801b0e721cdc35086a70712033420fc3b91bf50e960048d3501ea14c467940098012016a1d1c3cf0aaa0f4a082c105215500263e78008871b17fc7c3410180fe0402004c00907fd0b362b382af8b763a92093c00100f2008c23c917d0a9e37ea092d0d718d10406066809e813316ec29c4013800201c48c640098012357c07b8cf3027203b400d854919561b64367810f08ea0e8c6fd800100f2008c2a783ae801303b40ae8cab0db21b74367872d001232b40098057024a040404c8dfa824b034c63481a5024200040388bd917ba006c06280c3033a09c4136841f014d04068b48e02802703b400986da8133380400080790046108c24683af19e611d48694013800201c400d801280130004038801b0012004e0b9838c801303b400440018002016a004c0cf0db5000609280091b16040465680cf000203d469a813901ee357c01e800501da008c04c8dfd1c0212346fd803107c244f435386dd0d8a004a04cc0091b16040465680cf000203d469a8139007a0014076914d0dba44f404c8dfa824b00246c58101195a033c00080f51a6a04e401e800501da0fa41fa83ef1bfa37fc6fd914d227a1b72080c0df0202040e63482cd20b1040600080f51a6a00246c5813901ee357c0698173035602646fd8031000203d469a80091b1604e401e80050dce1ba435c913d07b237fc0aa915e81330004011848d1c01004e8418123086e12741e740098002054407a8d3501da00640098021001203a47c08dff00f637ec09e83d907ee0fa47028dfd094e0e248a686dd0e5a118a000c00501da006c00c801319e600b40008e050132459c6ff83e5074a03f46af82af0202052c0748f8100f637ec1f484791bfa010402e9139082205dc8c0410199e60e9407e8d5f1b1605c415780011c0a459c6ff83e5013200b400280ed00460494634808102020fbc08186b522723e14218917c820700640098023008200ec6fe8cad088a037c1e7812700f5040615783a50202000470291671bfe0f9404c8cf3000a03b400c8013004637ec23c9139008200ec3e98dfd195a125c1f4844501be17fc081807a824b33cc1d280fd1abe362c0b882af000238148b38dff07ca026400280ed0036006400980e5073637ec23c9139008200ec6fe8cad07d2111403d812501850e6e07284ae855f0e948b38dff19e6008c15784791bf638043648d8b01a631a41f7839a8d93052c7c042af8d9237f41d280011c0a459c6ff83e5013233cc07686ef055e461c29746ef8d9237f41d280fd1abe000470291671bfe0f9404c8cf3003600841f78dfb07121bbc634914f0e6e32d4231c463078132d68b38dff0d921d768c38dfc8ddf032c06980cd2136362c65686cd0316030c39b8437230e0ef2364c0cb074a1bbc09386c88e6711d423c8dfb1c02108c8bd46ef80461bbc6c580cf195a0fa4398c445079d1bbe1d280cb02961b261f4915e874b459c6ff809919e603b469a83a50d9237ec23c87cf0ddd1b261d28d3522ce37fc04c8cf301da1f3c36486ef821e42e436646c987de3804011842322f91546790875d0995153e2118e008a5f3aec08744af80360fb2231c5410a8645fa218c411013d0e9667983a507ff362c2818e0087db109c05343b998d240fc70043a5803615221c6cc69059a029a178ccad0076405484142c19e421ba40d542398876380a07dc0e521ad02d636480b2813333cc09f81411b1637fc004c3f51f5d000667980190012000409f81411b1603ec6ff4001801202640008dc319e6006400982391bfe0fe405a80e500f502d600c80fb1b160fe4257802d000a03b4010814f02b634d46f582a9021a1b3436986c50dae1cc41b98dfd1bf23ee417881e71e4209141378cad016a0ee43c84239801212bc04c8cf3000a03b400980230472043c36686d30dde1ccc072838d08223b046fd83e1227a43341d283a11bfa147c00683ed1d9a0b042b68dd50a82077412283ff1b16033c65684451f250ffe0a581571f710e3600480e5196908e623a84791bf638041f98431075d00266798099095e31a42a7800922ce37fc0a083f701da043c36985ff000a118c1ff915f1bfe050406980cd1b1632b40a58239071a37f2231c0ed0282043c36984af000a032c1ffd13d0a5e)))) (q (q (ReplayFast.packedGroup 6 0x26ec7d488cc839316e431582651d9a44941f681c904fa02e414942659e0e09940de81c91a69079628b85d90b423d442b2829300ce017c05c827d0a9a07947a945658aca083c29c4f518a2e17642d08fb504ea44942a681e50a7e186c01c8f509fc30bb423a85b90c56145c1518cb51de228f42ec8f0714962d0c4dd828705ca37c27eac69b1f5d3ef61438df09f5f0d345034fa982160a1c67b4f93964e2b5c2788b1292c70a144b14f8181361ba22a6d1250a9a14e27bec69b12a13c1e31585b91de21d2c1f68f06947b00e411586570b420e441d78a3d1ef3011c7bc4f29a24215bc29b4059a24a01647834ef1996a01e41f981cf0a713b067608edf8d3a37947584ec19d82253a76ec5591e9d3b6e2d5823e9d9b14e429f83f30e953b0634e8343053a3b046098eb09d830d140ae8163060e0264758c34d1409026614e86330a4611d42ee8dd5206a18dc56a8e051d322cec2e58b2508ea117c20180989d3309d413e8e8501ba046c14982150591026631981d91d4a07ac0128eb11d32026403b811b1d770bcc1644eb18c6614f42ac85451e6a138a752c0750416046c1644e05839a3b1c13a8dff84fa37f606e82929bbb02fc0cf43a783960e9a6eac22b0e3212bc1048d3581d60a4a65ac53f2242073a656c63b15b9304e115835b0625161e20085870eea1f043b387aa97bb354423084f31faa1f125edc6ed0f612f6604380a896fb3d3c3e9cf610f250e8627583a08f630a743d847cf8c5e448c14e830d0f631e8c07b8eb1211a0b1a3d1c29d21ee074403a821102360b1a16fc2df04aa3bdc38947918bfe43ea3c2c22b1dcd1da631e8e891d6e3bd42bf8f4a8ebb05cc1c242c3806e01ac01a806905e60b0a39ec6ed21b91cee0ed8fa90da91ce62e18325050e3d92399c3250502087c7d9473185ca0d1c711472f85ca0d34711470f863a08947d38f711e951bce18e865d0f663adc1a5863d1e9615fc36d46ef850a3ca2376c01d0042059a374c283043e441411f46db9fce3bd236ac55b0e2d1b4e32b8fbc8553169c154448d8b4e1232128c3e104a10f6e09f914080bb0f6c02e46c988021ec2251c63d094508e62d382388d070c6434146c580d2439a361c0f520511afe10c90bc8143035405043bf87c60efa02cc20d00b10bd60a982f48d7b05145be46a782721afa34fc13f21a91a4e0669094878f053c1e3456387ee1d2a05bc339016d155632390348a9f083c0e8454b8b4e40922a4c1370f210986104826085ff194417f4533806a1e12298c1512139000e01d80028a5f0f9c898452d81b23e4a292c3f11825148e32290ca89db16f4276439387d20e4a28fc3e71de1132601b8edc895f177c05f827c89470d54886877e88c70c5c1428462893f0ca41428ddd21650aa67fa8f3685430a84154448d9fce3cda23fc17d19f9118e1a49103053110c627a84e0884715cc2bc9090883f08543b443ff841e0a4a1f6c20f039d0f1e259812e87871e8c38782de81330ebc04c83b28773039405543a58c6214f21d1c3f509b10e862de867c873b038c7e0438d8b2e167c22641c381ca070a1c5cfe10acd0bc606f80c485cf085c89f4095812a024c2d042e181ca0fb2154c29f004d09ee075845884e706dc852426d85360b847be82f684a341e41d0424d8bba0d84349424387fa105211cc2871fd23c9c2f3421b8e460a5c80b413187d20f42093c6550bba1a4430485a0824b05440d8410f8926124431a8ed6821b09ec2cb8272820714542e08f6081ff16e41e340b79dce18bc02dc5910cf9004e28d8517076500362d28524801303847e040058236446408c400180b6002469a80f519e6040c093800d0eba003424e83a5001234d407a8cf3005a03f46af800100f2001401183cf086e004c05b82f0816b1ae405a40b78046000403c800d093a1cc2009c023000201e4006849d079e002469a8e03093e128c1e98541074a03d467980ff000a03b40108445195a043470280b70422081c00983a3021e17fc36982c70e76118a05bc00d0046002469a8e030946127c08680cf1b1603f46af8083000201e424e83cf086e0e9407a8cf300ea03b46e18125041637ac09882a9031a04446fc86cd0d8a0d3405b4125800201e4011800d093a002469a80f501fe086c1c683a2821b008c0048d3501fa357c041804b000201e4006849d07a60f3c21b83a501ea33cc01680ed17b62f5c5ec8bdd041a084c10c854b1baa370c6f590e3036a0aa430e811108621b343698dfb0d8a1a7c37680b70716451c128824d05a2148c35e400da2ce37fc0068dfd001234d407a8cf30e6604346fd812522ce37fc08183a5001234d407a8cf301da14ba092c0091a6a03d467980fd1abe0004038801b02ee0ee2086c0091a6a459c6ff80f519e611e408183a501fa357c076852f02e20ffa081c1031c0a0f9402d41038046002469a8057074a03d467980fd1abe000403880ed0036083410982191baa370c6f582a922ce37fc09381110da61b0c3769147073a46241f0841e801b0b9c0048d3501ea33cc07e8d5f003600340bb8532801b002469a80f519e600040818dd5041637ac1038dc3055201041d2802d01fa357c07f807500f200140118bd917ba090c36686d30daa1cdc3768f210ebe380c08683bd001a0e240e28dfb0a3e10c41d98cad08ea049426481311bfe12cc23f410d8082) (q (ReplayFast.packedGroup 6 0xa1c0128a7d044216ac2b488cd0ca2117c0af8fd505fa17e42278ad70b8a100c3e94fd58b561c7438f876f0d5e363c2714ee99dd204727dcc025047a29f455588cd06363ee459347d38fa6179a7dec3731b213ee60af8eb30ed61f047dac34720251de63bc90489f5f0c6c1a4822502be3acc39082fa9f533d6474e8f8f89c63df62c282fa9d9b021c0b64eb382be19a271ec1890361042686882c90732042423e4df98df608fa6e1ce0101c632026c7c57d0bcd34f63a784e28e6332e4893819c867b05dc23e423d804a1a6c69e823d067a29ec5a08a49062e0bb412084630e620d845024791862e1cc211ecb4113720a1c53d82210b560c641a38f9d0e3a3adc37d8725047a0e040df82e31b1e28142ee83610d320d043c84d8f9dee1e1c0ed8b3b0baa19146afc5c71dee1dbc3c38d5f1e9d151612a8f250a89363677b876f04aa178c6afc1d9203934f634d894e97af117c20184e2872b0a1c1ca449b8806126a43dc31b063221ea0b7c01f02dd0ece22a83b282df008c0b7436d86f60db46d7494ba1c2067a49dc09b0b6e08fa04ccd05190205f46d340598b6e1dd2012c0590132009247cc1831b4d0e461c8840e91c7252c14288f8916b054c84e4869880613923c9c5c50bcd09061728a4881331a6c04c82411bca3efa120c69b0f2602646f2824101321a6c23a828b1b1a37e445a88690656238a45acdf906f237b4891816322220bb477385910b2e0a3c2ff86470f62451487b82f30572056c0a68cf51c1634dc0bf84a51169090604c869b04823efc1ae822b061d090604c8d3d06ba0d7c34d8d8f0a0a21a4145893b1296238c47c864f0b560cac2e38e031abe2f5c1208d8a9b1f026469e835d06be1a6c434828b1b1d0e9e31983a69b1f238c1958e009a7b0c3c186859717b7183434c4a4d8a460a741458e850bba40d484e85ff17b5026628080988f47076c6eb40998f460c1c181869b06860a7452685dd1a7a09fc13c8275011a148c81a85ff1d8e0264376816703d603dc10582c8813305740b180991c7934f652685dd0f460c1c181869b06860a7423a8523206a17fc7068e85213a2f6e85082c91c0a38da526c7a306061a6c1458fbf1c191f3e89381a08f47140434d8343053a11cc7df828b0d3638343c9c35f129d1ba615b8df088e70d7423943c38a2a19040ed83c284d318941cf82690cd3117c26d46659ace36740b98c7a8a6f412c51e44db8802138a012c0250d3909a67c7852a8483136c0b986e881c7038c05540258a6e016432b8475149a0094145822b048213f427586650cd209a414e8f5117b60c42134ce8521420a2c23a81c9023e26ec3d18e2317d6389c67e826908f2168471283910769090602c85370f260094526828b048218bc7a8847517b509064dd8e8504811e4e29b8059004a293414589bb04563a14188829d04833acc0e487a31c5100962808793149a11d43e7862f0f620e840128021076a43dc0df89bb1a7a23245978aa70656090269ec2871c020cac45f889b073e38523e7c475197226ec3d18e01050e291c46482ed0392042c67e47a39a7a3b323c9ca4d21ba11d43e784eb0cca14143c9829d0f460c44011801b04560ed405485650002363c19588cc9b1f26b443e8983073e363c0c08c6c8f2707543c98edf08ea26ec14380011b16357c6e1811d19e605c445f81c111191f3e52687cf053a18bc02dc05b06213b7e76f8d3d86560c9c4b84a4d8cda0ce43e78d3d06063a147598a4c9a7b233414581c908ea3a1408f8eb31efa34f474c4f7d86b638c27a9c5c70bc51f3e4dd8b43050e0bb40e48df08a6f1f3c7a9869c874f16ec29b83a70a713c1e7838d8a9de332d477883ae9eab007c7aa4f538a0203fa7a8c35b0f09353e6a7817b18a93c1e63481731abd3b7e446832510f93b36192888c9b1b36342828e0c92c7138c1fd85a08f9f1f3c19c869c8f9f01643e7896306853b0629c853d07ce0e3c2dd83ae9d5301cc03b81b0966b364467b81711ac1258e33689630606253417681c908ea2cd47428d3d023e21ac74ccd671b3a05c467f4b3585da07247de88e492c719b459a45658aca258c4db47cf8686016433687cf06b62cd61768a4d839238c23e7c66d03af0bb40e4828b16863ef44dd41c985ca292a02cc1d700b21a6c76f4059868a075c891805908ea072459a89bd0f9e08ac3c2830f149a07540e08325119e32e475447cf869a28220e4c3451f5e3f1430283a108ea1f3c0e44793948e26dc4648b2f06622a9a0ebc05903ae3a643c94eb181ca3f0274cc343068a3ac44a78e3d8456177471b829d062611d40b18523206a17fc31b8dd515aa2cec74c81d91682172c598855b1e9a3c8c3cb8f4f137138de264827504fa083c6fe479383ae1a723b8c7710f25373e13a810d0bbe3baa69ece85147b039c0d84a03842e0a4a2b2c2870502280a0ebc3390d3619b402c82ed14962d0c4dd8b33050e07041728df103ae373a2a6ce3d1a7a12a471b43ed80f207aa0e4ca4b13762ccc466833115550166760869b1efa072402c426588be138a0f2c0450086068202cc34500b21e147d74059868a448c2dc862b0a2e11d465a8ef11f5e3f1411582ed147a0c3c2ec8f0700b204340c88a4b168626ec19282871f7107267be869b0cda0ce47ea822b068a11d42dc862b0cae3f846098163023a07940e48a4b1686) (ReplayFast.packedGroup 6 0x136a880cf69166d43ee2e78a1ca1ef173c27a8688a1bf174486f50f1853641461aa9050a133342467481750302336484c8c3ca1df43a40ad850ea1d30e8c28750e782f6318286fc5cf13bd437689384bca1b3192425e50d7843e0a0c49d448d8b861232155c7090555196e2d3865a820b166c2cb8657051e191c08290969e530fdc79450d5853a0b2c07b90f689470884251509f89ea427a868c14d025d0aa62e182a8a19b3b1c13a50cb86723b9c2c8903a80b3194411083fd00b13ad62e8878f8f1e3ad46a850c18b86354204ac09502d942f628c856718411d76201875ca17317242a350b598961eea7d2cea71f4942c6191865ea15b180428b84c9058942ae04d8c74a153191c30d5027843e0a0481350a786a240da5edcbdb06251e2e28a85cd03b61e2a7abcf570f6d429605f810c9cd3346c73c84791cd1427e342909b9d6a420a84ace350cda38c2848c3b703b6151a841c4f51f4941e674f8fb4a0633d64818505188461bca81fc4f30f5140de2e88ef4a053170c2d386daa04b43bc3d94cf1865e197a623cc4719c933b6678866d19d9408e75a8e8ca03b0cac3d050178342067404680c4a02b16d419686da88df12f425d846f07a13fde6de8e4306fa3872144c20905113fd632a85dd10193f9e03990b49fc336f468d817d19293f561458e1c9f7b0d7c34a428f8c8e0a3a623c37519ed1c960c18c468e1b1c3439245538baa154a7a9c2851ea53d363238df88a7f16e429f47a3850a1e8a72bc039006e14fa397c3250e5d381632384b89bf3177486c4d5f8b6a3fa4140821f1bf21eea67ac5150b96100c3ba4a4d843e0a0449d433d8f661d3c334845f0f721d443dd8745067a41221d9c3b30869258e75b89628a770a6c310853a92c7160c2fc82f68a77117429d47cf9b52141472b47af86260c3c14e83428d1707a46f8465982ee3172121c39f0485155e32c869c8aa30f842a8442f84560d6c1874091853a304a012c0250cb21a7401280910d160d1c18e86210cbe1ee43d98eb7085e27fc2ee894906c21a642ab864708ba2c2a3c3c3fd0ee91d762e987748d17009404883470c420c742d3865d0f663adc217868b0eba0c7431085a70cba1ecc16787b90aae11744f885dd0d32191c57d475d863a18842d3865d0f660b3c75b842f13e20d8449c46b785ca4142345c621063a169c32e87b31d6e10bc3dc864b10fe177414d886706c2148c34c88c30c8e408c22e88b28aaf148c325829b20461ebc4fd86370bba1a6229dc6430f5d10be18e8fa285b3057c5eb42d384420a1c7fb82d18eba3b6a167ceb70e9e117c0af8f8e84af011c0248556812300940488a77163e117c4da86211fd2231c16787b30e9e16d432584750a462cdc81685150436291412b834d05a2252212bc9b50c423fa446382cf0a4640b432585b508be2cdc28a821b148a1ecc3a787bb1dee1bec23a894904ae0b464ff822b0e0e05745268bd70e322b3a12bc5b5065a0914140821f0b9a0a2c12b823e859f0d7c4a44257843e1ab412b81a502fa02b43e78cf483c7269414089ee8213100420b4091804a024431081090a4629d42e0823912e90426048868d0d160d1431085a70cb61eec4ba81091dee1e1c6af81db14e904264e68361121102460f18091021107a67de8e0c8213258c17285a721d21eec3b787810f661ee432c84750a4604244f88a37134e07a458e85dd04561c1c81a82870b82442c2ff85e3162e29342ac8e051c1a14e429e842f09dd042629182e50e9e169c310864b08be3d3408482d9059e408c3d289fb0b021c1c0ae84e28213117c3a782e30b4e1884325865908ea04242ee822b0e0e379429d903502ba0c141a185ff0c6e138c7f08a4d0b0216ec35b8e3705a60b248938d368213117c29182e50ea20b8c2d386210c960a2c4b089c713f60a747f0910b204627dc16886330b7604241398dd69e9b117c291874f04fe0a1c4b0896d1362177411587070a7609d47f0864102ba16ec0ec8bd71e99258e14285a721d21eec3b787a38b8e179a337c1db0f0d0246345868d06ba0d7c1a288f70b4e188432d87bb1dee23843c38d5f012114ee2ee86550e0e40d40ae860912c5078e310865908ea078c4d38fe90ad21eec3c081e9868a0d3449c89f10bba08ac38385231bca40d458e83430c6e191c2e08dd5149a2bec5618275077607642a341e38c4219bc31085a70cb61ee4384845f0c96148c0f18329052e408c156810b1185078e31085230f4607a42d3865b0f661d3c3dd878108be195423a853b0bba08ac81a87070c6e18240ae84e307f6100c2d081e30b76293413a81d91e9a2b2c38c89449e9b3d342278ac68a7718844b089fb0b8208e20f4c6210b4e196c3d9874f0f72117c3258fd50a4607a43d1829720462a844fd866902ba1c1a0f4cfd50c42169c32d87bf0e561ecc3a7864b0a461e8c7f0853b03d13f86291874f08be11d414e8fe104561c1c0ae8a4d0cd2138c2018a890e32245a7f0c74f13a627ec20086690206057410e83128f470914142834d051615a46f689b1201e1e8a7eac6210cdf0d141af856911c107a650a866902ba1c1c4e38285069a0e0418a890106be0c3a0dbc1b703d115a67f4866f0ad11b8e37181aa9f730dc41be8dae9ddb3bb40d547d3805a00c423e4569865a440211ec15f06363ed2012c23d164e08f45a18fb91376))) (q (q (ReplayFast.packedGroup 6 0x26d23bbcb370c6e27fc2e6834d03b618bc3c18547136a0a2c1408e0f1bae12a425081ef1a6e382c01083c68c5f0d343588f91136908b61168a7708b719445a19151159e1a542918699004a1a6c59b85890b7e17745778b410a2a27fc18e822506921ddc3dd87b30f0e3adc55182f708b617bc58f8b2d0b5a18ba3bbc225166e14543288fa7165a116c55185b30f0e197438e85ef05ed116e31883ad1e523afa116cb4322a22b3c75289ff0ba608b40ae86950a46009434d8b3715de2d0458f88c708060cbc271916908b617b42f98b0b0cbe133c3dd8e050f024242116c22d1d4a27fc2918699166e165c0f781db06260d3414e8a4505da1dda752cdf912913a862308e8c90d311844344e9787d20f4a575c63f15d539b622f8e9689cb0d2c279863b08c20c6c0af84e522663df270bc62d0ce9258e38e8f9c8c5f194432e87bb0f66258c3174dcb8a32145c2b641098b660422319c5a70cb90c8619085b504421c7c3de815f0cba17bc17e43538d5e1f2c3b587c1069618ca12ac3531f46076c7cb8254845b0a8c11683129663093416582c704224012581c21f05021e2a1d4c3a909312bae2e58f1a8bc719ac80685e28863100c2184a71823a32e4831449f869a127a4fdc5fb0be617b418e9050919f233c44a832f14fd27de1268037006a0b224a2c24d00d600dc01a80691d75247e14388d08f53081c75241f3807e07ca3bfc5fb09bd11ee7f6847a8ef317ec272475d9c2e14846e544d38c0617fc269812909790a2606e826305111c3e4f384f713ad1c1628385091b7d1a163a78fea8b0b0d3c75042338b0a08ca31ac34f1ed229d2319c6870d0a15fc843462f844a1d72246c4f50e090aa61cf87792065096e326829b1d7a1dfa126c25b163e1234126861d055114be2ad8944891b096c3178b2488f7159c740433d8c7a1ea212dc24d0c5e18d412d833d15e62d042e1847b162218ec2798f570a5d11ee246862f067a2d04126863515e619fc34e825b0e1e11ec297c44f155111ee22f848d0c6618d430e86030bfe0e7c23d84c5079a12e42b3852f1cd91c3e2ac855b20822cea19ec24d091a18742d6870f1fe61ecc744891f1eee2a8c1cf833d118d247e227825a8e7718ec81f470f849a18d430e8aef05530d3c154425b849a1234317863504b60934246862f0e1e2b5427a909b049a0d3c382470f8b5a3d747f98acf0afb1ecc167ce891eed096e5798fdf15610936167825b049a247c31a89290bfe00942c6425b849a24e41268635125215f4167825b11ee17742ff80250d21096e24685ad04b6087c470457d849a18bc4a7453b9e4e3b12167c951049b09345a1862f168e14ec503857d14fa0c742468fa70f660d1c466863515ea0b3c593457d8c5e2d1c31a8af5091a18743028f5118260c54593815d1f4e26ec3d9874f04ca15f411c453b849a2d0c3178b47091a169430e88cd1e4e33c2126c48d0c6618bc31a861d0bfe09346fc802515e62bbc4f185c7050a1c3c52e835f0a4632ec847425b8c96144c3ae87bb1fe50936246862f0c3a17fc126858d1f7a1a547f68691068a16fc12d8ad5159e14ec4ee425b84b627dc5028fbf14f62cec112873a93ef169429d89cd13f640e42ad87950bc114ee29d870f14e914ee2d286ef0f2e3c8c36a425b968227fc53b8b370c9616b418e8225205a076c12d8f4a891b18cc598848d065e22f2246c53b0c6a18cc57585ff091a19fc0128fbd128112363198b310c3a2ccc1a7848d165914ee59886330c3a29c418e853b166618f4878453b8c662cc4538863515d622f418e8347216214ec3d98b031d6e25047d18f4d13ed46660128fec966318cc3178b30a32f173c27a8680a32b19fc01251938ab62cc2119c233083146461f583d29d4f16cc2f985e91d4e3a428bac0e705253c9e79387a287ef0fdc8ba518f88022f728c5c5c317b91b262db809b0d9146261438792a30f100c2e78bdc9db70a1410f8eda9e2f18f478b51859eee460e1979064a3031aa4330517f88e205b27bfc69b1fc507ce0f98f7e816301fc058517d86ea38d28bdc0a901562f640719061003601bc08c8b34a2df02a45ec822f062145b600d833380de0462155cea30666070415587b8a2d311842788e8ca1f30abc1d690f8a2cf063c13b50138636404a235c49308d60ec281cc31d207142f62008774a0733a7435490391e9542e628b90bca15b185c85650b18c4242c2526c32b149923e60be88f890f70c7443d46c580c21b12819c625206518e631c90b8a2c7191c34a421b8c46086a8b0d01701ba06827d6cfad1b71154e32285528b071d943b587a50f82160c17e4f098c5e3c2276ac6911daa1a5289ec077227906e60dc81eea2af18bc7f1514f88be117457f4e578b72395a89ec06f08b13c2e1cc85591e150bde11282f68f2716a43c95013863221f27f2c31d1fca197a467c31b063a233a445c31b20250c5e18d831711150e3e1c783b0930316a44c043ab8c6a124424a83ab22791e1e2d98786a29b19442e882250ee9451e3178678a283194411085ab0ee944fe6d78181190d43de1f88498a04743dc27a9022a27b045c03d513987321262899c7c10f9a1c7c357846109e61a242be84e4a26312f4897c6490a3d449628f8496a243133c2875117a1c2066a886c4692219444623484cf21b1404e0af9012a21b133c1e6510382be) (ReplayFast.packedGroup 6 0x3d8a44ac2670515212e10190b68f0700fc0fc86b48bcb02147e14365819e035c5b642318b8617244d741d183a21a742f241d1909607441b2833914f907460e883450462166c30b85170a3a0c2c5398977069a273c44a81d50f06283a44ac5930b36185c30090ad058a1e1c13a484b868e0742400c18f036107460e885e58a2e14642b38b808adb146428e856b841207aa0e8c1d10d39049606d8124887300d428e851b011a03dc013436986060cfa0e8c1d106ca0ce428b851916fa2ccc53e89bb167a08b42d88f9d0b820a1c38e876f0bc90d960e483650a2e26b428c89b3046214740ea8bbd0ada156c2b38bf286cb072428b82310a3a07545de856d050e2f54188823113fe2fca188c56b1405074611881d117d62fdc18886010462164c2cd861706ce0d940e482c5215a1e1c8b388c6862307441188beb0392185c2cd831117d60da428c860113ee0b14163869f1d8e10e21b4c045008e22520e8c1d11dbd09265c38b950a862e320e8c6010462185c16285170a3a092403181d08493185c2cd824906d20c4428c860104620b1476385932026273c3c388c704ee09d40c7836686d3404c118861713ee166c40089cf06161a7c1b448018462185c4fb8601058e03dc7a4808d0a320b1476385930b361e1c13b44398d862252124c5190a3a09140f7824906ca10e45e4478385ca07045de42499b1209141188519154620040ed884b118a1a7c1b4878317be44741248b6e918b146428b81db16560914118859b0c2e0c44189831506d22e0c5ea8b9b05b60b945c48a43031a0ce45d389b3167e23140b98b36970714640ed828113652a8e28c851d048a07bc5e28281137522565c582db178d10e659e81db140d08c68378b810d3a2254118884d20de164c2cd82ed087200948648b7d17822f942b2827721c22d9c11a8aa3133510e628b858b0a36180421c8fe3076926d64da8bae970330845bec9ff04592d261ef83dd1829291e28b851b181926d65d28543176d2256108851d0a2e0742426c5190a3a44aa400c84d03b62002118c51d0a2e423411689ff136a41bc60288950462291c34e906f159e32dc5fe4acf8656266a523c9b50b1618045238acf09d219f2567c69d1369291e523866d0d39291e30a86010932144615b82ec846326d48378c05112a2f0430a85170c0222b4118869d0cda2b3c24c82b7111908c64da906f180a22544568bc1169208b45fe869d0a2e22fc2d28519118a170428884ed10fa226c45d823108022df244ad06f1782166c30b85170a3a180423a8b8117fa291c5679013111a22543d88310970311d45978b8108f2305427e8c1a965f0adc4244a4788ea1a7483786170b16180433e8f87116a2e842828bb6936b41bc6108c07178614844da469f82c605947a4456d965e1a7c5234217842e372a1f9c5170a3208641f9856c968732745c14b378c3e357a596cb99173608d45a84b1f8732125a585c42707612bbe2448a448297052c0d84acf90fa070445f4aa38b1613a474386150c020adc28384948ad7145c28c80730ad527fe28c89fe94ef08241494a4587e2004a4ffc9b50ab62cf24dac517166525265708ab509e22ba2463d12d17551e1e28b851d0a9d1a7e0e089b6800f001c34f478581fa3e523c1cbed17be0df45d6456b80e215aa3bec469099e18b47e4471b87ea3d9a38ace0b0f891ade2d38f5c8c5f1bdc38045f39c3a17cc73045f586860c322f9c3751b7910fe2ff8603087d17462c49172880b176c202844c84af175432282568aff100c5ee44c3866a18ca260c21f0981116e19685b506a2419481b443f808a012426143598d8612f217fc3e91dca116421f85a084db174c14d83470c86076c575877d0f063a7435887151f463cac78942599e6a2baa116c22d1291094e12c857f04a509562e68254845b231c1168a77163e057c18d826d06960bfc38f87c10d5e1f342728b0b163e057c2188acf089e2a8c7598aef221a440217fc34b05f60be42bf85fb0bea3bd47d487c484db08b453b831b163e057c5a1826d08b617fc3238fb516161c7c3e084610d5e1efc26d8aa31efe0d62136c22d14ee0c6c58f815f068a0d844ff829b05fe1c6c384826d154617445a0869b22ae3a547f18a4515de187435b45d186c227fc0af82ff0f821efc18d878684db2c7c0af82ff0f821efc38f86af044a0c6c7d7910315de17cc2308b0b0c8e1d84090826d03b62cdc7f6869b06b31e1c5a0422d963e08b41ad8359168615548618dd51616379434d8acf08c213c418a8b411d1a3bec3c34359845a0d6c1ac85d10c5e29123bbc3e908b118be33f834f05ca1a741768e348ba30d645a0863d045a0d6c58f8785118e0c544da834f0b6a1e1c7ae87bb0f662b3c37d8e890e32113c77a827f154615fc49d4359845a0d6c463835906721e121acc34f148a0bb41728327212a388a116c22d06b22d044ff8b1f1eea1f2437d8ebb0eee13d456785d1089e2a8a2e8cf750f9217443278401136a0a0410f85b70c5e1dd407f851316593aee2758aa3118e29344da477793fe17444da828b050218bc701832b118d18be18a83391eca2912116c9ff16860d7c2918b370b9a076c317876b045a191c3bb8b0a86b3231c4ff83590ba218f48128eba9d7b16d419b865c9d770cbc3c34ea58d52406a3c3c7870cc1382e7ac84309a6f05f463f47878b6a)) (q (ReplayFast.packedGroup 6 0x2e944da81b5001e1a8439f86f1077e02bc0ee41018102014c0e18bb2813f0204029801b01f62eca02bc0330a3a146c4d940538102014c28484fb1765014e3048615097a027c04088c700ae04040298b850a062e42080cbb10a06304202bc013073216642c584350a0614045dc405381aa0334040805300ae004c28b851901462da45d38baf062223141c484a7136a0f045498b010e6e0e7c3ac84c6814714342818c1c813f02045a9850316c1020602b801301a6033c04080a316960c444628b6716ae04045ae83890a86027c5a7812d16a203cc0b083c1219e32aa0b0c10116ba12a45b2412d802604045ae838908722d345b284a9057a152204fc0d3014602041888b67019e2d2c4628b5702022d742a1812d00861e1404f412d8026145c28c8037107a14845aa409f813e00d44d680a301a602040678b4b118a2d5c1888b6702022d742a180130a2e14643c38b550a4204b40cb893e825b18242c9859b0c2e145c28c8b5b062629d449f80bb0d320d5c4fa409f81a6028c5a88081019e2d2c4628b5706222d9c0808b5d0a86032c30485930b36185c28c8787025a027c5ad831314ea1a6423e412d8146034c04080cf169623145ab8b55036a004c1888b67169a03c40b8810116ba150c1c4804b00ae00c403e800f0d4a1cfc37083bf078205842788b648147033c051897716e9040622285190a3604c2051c5e50101027e0cb82670181020606b83651666021407d8be28027273c096813f005a020436380130a4a2bbc1da8411148a11d44ff8b33102a027c05181010dca1b9c0038b5910962d72080c9cf0d8e004c577852513fe20540408b33025a04fc0d540a38d8e004c2928aef076a1464227851e813f145c28c85670145001e7c286cf000e027a051c6c70026149460d408194061b1c009852515de0ed42088a4508ea273c0968b6101a6028c605810101022e7a051c6c7002614945018b6115de0ed405184110a32147c4fb84370d262dd2080c9cf0d8e004c2928a0316c2034c1f88aef076a085c60d812d027e00b4051841107be07545ba81010d823e1485b8783040a2f3c4268bf083ab1b1c009852507e2280c10b8c1b16c204b45228475139e00e402188c50f0a2f3c3ad8b908103434c826808083a703c41ed412d8d8e004c577852516fd028e36380130a4a2bbc4e78815073a1b1c009852515de2cdc4e7408182e645e2009c6c7148e020430a86010d8e0fbc009849508ea273c051802b01a605cc0c08c11173e2fec0a2843922b22dd45f8803b025a306c1f282051ef504b64e780810c2a180436383ef002612540b98b9f03022fec8ac81a5042e202a051ca0316c102066508a030a321474051807101d607ac04040a3939e0fcc0a285170a361b1c1f783b1082218543008013092a280c28c851d03a62ccc05181eb03e22d845f1812d194e1f0c5978ca9099210e443a412d939e280c28b851b0d8e0fbc1d883f30c02028c5b085191d8e290c28e81eb03e201d40f781d31666051420886150026125401c80f5135a04b403e80bb013e1f5c1d540a383a6280c040cb6117a2273c5018b3307e6051428b851b0d8e0fbc1d884110c2a180400984950072146428e802b0d72329c3e18b2f15461ad40518f85013e040403e808104923d2408a80f703aa2cb2124c04316e9074e1f98a030a2e14642b681d3008a012425f87dd0fb21f541248a0f094e157435e8b5c83a715b436383ef0026145c28d83b1140600e40e98b610d7b15b44e783f3028a145c28d86c707de0ec420886150c02004c24a85190056034c35c8ca70f862cbc55186b51f0a027c080808116ea10e45cf46b9939e034c01581450d8e00e44d6807d013e3e1460d8bcf07ca1e0a1d5c6bd1f15074e30a85170a3a07c45dd83ab03a51326015851701461ae411a86c1099245e45cc47d78a2e146401d87d70fb62ddc2ad87de8d7b0f9435e8b7690eb00ac28b86b901461b0411a810109922daa35ec5170a361b1c1f783b108221464597851f086e1a4a1f9c6c707de1af410b8be1139e1b1c1be83f317dd1af630a86010d8e0fbc00984950a2e146c1d8841114062d7c4e780d310ea3e1459f802b182a2cac597907f179a1af43c14875813e04040408b7308722e7235ecb5f0a321af453982b710062fe45df823710e92cae5018b5f167e2cbc60a8c090082273c069802b0a2e146c36383ef0762104430a86010026125401c804716da2dcc06f8439118a2e745f080810406027c59586c1009a2d241d54b6d81a600ac28c851d02021b040f58b4983e2082c53990b6967f145c28d86c707de0ec420885190a3e27dc21b869316e52cde5cf817116fd26b602289ac9667035c0698b5896572cac35a8f85013e2d82597cb4918120f946074b2b828a04e45c74b0b894e0142551c041007e2f2a539c1450287050c5f74a43805e00ac5aa46e38dc630aa507cc152276303a4fbc4450a3d11f61aa81d088bb117423e43b58c2a145c28d8601076a0ec41f88494939f1b1c4fb86c7148e273a501c6c713ff145c28d83ef16150d5e1ab81d08a6b14d44ff84a1094a2e324ffcc0909522e3a4fbca471765273e2868c1c8d8f273c601409d8d8e02724e7c501180d12fe3048615008a012425f49b3808640ba4d7cb2f0ced26b607a8f4892ef10ac1dc4439808610e2463c5190a363a5a462c20904c6) (ReplayFast.packedGroup 6 0x8b434186f5072914a6199877322150cce2d28332801b18940064525835a06bc03d451b862a08ea264c02b00624122199c02f0062156c29442af805600c401683ad055e322c68682bf196a007401083330149131e22f87d28987198477d9168897f16b47d38f8d005e00c430f852a883310043308f43083112ae31f83bb0b9613c42018461095610f200ac0150e3512de00a869e874f00541d342a1802a0a82173c01505cd12c600a86d288fb005483a4477802a3eea205c0150815101e00a8406878b00541e24463802a3d2221cc0151db1009e00a802680f7005403d441f827a2c2a209c6152272004a1fbc65521510fce2d9853a87cf193c736400781a6001a0f9c02f03e5090e2d78242846715e411942ab8c460aaa1edc24d0f510ede2d283b683a705c40e943cf8c46130a1e0c67f23310aa62d782a884d316bc13440c381be030a04ec3eb01390efe1269000858b093416242cb849a0b2a163c24d058d0b4e18f82d2877b09343d8421b8c96086a1dbc5c10ddd0ed612690d4872b16ac88441e99f7207a21c7c34f0ed10176018805c801704dc07784a900163e0a059c32f01650e2619c80fe85d703f48878fce85930d041a18305058709341644055802a0fda025c155009601520e9c0cf03a50af606786e281670ca4196886c80171b2c39680b300160ef20a9c1531fad030e22280c28533195c14e9118852301cc038856e84cb02fc2ef835b1fa1096e3108ae484ab11641f78492849f34240be8c848493007c011816c846b08d46d983711b4108d61be917c83ff04f409141d59c3a038c64a41c18e3e1f0435787bf09c615dc33041ab91161c8426d409d896212dc01183d2806718847968264802b027400a8033071104068c08794813b092400a406b843e0c7c49d86b31f45019e6588e11049e376a00ac067002a2152033c09d0ffa019c034c2850459019e0808033013a01a4033806b052206ac3ff884f03820bac172834d1bda0d7c2318816838300cc3f881ab845a02743fe810121661eec3b785a70f450406019809d101e1fec402834d04b60af42b487f4815f1184271406d82fa05c46244039844a095201bc1db15d500ce0578841013a1ff43f18513045a1694080882d00d601b40578571013a019c01b8039051a1fe41418033103e13ac70d8e150a423722019c03300720752080c5c71076193c3f181011d2a455440f831508023e043fc41618c9e161a080c0150d36215201ac5b102c100561da8f75002a02bc42083b50f921bec01a88130ff21ccc4048339058500d611683b5050a00540578841013a019c0358291006e00e42d287c90ede3d4c3ae87cd0e561f1474e86fb0a260d441128299229a202416187f9062a19ac11f82d30069032e0bb8d62802b0054429403587f600cc01c866d086a1f4420981c0802b005411a40298f663a247ba401588ea00d40198029002a00dc01c806b00da0e3c06583950356124c08083b7055e15c422785070e0a0f3c7408dd1192e3474735813f1ce607fc069805c876f0e3c40f41ab81960e541c7822d0b86139c3e8881b103206ac31d832f1d1d032e1c780cb09ce207a065c24d01960edc4048ea30ff104060d5844f02010ede3d98e89045a170c41a8d5110750e3e11683b7071e187432d438f845a170c1c7839510690ede3d98e89013a3dd43fe43b5813a1ff212dc623101108de21d8692838300cc01b80391b8e31b470a82370cda37ea096c27f0e31027604e81c1025a08d641686210ff23fa43df872b0f721c2419685b50c9a01a403582f30c7a1bcc1a78813202a09242bd8809057a0a5c15683810f4a09fc23b823483831fe442983b704b607040968035006e20b419283b50fc6042c676425b8a2604b404e882d101218941618339062a204c110883b08be18f412d43b7815e21021dac82d006a00dc1da8cea846b00cc01b80391b9a31e411a8dee876b042c3f14395806a00e423484cf092d04b6096809d0c9a00d401c839509d220ec42984011ebe16cc41383b5106a11a4267910d092e211c2ff861d0a2a17247b784b91d8a0d141db87bb0f021dd431c821d03b212bc3f643b5a31e170c1164395819620d4096839501390eae2e1918e872b08b42e1838fa31e20ea096c09d006a00dc01c806b00da207c15784e71082124c0658507089e15c40808f0d1d01040633f81010259092614e8944813b027442a87ed006a00e48618df90bfe182c12484fd092d0e261a082c286cb338c62d81771aa50d5e2d38660862f13f434842bd85ca2022133c31d062d092601a8039042f17fc305849883e318842d38fa483bb339432c8d5483ab0e7c04d8c6c836b0c641ca409d813a2152058cc3319be05cc668409d813a430c3f6409d804a20b203fc07f019a027405841ab903213cc40d41618a263d8437a8fb2825b20c427b88248203040427984f11051040641b84f51045032e01a8039099e124a057c62b1cad028e02380430b3e165413e409f87ce0e3a041c163054a304a02bc0df07d211148a483d080ab419c12682ba80a7194c32b833e80971204245861a801f02040078b8500a6012c215906080972e44007c0a3010204045cb80f3013e02045cb80530066032c28b851d00ae2da40688083174e153c1888ba30ada003c02488c707d2329c20f8b7a801f004c0408baf07122edc02580550062))))) (q (q (q (ReplayFast.packedGroup 6 0x32521c5c3f90ade0e2c3ed86d700c608340de83a889573f8425542a382ca0a8c01342cd9d7e104a109c3f90fb615bc10982cc903f201c433481d90f621bc1968892903705c40bf8d7080db01b474548199b2e0dcc6fb48178b82171c479471b81ae1c6a40ac17d18a5204e836832b12c920466a28d3305aa350a407c1391f6e365c1bc8df690171f446de46cb9b7a39640ba8d7c8827104c73f42bd997e38746be8285057912ae42e886110be12ac43141dd8d960772404c37d1c85201e68d8dbd02e235f2402c7af06811fce70087f31b211ffe40287ff1862060467948059b1631540c18cda8fff05f40bf8c688fc31f8469c47fd853a45ba373c6e703351ee63dc87d18fa232040b98d6c8fa305d43e841bb9d8e06ec16147fb8f060b0a3fccd1902fa324a372c6e51b211f5e01e8d4680db1f5c036817318611fde04c8866800f001c7ec47f5845e0312372cc7102fa33da152d123054a1b923f9c18118e11fc618183408fdb0dc470047e382f23552150c2a1058d1e4652e8791144d1f866f882db1bb11f7e01288aa8fbb055484e46cd807a1b323ecc0790fb11f6e1fc856f0fb301d426c47259fce412c26c46cf86ea38c2365cfb119aa05cc61c40b18d9e02c4365872519991f5e0368cce8fab0ca444947d380960acc3c247d18302313a3dccda718ba05ec6aa47b1988a05f4664470584ce1c14197832911011eb60be8c8c8f53021c1e2c0f702d90ea61e283a881331ea404c818102fe30e23d4cce511f231723d2c35f03411e6632a814f21c90fae1f583d48f0b05547cf47838a461774866477584920ec23b9c08722b5040608085e68ed3326c0be8c288ebb45ac0d0475b8eb60dc41be8db08eb7383c1b98d928eb3177413c43a98c620ea401342778bba09da3a8c34d1bd91d260a7916a8e8f169c2d589808e83464c59d47219e2a271a382ca7514ce296c2558a6e8dff083c6ff828a8daf0fe470446cd80821c82297c02d005e00ac617405d80ba33e2209c52f128103663008412810b036404286ff212514fe142891e84d715bc2b382130a7d08a629185dd045101fe135828a80f70a1c142807e808f011c104807a8227082c17940ef827e044c36686d701de034c38240ef988231cc63784a901dd1cfe2058eb88e671ccc65180cd18a91cde1b081a08e6b083c10a82c28e67034c0678c2483a732cc6cb8cfb03a6358a396c287050a257210cc287050a255a0fdc24d04323b2c2b7413984fe3edc1bd83771b4104de09f813680bb035c6658cef1a1e344c09c81fb00b91c8601d8c9e8e37034406a8c228e0b04fc77681128dff37e4062441f807a107a09bc141026e34b237ec139028a331a379c287050a1fca378c9ab0ab626c2377cc3d0a0e30da373c14f025d07e60cb86c283eb1b9c0fc820303ea377a0fcc6e71ba607e46fa46e783ee08141008dda83cf098c10481e68dcb407c01346e390ce1b8604d88e08da725fc550866f13a51b3e05881810f310c668368881063221b2365c17902f630b2058cc5701611b1e0b981711879002e21d800a8197032c63a46c185623b4a35ec28712b117863e481578b521dbc3a284151e16178202ac15701d2015235cc0f720b91ace302861909210f960a08145028e3372028c3e5028a0142077c0ef19551a161268ff88a770cbc34287b30a751a961cf89aa8d432c141988a98837706ec0f5469f80462e4a349c58b0ce9196e2e190fa8cb3026c2d584011e063aca326c047041a01ea31fc5c70b8a17044ec463983060604673463388a6114403d46258b1e162402180490899187e3128629147d166627984f5113d15c62b88c591b46060c67045718b3205fc2b845fb9906341c0be8da88bd302fc02745ad863e16b22f2c5910b123de22d8c15f0f1d16be0af8430802300448af816c8b5b08842db816080b7093414e833900b5166e1938f648b3334dc6814595a0f23dda2c3c51f1c0915ee30d84910732004a186c17f18c10a961528163061915ce07b81668ae333840c08c348ad3170c211c2870d063cca1c7c34f0c7a0c7414d838f08461ecc875421984260864161455d8b6e3bca2a7d0f70929150e2e485c313f10a7e162829f03cd0ebe21383ae899704f41ee84a709950e0e1a783830b0914ee330865f0ae617a4747452b86be402a294c19d2116066a17cc5fb05f1146e34d90fd0b121a4217bc225063a171c14285a71b1a1c743dd82f70bde18ca103c31d098d06de10381b689933ab48b844c78b4e3c9c33044bf8c9e42f20e7c1190042073a20cc5b309910e562788e8e87130fbc199c0e508b10abe1f7845885530c741a58ef50f8a3a74354865f0bde1eb2006c00d10721f84154881d065e0ccc41584e7055e12fc41f42af806216ec31883ad055e3942199c621098e1d443dc903c855316cc197802b0062106441c400d908a2144006882b107208b4274862d005600bc01887f7050e16ac3f0832b04761be437e87350e8e0ccc824883f103a16e415780fe801b211442887f7107200ac01780310712009411682870b56003440e82a9209220fc3a48ec30dfe146a006c02b005e00c42758f3f1fa60c5441f823b1f3600321c4c22d0b9220e4015802f050e14a441f862b0a56207427583a1062a0e5411d88110df20e243a888070c52131a295c5ab005600c482482cf859e1d021cac02f0442) (q (ReplayFast.packedGroup 6 0x2741a0880b103a43147034079881a00b61e2819a803f00b4106801e805b000424285071fda007c0708107059a430c145401f800205541d1801f0002141c7f68213090a00b4166401f803e0fd4199402d803e000428390c30a5a44a4284819b0f4a1ea200fc001003e12142838fed00f2084c75f802c80f3141c7f6807907f20a4422c40798a0e00042428509003e122c24481551fda0fd422c907108261164038853d039e0afc407402d9fda104a00fc507003e162434b90c3000212147f6802d0312065403c82130b7a1fc403d90c50fe501e6283801f005a000424283f508b241c403c409d9cfe3f4c88386f080f3162434b81891fed00b6283801f0b121a5c1af8001090a3fb401682130b7a3afc28483411016215c40e8e5c805b00048948509005a066a00fc00100f2164c283848b0902195406c809d06be1a3c0c4801f0c361b04407409d8002121424485072252430c284809d0341036603c859300021204245865501de1a3c06c861b05621e12077c001090a12242839129218602740d140798a0e430c000848509123fb4348860d01de0bb483890bb201e045415c807900c6116421a859f037a101a077c5070d2e03661af801f0a0e03ba00fc0010a0e007a04ec0df005a03142048434805b0fd4241401f890a122c3ed400b884e0aba000c4fb0002007c005814f025e006c7e1401f80164044005814f0a0e0e8c000801f084e085c34a80d90f3209342278e950a123fb4262835f05da0cec3828fb6803f002c0a780010a0e0fd41d183330b1a0f1c1cd821680170004283800b003e02742198421005a139c39240e187f21d2a04ec00101c6002a00fc00100160e7400f402d8eaa0974093401f803e00b4283881e801713ec00085071fda03941fa800b07d6110c222840d089e029a005c507000203947f683f50016176c8708405081a029a005c3f50a0e000401680e5003e3fb484984590426002a016c00101c205640d8801f8a0e430c00f828b0139007e0ad850700021424016801f21860bb4179824d0fb2139c22784270a5a12643b9819a813b141c284880f0002007c04e85070a1200b47f6821321860d04124919109d6113c296800b884e002a016d0c306be00b43d2409d8a12445c000400b9a3639fc6de8e1d197e352473e8e6f07be035c005401f8002416400f800117b2066a016d1650a59007e8308001803e404400f814f0746007c0a78507025e006c7f6809d2186000410984111d7e1424273844f08ae0314016401f8a12007c283836310cd007e28390c30516007a016cfed1fc2215c660847b193208dc73a401f826a00b428485071fda000410984fb21863fb42278457018a405c00f8409011a0d7c0fa90ef101e0d042de8fd3076507d675f8e1d10ae0a1c6e08d4d19321a9c6c041358a12141c1b1402d89f614242838fed0002084c1b1844f07d61b3436b90c3098a01ec3ec90e921de07b409a81f51a6200b416082bd1c420df4723402d805a00ac377407b9d7e215c7108cc100f632621b1c4fb1fc10b1e3fc8dba857b157c46140018a0e0004163820d22ca163444a8fed07ea13ec10b87c30b1a3fb42b185ff0bb611342c7915d0a72083e1078d3484ef0fd413d420d8fb2450c149410789aa09ea000c001202213ec28480010a0e0b1c0838453103e0ec47e7410789f60b1c28385090002041c87490ef026a45944078fff100e0af46de410787ea0b1c2ed85071fda10342c6860b0c1a459427d85090002085c26b87c3089a0e348ae83f10ade1afc106838b04ee041c1b18303101d0fc62ed844d0b1e0e342c685ff22ca3fb429c8ec704ee0d8c1f88fab060618cc8a2880e87e3201c43f82851c390b1e27d85090002141c26282c687633c7c0b442c79fda12aa127c343101d07ee1a0880e82731c6c34a40ef8a12203a000c50700021f6485d850921861c947f681ed074613ec0a787e1101236f2000c4fb000100561278daa8003005407785090132141c09c819522a614ac8618fed03f6176c1fa840d02da0a2c40e90c5000107ee28383f508b209ec838880e8273430c34a91650bfe182c36340ef802a141c86181390b1a183428481d301de056c16341d385da0a2c4074139802a141c23a850909aa116413d907101be04e40e940ef858e3f34165401587e20054283916506be13a41a040158a0e0fc42c685ff1fda085c3e18015099a163c33a87f122c9005628383f11fda163410b87c30c1617fc2a791650a120d7c30685db067607ec00a8045029e04bc0cb8633004611341d8858f039a14e200ac58d0c1a182c2ff854f22ca0d7c19d81fb054e11d48618fed0336010c26b80150e6a201c1a08fd310fe215c1428d9501de33e2363c54f0d8e1d2480b80df03411b1e241819e87e313ec28383f1042e1a54348835f0b121b1c12687da8d8f141c1f88822890f3e84363881519b1120e06f845887e3142428383f109061b9c24388251fa60ce43ba48258e920fc422c80df0f4a0d02243c507090e120c41286750b121a5c1af833a904b142428386e70e92430c19d83690f4a037c80b46e789060fc42848507218620947e983b1003e008c17886e6904b141c39983409047085c34a869106be162470b833e8fb719d41a0473386be3ef438dc6970c1a411236bc71b0e650f8e0c0817f18790f7e1f183df1cc90ea66be8d1b02ee) (ReplayFast.packedGroup 6 0x60c68d45cba0960b9a0b5c10302d515263a08b4082d72d1c592831b02be05aa0d5c3470355126e0d091291a1505ae0b58b1082070aa424d844f020512be0128a5c820715242ed85cb06c2148c1978a75017e192c1168a6514a229b42d3835708c210043d981030e9e087426d8279095e057410481eb1bba068c01081ad025d172e2a4832f045a29444e690470f761bec86b89748a93113c3098323045a0d5c3d9874f1d6e15242b485ca8a9308f454e44e5868e0d560af854882d70d540b5449b8552126c2728b0f14f20d1c591815f08c206ac2278aa689cb126c53e849b119e0aa42d384e50bde2bfa272c44f09ca411c3d98eb7047a2c9a272c4e5153d126e317838f14c60d3c535832f09e6126a317c5a7230917e631d834f1e0114ee31d84f308c214ea264c9f104da2c721a9c31b06a61de426445f193f60d2c0e087a71df60be22c1c4610c76408a271c5f70be217e42c184e28a9f0cbc1c5449b8ec61ed2154c2a90a9e29ec24d83610a462c4456a8b25087a2cea24dcb110c5e126c4f989df087a27f224dc349093518be2918345093627cc24489de89370c6c1128ad5164a11840af849a8a9f153c5328613845a169c57d85ef847a3dc4801454f8a9e08b42d3832f14b2130c5364259a2d2076c12c454f845a169c191854f09860d5c3d98eb70b973e744d3454f86462b0c272c46102be070411e443d8776172c27884030c2e1d9c3a6843c872b06bc15742a985520e545348aff162a0c8c58786131d6e08f21cac39515fa2b1455e85cf14ce0d5431e854f0d110e561ca8af914c62ae4191838a872b169c1ca8a611eba294a1cac323072a0e2c57d439586462adc1aa863d02be17ba154c2a9072a2b6453f8b29091314f430b4395919e2b5c11685a709862c9a154c2a914f60c6c562835309ca2c92154c2a9072a169c2e191831aa23d1452a439594ae29ac197839485530d2c191863b2056122456085cf055112262448f008bdf169c2e18f010db61f142f7882e8c2f13c42c646138f660d5a1cac63b0b9e0e5217bc34905ed16ee2e6859a866b0a5c19a449b89e2126a2c0c7971ea50be617c8f8e875b16ec1d643358c86076c1a6878d15d5086e31183350cba086c3d985811a7917ee14e83391ea245bc2fd41d5850e07522fdc28b18d1178e8c4879d1e7916962018f1122d1167e04d8c97192219b464143ad875a18c465a43e78f8e1f1481883e68b37293431790268b331e543cf8e9d0dee1cac169458f87fa08da2c1c6510b0516360af88688ad31184881454f9d3e08f21dfc609077d152623081aa8a7b1dac3e0823c82b7056c6da452d81060462186c1830619135e6848dab02e235c21e1c29705ca0f0a26ac1dd0cda02c2266c2850b3513261a588430d0d13163e087bf06ad04d623d8134895b3eb4336817f82fe17ea205c40b1cb105fe31c8c5f02fe30ea255c75d033d12666a28e3505b6379a245cc7719fa05dc6b244898b4e419223dc47b1c560df47014485894a12846954483827e04dc671446b8c02185458f801288bb11ac25643bf8c02185c30a857a86db0db4706836f1b210a8622e8da51b5a0dac6cd416f877e05bc150448189260fbc804447b86f60de46f9445d88ba39241b98e2688bb0dbc1bc8e2e88af44a4067444d9cf235242538e6e88671184210c4032229104e3058490881736f40bf8d1a8813170c7ab440590e6221439c88a885df100417743f98ea6117209ac1351b250bbe28985a505dd0fc668e8c9702fa36fa1f5cbb502e62d8a1efc7b11a5d0f1e6bf8c9702ee34721d9c76919490ec61d88ce718be05dc6ab43b18762335c0b98c3a876305f40b88c50875f07a46ce80d783d21b3c34540d581ae364406a8c5c81af035c0698c70874b39bc8768de887470d7c8b1439b83420c0c0cd438b9eb6197c3d9874f1d121e6a1c1c2e507050dd67ba89ee82c308940b042eb85d6340201cc03915990d8e2d38f2f06ad04062d3810085e70a2c03f8eb88197032c67d42eb82fa31f2166c285007107ee7588fe08097012c30281fa8547058c15142c184123d1a15ec64f19e9054e2d4856881f303e40a942b1864e414a09fc13f0df90a461f783ae84d70644175425d8c56178a127cfe308b108de1a68b028117022c052423580821f5a10bc6010d25084e64a8d1b197e35242648548841f08d440c8e12841b167c0de840a83f7184c30b87d283eb0b5c73141cf9cc639141b88e1e82b71eb4688415994a225fc2518aaa826b367c1bb8da8824f1d6c6f98e3306ea367a08ac1150b32228427b88ae822b22dc45d84f1114d041e7c9810709ea13cc55d4107958613dc57d40ef809a0672070d12903350366142828712b5033e06780d919ca05d466a40d9819e05fc3f140cf9a0a369c0b88d6c813b35ec68b81711b7101ee6488d7b02e636e200fc0cf01a6309a000c00102aa007c1d140799b7a32540b98d7c803f141c000848500f2007c7f68fd30ace104a00fc0790002121424485071fda007c0708413041e0e9200fc509000212142838fed003e1afc7fb401f80f2142400f8001090a122428381551fda104c78c83a50c4a18cc0e68211049d01e628390c30516141c00f916506be142400084890b1a17fc7f6807907f21afc13581fa80f3141c00f916506be430c2848001090a176c8948fed07ea113c03c819520b2))) (q (q (ReplayFast.packedGroup 6 0x2774565898f0df61dbc7a7910b02d6156475f8ac6806f2bec561835f0a4627c458e89a7006e3c94271403380662d1c016821b0066096c14a829d182605741c1855315790e0e10d802d04b600cc14a829d18260574562846108420a7426f42958066096c5628295157a0e0c517429584b600cc562802d04361a748c3863b08c20d6c5108ad10b8643043c78bdd02ba10046098a8b052a0f9c1a78ab309ce398210dc03304b61a7410d8ad9168a28242e98b150c9e0a144de828b0b56087c5f385a48437437c562821b157a27b45868351050a1a1c3e487c50ede3d643c99083152e2b7c2738fd48437437c2bf821a87070c9c156421b8a7a2642019c25b005a0e0c019821b072a3d4418a8abf13462c3c266c5c5075b0a1c0804395853a304c0ae8f51062a0e548b486af0f7a3d4418a835720d226da1cac99315a60aae2da828720d21eec3d9876f0e9e363c057421b8a76153c55d4033805a0e0c1ad822b04b613343d78343016605747e29123052a086c5188abf1346100c2da8ea305ca00cc3dd82ab15c21d1458283ad15323cf4587421b9f8a0a543278461043645a435787bd0ad2190c1ca421b88c2288c4c985b50c86086a2b4d06912e1133612d854f0a76286480d87b31d120d3c79c8ab88707096c2668b1315ae13c48b486af0f7a26ec1c18a0689c70d342e69026899b14ec2a784cc8707100c32785b51d7a0e0c2f687671d1913364ea8431130d0e563de86230e4615d42fe43839d7a17ac625425b84b62c9217dc9f316521334590425b964e0bec1c18ac309c640f412d438395860cbc1c187c50d521f243b785cf045a040e7d389a702062c5a1c1c5cf1e2d0bee016869d072a0bec1c184e38b9e1ecc7448f1685f70a745428ab7065e411c31d87b31d12429c4eb835b18262f6417d834f19110e56593869d0ad215dc1a2857d0f8a1aa427183951469138e271857d8b9e3cda2bbc34f05da2de471a45699582286c311857d19e1154e38a8ac50b09137e609815d157a118456284df0d5e1f2c2c2453d8656118486f89df1aa20d4410f82810f921f143e686fb1eb21cac1c284dd0aee08fc0b9878e886318f422d425b932a096c7f44383865e41a41ab89a4855b100c17282970b0a0e0c3e387c50e123d6426e85ed055a05c421844e39d4a1f12204c50103b90f3e0128a90872b0f3c51b42fb950a026c4c4406b809a3b5c0379016805b00b412b806b059a176c34d86910bfe3dfc1dc869b21860a2c2ed86910bfe3dfc7f68a750d2e0d1417d8a4f12e616ec4e542fb94a225d414390aa859b01ac532806b14fa00b412b806b089e0ee41668a6d149e25cc279832b0b3d0b3653684f308c217e43e28f591d222942154c63b09e61022035c257005a0aa42ed869b0d22430c7f685ff1efe01ac166831b152a2684271822c859b2bdc18d89e7059a2be2035c69b0bb61a442ff8f7f0d2e0d147f690c300d60c6c0af8e83045a0bec38e871f1dee1abc2b486d280d71a6c2ed86910bfe3dfc8618a9d045a27c44d390c500d50aa615483951625138e14384c9844224ec37a874f1d6e1eaa1cac257072a0aa44dd822d0992113c55544c98b5615a4200809b1e0512268ab833b1e7d115e20085ad063e02f2154c257072a08b42e185b1055226821cac3950459103618f84a287f30cc458c43c19fc2447c03c4395889e2a7459382bd82a6269a12bc02d04ae0af434d8fed14ea430c5368a5914ca45a43b38781006e2732169c7c91eed0af612b82bd14ae29e453185cf0c7613dc34087c51eb23a8453542bd84ae29645368a7d080617145ee8a6484af00b412b82bd05a608b21aad10514990b4e34d8fed21860d541ca82d309922bea1cac39515da10f456e439593c22b6c1368ae286ab1a6c7f690c3063627741a9c2cd15950af634d8fed2186194431684e921fa146c74a91550b12168c30583150d2e0d141a9800106aa0e540af83c105f61c7438f82bd0d5e185c58343c1844208944af439593de269454d858f16350d5655d8ac106aa2a1a1a9c491072a143a16cc94915d22b844cd8a9108c21b22169c53d05b1090e1cf83f90485095e116825716262b5c2448b2684af170c12b8abb05a6057c20184f506a50b4e2e1899d05530d2c14385ab0b32179a12bc25709ee3d143e487c50f9a1bec7ac8e9d0e5616341a582d3134d095e31d85c30b62170c4c4831f04421a0c1a587270dea3bd474f82d282d7263c5268a8882073b7475f40bd8bd6138a016c02d020629ea016c103055205ac33f802d2186113c05e8b11004a42245738a8f0357057c0d540bda1860d84291844f017e114c22885070a1a140422b402d82d6040c016831b078218e2016c31b005a143428183411cb100b608182a902d6113c12b83470cba000418d80bd0a1e114c8b28451005a41640ca8341078b36ac64281731ae100b62ed840d068203ec1869129005902f60b581030552113c1a3865d0002095c18d845308a2140422b80bd20b20d041e281950f71115e2ed840d014e0384124915b02da03dc24043c59b4631fc2b88173078a35aa12bcfed0a1a113c7f682570a02115c22290590aa6172c7df83410fe5115e1a0868908ae066a344cbd91f7e0a2c3f9465d961a2c841aa8aa48c73281411682cd16750f061e08af281c303840ee430da1320c3400a4613a24e121a2f7cc951cb2) (ReplayFast.packedGroup 6 0x2904319802707a607840e381bc834f00b401981a902ba0ce47a8828b053a09341d0916f076a074c0d385010fe5069e0e781a683a704d429984ac835314140c480b6824f140402d40cb9a9e05d40c08c48815f0ce47a8856505160a7412683a122de02bc86590572076455476183b503120ef431281c70ffe114c2288ee1101d02be19c8f510aca0a2c14e824d074245bc05784e90a1a1fca057c02506723d442b2824d07420f3c4cd809b065617ea056c033005a02b405780cb0352074c10e8237024d073e1428281044e2692065c44f015a45540d483b90aca0a2c0e780cb043b0624281867a819745541dc80cb039f203c42487fe834f02d427980d681df26a451d8a9f07f22ba2057c315005a00cc05681a9034e0a2c07781a5024e0c0c176863d00d202bc0e74127834a06a422783b90c7a01a409380af1fde3b42093c63d078e01a405740ef805a113c1dc8127060e0c040778486824f00b401981a90516049c10e42279d6a088e140899e843b06a41458657089e0ee4243804d07360bb435d821d091e01e210ec50f0ce611020d3c02d034e00ca065ced10195069e05681a90aca0a2c17681c91bed049e18182ed041d040e63b847f1b3103860ce804d09a9035e06c89e8816b1cb44f740ad889e0ee405681a905da035c227821d0a8602d41118591048902d61458103034e02bc8c7847b12aa0cac3e740af820613cc0d340ad8352035c227866d0772075c2a180ad0206069c8c78955137e1ce44e840ad8a8618f418a828b05da0d440578069214e06943e480b51dee02b426089a109e6049c181807a81af113c1dc82ed03520a2c070859101ae087411382458c7a1404743823700d206943e88cb90131035e07081a9062a19b418081d70c7a035c08181a709e6134206bc28b05da01a40d280d681c306a414582ed089e0ee4070821d0446089e08181a709e611ec11b87ce844718f414582ed214e1f147ac8223044e08dc03481a508f61fcc2798281050a267a11bc327065625b2113cb79015e4074193896a844713a42828a710ffe1354140828502ba265c4d2866912f9087614582ed0aca00940e481d71bd613a456740e18352175c32b844f07721464335866d0b420fec0eb863d01c2040c0d384f308c243fa0d3c95b13d21ce44e1410392ba27bc39c89c481c318f418a85190cae0d4403481a5088202d2034d0a70f9a1cac1a88069070902d61cd849b03260382057d0a70f9a1cac1a88b790f420e0439689a4806700b4019802906be148c0d4828b015e3efc50291650cfe00944dc822d16762bcc1a685c10b362aa42738e0c815f00b4019802906be45940d485230cfe009405780b5065e176c11690c512c227ac1ab82ab0f76057437d8bdb043a113c49d89d2816b02d4197822d06ae1eec77b876f0b9a0d340d340b5865e08b486289b116120aac1ab834d043e096a057c9f1163a1734197822d134e2b941a684e30b361c043588a9d0d521e7c081403f805200cc01682ed007e0904057834303523efc14589c9064e37aa057c35f04820bb41228fbf05161d4201fc029006600b4889860d06be17d40ae86370a4619fc21b832f068606a4227854b007e02d480187b30e9e274c20080af13d502d614582ed16f227bc3968dea807f08dc01f8aa1142a08b40068821016900fe19785b30802411c3dd87b30e8a1e043a7841909b6138405785f708ca119c27c876d052a173425f822704461a8c020803f0a8d0a560578b08846f0cbc5bc8295045a08dc51b42959636127c51942538b6e145410f85cd06a900a6016803300521a740d48fbf0516387c5a38b2509e62c42014c295005a00cc0d4802904a614ec4f540298c7a116c01489a6852b00cc01681a9140e08b419785650b8e0402129c34f04a500a629d802884b71eec3df86fb0e560b420d4c35b017e1c640d48264805300a4218899e80530cbc014835684a727bc4f390f51df218ec780837483533a141049175095500de01b802d03521a7458882ed048239142798b211472170c19a82fa835300dc5a341a7850a076c78e40b58b820b9414b8327050a0d3431381db0ac2157c7cc82df0e261c441138ef70e52094c1bf81a9034e02d211bc2e5050a0d340ed83810e1a3e6201bc237065e18f414a853b006e0e5412d8a2a872b406c3d98e8907073ddc1164335869e0d6c71a4295946e0cbc31182950c7a0d3c8148af8852b08b431d8623065e096e1a79028846f1a7419782ed03920d0c716421b83b60d3414b82e505bd00de3118a2c806700b4019835f0a4600dc10d825b21862c447df828b046e2c845688a0109e20d347074237964a2b5459d89b9140a193c20185ab046d096e1af8523049a19fc5928b11045a2b5459d89b9004a118400084f107760cac3648af31552139c12d8e5321f2159c2a48e7084b729041eb421b806600b40b58037006600b41af85231622292456a8a051676090419a4037806600b401b8de50e0e0c540ae821b04b62aec11684cd1341086e1168ac3134e0a1c2e28315020105ae1a18de4806f192c019802d06be148c01b816b0a5604e418a815d04b6086c4f48ab9160e267c20185b5046d096e11685a709860aac4c7416b86be148c0b5822d04372aec20185a70c9627ac58489a1065e0d5c28a90b482d70d7c291822d0cfe18fc2d3832f004a0d5c2618ab10f76)) (q (ReplayFast.packedGroup 6 0x3d3433f806b0215021634d80270c8e00fc889833f064e14040e9406b804e00fc3239113067e45dc2868761009a064c28080ce809f11a48928e04807f013c01f867f004a289a027c69b004e11a428686470ec201342678e0500d6013c2498523079612040c98427081101ae0138469099e38143238761009a00fc7a684e700d6064c291851f092e187411689c714920fcc50a406b807e14340138f4d010a0d7c19f82ed006e02c40758240807f1a6c01f40698352069a01fc343007e0bb41938068807f05fc0358045007e009c32381930d32165c18582a3070e148c30c8605009a143433f849d09fa3b8c28f849709de10441768327004a0a8417283e504a2389201fc06b02fe0134013812b0a1a0584193802700d605fc0c9804d02560bb4286867f09fa00fc01386470a460bb47a68469097209240b683d1010e3f9c2b8810306e21ffa0bfc06b009a0bb4286808506be0cfc19382e50163359467e81711b31021628680270c8e067c042840880d7143401386470ec201ac1af868d067e0c9c03980b102fe021c0cc831703a70bb403441998c8e45fc25e417f8c8e01cc193833f05da0b9408140b1833602140584073823e047483386c480d70bb428680271e9a191c291819d00d6068480b9161010a01cc23784fd0dca342c1b881a682c30cfc0b680870131042e0b0810a82ef0c6c4094161806e009451484c71449042e01289c080d30b94714404f88d2161c249403f804a1e42013c069004e00fc085802d0066020c861835f1f7a05942ff8fe3009d042e01f8069004e00b41af8fbd0d2e17fc2c48f0e816b0a1408040ad9ade341c0bb8c8281071ccc0164069804e1a6c01f404f85e244f4255403786360cbc5064027806e013c0138f3f22aa02b47618083015a013c013810b22aa3cfc32d8069016a05845158a190bc6284a0b0cbdd231e100c50840b5816a269a085c327009e009c8aa8f3f059a02b4034817f0216342442481cf1da2203a096c6410b9a086a083cd151b6e05f464740eb845a271c0758a0a81df18e453d4033805a00cc1af869b22c903ae19184c51f4503860968a0481af171c0b040afa0c202a44034027805a00cc0278027062a02bc0708e95033203ac077822d020e100c8c580d6820f2aec2e1918f151103be07784f5020d03ae4d3822d050e45ec54e809b18ea073c075827704a9066659389bb15ae2c4c23084f10d922aaa083c0ef020e0ab44b441078b9e463c156896681df26344c383ab12f1038602780af005a009c0708107016a05fc07781958b9e13d484186af0f963d02077c0ef0216287a077c0ef050e08b20bfccad1562100c27a91970f8a3d6426e846115b902d605a898e820f269c5728a37045a0a1c08580ef9a36073c70e40e1804e2c9c56b8b1315ea45a43b287090562292a041c0ef01062b245118a8d13260cc455a40b5a30e2682057c03309d213ac0138069016a100c05785cf17ba268411680d78bc62a52057c2d90106453c06b822d015e2aaa06bc4031346260c4db91690b8a055c3b340b58066009c02784eb09d201a456b80b5227a047a034cac300d208b42f18a9c80d326a406b8068816b038405a81e1155e287454387b720aa1d9205ac5c3020e02d45418a1109e6042c68e40b5850e0aa404d8a19021602d2083caad231e2a02070c98d12f22614154898681af173c4d2897b133a0ff42f08f4480d325ac4bd89ab132a26743148068816b33ec0718c3c815f3cf4364874309e21c241588a3081070b648a78083015e45a427887650d921c241588a16815f1a8451840838c3e25c44d18983135601a60858242809f00b40198027010601a406b80af016a061c0c480e104563f14302867d0b12065402740e185da0a2c0838e3f1c320ddc1b88e4c816b0bb407080b509da32e409aceb1013102d6145815d17b202d43f940af80d2041c05740d78a1a00cc0418027005a009406b806905da075c070c35b1f8a18141d08bd9044e0262057c4eb09d214145ec8cb902fd01a62178135034a038411b863d00d202bc3e74135885e0a2c1768107026903860eb802501af13ac27482d881071434070802d0066009c33680d706b6074c0418199073a08720ccc02d0066009c33680e101ae074c041835b03324564113c1cf075d066608384ac81070d6c041822721c20664026812f1d0a2cd2113c4d5039e071a0e9c02d0066009c33680e103a6035a0f0c1e109ea13cc55c41e1958213dc57c41d386b60bb413f83ae81af00cc336802d0516074c06b830303c208767e0907b075d0786016830300660a2c33686e522b20eba06bc1d300660a2c336802d038e2cd487081e0816b431405a8351050226944c68583133d02d605780b501ae10cc4ed41d3862a074c11641e1809a0e6a054c0a922da02aa0e9c721050a086439680af0559073e1458e850a59071e6c88d6102e631c2070c50d01c1065613e820922e9038601680330cda038418182ed032a06a61ce83ae832b07241768195034f33fc6ce817d18f5065676b81179d0a0eba070c66d03ae14341ad894b01c102be38784f309ea2752013c033005a02b41268339053a0e847a8916f0516009c865905722aa06241da8453101e14cc1864027805a00cc05680af053a0ce412683a122de049c0b181650352069c27480b70d0a02640ca83090c4a174408b84510a0e) (ReplayFast.packedGroup 6 0xfd4127401386923bfa007c00f0062085c283860f001e0efc30486150102004a018c0410a0e00c2040c08121ba231a040c00f1832146428b85671836304430486150972302c25090be808300c400785190a2e159c60d860f077e32f48ca869c8027146428b85670c1e003c1df80131822306c5bf8479197900c660e800f82da0c4428084fb039e140c007858b0c0219dc00985170a3214745dc8c1717fe308404083e1028a06040e1854910060984194832d028d003e0e7816d09f6140c3c3817d0286003c89384e902e9003e1888013006214640078ca7118e15b4020853517762c242a8907e82eb05b41888501062a09fc2c986090d22074428b8519045a170c61081010a9105b60e785010a0605d4281850102f205b435d417982f21aea0e7c4fb08d614040098399168632f485c41c386de30020d4c7351bf906660c586c283032fd41bc8bb882fb08548424179856e0d0a020c041118a2a8a0bacbe917720dec5ff4147978607cc5e94143828e050c5d84041808200ec5b8416d8b16180427489ae828f051c0a28ba882c3000c0d8412b863e1322085c1370cf9040e00c8061023503fe4dd809b155503ae1a08805053a304c3fa403790220b5c01b40cb82e6319a056c53f045901ce03982d705aa30fc68f81731a4d01ce03982db18ca36140b98d5a813b032c783408585ca2402039cd29188605cc690406b9972060a029c6ed03d5009e74a8026807f135c0bc820d19d1009e3168fd31fb500360068908803f007c1e240158dc6245a006c15f1271000e17680028013037c3bb4003800600fc013849d001a06b400a8ed100a606140c481870012458c039806b086e140c10940738a06390a035c09d03ea352a029c03f0006003401381ad002a014c0398ed100d501ce227906080a7009c01f8003001a06b400a8ed100a601ae28183a880a70034013803f0006418424483a30109005674a862d0efa3aac27484cf02321a7c7ee400d804e00fc001800d002a32e475881830676040c1d1806b00e602fc0294073801a00fc0138003002a32e475881830676059408181e502c6118c1d1806b1fc219c41828653073604a425a863300a6177c0ef873e80a70a2c107401589d24482006c03f00060034243880709d60ee2006c027007e000c056801502fa058403981d30e62003431b80bf068a014a056d1550efa075c19d4015800600fc0138647074601cc00a8486810b13ac0b6406b87e2027411b403785ba378200fc01f21ce356200fc1750302314a00ac33b02ee05f426b400d9b4235a40b98c7c80070d0c0068003002a06340c5818501d6039c013803f07460134085806b061e3fc40564015868600fc001804d030625dc205400d807e009c001800d031a458c01b833f03310036013803f000604ac026833f006e135c766801480070d0c00f800301d6009c00681a909fe397c07f400d801a000a028c5031cb1007e07580030686073c006c0370a06089a001c343007e000c035840b0306070c26b400381d600fc013849d010a086c3248475099e143c25d856307d2139c13d83b9088a00340cd81a100063b5c1b4904b06b600dc72e8e551b5638b4102801f00a105b60b68e42835300fc0d485ee82db027473e40eb868605b2029c1c916f203ac84f8052833338b40cc8e4e82db05b403582268353009c0d6803f035200240f04227807e39620d4ced10352021408c84cf0bfe006c170849082db140c11340ff82da06240b291230616183407f416d897601240b6423785d63682113c343044d075e02680850c1a304c02681d303ae066a113c03f101d08760e18182843732e410d4179903605e46ac421b809a3abc0e94183830600520e9c04d02c2419c0e9807283070f8c630818319d108360ba8cd883c3346c6be81791cb102c6058836483af133c3b081d38976192402b41a98c061844305861508d23ba20b8ccc502e2348a0bec0a91d2a05f20b6d0f302d906661a781c882ff11a42bd8491225e12ea0bec11f023a01bc8c6416d897a039430c84b0827f38a46b3817b18f502b6056809d091502ce09f80b282c3013465c819a826b4314116410ba2360a9418783c9071903fe25d804908f903962ff86030979033e68c8e7708f2399a055cd25012b0b6c6ae405385ca289a01fc50d00a6140401f87b9019e013488b403f8a0e009c0298501007e02540268085194e06740cd84bb0c0e192406f83e9088a1a744fb839300ae1164335843504e2022a04ac0530a0200fc0ee80e5012902760858b78812b02740ee82ed1d322de40e484f501d6113c05540538a0200fc013850700a602540268cb91dae12ec23484d30d3a124407f83a1013d025602985010269014e28380270a0200fc0298161009a32e476b80f7010a329c25d846900ee134c3248a410d3a12444fb83d10cd60e6c221809482c3040c19d8501004e3ac47d681e5096e0c1c0298507007e0d0c33582ed034e2de40e484f501d61144227845302c20bfc25d4161868619ac33381e5096e0c140b18053004e04a425a83af07fe0bcc023820c827b36bc0b98c86826f16f45ec410b81d613d40e4410386060cea075c2e5143d02ce09b8483027a330a058c0b1186e05cc66940b182fa05c4626408783de07b400e8071018902163b0807280d702cc4b74037864e00da01fc69b004e00fc04286472226)))) (q (q (q (ReplayFast.packedGroup 6 0x13c27584e9007e007c1e7897f0656027200fc04f09d213ac004803f1556007c18a809d845a170c0ac403f8a0201ac001804f06723d44274803e801302f4035809d009e140416684eb09d20ee40708487224e12ec294800903350386200815d0cd21d9c3a28115045a1d142e185a902ae038208ac22d137616a479d40e1882a105c1cf809b135502f604e804f09d202f411685c30229035e14286bc817b2bc44cd813914bd007e070801f116a4274742880e813b01ac001804f09d613a419c8f51017a00fc01280d70ffa0a2c09a809c81af057433486af0f960e0a05ec06b009e13a400183391ea22bd44f183510c7a40dc3e486fb149a266201fc3392076415c01f828b116a203a035c04f00d604b449c886709d6245c34d84e9017a117c0d5890711aa100434d8fed14ea17040bc40bd8802249c48185a902be0c6c05e819501ae23b20cacec909ca248a09cc287025504b6027806b0d36060c09c887f09d202a4432885910b614fc10f812d1fda218a0c1c69b1e3d04e634d84e909d602a409c89251222237447e8331056224cc38585b90c56060c37d904f149a23c209cc4e90d3613ac054892902720cac0ca891511f60a1c82a86f90e061ca43b281c302ba413c4748edb069a0b940b9837e83872f5c4878fed1e3e459448988e9068a19ba0cac69b0802026c2db8195082e41543a141958802193c7f68f1f11fe094c473413988be193c05488d711a618a40ca87650cd205747f68f1f0272237c46883450785065682a88d283073d543768ef080d7013c0358867030605a40ca866d127224241a5831b02be0d9c6b54195830613ac0ca8911120a24dc0a988dc832b060c0b48195121105e62d48178832b0d2c0af8230830721ac27584e9123224f4495894d121a1964472406b80d6219a0b8c8710e72220a035c04f09d601ac48b40a986721cf40b8406b8a02254402784eb09d2060c0358339126e23f439c88dc80d71cf40b8819501522f640354195864e0cac4b5418392a208b420085a90b8623840bcc09b0aba1e7420b41719d8605c201fc03f026e060a0b8c3bd20ad007e1dc801e822b29740e8899881c3087401f408191862244452826d1165013e04080e1022a140486181710a0202047f680e1022a05e4016864722c6013c2738455085611bc0c98612809f140408a802d000609348b186471fda05e432a84ef08d2013c0eb87611c0a0acc0c983e90666007a0bcd0c31d3600cc0b8c8cb045a2244103887e828f023417841158a02430c1af83a30e6645940b282f10f4a12ac0a6904b041d03860708866816302c408a83b081c303844a740ff95a20a144ef40e18a020204070816901fe10ac1a0801e81ff140407f8ed481c31404070808081ff191c07f4115894a12840b8848481ff24e4070893108c2245c0d5890881c33fb478f822d02f223dc40b80b4810303840408b2481c3038404088b881c30384317822c81c32c9c040c0e11196038404084e7089e03fc08a833d09ea229208ac8a90d6e227207fc8ad1192229c31085c5047221f2040c08101c22334277846903850206070808109de113c08a8195028e03fc2bf820c832b22b446481f1114d020607084e7010208b207fc89d0e76227a070c0ff01c2139c2278195168d038607f84ef01c2089c5a3834f03a62b5424687c51eb216bc53d41d3869e00a488681d30c7a3bd43e28f591d3a07cc0af8a7a83e707cc53d422781c203fc280816912a6089c1a7823186ce35d2113c15f1215003e0078f9e8097003c025408b801e022a10dc00f21c901fe007807e842f003c3c24215801e0fda109c00f1dd108160078ff483eb003c15d41df801e12d20ebc00f208505f600790e2811f003c0474145801e1682084c00f0c35038600784ef01fe140432b8109028a000c014829d20860a6431b80e102fa13d456a40e189de00a4001829903a6075c3e4876f155208b42d487a301c2179a0ebc1d31e2d06061328a770e3105f60e98dbf0d021f147ac817d02e625dc64b417d89c21004554414581fe253a084cb4701ff03fc227810903be042407f8429083a113c273832f001e195c1c582050f663a247bb8f171eea16fc40689da821303fc22784e70212233c0a2815f14f905160eb865f0f661d3c57a8bd715ad042608481f50f761ecc3b7874f045a000c14e85a715ea2b5c2e28bd70bce057460985648213075c490894d0b8a08e447240ff89de084c014846901fe04240a28180821303fc1098029000613bc14c810915420d3c7b681f482130cbc0018299208e1eec3a281090136411c3d98e8904623c5a07fc32f02fa1eec3a28aab01fe0422109c91703ea1eec3a286e1021104c609884ba841b22c435b889e840b197c1ab901883eb43d4116419595e6065456a41f386360be20efc54f028a29620ebc62115e9074e2e185c9167107460af845683032944197854f0b66198452c87b3079a3a240c041cf844a087c46a41c39132073c1e6834f11863da43e286a90386411a0e7c89911723d7c45241c3865a21e20c0c38f0c6905f68238aaa82f30cbc4a740a9807e02a41e24177a0fa3f2a040c8cd010213cc459408191320204466414582be05120bac78910fd05b676386ff0f05051e2e185cf1145051618e85f08063141c018414382ee0c62009c5c70025020677e8ea71cb501061ee841e8063) (ReplayFast.packedGroup 6 0xd341228dec814f028c00180e08147049c82b40918d36432c1af80a88013021c7688008811f104404880a3011e22440168908811f140404740a3812219fc257409f8722103c1cb8490813b39ec6a684a51d01026604d81d48123430c484408f9e9a11a4267864706b2027a043c0af20cd019606b822480c7165c3468ee680c31ce411c405f9cc20dc47214055899e22aa024c5970b22037c047401180220152022c0110a49010e008816e807700441d3403980220b9a018c01108ed00660088406802f006434d8017002619fc012803115aa17040018f4d005a02440ae8f51062a004c2d3898f15762b0c143846120060d8c3d985590ab61d3c56384db03563afc558403180262b2a00bc0190d36005c145800306be004c1538031069a2772018c2190072277c0188acc8073277410c803113161ab41208e0c806302d40ed81f11bae15842af808704e607bc80781ed195e371400e81b31bda01c401d802f038a0ba405286eb18d6033435a40178d36004c52c869b0026005c00c803113be03fc01c40318d36004c00b801906a602744eb40198d36004c291835f06c229642ea864515aa0bdc4ee4017865e0c6c52d4011802e00441278019006213ec0e14019802e14240e1401780c2017c02181b1008a010c00c801702ce095a022c0430fd200443f280490032005c022850301f613ec2748167020602c2021c01100861f94001802d2196140405b40118fde026402187e500c2017c024804500c601940f2911b0a12143425d80110052028c14686f3040d02663f58043009201140f285090a06143425d82051065010e0218fab04b6010c3f2806100be018c0328003049a00441288303013211641d080290386092412784fb0206102a04cc7e50006093402480450c4a026428084fb0cee095204cc0170fca017c22780a70c4a000c1268061003219f404c80290492046a12dc04300c2017c71e40438fca018402f8049008a010c28485030a1a12ec0f981b080871fbc02180450335095e3f587e500be005c03180a505261f9c14381c682f3057c0bc4255897600a2129c35f04ad0946030805f0032005c021804500c601940b387a50021093e28381c28063143c02f80af049e19d4312803081470d74051424f80c2019412742058092011422640a381461794102424f887e1362124c4cf0385027e8639007092612e4318809e848b0b9411c4223850221da0ecc22313d10706142887e83031a6c7f64013802608b204ec34705360c7411e815f0381004e04e801301df06043d98eb71f3a03ba0c0c5a721d503be43c823d134d004e00980331195004e2ed8e931e9a02740c0867f10f60094009854101dd004e00989fd221a2792009cfa303b21c7477b8012848704d411241f18c820a1438b81f11e4615e42c040b58daa1dc41db409d830202747a68033112102760c0809d14ea17041218891139a0cbc05a409d830219fc7f68025112202748868a5c848729ec0c0c18106be09120c0c18104860d7c176916502b30564123c28b075d090e0b5818186be090c0c082458a1a4592121c5db051e013a0c0c35f0a46002422981810516090c80783ae84870d7c8b2800908a6060414585db051e00cc43f91130c1617fc33f8025075e0db44558495056e378c70082471c9509060d2815884732404001888883833f942f681c0846f170c2d5842281cb12ec072846922623f72118c6470a35089e0428664844b0a2c103417d9ff6417c323817c843b17fc209420f8a06002207ec0fd030a3fea103c2071c3a083627d8008840f140c70e406b80d615320ecc1d903b63dac59d41f3810602f20f8c5cd03b615120f1c4cf03a5075e74d800103a700242874137841204da0e1c0451f1106fe19c800283573d346f283150e8e2aa454a8899153a130c0198a88832b1a6c8614193850e25fa05ec0bd005105e6191866304420c8417e86af0efd056627e8008826f09cc14f40af82b218b427485070cf205e419c86751d2a02bc28483c0815f04dc05741798a0e3a541dc8159099e00b40b484e90a0e142403c417191ba05a46be815f11a90566267804f09d218b428386791d2a3aac26788cd02ae0ce411688b310f2226445e88b911220884177415781c22332098c1bf04b904b634d88cc822b0a2c09a87f2817b000c02d82cc813b00cc014406d884a106c0a2406b894e129471d404f800208b200fc20b1b9d0026027806b001200fc27484eb11721a6c7f690c30ca6000c126801f077200b432391631d360a2c89e809d03ea02f4036403f801222e40278009007e08b42758b2714da0af454e40bd8e5a078a004c06b009e002405e84eb0d360454861887f1fda224411283470c9e08b444c88c3050a10042d4878a822b430c1af83a30e6645940b18147227a04bc3d240bd817a0024027811509d608b444c889102a621e208ac009119902f628080bc81c308b443c8739111102f6004806b009e13ac27480bd01c2226c0b8889681c302f44668405045a10042e185a901c21d143b78157082a157435240e18f923c5a05ec3392076415c7618f510b4605741da887f037e226405e863d214e1f243e2876f1eb21e8c33488a8817b22b413488be801301ac02784eb09d2194c001824d00121a6c7f683b9003e00b432391631d3644f40fa8487013b09240c98130803f0ce429540098012)) (q (ReplayFast.packedGroup 6 0x141c7588007058644a439b80b900c6087403682ae80c7021c05b850100bb045c84e40078a0e37942aa85dd045602dc280865520e241f486482b702ee116486883d5016614bc208803b00da03540318857019e36ec02e80071925018e06a82350166041c372815b058e3eb468583df094a0f741019135188d00c604381650d3602dc14e824d0a020a2c05381a1017a0a3c04a8215020a04a40319127006202fc1648113037902fe15a83ae817b02dc05381a1010e059434d852302c6004c2808eb1017a06dc145812f225201dc03a814d227a15bc0d3803b00cf21fc035885700cd02f605b80a70342021c0b1829d0d3604bc894814d05920b2a053c0870d36004c0a340498a020a2c8a58df1009238fc69f84a91c71021e14e80b70a021a6c239831320420a2c2cb822f017a004c7fe80a7033e44a487080eb03ba41c404340bd816e4084280829d08e60a2c43380ad0dd22cd205dc28b015a37c205bc0e906be0d7434d88f7045a171c142894f065e0402043c06b1be1009e11388668013021c004850f02a2009c768400989d20022058c3e92145016e05b818900b502ae528840d12fd02861a788cc813f0d04028409d8006026611682390e72238204ac469042901fe00180b0803f01c400f407d837e00b203cc19f10cd009e31680350ca6003c01383ef043900de75480af08b9009e01a8119023e008c2368026806b08b401b8079006a451c19c8170806f01e401a914706723c24143803680f3451c19c803500f200b412686750b123a4c03e89bb1e12026203ed147067200d403c8f0900fa02644ba407da28e00d403c831502a601ec4d34079806a451c18a83391e1201e45558a9d14a201ee0af859480f33c240c982251e12064c01a91470672065401bc169040e3a140718a3d00f100d67848899045a01cc8a3803500f63b24000803680f701641164037845a09340398fd303ae06547648fed006e22cc2b38857013901ce145820700d721fc0e08222809303640ec4041824201aa01fc603038500f630280fa806f19540be40338b3a0122017c4fb007d00ae27d820e803b193c2d2401b806e126200cd0e10366006400d8003003a35543dc82b71ace00ac0fc8d2506fa358406e82db05823572015c019003a35540d9801b00061ee415b8d6706e635ca00ec01b0366006406d8199031e00746b94021899e039200ecd2502a20b5c16e8d6702ea357200dc1b3024a008400c81b30f72006c15b8d671aaa0df46b080dd04c6030400e81e6804300640d987b900360adc6b386c30155006e00c81b30d863494010801b1f8e359c04a81b30032008400d8fc71ace00746aa81e706fa071a010c019189e355406981b30d86349401580211f8e046408e8d6700de055423a80c11af200bc0fb82011aba098c6b0402f818601046bb4021836603b400c86c30042141c6be40219af634946bc84a503fe1b7c3af80c3099635da00cc1b300421ee428880210cca00bc0198021003206cc36181c500fe031a019c0210cca06cc01786c3007a0084332802f0366008436181c5088a00cc03d84a9126100ce6da8173191900be0178073006602f2039c0210032065c017803d888a3dcc03c402f804206cc3dc8003057e075400c8197038a04ec079803d01be01cc24e812300fe031403e82db01960b040e380d5005d01ce12980bc805f07f401786d90dba3e1479083d908b21044050807280ff09bc16d80ca80e70df462e4021803206cc06d815110010066010814b036601cc010804d056e006414483ae804301cc00c81b30042082c8424021803201cc0f280210cca071416b813c804306cc06d81510a1606c4001824d056606ac01086070c2212f2010c15101b606c428584bb038604243248021017e112c22481b9028a19ac402402182a2070c0848649097605fc86d802300420fb41e8407383661ee406d815102c201fc00c807304c604da03fc1b30f72036c00c820b01f23b3c17a80030572420200cc1e50a1a0062039c13f02de05ec3f68e4a803301cc0d981db0f720adc33283eb03ca07b40e281e9224e03d415982bf049a006406e81490d3a06ac0e18214803319ac145807f017e02ec12f81bd0032141c04f41ed82420672039c1b303b61ee415b86650d8601ca0edc1db05da000c11341db83b606ca0f2ce61036601e464a817b00a2076c15b8e4303320b5c6a441db82a2036c0b040cb8196361a0eacd8302e6318a0e2cc4502e634ba0e1c60b08d207d20d5c0030356408401641b383ba14341d441ab800600b405e80b7006603aa0bad07d0871052e06d818b029505be6388c8706e231ea028c051041a39620abc6470ec104ce8578290824f064409941038e6a0a4a07fc097227e392a07dc60d0566003a074c35f10cd016607088cc806b0c5445283fd0b8a0384466812d1fa622e445e864f10f2144c143805911220ce411c8035043e149c0ba864510ad016602c896281c3033443c40d783060cea066c5c305a61dbc798403f8a0600fa05ac95100062332058c0e90361029e0d1819d01b60312051c0a70162028c00140b1816a10bc058835f119221fc142828b014621f444682e5064a111a058c0b5085e4084145887f05da03340e080b0819b221c3978876816b08b419c8003016a0d7c46640b5816a065419c800302ad02d619c800310fe070414582ed0163) (ReplayFast.packedGroup 6 0x398405080170a1214340c581af1dde05740d6807f03e60a9c12690071cf232fc68d83a901e205040128133002a39a4068824b02221b4461540178a1a05740f081af1dde028439986950c1a2cc400b4025800a3f0c0448804800f001c116400d800a0032007c005001d005e002800304720cfc02882670fa900260948c1f068a458c00480fd002e017c721820703920dac073824d00a200f426780392232077c7ee83ef008e0e9459e401785da0adc8a380512042233a004c3451b7a17cc1b990a11c850016012802f0012001443390c3002d00be0128005006a00247e981810ace215c12282ed1c8100260028009005600d2004c00500120cec0a18050801300140128f1f051600bc0048025000a02440018f1f015900be00282068013009400284e922aa3aac118807d0011009601280b50076009404e4009800a00d400480af1d2a00dc0e94025800a00bc01a4017851601ac00b4005845a001c2808033004a002c57a862d000a028c09680030672042c0184005806600940058af5045a29f400284ed13762aac1438b27025604b2002c22d000e00cc020800b00662c9c0028ad714fa009457a822d221a2cf42e0844f155604b4019800b03a226ea002c033000a010603e812c800b100c11685c5086e00cc005802515ea02bc28080e50efa03d40a4812d001600cc0128af50efa29f41168653047a00f4002871d167a26ec28a9140807703841164033845a0334020803b045a25d419c803310f1010601d8315045a170c25189a7045a00ec18a859502be038201dc22d01c208b428085c3000e000c12683a1077200ec0188043008202aa021c31b065625d2020cc81013601ec4ba40318062000a01dc003045a269c54e82870656054c04d8a6d18d23d4414540338006001a018cf5100b60452013c00b040d005e2808206802b1434103400d80161a72003c017129e005448b85bd001a1404003895111c208dc484868500c1005600389511eee1f243b786fb10ce16a4208800d002e253c280800712a2170c4708015004e0cac1438941047604c46e140278ede1bec43380270822001c4a885c311c2005419582871e9e08ec49d85210465009e00382cf12a1005e00680070aad00360068239000e25442e18017129e219c19783ad11c1005e433803522ae23842748917015224e40e88908801b0a9c003809912a1001e0038867002e253c470906b0f663adc006801f9e3e090a006c94f11c20cdc484800d04421dea00bc00710ce24e400b823922ae090c4708917030604e40474017800e219c1938051054e035c1214013884e0e22007d077013d002e11680078016001c280869b20ee003c4dc83471f3a08840da85ab050e1c740d286fb047e025c46583410fe603fc4a783610515003e077800b800e140434d822d001625d483b8287068222440168f4d05163802005c909000f02dc003800b003e091434d850102ca004c2868163001e0a7400b87a5028e08ac06f85dd0a0e40d403182e300ba040c3fd4017848a148c00982e30322005c8b5912900ee01d40378e8507aa15bc0dd8459014a08a401d80671f5a0ecc21d815a802f3d3400b401f8d3602dc005850d000e0914009819f2042037c075400b8a0202dc003850d00160b8c042829d08e6091a00bc28b03d1002e0038085016e143400382e30a02005c005808d003e009c89b813510ce059c07b86e4804f0a7400382e30062025200fc08d053a15cc0d4400b8bb6148c123822b0015005e05b8523002e03247828eeb0456177413a807100a5005e05b8523002e08ac2ee800b84fa002c376856a802f143405b800705c60562007c22d002e2292005c5dd0d55001e28680b7000e00cc007800b009a0682005c007003e002c00780b70a46013488f8cb91dae3d540ab807707a60104498400f800e1a6c0b5800b016e007c0038501001e000c43f834d1c61003e280806910cd002e019801f016e14040058e9900f1002e05b80070a021a6c32a80270bea18143068217001e084c8a8806f00161aca013c033016e067c00f80070a02009a019c04f016e010c0248033018e176c5ed4049816e010c00385010d36195433f8003033a012489485f50c0a183430c821b029e12543ef4049809e001c0018043016e148c323828f0b2e0c4c30c804900ae12e2024c67f0091010e05b804f011a010c8bb82f08093009402a4043803e1a6c027826b016e148c00385010086004c0244043811a030489b806f0085013e2aa8707024e02dc11585dd0a4640d4383808d0aaa007c280869b232a013c05880df00c62b74020c0410a9a35042508d3a80c71954863821d01ee01b4157801302cd013e2aa804e8087219c76b81a6803f0bb4003c0b7010e001c291804300c6007c04940638a0202b4145886700c61fcc15b86e480c741c47e04043800e02dc2918043010e0a7428082c505860c1c07b905b0d721bb403180a70bba15ac13e40a79be21d6405640958ae60b0a00fd0c920e23f3c11585dd04ea1bb400f81ea812708ac2ee90c904f1018e1458867015a1b948ac8df0808702dc04380070062140403183070126425c07b804320e23f043fb40639dce0ad405d4031816e08ac2ee8e370396073429185dd0f0607ac37f4007816e148c018822b0bba05b401890350aaa1774115808702ca1a6c05b852302c6004c14e85010caa))) (q (q (ReplayFast.packedGroup 4 0x11c41f483db0089002e00580fd003a00ac2848009831a0022005c509035e06b4015801b200a004483e90a108720844013800b214a00ba005c00b000a12ec001824d00420f4428f8ec10046046c7348cbb1cfd006e0138509035e06b4001824d0056002c002907309760fa40228029089e0f2422281a300360824763864d058614c400b810f172614e42f4802e80531424005800509760fa40229073000600ac01083d100460f6c00d401f821a00ba00ac22d002a007c02c4027805e001c006835b001d00760418004802f184401f4015801a003a005c00b0eaa002c8b18017003e1d5c0148015005a22cc451888f10fe09b44604017802e005449b4017802a002c3ab9163005223d44a1891d04b224ba00ac00b22c61d5c0148015003e00b4040887e802b002c8b1800103a614dc0059163003e00540168072802b007c005875722c600a4018801511b60a0c01340158052002c8b18757003e00c431f80170052002c8b1875710ce005428a81cf0b4e009c14188dd003a236200aca7511be005449a891b125a13c40bc4031939a23bc47988f111d610f44334017802e081a00fc00b003d00be00682428053002c8b24025900e41841d44009a2c6143c0c280091af900160028028802f00144714015800a251a004ce61002a449c1a78008802b) (ReplayFast.packedGroup 2 0x7ea001c5090006002c7f68005002200240c480fd030e444483984bb0a620fa40228735003d00260058fed000a00447b586490a1206bc0d680030056003c0048611002e00941d48013085a022c73485d900c9002600280090979003e14c800e8023002c7f680050a12000c01580090a12444486c90730976)) (q (ReplayFast.packedGroup 1 0x1c00181d30012000400240098006074c01581e30016002440386cb183e012a005c00303a6078c01584b3001600640cd400b8006074c01580098fba) (ReplayFast.packedGroup 0 0xa822d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25833 : (runProg 6 (evenMask 217) (s25833,get4 s25833 0) p25833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h60 h64 h78 h86 h91 h96 h104 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4252,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z5308 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z6598 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),(R Z7648 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4785 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1184 32),Z5653,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2166,(R Z6844 u46 46),Z2166,Z2166⟩,⟨(R Z3232 u64 64),(R (R Z7852 u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z5802,Z1475,Z1475⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z7127 u64 64),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3538⟩,⟨⟨Z666,(R Z5136 u86 86),Z666,Z666⟩,⟨(R (R u32 Z1628 32) u64 64),Z6162,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2731 53),(R Z7397 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4503 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5371,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,(R Z6710 u64 64),Z1959,Z1959⟩,⟨(R u57 Z2952 57),(R Z7687 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z251,(R (R Z4851 u78 78) u109 109),Z251,Z251⟩,⟨(R u121 Z1271 121),(R (R Z5699 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z6916 u64 64),Z2194,Z2194⟩,Z3319⟩,⟨⟨Z493,(R Z5011 u15 15),Z493,Z493⟩,⟨Z1509,(R (R Z5833 u109 109) u120 120),Z1509,Z1509⟩,⟨Z2576,Z7179,Z2576,Z2576⟩,Z3596⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5162 u60 60) u86 86) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1734,Z6286,Z1734,Z1734⟩,⟨(R u117 Z2752 117),(R Z7443 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4682 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z5409 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u104 Z2007 104),Z6752,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7728 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z328,(R (R Z4894 u78 78) u120 120),Z328,Z328⟩,⟨Z1334,(R (R Z5728 u109 109) u120 120),Z1334,Z1334⟩,⟨(R Z2240 u111 111),(R Z7036 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3375⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z5869 u60 60) u120 120) u124 124),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2613,(R Z7245 u111 111),Z2613,Z2613⟩,Z3671⟩,⟨⟨Z882,Z5198,Z882,Z882⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨(R u53 Z2807 53),(R Z7488 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z5551 u109 109),Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R Z6792 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7793 u46 46) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1367 27),Z5760,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2319 u46 46),Z7073,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3446⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5070 u60 60) u86 86) u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1599,(R Z6014 u46 46),Z1599,Z1599⟩,⟨Z2673,(R Z7339 u46 46),Z2673,Z2673⟩,Z3733⟩,⟨⟨Z947,(R Z5269 u109 109),Z947,Z947⟩,⟨(R u4 Z1833 4),Z6474,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7587 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,(R (R (R Z4037 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4302 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z5312,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6634,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),Z7653,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5660 u60 60) u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2177,(R Z6855 u64 64),Z2177,Z2177⟩,Z3237⟩,⟨⟨Z440,(R (R (R Z4976 u15 15) u60 60) u124 124),Z440,Z440⟩,⟨Z1487,(R (R Z5808 u60 60) u124 124),Z1487,Z1487⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7136 u64 64),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3566⟩,⟨⟨Z734,(R (R Z5140 u86 86) u109 109),Z734,Z734⟩,⟨(R u1 Z1663 1),Z6186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),(R Z7422 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩⟩,⟨⟨⟨Z35,Z4550,Z35,Z35⟩,⟨(R u117 Z1062 117),Z5380,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1964 104),(R Z6727 u46 46),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u57 Z2956 57),(R Z7693 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4864 u78 78) u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,(R (R Z5705 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2207,(R Z6958 u64 64),Z2207,Z2207⟩,Z3331⟩,⟨⟨Z526,(R (R (R Z5018 u15 15) u60 60) u124 124),Z526,Z526⟩,⟨(R u32 Z1513 32),(R Z5837 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2583,Z7193,Z2583,Z2583⟩,Z3616⟩,⟨⟨(R u32 Z772 32),(R (R Z5171 u86 86) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1746,Z6306,Z1746,Z1746⟩,⟨(R u53 Z2756 53),(R Z7450 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4699 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R (R Z5415 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2016,Z6767,Z2016,Z2016⟩,⟨(R u121 Z3039 121),Z7736,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z333,(R (R Z4900 u78 78) u120 120),Z333,Z333⟩,⟨Z1338,Z5742,Z1338,Z1338⟩,⟨(R Z2266 u60 60),(R Z7049 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3385⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),Z5947,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2646,(R (R Z7289 u46 46) u64 64),Z2646,Z2646⟩,Z3679⟩,⟨⟨Z894,Z5206,Z894,Z894⟩,⟨Z1802,Z6414,Z1802,Z1802⟩,⟨(R u53 Z2817 53),(R Z7508 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4749 u15 15) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1164,Z5558,Z1164,Z1164⟩,⟨(R u121 Z2112 121),Z6819,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3198,(R (R Z7814 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4925 u15 15),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5767 u109 109),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 Z2386 112),(R Z7081 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3472⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5079 u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6042,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7352 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3739⟩,⟨⟨Z966,(R Z5281 u120 120),Z966,Z966⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6490 u64 64),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u57 Z2914 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4409 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z5352,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z6674 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z7658,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5671,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2183,(R (R Z6878 u46 46) u111 111),Z2183,Z2183⟩,(R Z3258 u111 111)⟩,⟨⟨Z464,(R (R Z4994 u15 15) u109 109),Z464,Z464⟩,⟨Z1498,(R (R Z5814 u60 60) u124 124),Z1498,Z1498⟩,⟨Z2507,(R Z7154 u46 46),Z2507,Z2507⟩,Z3575⟩,⟨⟨Z742,(R Z5146 u86 86),Z742,Z742⟩,⟨(R u65 Z1692 65),(R Z6218 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R Z7430 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4590 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1081,Z5389,Z1081,Z1081⟩,⟨Z1968,Z6736,Z1968,Z1968⟩,⟨(R u121 Z2980 121),(R Z7701 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4872 u78 78) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1317,(R (R Z5714 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2224,Z6980,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5026 u15 15) u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1517,(R (R Z5860 u60 60) u124 124),Z1517,Z1517⟩,⟨Z2601,(R Z7201 u64 64),Z2601,Z2601⟩,Z3632⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5184 u60 60) u86 86) u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,Z6330,Z1761,Z1761⟩,⟨(R u53 Z2760 53),(R Z7458 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4721 u60 60) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1148,(R (R Z5529 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6776 u111 111),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7744 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4904 u15 15) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1343 27),(R Z5748 u120 120),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u112 Z2273 112),Z7058,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3415⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1562 32),Z5966,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2659,Z7297,Z2659,Z2659⟩,Z3710⟩,⟨⟨(R Z913 u86 86),(R Z5254 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1814,Z6442,Z1814,Z1814⟩,⟨(R u53 Z2821 53),(R (R Z7565 u64 64) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4756 u78 78) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,(R (R Z5574 u60 60) u124 124),Z1175,Z1175⟩,⟨(R u121 Z2125 121),(R Z6825 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3203,(R Z7830 u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4929 u15 15) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5785 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2412,(R Z7094 u64 64),Z2412,Z2412⟩,Z3500⟩,⟨⟨Z653,(R Z5087 u86 86),Z653,Z653⟩,⟨(R u32 Z1611 32),Z6074,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7361 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3763⟩,⟨⟨Z970,(R (R (R Z5289 u60 60) u109 109) u124 124),Z970,Z970⟩,⟨(R u68 Z1859 68),(R Z6518 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R Z7639 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4114 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4478,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5364,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),(R (R Z6690 u46 46) u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z7682 u46 46) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z242,(R (R (R Z4846 u60 60) u78 78) u124 124),Z242,Z242⟩,⟨(R u57 Z1242 57),Z5679,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z6883 u64 64),Z2187,Z2187⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z487 u78 78),(R Z5001 u15 15),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1502 32),(R Z5827 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7168 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨Z752,(R (R (R Z5154 u60 60) u86 86) u124 124),Z752,Z752⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨(R u117 Z2747 117),Z7434,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R Z5395 u109 109),Z1095,Z1095⟩,⟨Z1990,(R Z6744 u46 46),Z1990,Z1990⟩,⟨(R u57 Z3010 57),(R Z7714 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z315,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z315,Z315⟩,⟨Z1328,(R Z5721 u120 120),Z1328,Z1328⟩,⟨(R Z2236 u111 111),(R Z7015 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3353⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,(R Z5864 u120 120),Z1533,Z1533⟩,⟨Z2608,(R Z7234 u46 46),Z2608,Z2608⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z6346 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2784 117),(R (R Z7483 u46 46) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1154,(R (R Z5539 u60 60) u124 124),Z1154,Z1154⟩,⟨(R (R u104 Z2079 104) u120 120),Z6784,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3158,(R (R Z7765 u46 46) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4910 u15 15) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1348 27),Z5752,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2292 u124 124),(R Z7067 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3424⟩,⟨⟨(R u68 Z590 68),(R Z5063 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1571 27),Z5982,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2666,(R Z7306 u64 64),Z2666,Z2666⟩,Z3725⟩,⟨⟨Z917,Z5263,Z917,Z917⟩,⟨Z1818,Z6454,Z1818,Z1818⟩,⟨(R u117 Z2845 117),(R Z7574 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5583 u120 120),Z1179,Z1179⟩,⟨Z2151,Z6831,Z2151,Z2151⟩,⟨Z3207,(R (R Z7845 u46 46) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z421 65),(R Z4935 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1470,(R (R Z5792 u109 109) u120 120),Z1470,Z1470⟩,⟨(R (R Z2426 u15 15) u48 48),Z7116,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3530⟩,⟨⟨Z658,(R Z5127 u86 86),Z658,Z658⟩,⟨(R u32 Z1618 32),(R Z6098 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2725 53),(R Z7388 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩,⟨⟨(R u4 Z980 4),(R Z5303 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z6550,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2927 57),Z7643,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4178 u60 60) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4275,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z5309 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z6614 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),(R Z7649 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4787 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,Z5654,Z1186,Z1186⟩,⟨Z2173,(R Z6845 u111 111),Z2173,Z2173⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4969 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R (R Z5804 u60 60) u124 124),Z1476,Z1476⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7128,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3539⟩,⟨⟨Z669,(R Z5137 u86 86),Z669,Z669⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6166 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2732 53),(R Z7407 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4518,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z5372,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u104 Z1961 104),Z6716,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2953 57),Z7688,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z254,(R (R Z4855 u78 78) u120 120),Z254,Z254⟩,⟨(R u121 Z1279 121),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,Z6934,Z2195,Z2195⟩,Z3321⟩,⟨⟨(R Z515 u15 15),(R Z5012 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1510,(R (R Z5834 u109 109) u120 120),Z1510,Z1510⟩,⟨Z2579,Z7181,Z2579,Z2579⟩,Z3613⟩,⟨⟨(R Z757 u111 111),(R Z5164 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1736,Z6294,Z1736,Z1736⟩,⟨Z2753,Z7444,Z2753,Z2753⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4683 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,Z5411,Z1102,Z1102⟩,⟨(R u104 Z2009 104),Z6755,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7729 u46 46) u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z329,(R (R (R Z4895 u60 60) u78 78) u124 124),Z329,Z329⟩,⟨Z1335,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1335,Z1335⟩,⟨(R Z2241 u111 111),Z7038,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3376⟩,⟨⟨(R u4 Z563 4),(R (R Z5047 u15 15) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2623,(R Z7247 u64 64),Z2623,Z2623⟩,Z3674⟩,⟨⟨Z885,Z5199,Z885,Z885⟩,⟨Z1790,(R Z6398 u64 64),Z1790,Z1790⟩,⟨(R u53 Z2808 53),Z7502,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4746 u15 15) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5555 u120 120),Z1161,Z1161⟩,⟨(R u57 Z2097 57),(R Z6802 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3183 u46 46),(R (R Z7795 u64 64) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4919 u15 15) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R Z5763 u109 109),Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z7077,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3469⟩,⟨⟨Z637,(R Z5072 u86 86),Z637,Z637⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6016 u46 46),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2690 u60 60),(R Z7342 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3735⟩,⟨⟨Z950,(R (R Z5274 u60 60) u124 124),Z950,Z950⟩,⟨(R u4 Z1834 4),(R Z6478 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),(R Z7593 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4303 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z5337 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R Z6638 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2937 121),Z7655,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4797 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5661,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2178,(R Z6859 u46 46),Z2178,Z2178⟩,Z3244⟩,⟨⟨Z459,(R Z4977 u15 15),Z459,Z459⟩,⟨Z1495,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1495,Z1495⟩,⟨(R u112 Z2499 112),(R Z7141 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3568⟩,⟨⟨Z736,(R Z5143 u86 86),Z736,Z736⟩,⟨(R u1 Z1666 1),Z6194,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2738 117),Z7424,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4577 u60 60) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5386 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1965 104),Z6732,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2977 121),(R Z7694 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4865 u60 60) u78 78) u124 124),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1310,(R (R Z5706 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2210,(R Z6970 u64 64),Z2210,Z2210⟩,Z3333⟩,⟨⟨Z532,(R Z5020 u15 15),Z532,Z532⟩,⟨(R u32 Z1514 32),Z5856,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2585,Z7195,Z2585,Z2585⟩,Z3619⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z5180 u60 60) u86 86) u124 124),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1749,Z6310,Z1749,Z1749⟩,⟨(R u53 Z2757 53),(R Z7452 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4706,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,(R (R Z5416 u60 60) u124 124),Z1137,Z1137⟩,⟨Z2022,Z6769,Z2022,Z2022⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7737 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z334,(R (R (R Z4901 u60 60) u78 78) u124 124),Z334,Z334⟩,⟨Z1339,(R (R Z5744 u60 60) u124 124),Z1339,Z1339⟩,⟨(R (R Z2267 u48 48) u60 60),Z7051,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3386⟩,⟨⟨(R u68 Z577 68),(R (R Z5052 u15 15) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),Z5954,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R (R Z7291 u64 64) u111 111),Z2647,Z2647⟩,Z3683⟩,⟨⟨Z899,(R Z5231 u120 120),Z899,Z899⟩,⟨Z1805,Z6422,Z1805,Z1805⟩,⟨(R u53 Z2818 53),(R Z7511 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4750 u15 15) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,(R (R Z5562 u109 109) u120 120),Z1165,Z1165⟩,⟨(R u121 Z2117 121),Z6820,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3199,(R (R Z7816 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4926 u15 15),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5776 u60 60) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2388 112),Z7085,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3489⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5080 u86 86) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1607 32),Z6046,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2715 u120 120),Z7353,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3741⟩,⟨⟨(R Z967 u91 91),(R (R Z5282 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z6494,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),Z7633,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4108 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4410 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z5354,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,(R Z6678 u111 111),Z1931,Z1931⟩,⟨(R u121 Z2941 121),(R Z7659 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4824 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5675,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2184,(R Z6879 u46 46),Z2184,Z2184⟩,Z3259⟩,⟨⟨Z466,(R Z4997 u15 15),Z466,Z466⟩,⟨Z1499,(R (R Z5815 u60 60) u124 124),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7156,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3577⟩,⟨⟨Z743,(R Z5147 u86 86),Z743,Z743⟩,⟨(R u65 Z1698 65),(R Z6222 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R Z7431 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4608 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z5392 u109 109),Z1082,Z1082⟩,⟨Z1970,Z6738,Z1970,Z1970⟩,⟨(R u121 Z2981 121),(R Z7702 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4873 u60 60) u78 78) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1320,Z5715,Z1320,Z1320⟩,⟨Z2225,(R Z6981 u64 64),Z2225,Z2225⟩,Z3341⟩,⟨⟨(R Z545 u91 91),(R (R Z5030 u15 15) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1518,(R (R Z5861 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2602,(R Z7226 u64 64),Z2602,Z2602⟩,Z3637⟩,⟨⟨Z811,(R Z5186 u86 86),Z811,Z811⟩,⟨Z1762,(R Z6334 u46 46),Z1762,Z1762⟩,⟨(R u53 Z2761 53),(R Z7460 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4722 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1150,Z5533,Z1150,Z1150⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6778 u64 64),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7751 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4905 u15 15) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1344 27),(R Z5749 u120 120),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u112 Z2275 112),Z7063,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3417⟩,⟨⟨(R u68 Z586 68),(R Z5056 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1564 27),Z5970,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2660,Z7302,Z2660,Z2660⟩,Z3712⟩,⟨⟨Z914,(R (R Z5255 u60 60) u124 124),Z914,Z914⟩,⟨Z1815,(R Z6446 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2822 53),Z7567,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4011 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4758 u78 78) u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,Z5576,Z1176,Z1176⟩,⟨(R Z2131 u109 109),(R Z6826 u111 111),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3204,(R (R Z7831 u64 64) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z398 1),(R Z4932 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5786 u60 60) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2413,Z7108,Z2413,Z2413⟩,Z3506⟩,⟨⟨Z654,(R (R Z5111 u86 86) u120 120),Z654,Z654⟩,⟨(R u32 Z1612 32),Z6082,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2721 53),(R Z7366 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩,⟨⟨(R u4 Z973 4),(R Z5290 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),(R Z7640 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4482 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z5365 u109 109),Z1018,Z1018⟩,⟨(R u104 Z1951 104),(R Z6694 u46 46),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2945 121),(R Z7683 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z248,(R Z4848 u78 78),Z248,Z248⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5683 u109 109) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2188,(R Z6897 u46 46),Z2188,Z2188⟩,(R u112 Z3293 112)⟩,⟨⟨(R Z488 u78 78),(R Z5007 u15 15),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1503 32),(R (R Z5828 u109 109) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R Z753 u111 111),(R Z5156 u86 86),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1723,Z6246,Z1723,Z1723⟩,⟨(R u117 Z2748 117),Z7439,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,(R Z5396 u109 109),Z1097,Z1097⟩,⟨Z1995,(R Z6745 u111 111),Z1995,Z1995⟩,⟨(R u57 Z3011 57),(R Z7715 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z321,(R (R Z4882 u78 78) u109 109),Z321,Z321⟩,⟨Z1329,(R (R Z5722 u60 60) u124 124),Z1329,Z1329⟩,⟨(R Z2237 u111 111),(R Z7021 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3355⟩,⟨⟨(R u4 Z554 4),(R (R Z5034 u15 15) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5866 u60 60) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2609,Z7241,Z2609,Z2609⟩,Z3647⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6350,Z1782,Z1782⟩,⟨(R u117 Z2785 117),(R Z7484 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4735 u15 15) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1155,Z5540,Z1155,Z1155⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7767 u64 64) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4912 u15 15) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1349 27),(R Z5753 u109 109),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2310,Z7070,Z2310,Z2310⟩,Z3425⟩,⟨⟨(R u68 Z592 68),(R Z5064 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1593,Z5994,Z1593,Z1593⟩,⟨Z2667,Z7323,Z2667,Z2667⟩,Z3726⟩,⟨⟨(R u27 Z935 27),(R Z5264 u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1822 4),Z6455,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2846 117),Z7576,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4766 u78 78) u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R (R Z5584 u60 60) u124 124),Z1180,Z1180⟩,⟨(R Z2157 u46 46),(R Z6835 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3208,(R Z7848 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z422 65),(R Z4940 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1471,(R (R (R Z5793 u60 60) u109 109) u124 124),Z1471,Z1471⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7117 u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3531⟩,⟨⟨Z660,(R (R Z5130 u86 86) u109 109),Z660,Z660⟩,⟨(R u32 Z1620 32),(R Z6100 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2726 53),(R (R Z7392 u46 46) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3784⟩,⟨⟨(R u4 Z982 4),(R (R Z5304 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z6554 u46 46),Z1871,Z1871⟩,⟨(R u57 Z2928 57),Z7644,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4298 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R (R Z5310 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6622,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2934 121),Z7650,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4789 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),(R Z5655 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2175,(R Z6847 u64 64),Z2175,Z2175⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4971 u15 15) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z5806,Z1479,Z1479⟩,⟨(R u112 Z2496 112),(R Z7133 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3540⟩,⟨⟨Z732,(R Z5138 u86 86),Z732,Z732⟩,⟨(R (R u32 Z1630 32) u64 64),Z6174,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2735 53),Z7414,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4522 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5378 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1962 104),Z6719,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2954 57),Z7689,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4856 u60 60) u78 78) u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R Z5703 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z6942 u46 46),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z520,(R (R Z5013 u15 15) u109 109),Z520,Z520⟩,⟨(R u32 Z1511 32),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,(R Z7184 u46 46),Z2581,Z2581⟩,Z3614⟩,⟨⟨Z758,(R (R (R Z5168 u86 86) u109 109) u120 120),Z758,Z758⟩,⟨Z1738,Z6298,Z1738,Z1738⟩,⟨(R u53 Z2754 53),Z7448,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4697 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1129,Z1129⟩,⟨(R u104 Z2010 104),(R Z6760 u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z3036 121),(R (R Z7731 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z330,(R Z4897 u78 78),Z330,Z330⟩,⟨Z1336,(R Z5730 u109 109),Z1336,Z1336⟩,⟨Z2242,Z7046,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R Z5871 u120 120),Z1553,Z1553⟩,⟨Z2635,(R Z7264 u64 64),Z2635,Z2635⟩,Z3675⟩,⟨⟨Z888,(R Z5200 u109 109),Z888,Z888⟩,⟨Z1796,Z6402,Z1796,Z1796⟩,⟨(R u53 Z2809 53),Z7503,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,(R (R Z5556 u60 60) u124 124),Z1162,Z1162⟩,⟨(R u57 Z2100 57),Z6809,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3196,(R Z7802 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4920 u15 15) u86 86),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2321,(R Z7078 u46 46),Z2321,Z2321⟩,Z3470⟩,⟨⟨Z639,(R Z5074 u86 86),Z639,Z639⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6018 u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2696,Z7343,Z2696,Z2696⟩,Z3737⟩,⟨⟨Z956,Z5275,Z956,Z956⟩,⟨(R u4 Z1838 4),Z6486,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2882 u40 40),(R Z7601 u46 46),(R Z2882 u40 40),(R Z2882 u40 40)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4304 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z5338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R Z6642 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2938 121),(R Z7656 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4798 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5662,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2180,(R Z6865 u46 46),Z2180,Z2180⟩,Z3246⟩,⟨⟨Z461,(R Z4978 u15 15),Z461,Z461⟩,⟨Z1496,(R Z5812 u120 120),Z1496,Z1496⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z7148 u46 46),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3572⟩,⟨⟨Z737,(R (R Z5144 u86 86) u120 120),Z737,Z737⟩,⟨Z1680,Z6206,Z1680,Z1680⟩,⟨(R u117 Z2739 117),Z7425,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4578 u60 60) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5387 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1966 104),Z6733,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2978 121),(R Z7696 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z281,(R Z4867 u78 78),Z281,Z281⟩,⟨Z1311,Z5708,Z1311,Z1311⟩,⟨Z2219,Z6972,Z2219,Z2219⟩,Z3335⟩,⟨⟨(R Z540 u91 91),(R Z5024 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1515 32),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2598,Z7197,Z2598,Z2598⟩,Z3620⟩,⟨⟨(R u112 Z791 112),(R Z5182 u86 86),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1755,Z6314,Z1755,Z1755⟩,⟨(R u53 Z2758 53),Z7456,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4708,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1141,Z5417,Z1141,Z1141⟩,⟨(R Z2029 u111 111),Z6774,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7738 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5745,Z1340,Z1340⟩,⟨(R (R Z2268 u48 48) u60 60),Z7053,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3412⟩,⟨⟨(R u68 Z580 68),(R (R Z5053 u15 15) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5958,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2648,(R Z7292 u64 64),Z2648,Z2648⟩,Z3684⟩,⟨⟨Z905,(R (R Z5232 u60 60) u124 124),Z905,Z905⟩,⟨Z1808,Z6430,Z1808,Z1808⟩,⟨(R u53 Z2819 53),Z7514,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4752 u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1169,Z1169⟩,⟨(R u121 Z2119 121),Z6821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3200,(R Z7817 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z387,(R Z4927 u15 15),Z387,Z387⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5780 u60 60) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2391,(R Z7091 u46 46),Z2391,Z2391⟩,Z3493⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5085 u60 60) u86 86) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1608 32),Z6054,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2716 u124 124),(R Z7358 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3753⟩,⟨⟨(R Z968 u91 91),Z5283,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z6498,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),Z7634,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4110 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4411 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z5360 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6682,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2942 121),(R Z7663 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4825 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R (R Z5677 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2185,(R (R Z6880 u46 46) u64 64),Z2185,Z2185⟩,(R Z3260 u111 111)⟩,⟨⟨Z476,(R (R Z4998 u15 15) u120 120),Z476,Z476⟩,⟨Z1500,Z5816,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7163 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3579⟩,⟨⟨Z745,(R (R Z5149 u86 86) u109 109),Z745,Z745⟩,⟨(R u65 Z1700 65),Z6226,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),Z7432,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4610 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5393 u109 109) u120 120),Z1088,Z1088⟩,⟨Z1975,Z6739,Z1975,Z1975⟩,⟨(R u121 Z2982 121),(R Z7704 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4874 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1325,Z5716,Z1325,Z1325⟩,⟨Z2230,(R Z6991 u64 64),Z2230,Z2230⟩,Z3351⟩,⟨⟨Z546,(R (R Z5031 u15 15) u109 109),Z546,Z546⟩,⟨Z1519,Z5862,Z1519,Z1519⟩,⟨Z2606,Z7228,Z2606,Z2606⟩,Z3641⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6336 u46 46),Z1763,Z1763⟩,⟨(R u53 Z2762 53),(R Z7470 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4726 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,(R Z5534 u109 109),Z1151,Z1151⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6781,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7762 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4907 u15 15) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1346 27),(R (R Z5750 u60 60) u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u112 Z2279 112),(R Z7064 u46 46),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3420⟩,⟨⟨(R u68 Z587 68),(R Z5061 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1566 27),Z5974,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2661,(R Z7303 u46 46),Z2661,Z2661⟩,Z3713⟩,⟨⟨(R Z915 u86 86),Z5259,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1816,Z6450,Z1816,Z1816⟩,⟨(R u117 Z2843 117),Z7568,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4763 u78 78) u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z5578 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2136,(R Z6828 u64 64),Z2136,Z2136⟩,⟨Z3205,(R Z7832 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4933 u15 15) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5787 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2415,Z7109,Z2415,Z2415⟩,Z3527⟩,⟨⟨Z655,(R (R (R Z5112 u60 60) u86 86) u124 124),Z655,Z655⟩,⟨(R u32 Z1614 32),(R Z6086 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2722 53),(R Z7369 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩,⟨⟨(R u4 Z976 4),Z5298,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6530 u64 64),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u57 Z2922 57),Z7641,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4501 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5369 u120 120),Z1023,Z1023⟩,⟨(R u104 Z1952 104),(R (R Z6698 u46 46) u64 64),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2946,(R (R Z7684 u46 46) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z249,(R Z4849 u78 78),Z249,Z249⟩,⟨(R u121 Z1268 121),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6900 u64 64),Z2189,Z2189⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z491 u78 78),(R (R Z5008 u15 15) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1504 32),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7171 u64 64) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R Z754 u111 111),(R (R Z5157 u86 86) u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1724,Z6274,Z1724,Z1724⟩,⟨(R u117 Z2750 117),(R Z7440 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4674,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z5405 u60 60) u124 124),Z1098,Z1098⟩,⟨(R Z1998 u40 40),(R Z6747 u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7724 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z322,(R (R (R Z4891 u60 60) u78 78) u124 124),Z322,Z322⟩,⟨Z1330,Z5723,Z1330,Z1330⟩,⟨(R Z2238 u111 111),(R Z7030 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3359⟩,⟨⟨(R u4 Z555 4),(R (R Z5035 u15 15) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5867 u60 60) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2610,Z7243,Z2610,Z2610⟩,Z3649⟩,⟨⟨Z859,(R Z5192 u86 86),Z859,Z859⟩,⟨Z1787,Z6358,Z1787,Z1787⟩,⟨(R u117 Z2787 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4740 u15 15) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1157,(R (R Z5548 u60 60) u124 124),Z1157,Z1157⟩,⟨(R u57 Z2086 57),(R Z6789 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3180 u64 64),(R Z7768 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1358 27),(R (R Z5758 u60 60) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2316 u46 46),Z7071,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3427⟩,⟨⟨Z599,(R (R Z5065 u86 86) u109 109),Z599,Z599⟩,⟨Z1594,Z6002,Z1594,Z1594⟩,⟨Z2670,(R Z7328 u46 46),Z2670,Z2670⟩,Z3729⟩,⟨⟨Z940,(R (R Z5265 u60 60) u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),Z6456,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2847 117),Z7579,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4767 u78 78) u86 86),Z175,Z175⟩,⟨Z1181,(R (R Z5585 u60 60) u124 124),Z1181,Z1181⟩,⟨(R Z2161 u46 46),(R Z6838 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3209,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4944 u15 15) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1472,(R Z5794 u109 109),Z1472,Z1472⟩,⟨(R u112 Z2492 112),Z7118,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3533⟩,⟨⟨Z663,(R (R Z5134 u86 86) u120 120),Z663,Z663⟩,⟨(R u32 Z1623 32),Z6150,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2728 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩,⟨⟨(R u4 Z984 4),Z5305,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6562,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2929 57),Z7645,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4301 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5311 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6626 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),(R Z7651 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4795 u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R Z5659 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2176,(R Z6852 u46 46),Z2176,Z2176⟩,(R Z3235 u64 64)⟩,⟨⟨Z436,(R (R Z4975 u15 15) u120 120),Z436,Z436⟩,⟨Z1481,(R Z5807 u120 120),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z7134 u111 111),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3543⟩,⟨⟨Z733,(R Z5139 u86 86),Z733,Z733⟩,⟨Z1659,Z6182,Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R Z7419 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4542 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R (R Z5379 u60 60) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u104 Z1963 104),Z6721,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2955 57),Z7692,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4858 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1288,(R Z5704 u120 120),Z1288,Z1288⟩,⟨Z2198,(R Z6945 u64 64),Z2198,Z2198⟩,Z3327⟩,⟨⟨Z523,(R (R Z5017 u15 15) u120 120),Z523,Z523⟩,⟨(R u32 Z1512 32),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2582,Z7189,Z2582,Z2582⟩,Z3615⟩,⟨⟨(R u32 Z770 32),(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1744,Z6302,Z1744,Z1744⟩,⟨(R u53 Z2755 53),(R Z7449 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4698 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z5414 u120 120),Z1134,Z1134⟩,⟨(R u104 Z2013 104),Z6764,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z3037 121),(R Z7732 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z332,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z332,Z332⟩,⟨Z1337,(R (R Z5740 u60 60) u124 124),Z1337,Z1337⟩,⟨(R Z2264 u48 48),Z7048,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3384⟩,⟨⟨(R u4 Z566 4),(R Z5049 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5872 u60 60) u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2639,(R Z7274 u46 46),Z2639,Z2639⟩,Z3677⟩,⟨⟨Z892,(R (R Z5205 u60 60) u124 124),Z892,Z892⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨(R u53 Z2810 53),Z7504,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,Z5557,Z1163,Z1163⟩,⟨(R u57 Z2102 57),(R Z6814 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3197,(R Z7813 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z377 68),(R Z4921 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5766 u109 109),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2385 112),(R Z7079 u111 111),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3471⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5076 u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6022,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7349 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3738⟩,⟨⟨(R Z964 u91 91),(R Z5277 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6489 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7604 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z5339,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u109 109),Z6646,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2939 121),(R Z7657 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4822 u78 78) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5670,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2182,(R Z6874 u46 46),Z2182,Z2182⟩,Z3255⟩,⟨⟨Z462,(R Z4991 u15 15),Z462,Z462⟩,⟨Z1497,(R Z5813 u120 120),Z1497,Z1497⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7150,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3574⟩,⟨⟨Z739,(R (R (R Z5145 u60 60) u86 86) u124 124),Z739,Z739⟩,⟨(R u65 Z1689 65),Z6214,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z7426,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4579 u60 60) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z5388,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,Z6734,Z1967,Z1967⟩,⟨(R u121 Z2979 121),Z7700,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z291,(R (R Z4868 u78 78) u109 109),Z291,Z291⟩,⟨Z1316,(R Z5713 u120 120),Z1316,Z1316⟩,⟨Z2223,Z6973,Z2223,Z2223⟩,Z3337⟩,⟨⟨(R Z543 u91 91),(R (R Z5025 u15 15) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1516 32),(R Z5859 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2600,(R Z7198 u46 46),Z2600,Z2600⟩,Z3625⟩,⟨⟨(R u112 Z793 112),(R (R Z5183 u86 86) u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1760,Z6322,Z1760,Z1760⟩,⟨(R u53 Z2759 53),(R Z7457 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4714 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1146,(R Z5528 u120 120),Z1146,Z1146⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6775 u46 46),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7740 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4903 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1342 27),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u112 Z2269 112),Z7056,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3413⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5962,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2649,Z7295,Z2649,Z2649⟩,Z3707⟩,⟨⟨(R Z911 u86 86),Z5234,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1813,(R Z6434 u46 46),Z1813,Z1813⟩,⟨(R u53 Z2820 53),(R Z7518 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4754 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z5564 u109 109),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3202,(R (R Z7829 u46 46) u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z389 1),(R Z4928 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5783 u60 60) u120 120) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u109 109),Z7093,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3498⟩,⟨⟨(R Z651 u109 109),(R Z5086 u86 86),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1609 32),Z6066,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7359 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3756⟩,⟨⟨(R Z969 u91 91),(R (R Z5288 u109 109) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6514,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u57 Z2918 57),Z7635,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4112 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4414,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5362,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6686 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2943 121),(R Z7666 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R (R Z4845 u78 78) u120 120),Z228,Z228⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5678,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2186,(R (R Z6882 u64 64) u111 111),Z2186,Z2186⟩,(R Z3261 u111 111)⟩,⟨⟨Z482,(R (R (R Z4999 u15 15) u60 60) u124 124),Z482,Z482⟩,⟨(R u32 Z1501 32),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7167 u46 46) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨Z748,(R (R Z5153 u86 86) u120 120),Z748,Z748⟩,⟨(R u65 Z1703 65),Z6234,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),(R Z7433 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4618,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1093,Z1093⟩,⟨Z1977,Z6743,Z1977,Z1977⟩,⟨Z2999,Z7713,Z2999,Z2999⟩⟩,⟨⟨(R Z307 u15 15),(R Z4875 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1326,(R Z5717 u109 109),Z1326,Z1326⟩,⟨Z2235,(R Z7008 u64 64),Z2235,Z2235⟩,Z3352⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1520,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1520,Z1520⟩,⟨Z2607,Z7229,Z2607,Z2607⟩,Z3642⟩,⟨⟨(R u65 Z840 65),(R (R Z5189 u86 86) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6342,Z1765,Z1765⟩,⟨(R u53 Z2763 53),(R Z7479 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4727 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,(R Z5538 u120 120),Z1153,Z1153⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6783,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7763 u46 46) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4909 u15 15) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1347 27),(R (R Z5751 u60 60) u124 124),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u112 Z2281 112),(R Z7065 u111 111),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3422⟩,⟨⟨(R u68 Z589 68),(R Z5062 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,Z5978,Z1568,Z1568⟩,⟨Z2665,(R Z7304 u111 111),Z2665,Z2665⟩,Z3719⟩,⟨⟨(R Z916 u86 86),(R Z5260 u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1817,Z6453,Z1817,Z1817⟩,⟨(R u117 Z2844 117),Z7569,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1178,Z1178⟩,⟨Z2145,Z6829,Z2145,Z2145⟩,⟨Z3206,(R Z7844 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4934 u15 15) u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,(R Z5791 u109 109),Z1469,Z1469⟩,⟨Z2418,(R Z7114 u46 46),Z2418,Z2418⟩,Z3528⟩,⟨⟨Z657,(R Z5114 u86 86),Z657,Z657⟩,⟨(R u32 Z1617 32),Z6094,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2724 53),(R Z7379 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩,⟨⟨(R u4 Z978 4),(R (R Z5300 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6534,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u57 Z2926 57),(R Z7642 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z4177 u60 60) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4502 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z5370 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1954 104),(R (R Z6700 u46 46) u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2951 57),(R (R Z7686 u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z250,(R Z4850 u78 78),Z250,Z250⟩,⟨(R u121 Z1270 121),(R Z5686 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z6910,Z2190,Z2190⟩,Z3317⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5009 u15 15) u60 60) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1508,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z1508,Z1508⟩,⟨Z2560,Z7175,Z2560,Z2560⟩,Z3595⟩,⟨⟨(R Z755 u111 111),(R (R Z5161 u86 86) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1729,(R Z6278 u46 46),Z1729,Z1729⟩,⟨(R u117 Z2751 117),(R Z7441 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4681 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z5407,Z1100,Z1100⟩,⟨(R u104 Z2004 104),Z6751,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z3013 57),(R (R Z7727 u46 46) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z327,(R Z4893 u78 78),Z327,Z327⟩,⟨Z1331,Z5724,Z1331,Z1331⟩,⟨Z2239,(R (R Z7033 u46 46) u64 64),Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u4 Z557 4),(R Z5042 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5868,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R Z7244 u46 46),Z2611,Z2611⟩,Z3651⟩,⟨⟨Z864,Z5196,Z864,Z864⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨Z2806,(R (R Z7487 u64 64) u111 111),Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4742 u15 15) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5550,Z1158,Z1158⟩,⟨(R u57 Z2089 57),(R Z6790 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7791 u46 46) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4916 u15 15) u86 86),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u27 Z1363 27),Z5759,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2318 u46 46),Z7072,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3430⟩,⟨⟨Z609,(R (R Z5069 u86 86) u120 120),Z609,Z609⟩,⟨Z1595,Z6010,Z1595,Z1595⟩,⟨Z2672,Z7333,Z2672,Z2672⟩,Z3732⟩,⟨⟨Z944,Z5266,Z944,Z944⟩,⟨(R u4 Z1828 4),Z6458,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2848 117),Z7586,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z5586,Z1182,Z1182⟩,⟨Z2164,Z6839,Z2164,Z2164⟩,⟨Z3211,(R (R Z7851 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R Z4947 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,(R Z5795 u109 109),Z1473,Z1473⟩,⟨(R u112 Z2493 112),(R Z7124 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3534⟩,⟨⟨Z664,(R (R (R Z5135 u60 60) u86 86) u124 124),Z664,Z664⟩,⟨(R u32 Z1627 32),(R Z6154 u46 46),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u53 Z2729 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1877 53),(R Z6566 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2930 121),Z7647,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25833 ok25833)
