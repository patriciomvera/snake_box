import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31803 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375445) (lf 999907981678657598) (lf 155659)) (node (lf 99517413531813) (lf 1144040758115811430) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 9371900851529957670964) (lf 5973286983) (lf 5973286983)) (node (lf 13355938164704931299370) (lf 15235416144) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 116553870163996) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 1035944469373550650) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 10738581518) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 927836090164428844) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 86867861520414) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1035953265466703968) (lf 48934106587159) (lf 48934106587159)) (node (lf 135256306679992) (lf 990896381692985366) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10604470418) (lf 116557292929082) (lf 10604470418) (lf 10604470418)) (node (lf 8523341871) (lf 1144008871808598060) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3473755) (lf 1818844) (lf 1597579)) (node (lf 1035920284480454790) (lf 1134993975837704220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 125351036928054) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 16846225512) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 8925954076) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1035941170838618140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1144052852273938490) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 122060555796494) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 927837189676056622) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 8412670147600688250910) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 124809469067276) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548161054703804) (lf 1044923084815794202) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357615247) (lf 112159112298572) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325425) (lf 1144009971319881774) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132901) (lf 1022431475763118118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 855787294433984550) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 918829986595848220) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1135023662652096566) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 122056529248268) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 139647037456412) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458762415) (lf 1144039658134208540) (lf 131404458762415) (lf 131404458762415)) (node (lf 696403) (lf 7896161339924160348238) (lf 696403) (lf 696403)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 918833288956182580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 9371756731943835041836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 124807187447830) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 792723705108496420) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 1144027563976278094) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042021443) (lf 954858784957300782) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 15235219512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 107763951239216) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 1026919677798285340) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629957) (lf 927853678659469370) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 720657313769357326) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 86870479077406) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 810734798238023710) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510599237843) (lf 963886874932985940) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 747685509140365334) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 116557158711350) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 8412634126500250615852) (lf 139100905971885) (lf 139100905971885)) (node (lf 16913244372) (lf 124806382223408) (lf 16913244372) (lf 16913244372)) (node (lf 3244301) (lf 1540256) (lf 3244301) (lf 3244301))) (node (node (lf 87650737709102135901454371) (lf 1035945570965700694) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98530627489893313900199942) (lf 918833285130829876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 1044959920871243838) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 14765457464) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 14765506622) (lf 548883)) (node (lf 6641602578041397330052) (lf 774706000279355420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1035926877187604532) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 86870478536732) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 126450682773532) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945487) (lf 1035945568885194810) (lf 122609573945487) (lf 122609573945487)) (node (lf 974931) (lf 846773496498749454) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1035922481221517356) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 1144001175226892318) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104419557713788998) (lf 1144052852273938528) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 134155989614776) (lf 14899396630) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 15944730714125) (lf 9060483130) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 9298194935630231552044) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 3375389) (lf 7305739405685070168100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 94561892663324) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 954875276826345526) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 7231790286609372577804) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 113258757996572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 116554675683356) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 7896161338824648720460) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056403) (lf 720660612706942996) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 963865986829303854) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 963857188119035934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 124809469083662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210015244697710) (lf 990893083426488346) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 105014166282391) (lf 1135019265344110668) (lf 105014166282391) (lf 105014166282391)) (node (lf 21475344432) (lf 95663954542638) (lf 21475344432) (lf 21475344432)) (node (lf 9003074085041039229092) (lf 15235072038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 999903582021468198) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 95663954444316) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1035945568885194806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 96766418878476) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 810734803271188510) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 774706001218994206) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 963883576398102606) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 855787293226024980) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 1026919677798285319) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 954857684640120876) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 124809469149206) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 855775199403425830) (lf 3416479) (lf 3416479))) (node (node (lf 8191075032088930599054) (lf 1026937269984591879) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 124807724630084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 122060556075056) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3375485) (lf 1646737) (lf 1646737)) (node (lf 783720904639398026) (lf 3892756508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 1035940071326974010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040730801) (lf 82472901722126) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 1134993976442454046) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 9371756724247253647390) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237829) (lf 1035944469373648980) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023639) (lf 882793497961725974) (lf 2023639) (lf 2023639))) (node (node (lf 14564139161) (lf 125353251864630) (lf 14564139161) (lf 14564139161)) (node (lf 16912982188) (lf 9298086849239174463532) (lf 16912982188) (lf 16912982188)) (node (lf 122609976598687) (lf 124807321747518) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211535) (lf 120959433703492) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 1144031962157006934) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 1026919677798334516) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908937) (lf 16845930564) (lf 1908937) (lf 1908937)) (node (lf 3342661) (lf 12752224318) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 14899773508) (lf 1335429)) (node (lf 1368103) (lf 86865311154204) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9298194940028278063156) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 16846143708) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 95666437472284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 963882476215304220) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 126450683084858) (lf 122609439694991) (lf 122609439694991)) (node (lf 679987) (lf 120958896685070) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 1144008872278605868) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995749) (lf 918821191845249054) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 124805308317708) (lf 119311441748167) (lf 119311441748167)) (node (lf 208915598835820) (lf 103364831690778) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1302559) (lf 126452897726522) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7896017207143898185774) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930430971941) (lf 15235055652) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490079) (lf 104464611000356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 963864884028997660) (lf 3288670245) (lf 3288670245)) (node (lf 614467) (lf 1144026463994478646) (lf 614467) (lf 614467)) (node (lf 2072813) (lf 747685508469276684) (lf 2072813) (lf 2072813))) (node (node (lf 81605370651179753903570950) (lf 117656804573212) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 1026938369496236060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 9298113888429124780108) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 103364831641620) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 1035923580867362862) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 1134993975838244894) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1130507970007253012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640382) (lf 990896381961420826) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 122608365609119) (lf 1144026464598868044) (lf 122608365609119) (lf 122608365609119)) (node (lf 13356277955) (lf 7600977388355065577518) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 990893084902883376) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1144009971319816220) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 138546787385398) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958119) (lf 990896381021896716) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 86870344548382) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 7895981169550786134046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 9371909873022863589454) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 999903580813508628) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410069) (lf 1135006070465789959) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1035922479140749356) (lf 12416622745) (lf 12416622745)) (node (lf 23220338762) (lf 1022425977399590938) (lf 23220338762) (lf 23220338762)) (node (lf 3178761) (lf 11812470832) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 1135023663390621780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 1144009971320225838) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 15235514556) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473723) (lf 855787295641944120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7379454317793767374980) (lf 3473789) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 117653515976732) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 963883575726948410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 828750301896310798) (lf 15638077617) (lf 15638077617))) (node (node (lf 1204243) (lf 783720902088310828) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 86867861487646) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 9371981933915436531796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 1044923084547358742) (lf 16577798361) (lf 16577798361))) (node (node (lf 2080612379) (lf 138547525812278) (lf 2080612379) (lf 2080612379)) (node (lf 4228341815) (lf 9298113870836938735660) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 124808529707088) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178773) (lf 120960239009872) (lf 3178773) (lf 3178773))) (node (node (lf 55528894275619) (lf 139647037456480) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 7822338320538517733428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 124809469542470) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 122060287737944) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 14899871824) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 963857187447488540) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 113254932627510) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 1818723) (lf 2056395) (lf 2056395))) (node (node (lf 42334217805837) (lf 98959536390151) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 954876376337989660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 1135032458745249850) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007267) (lf 104463134605326) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 95666571755566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 7822347315643144585246) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1130507969470382092) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598835820) (lf 936836693758705690) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 34636696838159) (lf 139647037456442) (lf 34636696838159) (lf 34636696838159)) (node (lf 17047216302) (lf 918829986595913774) (lf 17047216302) (lf 17047216302)) (node (lf 107598678076773038304280644) (lf 124807187578918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 96768163708966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 1144008871808172060) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1135020364117164086) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 855771899526365196) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 138547391594524) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155303) (lf 125351037239324) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1135019264605683788) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 120957017686036) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879251) (lf 1144009971924451374) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 9372080983420424912926) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 124809469132820) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443678910) (lf 122060555894810) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031887) (lf 1026933973664432206) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 7896134300734210031662) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 16845766704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 12617908272) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 927840484519739420) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1144039658134208566) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 990910674673270796) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 927828393717252126) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 9297933719155262193694) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 1144027563506270286) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 14765162516) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 9060171830) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 94564442914860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 190221015138330) (lf 124809469181978) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293449) (lf 12349341752) (lf 3293449) (lf 3293449))) (node (node (lf 10805821584) (lf 1144030862645379156) (lf 10805821584) (lf 10805821584)) (node (lf 8412670172895966150788) (lf 98962489393204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 2056380) (lf 15638257893) (lf 15638257893)) (node (lf 3375425) (lf 999903583229427768) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 138546787041308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12322920481182758551622) (lf 1144027563506122810) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 130857723101360) (lf 936836692953399310) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10134659219) (lf 94566925942828) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 918821190502924318) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406036) (lf 1144031961552781398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580601) (lf 846777895082197014) (lf 16443580601) (lf 16443580601))) (node (node (lf 3959644171) (lf 112159246352442) (lf 3959644171) (lf 3959644171)) (node (lf 4228309039) (lf 9298122878036193493036) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 15235530912) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 1802400) (lf 3326229) (lf 3326229))) (node (node (lf 88253503491431971867082756) (lf 1144039658134208519) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 927840485727911988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 1818812) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 286731) (lf 3424597) (lf 999913479236878398) (lf 286731)) (node (lf 125905692598437) (lf 1144040758250029158) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 963869282746941492) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 16846028880) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 117653516009500) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945543) (lf 1135023662652096570) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 90169483231246) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 954857687928700972) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1026907583170428958) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1135032458745249888) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306548920) (lf 999903580947726358) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10604470410) (lf 117656670355514) (lf 10604470410) (lf 10604470410)) (node (lf 8523341855) (lf 8486529189186280128556) (lf 8523341855) (lf 8523341855)) (node (lf 843875) (lf 124807187562532) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 990888686051000356) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 1144001175226662940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 126450682773558) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 720654015100207116) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 9060171804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 1135020364117164060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 7822347340931912024140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023635) (lf 14899331086) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 954858787440328750) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 8486457123895660675102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 15234859020) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054572732) (lf 10738679834) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014166282395) (lf 1026932874152804428) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926021652528) (lf 918829986595946542) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 12617826342) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 927837185984806940) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1144030862041055286) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 10738565132) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 774706006252159006) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221903) (lf 1135033558256893980) (lf 131403519221903) (lf 131403519221903)) (node (lf 712787) (lf 954876377143345230) (lf 712787) (lf 712787)) (node (lf 2072821) (lf 990888684977258516) (lf 2072821) (lf 2072821))) (node (node (lf 963853893275631750) (lf 927840488210939956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 94561892745260) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022421579084578838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195139) (lf 828752502127525924) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592727) (lf 1144027564110495822) (lf 122608365592727) (lf 122608365592727)) (node (lf 55530505183301) (lf 9298113871936450363438) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 16845832248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 108863462883376) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 1035926877187244060) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 954875276826345530) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 81373390077966) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 1026907585385365534) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 7822230222052832739358) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 8486466160781729382484) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 828750302433181718) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 116557292929078) (lf 14563877013) (lf 14563877013)) (node (lf 12685050028) (lf 9371864818334892130348) (lf 12685050028) (lf 12685050028)) (node (lf 16913244364) (lf 124806919094328) (lf 16913244364) (lf 16913244364)) (node (lf 3260685) (lf 120959031050302) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1135024762768031830) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 954862082686664756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 15235268670) (lf 1908965) (lf 1908965)) (node (lf 3195205) (lf 14899675192) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 14899724350) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 783713199668314140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 1135006070466150452) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 15235481688) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 94560953008133) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 138546787074076) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1135024762163740730) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 96766553096206) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1035922481355735084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 7600977379558972555294) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788950) (lf 9371981942711529554020) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 738678310154043418) (lf 2072827) (lf 2072827))) (node (node (lf 156132597514260) (lf 125353251864634) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576082975) (lf 9371981911925203976236) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 990893084097576996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 918828887084204060) (lf 3288670247) (lf 3288670247)) (node (lf 630859) (lf 963882476215304246) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 81373255860236) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 116557158711324) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1035944469373550620) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395921) (lf 954875277631717452) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056371) (lf 84672327663636) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 95666572099630) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 9298122870339612098590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 15234875406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640382) (lf 855787293628678170) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 122606352326807) (lf 1144026463994478597) (lf 122606352326807) (lf 122606352326807)) (node (lf 21475295280) (lf 1035923578652409902) (lf 21475295280) (lf 21475295280)) (node (lf 8707908163813707907236) (lf 16845684774) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 104464745218086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 1026916379263352860) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 1135024762163740726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 990893082486964236) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 810734803405406238) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 7527046288075924013086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 8412679181188222074958) (lf 14295916739) (lf 14295916739)) (node (lf 16980549861) (lf 972880883537870868) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 1035926879268028468) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 963864884029079596) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 16845553686) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 120957420437542) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 1035944471454072916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 1026916379263762478) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076843046387410583718) (lf 124807858847814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 14765391920) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3391869) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 112155286749212) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1135019264605519930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 720660612304289806) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879587985) (lf 1134993976576671774) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 86865311350814) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 1135023662652194900) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783975) (lf 891800697216483350) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 126452763508790) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150149804) (lf 9371873825534146887724) (lf 138551150149804) (lf 138551150149804)) (node (lf 140202699579551) (lf 138001461280830) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 13154648132) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 138547391594592) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1035926877187293236) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908905) (lf 1022431477910601798) (lf 1908905) (lf 1908905)) (node (lf 3227975) (lf 13154877508) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 122060556255302) (lf 1597573)) (node (lf 56628003282983) (lf 918821190502694940) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 9371981916323250487348) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 1802339) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 95666571690012) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 112156629106716) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491847) (lf 138546787385402) (lf 131406606491847) (lf 131406606491847)) (node (lf 13651122103079349665842) (lf 12617629710) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 29139004497941) (lf 1144008872412823596) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 8412634118803669221406) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 1022408384273760268) (lf 122610110881991) (lf 122610110881991)) (node (lf 208915598835820) (lf 855771900465889306) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 17044242358287) (lf 138547391594554) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672799) (lf 810743596881182766) (lf 69823216672799) (lf 69823216672799)) (node (lf 64328477483045) (lf 16845668388) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522847) (lf 122060555976740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 94564442800156) (lf 3825541157) (lf 3825541157)) (node (lf 614411) (lf 963883575726948406) (lf 614411) (lf 614411)) (node (lf 1941709) (lf 792721504743063564) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723237347941498886) (lf 9060483100) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510375) (lf 1035945568885194780) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 9371900864724097204300) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056518695862450) (lf 855771900063236116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84022336846697872777953286) (lf 1135002772535476270) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 1144001175227203614) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 1022425976996937748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310257855) (lf 999903581216161818) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87421577519247) (lf 954876379760590926) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 7822338317239982850094) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127207) (lf 1022435874480783408) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440943) (lf 101166881374256) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 98959670804508) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 139646433230902) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089199) (lf 999903580276637708) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 86865311154183) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 774706003769131038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1026933971449806926) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 990899680093700116) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 1144013270325116980) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 1135001672419295276) (lf 101716906541208) (lf 101716906541208)) (node (lf 23220338714) (lf 1022431474957811738) (lf 23220338714) (lf 23220338714)) (node (lf 3211529) (lf 891813892027105336) (lf 3211529) (lf 3211529))) (node (node (lf 88521290481808) (lf 1144030862041055237) (lf 88521290481808) (lf 88521290481808)) (node (lf 7822338331541218279556) (lf 9371972905825460846638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 16846127292) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 120958897029176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 6442893340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 113256140750906) (lf 1695823) (lf 1695823)) (node (lf 130857723298000) (lf 103364831592462) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1543675923) (lf 810742499852582956) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1026907583170396190) (lf 3959857203) (lf 3959857203)) (node (lf 134705007206549) (lf 9372081013107238862932) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577798329) (lf 10738647062) (lf 16577798329) (lf 16577798329))) (node (node (lf 3959660571) (lf 139646903238710) (lf 3959660571) (lf 3959660571)) (node (lf 4228341807) (lf 9371900847131911159852) (lf 4228341807) (lf 4228341807)) (node (lf 139652943757470) (lf 124809066578008) (lf 139652943757470) (lf 139652943757470)) (node (lf 3195157) (lf 14496825432) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 1035953267547095140) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 7896125296833490157620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 14497054808) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 122060556402776) (lf 1597575)) (node (lf 127005338443943) (lf 86867861291036) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 116553870164022) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 1859806) (lf 2056363) (lf 2056363))) (node (node (lf 80999653353768227677749252) (lf 98965106622492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 963883575726948380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1144039658134208570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 107761669537806) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 95666437570606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 927828391100006430) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1022425976460066828) (lf 122609976631495) (lf 122609976631495)) (node (lf 208915598835820) (lf 972865490777735194) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1288063580369010710) (lf 954875280114745420) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 17047216286) (lf 95663954509870) (lf 17047216286) (lf 17047216286)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 846777896155938854) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 810743593928343580) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1144027563506122806) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 882793497290637324) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938927759) (lf 138547525812252) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 126450683084828) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 1144026463994642508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 122056529313812) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 98964972421172) (lf 118208171548823) (lf 118208171548823)) (node (lf 65425170161703) (lf 783720899605282860) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348761) (lf 15234924564) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443547838) (lf 14765211674) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 122606218076303) (lf 1026933973798649934) (lf 122606218076303) (lf 122606218076303)) (node (lf 8338874188302428700867) (lf 927837187193028654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 124807187726392) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 990896383437815856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 3959775267) (lf 954862082686615580) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1135033558256894006) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 122060555780108) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 954849991347306526) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 9371720695450234617886) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623812) (lf 9371972923417646891086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 14899380244) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 112159112134710) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814563866) (lf 1026915279751823404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 139103053717709) (lf 1044959918455324698) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326217) (lf 104466222415934) (lf 3326217) (lf 3326217))) (node (node (lf 88521290481808) (lf 117656670437462) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670172896167501956) (lf 1026919677798301748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908967) (lf 1022425979815510078) (lf 1908967) (lf 1908967)) (node (lf 3408193) (lf 104465953177656) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 139646432886812) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551566) (lf 963886874261880890) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 130857454665904) (lf 120957017636878) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10403094675) (lf 94561892663303) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 927828389891883038) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 9371972927815693402198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 855787293360242710) (lf 16443449529) (lf 16443449529))) (node (node (lf 85231410240267290920763402) (lf 113258623778874) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 23623114840) (lf 127558583844968) (lf 23623114840) (lf 23623114840)) (node (lf 3162391) (lf 1818784) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608580) (lf 1144039658738401380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 9371873829932193398836) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 124809335406672) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 15570796648) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548875) (lf 3473749) (lf 999917877283455038) (lf 548875)) (node (lf 125906229469349) (lf 1144052852743716988) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 9298122882434240004148) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 124809335472216) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 98964972404743) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 6442926108) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 1144030862041055290) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 846767998940528654) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 963864887183458348) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 1035914782559387678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 65426915254295) (lf 1144039658134208608) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019664322756792) (lf 122060555862038) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10403070090) (lf 117656804573242) (lf 10403070090) (lf 10403070090)) (node (lf 34638576148527) (lf 9298185928430976794668) (lf 34638576148527) (lf 34638576148527)) (node (lf 811043) (lf 138001327095844) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 96768029491236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 783720896249823260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 138546787074102) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 990869992742436876) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 112159112134684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 1144027563506122780) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 927853679867445324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 127552879132686) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 954858787574546478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 9298113863140357341214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 16845471756) (lf 135804653068439) (lf 135804653068439)) (node (lf 9335178535360133824700) (lf 990888685379911706) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606352326811) (lf 1035940073407561804) (lf 122606352326811) (lf 122606352326811)) (node (lf 175926021652528) (lf 927837185984905262) (lf 175926021652528) (lf 175926021652528)) (node (lf 130307497435301) (lf 124809469280294) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 7231979452087373643814) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 954858784151683100) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 117654187327542) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 846766899294666764) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 774706006386376734) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 1144040757645852700) (lf 105015105904783) (lf 105015105904783)) (node (lf 680003) (lf 8486457150283939741774) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 96766955749396) (lf 2007269) (lf 2007269))) (node (node (lf 963857191877664902) (lf 954862085975212084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 918828887084285996) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 1022431474689376278) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 120957286219812) (lf 3227907) (lf 3227907))) (node (node (lf 122608365592719) (lf 116557293027412) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042086981) (lf 9371900848231422787630) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 124807321976894) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 114361021104176) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253521) (lf 3187075) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 1135006070465789980) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 963882476215304250) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 720658413281001486) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805715085) (lf 1026907585519583262) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 810734800788160542) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 9371909876321398472788) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089207) (lf 103364831658006) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 117656670355510) (lf 12416458905) (lf 12416458905)) (node (lf 138551150149804) (lf 927836087681400876) (lf 138551150149804) (lf 138551150149804)) (node (lf 138553297895628) (lf 15235252384) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326221) (lf 122058542678078) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1135024762902249558) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 963869282075623476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 16845881406) (lf 15638241481) (lf 15638241481)) (node (lf 3227973) (lf 127555697705016) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 127556100358206) (lf 1138821)) (node (lf 8412526037914533249156) (lf 810734797835190300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1144013269855109172) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 16846094424) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 94566925828124) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 139646432919580) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 1144031961552699450) (lf 122609439695047) (lf 122609439695047)) (node (lf 811091) (lf 101164599672846) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1135001673023848492) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7822338308443889827870) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 9372081023002843512934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 747685509408800794) (lf 2089211) (lf 2089211))) (node (node (lf 156132597514252) (lf 125353386082362) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823216705583) (lf 9372080991117006307372) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 124809469263908) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 101166076067876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3440993) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 927836086473162780) (lf 3825541159) (lf 3825541159)) (node (lf 5167996939) (lf 112156629106742) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 720658413146783756) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863667727) (lf 116557292929052) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 1144030862041055260) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 8412670172889455689804) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 792721505279934484) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 1026916381478387758) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 1026907583170740254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 16845488142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244697662) (lf 120958896783386) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 105014166282383) (lf 1144026464464650316) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 1135002771930955822) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 1022418282294476848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506477) (lf 7305793449980110340134) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335889) (lf 3441003) (lf 335889) (lf 335889)) (node (lf 15637815465) (lf 1035923578652311580) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 125351037239350) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 855787292689154060) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 86870344515614) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 7600833264370896437278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 8486466157483194499150) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 12617678868) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410071) (lf 1135006070465789957) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 94564442882092) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564368537) (lf 124805308432410) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 11141382182) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 1035944471588290644) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311491) (lf 1035923578652721198) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 124808529936464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 14899609648) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646745) (lf 3416479) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 113254932594716) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1144026463994478650) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709681) (lf 738678309348737038) (lf 15906709681) (lf 15906709681))) (node (node (lf 14027071633) (lf 1144001175697211422) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 927828389891850270) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 1144030862041153620) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 120957017702422) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 126452897726518) (lf 1269787) (lf 1269787)) (node (lf 138551150149804) (lf 954857685445673004) (lf 138551150149804) (lf 138551150149804)) (node (lf 140202699514015) (lf 124807724400708) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260687) (lf 122059079548998) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 138547525812320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1135006070465839156) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 13289095238) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 14899789894) (lf 1138823)) (node (lf 56628540203047) (lf 927828389891653660) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1859804) (lf 1859787) (lf 1859787))) (node (node (lf 42333143932939) (lf 98959536390149) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 1026932871938015260) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 139646433230906) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023669) (lf 990896381156114446) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 810743599364210734) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 9298077834343338311710) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1022413881831981068) (lf 135804653084887) (lf 135804653084887)) (node (lf 25502392436) (lf 882793498230161434) (lf 25502392436) (lf 25502392436))) (node (node (lf 34636696870935) (lf 138547525812282) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551768223) (lf 9371756733043346669614) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359011) (lf 14765293604) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1155205) (lf 3375461) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 1026915279751708700) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 113256140750902) (lf 13893214411) (lf 13893214411)) (node (lf 1941677) (lf 828750301762093068) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590043142) (lf 125353251864604) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155307) (lf 1135024762163740700) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448465) (lf 9371909871923351961676) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 882793497827508244) (lf 2007157) (lf 2007157))) (node (node (lf 84023517438318590189256710) (lf 1135002772669693998) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65425170178103) (lf 9298185920734395400222) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 990899680496353306) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031895) (lf 963883579015348302) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 7896125293534955274286) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 124809469362224) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 855787295105073200) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 98959939239964) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1035953265466703926) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958095) (lf 7305793435686459179020) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 86870478766110) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 8412490003615593103390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1035941170838765646) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 990910675210141716) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 1144013270459334708) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 1144008871808253996) (lf 32439015923739) (lf 32439015923739)) (node (lf 23220273178) (lf 1022435873004388378) (lf 23220273178) (lf 23220273178)) (node (lf 3227913) (lf 936849888300892216) (lf 3227913) (lf 3227913))) (node (node (lf 88521290481808) (lf 1144030862511161428) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 9372080992216517935150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353596925313064) (lf 127558584074344) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3522875) (lf 12617973816) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 125351036895260) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 1035941170838618170) (lf 44535523106831) (lf 44535523106831)) (node (lf 130857723297968) (lf 855771899660582926) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1812111379) (lf 94566925910060) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1134993975837900830) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1035945568885276758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 846767999477399574) (lf 16577667257) (lf 16577667257))) (node (node (lf 3959676955) (lf 139647037456438) (lf 3959676955) (lf 3959676955)) (node (lf 4228341791) (lf 963864884700430380) (lf 4228341791) (lf 4228341791)) (node (lf 139652943691934) (lf 15235514528) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227925) (lf 14899970208) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 1135032459349426276) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 9298077846437966217268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 15235334214) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 14899970236) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 14899937368) (lf 1204363)) (node (lf 783718705347707014) (lf 1026907583170199580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 117653516009526) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 2056414) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 8925921308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 113256140750876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1135033558256894010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007219) (lf 108861181181966) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 95666571788334) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 9298086841542593069086) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 1022431474018287628) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104127525053) (lf 120957017735194) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288063580369010702) (lf 954875276826345479) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 139650795946142) (lf 1026916379263418414) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 1130507971215212582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 7231952430489609371686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3408231) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 95661135872028) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 116554675683382) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 936836692819181580) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124972175) (lf 139646903238684) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221927) (lf 138546787385372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 10738630676) (lf 7852564565) (lf 7852564565))) (node (node (lf 118208171532435) (lf 98964972453940) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 8412499018511429255212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 1022401787874983958) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555359906676926) (lf 14899429402) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122608365592731) (lf 1135020364721520718) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 8486430111093989425198) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1022421581366280248) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 999903582692556848) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187973) (lf 3506547) (lf 1187973) (lf 1187973)) (node (lf 3959775243) (lf 963869282075574300) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 1144040757645852726) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 14765096972) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 954849991481524254) (lf 9731956877) (lf 9731956877)) (node (lf 3288702993) (lf 7822203200455068467230) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623764) (lf 9371981930616901648462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 720660612841160726) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 113258623778870) (lf 14563877015) (lf 14563877015)) (node (lf 1414162721943142426) (lf 1035922479140782124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 138553297895628) (lf 124805576917028) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178765) (lf 14765490336) (lf 3178765) (lf 3178765))) (node (node (lf 10805772432) (lf 117656804655190) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 1135006070465806388) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1022431477373730878) (lf 15638257865) (lf 15638257865)) (node (lf 3506497) (lf 107764488110136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 103915728511147) (lf 112155286781980) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 116554675683386) (lf 114912858300615) (lf 114912858300615)) (node (lf 129757943038128) (lf 122056529264654) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12013707411) (lf 94567060160556) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 954849988058759198) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 9371981935014948159574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15638143161) (lf 120958896750614) (lf 15638143161) (lf 15638143161))) (node (node (lf 86871821664394) (lf 113258757996602) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341879) (lf 1026915279752134700) (lf 8523341879) (lf 8523341879)) (node (lf 23623114832) (lf 1859744) (lf 23623114832) (lf 23623114832)) (node (lf 3211543) (lf 6789149506826970382372) (lf 3211543) (lf 3211543))) (node (node (lf 99517413499043) (lf 1135033558861054054) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 954862083492184116) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 124809469624400) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 999906882167013438) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 122060556189758) (lf 286739)) (node (lf 125906229502117) (lf 1144052852877934716) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 9371909858729212428340) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 124809469689944) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 86870344319004) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 125351036928028) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 117654187327546) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 91268994875406) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1026915281966759980) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741530132) (lf 1134993975837933598) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 1135033558256894048) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255501242552) (lf 14765178902) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 86871821664394) (lf 8926265402) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148511) (lf 9371972904725949218860) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 7231952429390097743908) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 94561624227868) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 139646432919606) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 78074720927756) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 112159246352412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994343) (lf 963886874261880860) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 9371873843126332932172) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 720658413683654676) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 963865986695086126) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759956) (lf 9371900839435329765406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1022431474152505358) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 96767358402586) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 1135019265209892940) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475344440) (lf 954858784151781422) (lf 21475344440) (lf 21475344440)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 990896382766727206) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 963865983540641820) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 1026938369496236086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 990888684440387596) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 783713205641134110) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 1144052852273938460) (lf 105015105872015) (lf 105015105872015)) (node (lf 679955) (lf 9371900865823608832078) (lf 679955) (lf 679955)) (node (lf 2007253) (lf 990893083023835156) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 1026919680013271092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 927836086473244716) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 124809334931478) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 11007164452) (lf 3260675) (lf 3260675))) (node (node (lf 7010483411371519295630) (lf 1026937272199315540) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 963865984212058158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 138001461510206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 118759067680816) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 1144013269854748700) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 112156629106746) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040927409) (lf 990874390923231246) (lf 16040927409) (lf 16040927409))) (node (node (lf 11879456909) (lf 1035914784774340638) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 9297969747952281223198) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785941) (lf 1026937269984690260) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 855771900197453846) (lf 2023655) (lf 2023655))) (node (node (lf 14563942553) (lf 8926265398) (lf 14563942553) (lf 14563942553)) (node (lf 16912982196) (lf 8412643133699505373228) (lf 16912982196) (lf 16912982196)) (node (lf 140202699579599) (lf 16845865120) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 12751994942) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 1144031962022789206) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 98962489425972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 15235317828) (lf 15638241449) (lf 15638241449)) (node (lf 3260741) (lf 120959031279678) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 122060556238916) (lf 1204357)) (node (lf 8412526040113757855876) (lf 86865042718748) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 9371972909123995729972) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 15235530972) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 94567060045852) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 954875276826345500) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 125351037239354) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 855787292823371790) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 1135001673158066220) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 7896125284738862252062) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 1022401787203895308) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 792721505682587674) (lf 2072701) (lf 2072701))) (node (node (lf 156132597465100) (lf 126452763508794) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705567) (lf 810743594331045934) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1044959919126413348) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 12617809956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 954857684640038940) (lf 7046766631) (lf 7046766631)) (node (lf 647243) (lf 1026932871938015286) (lf 647243) (lf 647243)) (node (lf 1941733) (lf 720660612170072076) (lf 1941733) (lf 1941733))) (node (node (lf 81604190059559036492267526) (lf 117656670355484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 117654187327516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448525) (lf 8486457149184428113996) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 828750302298963988) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1035923580733145134) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 1035914782559698974) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 124805308383252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244632126) (lf 12617728026) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 122606352326799) (lf 1144026463994478599) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 1144009971319914542) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1022425978875985968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 122060555993126) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 15637881001) (lf 1135002771930857500) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 126450683084854) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 12617613324) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 86870478733342) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 7822194193255813709854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 9298122896727891165262) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 990896381558767636) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893719) (lf 1135006071070359604) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 1026915279751790636) (lf 12416622761) (lf 12416622761)) (node (lf 977398781112287384) (lf 1130507970409906202) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3383707) (lf 120958091526192) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843072142) (lf 1135023663256404052) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 1135002771931267118) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 14765490275) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 127555160834096) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646761) (lf 3441021) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 116553870131228) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 954876376337989690) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906513073) (lf 747685508603494414) (lf 15906513073) (lf 15906513073))) (node (node (lf 14027202705) (lf 1144001175831429150) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 954849988058726430) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 9371972926716181774420) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 122056529330198) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 138547391594550) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 139652943757518) (lf 124807858618438) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326223) (lf 13288865862) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 139646903238752) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1144013269854797876) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 124809335324742) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 13960183888) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 122060556337232) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 954849988058529820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 112155286782006) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 2056412) (lf 1859755) (lf 1859755))) (node (node (lf 42333143965709) (lf 98964972404764) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 1144026463994478620) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 1035953265466703930) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056437) (lf 999903580410855438) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 95666437537838) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 9371864810638310735902) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 124807187365900) (lf 122610110881943) (lf 122610110881943)) (node (lf 25502392428) (lf 891800697484918810) (lf 25502392428) (lf 25502392428))) (node (node (lf 34636696870927) (lf 139646903238714) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819218590) (lf 95661404373038) (lf 12819218590) (lf 12819218590)) (node (lf 64328208785445) (lf 1022418281623388198) (lf 64328208785445) (lf 64328208785445)) (node (lf 3424547) (lf 846773498109362214) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 1035922479140667420) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1026933971449659446) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 103364831576076) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044522893318) (lf 126452897726492) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524510351) (lf 1144031961552699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 1035940071327137868) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 936836693356052500) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 1144009971790233646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 9298194927933650157598) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1022435872601735188) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678942) (lf 990910675612794906) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218076311) (lf 113258758144078) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624729795) (lf 9371864819434403758126) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 15235153968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 120958896963632) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 3154468899) (lf 918833285130780700) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301381) (lf 1135032458745249846) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958063) (lf 990899679556829196) (lf 1958063) (lf 1958063))) (node (node (lf 3288473613) (lf 918821194328277022) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8486276979910565527582) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1135020364117311566) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 122060555845652) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 8925954102) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629418) (lf 954857684640153644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 190221015138330) (lf 124809334964250) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260681) (lf 120958628397112) (lf 3260681) (lf 3260681))) (node (node (lf 10805821592) (lf 1144030862041055239) (lf 10805821592) (lf 10805821592)) (node (lf 8412670170696942895236) (lf 963869282075590708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 1859772) (lf 15638257893) (lf 15638257893)) (node (lf 3350935) (lf 990896383974686776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 126450682740764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806735) (lf 1135020364117164090) (lf 61028331806735) (lf 61028331806735)) (node (lf 1071986469257216176) (lf 891800696679612430) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1812127763) (lf 94561892663301) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1144001175226859550) (lf 3959840803) (lf 3959840803)) (node (lf 8117540287063797563540) (lf 1135024762163822678) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580633) (lf 96767089967126) (lf 16443580633) (lf 16443580633))) (node (node (lf 3959644179) (lf 112159112134714) (lf 3959644179) (lf 3959644179)) (node (lf 8523341883) (lf 8412679162496524402732) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769360) (lf 16846127264) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 127558114082920) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 1144039658604183652) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 9371864822732938641460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 16845946950) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 1802428) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 127558248792168) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1035914782559158300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 6442926134) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 15571116136) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 9060139036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1026933971449659420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1144040757645852730) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056439) (lf 118756785979406) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 918829990421299246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 954849988864278558) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1022435872064864268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703836) (lf 122056529362970) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357615255) (lf 963882479369502796) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 1135002771930923054) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307766132933) (lf 1022425978204897318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227943) (lf 8560118003799113007142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 95661404307484) (lf 11879653543) (lf 11879653543)) (node (lf 927853687049044106) (lf 1026937269984591926) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484269) (lf 120957017620492) (lf 16980484269) (lf 16980484269))) (node (node (lf 113811198713999) (lf 139646432673799) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155279) (lf 139646433230876) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 98965106671668) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 810742497369554988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 124805308399638) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9408965512754617893054) (lf 747687708834709540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014031999119) (lf 1135020364855738446) (lf 105014031999119) (lf 105014031999119)) (node (lf 55530505150531) (lf 9371873826633658515502) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 124809469427768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 104465416306736) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253509) (lf 3539315) (lf 1253509) (lf 1253509)) (node (lf 11745468587) (lf 98962489376796) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1144052852273938486) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 14899314700) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 963857190602063902) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 9297942726354516951070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 9372081009808703979598) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 738678309885607958) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 113258757996598) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 7822338316140471222316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832795852) (lf 124805711134758) (lf 14832795852) (lf 14832795852)) (node (lf 3195149) (lf 14899708064) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1026938371710943318) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1144013269854765108) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 138003474792510) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 122060556140600) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 113254932627484) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945547) (lf 1026937269984591930) (lf 122609573945547) (lf 122609573945547)) (node (lf 974965) (lf 1044923084010487822) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 918828890909671468) (lf 14161191059) (lf 14161191059)) (node (lf 98968060313746) (lf 963857187447717918) (lf 98968060313746) (lf 98968060313746)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (node (lf 135256306680024) (lf 12617695254) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 86871821664394) (lf 116557158711354) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228243487) (lf 1135001672419639340) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 2056352) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227927) (lf 7010510435711887654948) (lf 3227927) (lf 3227927))) (node (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 8412670159695316156468) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1044959922079203408) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 107764890763326) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p31803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46dc33c8d7f237b05948ddc0ed03b946e686c84f88fff1ffc3aa51b79afe46d607591b382ca07723ffc8610ffd46c67018619007600d42368de91a4a11144d151af8c36183c8608071008a0b528d6c9f713f601c28d0c6a70c1e1a5c2f191a10cea16a41438364a357038c03851a990fe461c8b351a782d201c2411c6db0986154c41188330fa622041ad81838bf21cc20c0c183003a060287cc64d0db643e28d2c4af0add468e1458368a3431a9c34f86c90bc61c0418b85a8a33f0b8c8cec65705a1427681a86b9213915661ad84fda32a156227bc4f70d3613f28cdc3b9076213d28ccc62b0e2d417e17a817520be465e2a991958faa1f8441251938e1a1bac32c8738a3230e2484f507fa0fe206a8c7c0eb03b5202e431880aa31b05a4125918b81de01c284bc173212d46263f087d48f8b1f148c3c855108143ee30090fb0fa143ce1c490f2a30b0bd41c38356a3070954300518187de171a8bfc8770f9645f6395917b8d160d5a8bcc82b0af545de8418868a2e30dc4879509586ea05d48b883590bfe42528bac4c30aa145ce0ba8554a2e30dd4818516f834a075a8b6c86d105516ee2c185baa2d71b643228728a2d30b5c1d4516787be16da885c83122154496257849e9097207442591248f0b21943c247578eae01423e4c8270f914596261850a8e9f1d3c3d251638c6619ca8b0d1530e51457e32b8678a2bb213c300515b8ca61cda8acc0991cbd455e3768736a2ab1b6c39647498e9221aa8a9c87710f61d3c3a48869103a43d687a91518be21c5a882c42b0c5244128a7c6b72145453606284a0a29721e440d510b8aaa154c2fb910aa29301a48a3c06d03a94516325872ea287075c7bd5141875244fe435886d0fb5427e36e872c906321dc43d874f0e9221a440e909e8e971d2c418513d8a6e142a895c62b22561ca289dc4cb099a00a289cc24d05d914c631a836c8a5714c4351852aa26f193436e83910e5544d632a861ea26710f421d80288e231c4488091318db244be322872aa25b18a438dc6b90e3544ae8808716a253090c11e85a8a24f16242c6821e9093206c42491258aa21a3430051238e9e212430047198e324486300886910f2212288fc74b10454476314911ba22e1c4488cc8690e9e206c43b9066a22f10bc325867f0d061ca488ad07d0aa1444e436881ca22310e421b8028a21f1ca483ed07d1039443687f887ca2171a2439451098b16163401451078db61ca23f9c8550fe5441643d8749103a21dc3a788690e221a0c2a851038b0e1b2c31b85a8a20343a443b50e784a6439a87fc863107d16ee1ef85ba901b210442a880ca1cf0e0416d873121ce0aba87ec601104243ee42a884ea1f309641c690f782e641ce8398730a1eb15443418714a1e70bd41ab50f1897e1422877c551089243b640d88790fe143ae40d90e990f221a23dac8550f69439e3da885510fd439610e865d04411d5e42987568b7f0ec41f942bd809216fc15e821e865b00e411e81e304190c8e191869d0659438e07581dc814700d414580a2a1c303fc07e86b2a1bf195c05480a30c660214133861ea1bb00dc36386c90259436e28785150d65436601b816100e1435e2e08417217543562c485c30c3d434e0f1820aa1a31b2419350cf80960edc21a83f0a19b161c2c583d4a19708fc11e829aa19312341db83f0a18f431486383f707ea120c1d88468a18f10442098468a18b123481250c38cb610d430f50bb809242ea7a0c239046a3d02860c049048201c285fc3970cc20e6a85ec0fb02c2049285dc221004e0fd285cc5210a361aca85bc04b082e01c285ac6c9065542ce18b8352a16342bc0528641053542be01a80a28f37219c3cd50a9809242a2855c23d215542b60b281daa15701240f18220a15308840088070a14f012411f8222a14b42842aa835910361a14851c74f10d21c62850c7cb0fa61d3c3a588691046427e2a985550d0642762f88718a1370e2c84cc0ad0339425e1ae90958d22155a849c70b0c6e1b2c3905091884201c2847d08f0e3221a43a787cb10ae0d5c2fe8692a11f17bc2f9869306ae423642d88630f9d41961c79065211741343985045a08a17fc225508980ca153a843c4bf0a6e1422842c6630949420e43c87caa10341742bb507f90f220a283ec74910f541ee2548427089141e61f58028a0ef12a42be50758f9a1f4c3a4874b10f6208c39485f70aa941163169044a0e741341ad50418b021afc3139040a0e30d141d3506f903613041e2874f1002136a836c5370aed41ae2c385a6a0d31dfc430876aa0cf192c21787290d121542832c38f02de418e12a835a8fbf220c1d4874d8e9a1f7a830c41b0dfd417e0ba835ea0bb40ac414505b8e2e41662f98356a0af081c82ac58707a216ba829c6bb20a318ac389504f8e5a1cbc33f85ed0e2540f61ac868520794126824874f10d21c5433f86850e5a0d64826c87b209721b43e650498f9621dc823c3590d161cb2822c09904ed410e1798356a08307dc2ce503f895215da81ec35b0be61c4a81dc81b103a1d3c3a4886910f640e638885ed0e5140de32682530e56180443d886d109540d62608550a0670ec420886c50d8e0f5a818c17506b540be1d2872b205b1f64815c87910ed40a63668724a04f1d2c44041d9813206320ebc1d700ca0762812c3b707f1408e21383df08f1) (ReplayFast.packedGroup 6 0x171c1ee84790ffa20cc440872f06fa25ba420c64b0e321fdc8b5872f0e5227f41c086d70b12176c32885c9126619d4159861e8fef21dc43c88290af91c66307861b0e1a47344dd8e210b9e176c4208039006a212c42684a70ce20a7438c84af0fed213601a803b0c3211b46f489a69097210401a803b1c42176c4dd86190c461adc425846d006a00ec386884d1bd226b2426c035007637a44d2897706ee1c42425c9bb0c46210401a80391c42473430d8671053a1c64257884d1a4a212a426c03500721c3469289109097446c48047f78b0228144c989fd121a26f412a86d90c8a189c217884b10da1fdc41e887b08f616e439880ab055a084416789328e3319c42ed85cf0b021c34354869f1336189438c8a05132627f4486842b04aa1b643228601109a213c4318855107e20842db83dd0856017425d917522e640d44f188e9139e15a4895c5450a511c6631280370076173c2c0870d0d521a5c35b8e030e3213ec2a2912b12222424482842b0db240ec8ba512b806a00e46924d9390aa20e2692cdb91b2609bc692499b935a26944d388ff0db219148954849a146212238cc97f1206266c4ea89cb04aa191421587189c071adc3118581078a257c2cc4de99c0637a42228d249c1b1c3415f839c9bef19142db475590c21d5402847ff8ffe01426bfc051238207e24afc713125320dc431886e90831a5c34f91cd1c4217ac30789290cf226ec420895f1b8635fa6f2c2b9043d370e8e889b50e0536ae408877b90ca1dea6a5d187104126d60b291ce92bf183c3118619008a012c24f895f0dfa352c6d589b490b321b442c86929b57380c6fb84751a5926d6354804700961a7c29789b51c1a140c6fb4d4b808e352a4afc619008a183c025849f008e1c344af8d4b1b560cdc6e14dab809236aa4afc95f223625d26cec503136924a671091cd1bca1a7c34b8d9d0e0619c42f5892900e205946bf49299c1a36e4354869f0c36183c02380450092012c6a58d2d1b560b3c6fb852f0552140c494477390ce1dca6f2c4b90ac6385a6cecd9d01da35fa6cec6fd0ce217ac6ce91a100e1367630780450c36012416780471b8636e46a58d2d1b560cdc154891896d303cc09a48419c42176c2f585cf13764734386869f0c36183c34b88410cf22da43818d9d1bca46fc03885490a9a46948e451bf8d3e1a5c381870d096a12e48e291c8a3631c341cd50c187ea12926f2c581008a012450389ff059e191436c893512e208548df85b896d336745b44b9f973e474c5ea4d9d8e1a2e24650837118bd2eb619f887d0f87218c3e14b699c421bf430788410cf2176c2f589bb239a46c46ce805702c22da45d68221004e37942c786a90d2e12bc1ea84fb239137965b48bad1bca0b1c86051b18c1e210433c84b501c6015471086fd0bb617ac8e690c19bca1c3430d860f16d20e6c1678221004e0fcc70e870d0d521a7c0e1852f0add3676386861b0c1e01c48608045140e0b3c6ce4d858d7e3046431885b0d25205643088148ecf21943b34bad8e1a186c30782cf059a0e6c0e28e1c96d31c345b448419c42176c2f585cf13764734386869f0d2e19c48d88703238e2eb4032835102b62e2442082e316d30e646f248419712163c176820f10822da25c4c37706fa3092420cde5057e21025b4c3651712361460848418b021aa434f86190c1e2de48d7884116d12de636c864516f214ba8dfd10d0e6146be36c8645093e2de61ee8731221a16da5b4c365180a36145bc48418db21914398887f10f6215443688410f9a459c63b8b69187246a612a90f2975b17ac2ed869f0d2e1c0c8e386710b9e160435486190c1e2eb417391af00e242dc1b782bf008e27fc297849f0c8a1b648d489e4975b17ac2ed869f0d2e1c0c8e390a71b3a475464e8bad184a0e048df51d58e1a0e648ea4d9d8e1a0e644ff893512e20e046ce51d7a30e1f428e3d1c70e1a32845ea83731a1a281c8df8c5ea38f1c34503858f05ce0b8c0388b8d06a20d941078c151b0b07dc6c251b19c4219c42ed85eb0b9e26ec2c091cd0e1a186430785352362281c6868e1d238e15142a68cff0ade01c426180e105ce127c5ea83dd0c9220328e9c38518bd203636f8509101a16da8d4c731235226fa3afc8670ebd46c671086710bb617ac2e789bb0b02473430c860f2362474a8eac3771bc9474e6bf91d182ce473e0758070973f0e241c68b9ea3630114025899513fe127c32286d912e226fc1c4842f0e6221fc43d885510da210440e916713ca151481a89d09c4326ec8e686a70d3e183c34b86750ce61c048d8824b01de474471080712182012c2e491cf13fd47468e88e21807200ec7108d930b2a37a28e8c0ef0d2e1a7c380824b05ae46c403890c10c1e1a9c34f85c900961adc31186970e020d0c38691cf1322280c1bb83a5227e1c4a8e7ce211b5616d46fb4d9d842a36728e6c69f0c1e1a5c2f48673083e1bfa8dbc0ed00e126ee4dd8dd8a3631a7c34b86ff02d21c024ddc69f0d2e46dc38189bb2343059c6bf49bb8d2e1a7c8db87010bd217ac38191a10e1a35fc4dd8e170ac2158c2a291a5a34a38724ddc6190c1e19e470191b101d601c485b80451bee127c69684751375472e3af88670ef947262ae8e16a38f158470b51c58a8a470e2b78e1ca37f08543868399237d47063cd8752a37f088c6ce51b78c1e)) (q (ReplayFast.packedGroup 6 0x188c35b81db0e2621a4435887910da1f2c3ed91851e8e23e446182f506b205bc4465185806a00e447a8f479e8e0ea41378e42a30700ec420899713ee24444b986230d6e14447ce517f8c461adc3898fa590d621b43ed83a69eff1ef43d5c8550f553ab632b85db0b920ae47654a019f1e3b341818fd490930cac01d88410e323ab4350858910923ba450089cf1bc521260298061224e1a842c4836f07320e5c8ad84790ada2124496896913e608546d4484980a6018489385890d6e36a44248917123624bc7d289269093212410a898f1efe27828a7c42f206944be6978d111f5706246a64ead865600ec42087191d5a1c9c029801100c2273c10e8399201a3eac897864d211e1b7410a872b13e621de43b8623229d45a632a8674a25f24b449790fb8c461adc38850e986860e9a847c9690d6e42a2756c05300c2004410e900d0076210450086e522b63ba41b7839708f215b40d88ead125a245c48d892f124e1adc7d2c2f50dc2130c8474ead80a60184008821d10923ab44f9898f13c21adc7bfc2f509863c3e371908e909325a44b5895d12ae188c35b8649085e09644244a0180a60184008821d007200ec4b9893713ee28041cc899706f2160432486e1042a3e947bf82590b2a45c48eb85b89d5b08547a64e339e1e3ab40c48e32a05b40b41d350a992d225ac31187109bd328041bc82f1068a160432486e1042a37a419e85cf0f8e16e43f08842a14709648b8508d84b2410a81bcebd0312390a806c5db0dce34927ffc27d0c3d3c5675e8e4303123c8a765c5db0ca219d275ac4c30aa538ee3898e37a1d245fa69bd00d0b2a3ffa3fdc8550ff5273e1c083771235216e71b81891e211ece01b803500763ad471d81891e29144685187ca89ab21d43a683a487231444359432b86561ab435786990722176c4fe85cf007621044fa803700721ecc7c0890d12de1b8441c894f06521bf427d89cf13261af431385811f3a0bd43e587cf10f2218c41a885b0b321a4c26b84d51a6d20e60fb8838907f07dc41f432b865626ee02f884f80ba07723e2c2ff0d650e8e3e28fe4865700ec42089f50722173c3d98f81121a0e8c4b78839129e213c3138581006e00e44c98f9d0f9621e441a859b0d7a273c195836906450cae37e832a9073189c2c086bf05e20d142cd8305107221543de484f8c4e160435a86c90b36253c41c82f1068a21543de830487471ecc7c0890d0cae0e442ed89fd007621044fa803700721c640fb894f0d9225bc1d18679109e0ca4352870313263e743e58879105214d4253857f13d5213e48681f7129e1b244b785cf0dfa1bcc370890d03ee253c313803713260bd47ce87cb0f9e21e4431883510b6213c19589ce909f160435e85990d2612f426b84d50d660c2c765432b806e00e401d84fb0d620da419543a38722176c4fe803b108227d43d98f81121a07dc4a786c912de1b8431386570b0200dc01c871907460ca435289bb13263e743ea87e11106213c39c912f1409213e7c0890d12de264c7ce87d50fc220943e88855109e095432b82b5206e187c1cd842522b6180432389bd0ace45d44f143a392de27f41a186f3074626ee1b7837d0e7228121d1c6270b023d9c16b896f206e23a44c98255230a26ec1d15037856a0e5430f8993140a109412a8f9d0c8a43ea7cec25522e13e0601a803905c6097c14e483f8d7e160431382db04a6166c139883710c61ea23e6c5b923ae0d5a3d9c3910bb627f449986490b9e00ec42089f50b021c647c0896f0dc208542dc883d107e21b443187cd0f6640dc7ce890d13370b6c4cd503792660b5c157825913253f96178834506793f7630986789f5b1ed43e84f9fa11a1a4a7c0c3811f021b945024f9d806a00e414e8251132645c44b74f8d83ee360a1c8c391007236441c8803b108227d46f385951c3d369e1148da69f030dbc1c08a051dd3194c39c4e21806a00e433a89a78c260a721c8c96f072200ec42089a713e937a601c803b1efa3e7c2ca8f9c9a4b19442e449a78d92253c02f8039007601841a283531fca3e342ca8fdc88f315ac8ad4391807621044fa805f00ba003c029871907222814372915b0ca61bfc33a87390a6a0dbc23c88e903b625bc09f89a70262278c2a289cf0982264c1cb905f05c6095448649bba1061f624d3c03900763bc477485951dbd11e62c080530022004c01c803b00c2018c2b5856d072a278c4de83f1126608744b784c30c9e171c4fe83df042a20347c085951f590e461c889bd0caa19cc25389eb08f21a8c36b86e70dd227f44f186450e5221dc43c8829134e41b44e749a7806e00ec27d85350aed266e12982ae88f300ec42089f5072226f432a8673094e12bc37f847913c614d44d389eb109b10ac26185511037206c43c88290aed11e64d386250a8a273c1e2842b206a43b4223439188e60e4432b84790ce50e463258473126625bc36e83910e6221dc43c87d912660e4423c91690cf911e602e806308f212ea420c58713351fe641f88630ff111e64f584af137a192c253803b1082109430e86110c2a11e44fe916b10ee21fc43c88550fb21fec427847b015621344fa899b8d8a178c2d3484d93fa1b6401a80390b022134499838122d20a744868627206d21362c0805f00ba0184031899321520b3c171890d0c4e460a425c5751ef511e632585db0dce) (ReplayFast.packedGroup 6 0x1542863c4db2183200c40f50b388561552858c3c50b31425e12c835ea0bf1b94813c65f0e6d408e07080cc9d5b094c413449d8c2212726fbc3b107e93796215903496d31afc75647cda2da1f32045c04501150b8617091ea936b161c8ed4879802a4302406c583101921b6215909690cf0e1c82f4865806a437a431c0352161169e2c385a690c31b7c8b3485f8096431a42ec6472045215e22690268ffb160c3fe4855807e2da2429c5831bed11e6386847890a301246f24847849626d241bc6e9238d20ce0ad83528fdb091c85945998b02166208cc02f023116de2c185b683f300c40fc43c780660f1a1e4c0330791027e016809e813700b404d409d805a027209bc03f026d04d601f8134826700fc099411d805e0472057c03d015d02ce01e80b2816300f405840b7807a02da05ac03d0169085e0208216823f00bc08f41fb806207ea10cc0410431046e017811a87c7010c1f143e580860f921f0c04307c10f9e02183e68b73160c2dc47a790da1e9a3adc8790eb51d6643c87588017214c00547e790a61f9a3d0c8530f411d8e42987628edb214c3b647eb90a61fb23a2c8610e891f9643087e48f3f21843cf477f90c21dfa3bac8610ee91f8643087ea8f8f1f843e347bf8fc21efa3d7c7e10f5d1e4e3f087928f1b1f843c6480f9066203a403c833100d1fd641987f48f2320cc3c8478b90661e2a413c85522b9078643181e08f77218c3dd480390c6200a3f4c863106d1f5e3eb87e890331f5c40c47ef8fae1fba3f1c827108d1ede41387b68f47209c3d1474390ce1d0a3cec8670fc51d0643287408f2f21943ce469390be1a4a3cac85d0d251d6e42b86928c03214430041e18f2e07823acc79503c101463ad80508ea71d6402847518ea601423a3c75100a1002e3a3800a8e8b1d1400547438e86002a839c38d0c9a05cc12c9072903b0e3c0ba83590d220d6c2ff868b0bf21cac43d886d103a155a2cdc5810b3516762c0859c876f012c1db51e7808a479a8eac63523a91f5638687d49dd31c347744d258b1234928dfc4af237d469631991a48e331c2c38c519f84be467a8adc70d22b5455e3869156857b08fc15e50e580924392051c0e7014540a63859028a253161c89445bf809616fa8fbc64b220d431602590c4a193012c86450d3847a434a85ec0372179435e12190d6843b012410e421f8092087a110c04904410896024822487eb012c1fa43f980960fe21f9c04b07e50fc602583f087ef012c1fb50258096409239dc70d0e751ce638687388e7b1c3439e47378e1a1cda39fc70d0e7d088e0248222841700e410547238e161c8a053c035014d029601a80a483db16340f643bb8b160eea095c0370255049e01b8126824b00dc09240cb808a032a2e6c5890b99050602381408287011c0a14147808e051a0a2c0470289033602280cc818f011406340c9808a0322054c035015104a601b8128827f011c09f412d806e04b22d4c5870b5116b62c385ac8b9716242e545c98b1217222e3c5890b8d082601c8208841f00e4107420d807208321eac03b07a90f4e01d83d287b300ec1ec43d780760f5a1edc03b07b516ae2c385aa8b5f161c2d747258e161c92390c70b0e411c7e385871ea3db01148f648418c5e21027c0c6351f01449e0249126a19b00ec8665033807640ca3a0c7410015022e06380890116187a8fac3371ded47ce1fa858b07721aca8f8c6b302163e228f7c4cf09a200a27c4c6170c2a02448844f7d868a20e40fb8f890b6a3df2813c47f09751ff632285b88e63192c23d8731204e1ff28f6c0e30902479a8f5c25f01c603a416790ab05390ede23e83b707e547a634c86a10dfd479e04580c8a3cb011402482cea3c71b148f0c5870b521c0412391c4a3bf1b142f186fea3bb189c0fb8272a3031ba432a85890bb64602384c709009614aa8edc58d0c2e083414e51d9884e12a423d51d78d8e153438151d585d646122d3c6c520c2169a8e9c6e90d8e151438151cf9ed216547a250c1804210f486051cd8a8a14aa384c6e90a5614b41dc83f28e0f1c1c34a8708a393059c0ee51c78a9214ba8e2c6ff0e0205a41a951c18d8e139435951bf8caa10d42504f359d2e400c23a90009cc339ac71181891cc139ee78e8eed032639ea769c015002e05fa72bced31e6a062472b51a58caa12bc33c51a18d8e152c37f51858caa12d433c51838caa17a42598672a2db23d4478838511f13d1e2c186490dc23d1a3e6c90911ea23c447c85830c921b8410a82590f99423e12c87cb871a1f2a806c57f10d745b44354f47842a16e23e5c64d1c751d3e3a787ca9d5b160441a87b90b360c142e783430e0134de35b86230e2521262c4900c8fab1b94774432b90923e0432b803b10821c647a3832b1316241c12a837712d21b7487987d50fc2220c898872b13e6192c2c485db0dce172476589b90ce6171c159847d21a90cae1958f4710923e0401d88410c461adc7568d371f230df41bb89569a6f188c35b871310d221e43e5803900761c447c8908f0bb634da756cf810e2621a443c87cb007621041b78711211e16243738eaca11f423c4848f9d131d3d1e19588491f0200ec420805f00ba00d401c871923061b94774836f072a46144c58969120e3e743e588790fb2076c7a3518590920cac7c0871923061b94774839506de017c02e80350072))) (q (q (ReplayFast.packedGroup 6 0x4e6011801d02724cb29d6c15b0df61bd49d5c143020b041408186b2a75301fc06e90af014a4d4406393a7886a198c9c740098012000423a80b107c21dbe3f7876ea74b13649d1c0f3023911c6301861108d911ae238860908d54e8623384550c3d4e7e0af812688b3167c22c83d4a73b008c00f81848cd719ac332861ea7370c6c09447b78da616ba251c4d9075e0f1a24ec49d09450b7e3a987b705bd4e661c0837306f2309a3b2c3c70fae1d929cbc421083e01bc03683530d921bfa003c133000e085a9cac41707ed4e4e03481dc8e7b19841ca873ca723180c308846ea71f1904969538d80da07729c5d08327131f641d3538781ca47229c2c4eb27074ca409386c921c14e06201875488bf113c22f861ea6ff08cc018803f029a1d5a9bec54f0d8e1b9c359537b820e4de60408184a6ef1dd43b553758b460f5a9b9c1070d654dc6079811aa6df079c106536d847a08729b5c6c50b514da637886b2a6c34d841ea536781ea062408d53658906148c1f85363810202929b0c5d707e54d7e1d88df70bb20f5a9aec075016202749adc75f0ed14d6608c931d02694d5e03284baa6ab01d4059535389d6049a9a8c07f01ba03228bed02b210645f29a7c7db0fb2412c815917ca69b1a1c9a5c8270fa221fc8be46878d0e1a3c9a4c72b268f41341ab5345810603a40525079a3de4cb4294813d20f14d0e122820ca6830bc41a28304a67f06c407590aca67b168c1ed533b873203141cd53398daa44ec27d53378bda1caa99ac2f518994cce03d80b0a663102c6ff4e0d81c20afc706808aa65f1d4c3f185d4a65b47bc296532b821600a26fbc4111bed4ca60b1812c831f02640c753278a6e045c25f84dca64b0394054532382b20512990c0df01994c7e08c931d8ee61df298dc64d0e5539d60c98e74a6331eec18353178d820d141789315822e0c1a983c37b260d4c4e17892b0a27f44fc8385311846a1d5a966c62525994c3e1798358a61b10ac225530b822e137a982c75726094c268a58788a60f04c437192f6a60b205c2a05303905a15ea980c6c30dfd4bfe3618720a5e705d497952fd8c521c5a97dc10102814be634485f70aa14bde1a282f1067d4b0e1bd81752585413e4408873209d4bd633f8712a07b05d41ba903ca5e70dd494d52f183ae4bbe0c08f22a5db0e5c39c52eb8c7e1c8292dc53524b54ba636a86b2a08f209488f91891102411a973c1f70d7e166a972c6e90dfd4b8e1c9909ea5c30bc460852df8bfe0d7a823c38f208d4b7635c8714a5b71b3c39052d98b9e166a96bc25f053d4b5612f82d0a5a7097c30f52d182e24b3e2608552a59b0f142ce52cb885645ca964d1330c3d4b1e38991010e594b160b9929aa5870bd494d52c18c724afe369906a8b971b142e552bd8bf61542411c17310454aee35d8712a573055c09f52b7840e16a295ac215055d4ace8868f46a563160c3708c10a55f20c439650b780c642da756c64f1d594ab61c382f5255705d41af85ff22e5415e3689056a5531aec38a40ad815a193c15852a78eb621a2952c34323a54a8e2c186e1246544f625f913ca54346542aa529f82621b8c8b2529d85ea0d6294dd0a106b14a660ae8144a52f1e4c412529581ca11b2949c7bf0d254a4621a8570a51f0904111528d80ce01ac0ea528b8bfe155a944c4c909f14a1e2819012a50b05bc1ac5283894e15f2149c2930c3d4a060ac813ea4ff1dcc3a8527d840e49ee31d85aea4f31ae490490eb1bc949de179835ca4eb12fc26d52738e5a417682e857a8fff1c54435857a895b1ffc2565271a23e2204396526f8d6e1c4a936c083215d49ae0fe829aa4bf130492f45cb8dce172a934c78b031940e635c86db0a6e40e42bd52678dd6196439b503ba07615442f885f70e26440439452658d82304292fc6b9213a40ec2a8887b24bd498e826872ca07320ac4148749205640e2930d02b0aa2497e2fb8728a4bb075c7b3525b8b9e1bfa92cc01f05fd495e31b85d90e3e1bfc274906a8b9717642e55251a23e154a2e5c5c70b96180c32e912924a2087292ad1010e25494e4038872a4a3078c2d4524f87620fc2926d20909524032925c71322ee0d62924c3c509b6111c3f98804a48f1bac2ef86ff0cb21bac20a84230b8d491626484f4a487099c05c82d0a483090c10e523f90e61c4a91ed1eb07aa13ec0b0923ba1c248e61878124a46f136476d5235a2261542917c3c70fae01428d0c6370d961c7a7b7c415082e1bfa2f2cf731ede140c77945a78bca169a85bc6e90a8e01bc03680690d8e13248d090b7083a48ba919d11f0f29431e1e290c6a4631b0c8ae84230e0548be27d852f01f204fa916c15b027d48ae29b9179a13a45e2914c2d105a6099411052278a12202c40f522582c20492911c38f21162072910d0e1024942c631290b0a18f431c6f2521f90f6444c6f2521182e2484284ed1130e92427290ec3c50a6e12fc35e84daa43704dc3bd8746a433021c06452178cc248563728736a42714d438352118aa641fe83f857aa41f166426d920d900e20ea905c55f0e3d48263148712a40f18e436883d120d54816875871490bb12a442e52038c52471c900d0eb0e2547fe8bb835aa3fb1fec41051fb8c7a1c828fcc65f22ad47ae31e855b0e3d476e07681d4a38f130c8b6c42b0aa1459e2ad83d6a2bb1b0c38050df885e) (ReplayFast.packedGroup 6 0x122c30f545786e642328fcc395043940be2b391f885871b741be8345205d0ade15b82c30c3d5156281813484f303d4181811884e309c42f98278a8a7057428b8140a8a3009c10653118062053c01f840f2621479e24891e6a6a7058c9a9508980d24222a27c4952431513626485450d8e13eaa25d31d023551262088495249d42460779090a88f0aec10f801f0195511603d80aea7af13049eb484f8c7e1a6442787209b4f052c6c7c0f3026508be1178da71b1d510e3ab87770235510606e80c780fe031aa1fc039006a0a82a1ec07701354d0e2c3858d268550ee03693929a4f036c0698d26a87307746b15167a2ce0f52a1bc15701f2049aa1ac0eb2867057c0ee5431835e0b52a17c15f285b03940ee542b88ba0292117c235045e36026c3c0330062361a6bfc1df1afd372e2da8dca823f1d443b9811ea85313c423183d8a84f005402a80a4a84b0c6ca09542380fe032a4dac4151369508641387d106b9507e0ac941d8352074aa0dc15f025950661ac818b0f161f4aa0bc6a10d321c02a0ac0d10ead1f9e0ab87e6a827161c2c6906aa823420c3dc540f8b2a35b2a06c0cb28170e640e354098d421ab42c4858b0a5e14b424183f2817b02f42505407a5160d72a02c5870b1a092410650c1a1821372907c625078a483aa01cde709b2382aa00c1731d69484e1758678a19b161c2c583d723d64332427c3610c7e213a4ddc5870b1613a41eb49b58b12162c28983f4909f1a8434c89b50e02213c6be49b58c1a17ac4dd805d05d626d40748678937735f44dd921291370d0c1d243a38dc20de47a382150745225e44b889b00e14ffe448889300e14fe622b841907a94fce174824f0ce94eb60de8180a56f05840964e8786ee3a6a427ce8702ca213a909c6a10d323a1c8e48702a17703a425d4f6f8d421a647b7506b848e0832819cd631aba0c0c6974ea5a39235f274fc2e307313a766f88e070a063522743ce8723653a6e1be8c1e9d330b8c33a4e8d849e0d4a743c06701d603944da4e8380ce0772734c4eb2651398e412918906b134b621785548e4b1b2c39249c98da64ada081c03f020639a22e2c6030c160b4228fc5410fd6205a081cd2d1a56010c0208e9d1d0e147c2e085c502061bfc38085192759252631d906a8a3f010474380431d3a34b469589490442008c0f581030a3e42ec0a141038d8e040a4a4c0431d3a01bc03589491d3e14641fa8025028525260208e870482090c90947e781f204922e1c3b107ad040e0218e9d0206148c751432d8fce205a081c10300823a1c0218e9d21ae3a941968e9f129201b40378143004603e42e1822092930cb474f80431d3a010474390d71d4a25249ff81429293040c0218e9d004a008c07c83f50b87398c0218e9d00823a1c2e186950d9240cc36293f31d363a0c26c859513910cb60218e9d00823a1c86b8ea5020605740a180f90d9240cc37d86c51cc63a6c746832d1d060c0c2ca89488207010474380431d3a34b4695810302ba146420a8143004a04142e283f482073a040208e8700863a749fc80411d0e010c74e8d2d1a563a6401280230206088428f806f07e93a660ac80411d0e010c74e8d2d1a56050c09f851f035207ac74c8221047e090474583a11d19147e28f85270d6542ee036806b21754ffe0ad8706a7fb090411053fb81f2055c0a153f98b82171437f53f783c608228f5c6cd23d54fd607390ae9f2f0ab47cb53f3841a0cb412485c8a483173492085c6a7e316bc124906a879b18e41e685aea7df039c077846ca52b03b494a53ed8c6612e49f5c0e508dd4fa633786690c3d4f9e07591c8a79f212476593e3047e4f3a43bc87722d54f963a48d36a7c719442ed8672a7c318bc8f0c6c50bc6478296cc1ef25b14f7e2c486ef25d14f7627d846309f14ba626492e8a7b718c497f503b8db6130c81d467d89864f6233dc67d0c0619ea430c58310c14f6638990eb21bd4f5e40d90dea46f056c0a250298ab640a2861c58921854046808923720394f560eb8ef2a7a740ac8b550558da241529e8c37d0e554f3e07782eca79b1cac2fc8356a797111c2538672a793194c8ab53c7a6820bc494953c59b26208241dc7f51075083e124820ea78748943814a25944a29229dac41d07a94ec61bb825526914ab6097833e949b437c51dd11f10e61c5a512d3b114a21b948ad8a4d149e1aec51d86b714961ae452293b114a21a0c35a8a250ada290c86f911f10e64ed2512c1d727864ab451253c3a0ae4eee2b18f78a55b09ac92bc3691ec1293631893b114a21b948ad86b5276229443908a3d255a290c34193c3141615ac523842f0aa2208441287fb2312293451d8361277628fa526d3b114a21b9435a86c10d7e291452591eb24ae290442e8a4ca78706449e0ca3d03ae28fc1cb83711ecd4ab69d88a510dca197c813856d0ace1ce45058a4706de04c49e087cf103e4ab451f53c18d0a19fc34186b50f86202c19f850b277f0d0c29a8702a77b05d4791480d87be20329ddcf9d14494ee612a8356a76b18bc2f185a9040e466451253b1a76a21ec33f93b10e594ede12a8a24a76b412c88986850d0615442ff8a3f06ee0d5a9d9c3d110814ec61be8a3ca0af190482b53af82623bca5d1c16723b52e665d1838917314ade31d92b68f8f3d1c10a88430f8e0d029b4c5eb065601c2996c6f726d1)) (q (ReplayFast.packedGroup 6 0x194176555384960bb2792c2111fc93b0e2608e47885e155a232cec31e4a0624723445388a6119430f55518b061b8410a9502aa9f1304aa5554d8dd214b2aa5c42b0aad5526a3280a4aa8f039c054554588360f5a794c5d90dce17220ffc1ff00513b1e88987da9c973b1c79481891c95550e02583ed00515506084817eaa7f13042ab553d853e51dc96a553b808e01140e7553988d611bc01d9110aa6f130442c53f18b5e4fc4104514d8c66195421a91bf093651642e1846c90db198c8a64601885618044139189104221b288ad10709864452a9ac6350cf149ae130926a870f310c1c38b26aa6754cc1bb8371188554ce642837d183554c607c8140aa5f1b7481590830e5617e48b8552d9a6e21a4841902b0d6e188c925835b0d16060a0f6c1fd03d9508612c8649284154ae16d825323b954a612c8d3722ee45c2a93c71310d2420c1bb86dd22e217e492a551590d217e4a8a552584be18d430f552382ea1cbc39685f90bee1a242ac55218c4a189c5af4e45813239123d7c7af10e9495692a872aaa3f4aec8bb908ca50b0bcc94253b985e64ee29b4c5e926d14df62c4937ca0f315a483c4b798b062de28d7c583235d1fbe0a987eea6e705349b9412982c204a28f9c04b23e543be21590eea1e71b7487943c988020f22a79c40f29e549d635c927485a7064c16954ab81aa52aaa2ec07b28b954760d881d680130354004413980be04e295cc0f925711f1e37087c68d0f17d434350c78d7a431a8dbc047236d09e60a88278a8bf0354a2f5455829e515204fc0d5013d511e0d281d4a7e70384a2353a58c6a4fca9aec0d126b9128e20084a2a6bf053c9d24585883a4d7a0f0c58503c11d662c28758a9eb0924a7a445988421162242c417090952e621c94b8a673048499c5469848e51a2a31c41d28c5526e121949aa89f06eca27539b82c24e6a430c64710c14d962099364a6ab03449aa47fd8db21ff242ac14b10a9214e36c8852aa371bb423c4851847e2142a2cc07f28b1040e01e81028b8710442e1542381ba508a4ddc41b137549f6369927ca05318f4814524f8822493a1dbc413076d1c6630387188b7f10442df50d38072434a879c389211643caa6fc2fd29bd4b5e17192d6aa33462443a8714aa2f1b948ad5515a1060d5aa88c1730aa932ae63e8cab17fa0bcc55485f10be605cc950835c995732ac310951119d6544e1b092daaa2332ac3118ce72a1b178c4e450f786ee43da655cb6d0c4e339c3158ceb0c5a32ac8d0950d08ae2102a86cb6d0c4e339c310950d19da194ca87c5e30ce554365548c7d0be217cc1bb817325420d6aa85d19506b9542683e872aaa0f17b42f99348a34f092c8d35505848a08221e4c14f075e140c1e4832d865a1502a81c8590f820cf218fc161025a0c7c18e54b587a652d41eb550181d202a22d6c6d10b5953fe209848307ed53f601f814f0ea94afe10492bf041553ee2b4852aa433038c24481bb243153e632a86770c1212826d5c5411b5604d2a7bc663093d4cf620e933ca9eb168c10654f3847653c60aa8754a9df18d433b54bb81ce52eaa76c75f296d53ae074845d26c553a6162861ea9cf180c309829aa9cb03b48e454e381c6032a848c24d21215386047808d0c3d12162de848507e5537e17d8028a9bb009c10554db81de12ea9b6c1e326d9536624480e30975535e32a843529ab18cc30f51b782b246daa69c6ed1dd1534633083950e71533e17d82fd2265533615b80e10115532e2138446a9934aec17892a6a98f1a6c3518702a98b104c1f9506982be074a169d33301ee41a2165c2d30c260b2aa61c6c30e45332658d856b19911c9631b8724a983220c39754bf90e2364c2ce54bd8b16161c1eb54bb810242baa5cc0a104c602426c7c0f31b1d4dc60a59370a897148c0a05373869a512c099410982124dcaa5bc075296d415631c90549d0701ac74154b781a20272a5ac6390b5152ce141861e83bf077c10b54b188be0292a57c41500e1517e03d945ea95b1bd437d90e0a957065ca2f48198356075240bc495035e4d422a1c757102e150a3f7c819023501463f78050a9531b9c2e354a782ca0d4aa52c19103ad50ae074942a8547510c3b084d3013a11041e942998532182c1515339803a005c00780232671528e37986b2a0d341a409954a182ce122aa4fc5b1044120663bc88190a81527600e90aea9371704110548b8312522aa4cc41d07ad525e20b83f4929308244a4820ca92b03948575493876210441e9549188b612eaa47c41b0a9d523606c84450139522e03b809ca9130ffc1f05487849e01c2a42c1672907037c0ed544b8f921e0a6c7c14b2896363aa40c24106a54bee0cf92faa8ff01d406880b0a8fb178c3178674a8f710541f854798202050aa3bc07f01ba0292476c8ef11da01c2a3ac0fb26a54e060219380a8e7003c00b8070a8e3003400a8070a1bb4374093431da1c2049a186c31d061a1acaa29c10528a50ece1d983d4a8df049486ed0dd21c151b627483d2a8d71ba437383f4a8d30c34106412982520c3c18f86b2a8cf0c6485e54658106021430f54638b460f529bac41d26e9518615680aea7ef08f49fb545f88ea02c2a2ec193055202ba999c1932665510e0179442a8b700bc0a9840b2885027e03a8445013d484e31a9212a8b30374857448b806a039403844818902) (q (ReplayFast.packedGroup 6 0x596611f81e905660872b2bc383151935fe1148d7e800f1dfc3cf8006acab01d40575653851652eab28c145027e1ba4082564f8d861c7a7b9cfc71d8a13647e04f6b9ed63dcc26c8ebc889310ac316809908921014986527f82a603d493f564d8eee047291ac42b246948ce00e806502491e1e8e384c32465002e005878702f5592e257865522c5592626190deac8f1f4c3c58173031959160b98d2cac8703cca215581ab023e72b03c42b104d548e1c79522ab630ba4b0354ab80f652aaa2ec0d328b900261ff80088273015c09c55a98c5e56c2966c6bd259951a631995a8a5a71c2c96950b18d7a42c2973c62725cd079e0f39468a47b1a9491e54c98d765322b20c6330ce958ee312963aac0b0bd4b0290a2ac7f107c25d53b784b24eda2fec81f104a30448c485fd06b91cee257849a8c6f1cdc85f873a87a718dc1e94b6b81322daab1ec0d9095958ee1e294caa10b031484254cb8952532ab1cc82b0aed4d660799358ac6f09641ab56358f861a4ab19c2e329dd58c61d883d4a5bf412c88992deac5f1dd49b85431836250c274cc6350cae3a62b16c6570ce958a632a849eab631944ad852c98caa4b2236ac6d509ea13e41e79628a9eb05cc1ac52dfa5be155a422c1e329e91e6e3cd8844a57b0bd426092bcac1b1c2cb06562b87320732ae7d5cf2c2958a60918070aa7b097ca9e55138c7e544ab0dc6632c35589e33192d4ac4b16fc2975523903a4134a91562384be195c17182ccac43462444187d3223e130c395961f8bee155ab0ec657059d49fe93f811ca53b05cc94e561b818a0b3ab0cc2d70749585e0b9954aac2b192c39555d785ea0e24aeb561384be0b3ab08c6090c2219d2934d2690fa51e5613d82890c3d1b4e2c083c50f2907fe31786d303fd57f633c95fd0ce9583ea8392548bdf13042f7560d8cc64b4a65bcd01078a32da2e3c6510dde175c2e353378c6a19d2709c51106ad17d62ae8e128bdf4cdc2f785f524a916a632c86eb0b51550e5ac905317cd1736aa185ccac17092c86c52a78b024a9c69b5489808e01140e35319a63221ba028c0512911582612a90f2ac0f091ca7393a4ac0b08543e787c306790c1e08b875b060d02ee03380bb245157f617095fcac0704140a35601a1160d7aaffc2cb048648a2afec42109754ab61a192aca57b464495e887d0bea3042183c7b9060d57ee1218222a66f2164608887b10de4cdaafcc64d1d6a41f488355f7a9c20612436c43510d94af6394887d257a21ea8a6c4af229957d62e18468a8230bcc12a81f706ba50441845349871a193412c9348abe7420c41a55f1896601c2abfc42f2afd57be39c873b0cbe15c223dc4a708f557b631a829ca66f4cdc38953cda056420c9e655eb8c6a0a7a3e5c2550c561f2aaf4d201229d47fe8ff8714a7e708fc9f954218b065082af3c0df019141261bb9048abcb5404aa38678abc71bb435955e18c621c7a0ffc3d303fd54c618886b29e9308547a452b584a60b6c95a521f8eda02ba905c62b2a4d055e0ab9530a21f0e0498d4799a43e1cb217cd10f1bc907e617c82f70e821e640fc504782ea411c2a946cf8d9e482a9e5c625078a10ac32986311bca20846c987f32162173c9e555dfa23e3792aeec0e52365576e12f863505c654f295ecc1122264af2aecc655095e19daaebd5072a4d56ce82595b2abab49c475a55d3818a46faae8cd371571573e83e90de8d271f3cae746878d0e1a4c60891892b9f21f49e646878bfa1a1aae6c3811751572e0e781cb010e032aa8cd519211957267f98feb09b23b32ae3c62b24a9549632b95248a57105c29555c58a5a14ac26783f2ab87508c0e455c186ee56fe1b98bd0ab7b08fc176486d895e15a443655bba34a0afc8df55b985e62f62aa0d4e12a8156de0b88f22ab6b05bc79155b38d1e2162ad8c5d70ced3c3e25f8f0eab5f18cc2579558ab5b332458d8567165133260c8856d199156ae8ca92ceab5312bcad3c43508d9569620c83daab470f1464755a182de3c42acfd07f229d4c7e079814b263d5676a70955cab37059c0ed55998af605d44159113259d4b4e31f884f25a5565e20d83da8e7f1bb4330856b0e7d5656254881b1bc90f4e01d80390b5d07fe0ff83d28e7f0e5439f50c78982431aac9c0550051556e315905105b6094caad8870ab23160c323842f104d1efe3df8874aaaf094c16d9556ab1f5194053558d82de0632787c37105ea3c3aac3c2f50d72561aac5c1730aad56260b79568a71712fc9c5468f8bfa1a3c1ab5587897e3c3a9f8c6c527e138fe0c48e3eab0b045c4a955838d3a1a943825581a2ee4142abfc64f104d55f60b98ec2aaf7420c8a59094aaf3012402585cc8f43187414e4217842e1e843c0557788561122abac1710315046607a8118a63f4c7c0994beb992e27245f5557382ea3b0a9c5c583271555c6870812aaadf465498747c5804a009c3e2520da41a16727cfc2f51f3a1b8c7cf556d86e609641ad556ba30e2182ab4c37125391e5626d88070f29559e8ca835aaacb452caa75563a226412c2ab95618bfe0d6a235c3d708d5501e8a59083280d557e3c6818aaabb04240c2555b8f5609d2a85d50b2a9d1eb613a818d0f161eb29c5c6df182107b617d826103d917269c5929c8b5308442e443d38f6e16a420e83d2aab310d42375557813218b413a555580d6) (ReplayFast.packedGroup 6 0x203632385350a8a2614261880cad031c9c23996810a8a15bab40c9890a6a59feacf8980acfb19643759578acf71954304847f0ce552a62ed94a888f718d4171919f0cf202ac23d56798dba0df47f24533808e012c29956778a063c22b3ac0a5015218d4a3254af809652bab39c2150b7620f482590a2a4d3026493490628da71af43695671885e45d46a585baacdf0ddc9dc474fa8ae1d3ca954da58b1a08946d2550385e21b041a29502a1370dd484d42af8c920abab36c38d2c43193471d52df8db65882183c4c10d820c1a0c1c4c32c424b7c1af887b0305391e2618e46acd70b8425d56698db61caab33c6850e2516ee36f85baaccb12fc36d8686ac0b1b84b0252658982499293bc3770db6130c0b985572c4255827d6c17324ed02b612c80ad1f5a40c2890c5810c46448469b566390d21c5a288c51106b944b68968929259959866c992e6aa4f1adca934e3b9c7659843429346acc31cac33f8e3aa50b0dd4942526f8c4a49bab2fd11f110220948c4965d86ee17e2157c385214608547d682aeacb70924105561fa8ca028a984c42b26113f6e1a28fdaa613155498481d8a20f40ac8a584c32c3e441a2ddc6470b75583e3608117061157d631492baa12f1a44344838d2116425aaf8c6910d121a0caebc3772a2b541cb0795150e2555fe0e58087039d55ce3648039006e0ca2ab5c4b1017945de8bb96368e7710d439d4d7f808235fa8b1c65322c549ce0ba9272a13705d4217909b0f1e444c82585570d22425aa96c41707e53ab62c08eaca5af18d496b55098c4657a2a6dc44d0ce5521e13f93f4812f1d0404b8746a7a319cca6d8674a7933f042ca8f84a4eb025c0c65253878a44b49299274a69718cc21a80c5095e57d4a7b526184ee035c139507da296498264fd14f20fa327a756c6271d592e96325864d174945ee1be909e8e37188c38d418b831613642bc426d8bfe09b281ad035223e413a2fcc72f0e5a17e48bd52bd84b255fa939c5530d224bca91fd1952ae5463625f918c89bf13041e284dea3c718d4a738678a31b14dc26d51598c96109c9a5510b86ee54b2877c6dd2579430636d925ea04f15b48135099aad6208282fc6dd2bad38de3268259071a38dc96e50398c6618d45b04c9f8c961ca264ed5091d6926462178990992f0dfc84c4c918d8e1c0a644cc99218e31aa63ac6c518e9112e2f1867a84db09b42254c818f760c2263ac6530dca169a5d5c38324e52d766f293c525992c1620a83f495131ba438245a78c5e178ca3e91df0b4e19cc8c6870085f30be45828a8902e24bc2418c83122164abc397911f0cfe17b491f4a4d8842521a17cc2f91921264632591148c4318b404c90ee85f30be46448a4d190231d4310856d193e1b6c8e3911f110226443964621990231d432a86210c62293422082f91912417c64f86db238e10ac88a911f0c9a22045d5872d018a0dbc8cf8b5d151257948ac4c8185f232245268c69a38e452c4149076949b31a431091eb149a40ac8a582f9191232048a7917518ea17dc8838c9f184715b4a8b4a4d8c4231a48f582f91912320429b88290af5188617c8c89193a32443108c9f149a40e46404a4d993a308c6348629193a1c5c5268868984732743108c9f05f2322481d86b7279129363108c9f05f232243d6c6db229640ac39485f722e9188664e86e52a2e1eb4310862b0c462d7464b85e31392478a3d6c2f9191215b463a87998986293217cc2f9192111e68a781170982430217cc7ad19020be43748479193e1e648a7911f11024f423d6c2f90f5a32743748479193e1e6461186dd0e5222043a58beb0ab641dc6344beb8d8657823d6c7990f5a31a4a8d8c9f17d621a481593d18e521b746114beb97d6320469b93c9a766325a5f5c6b91a6e414464b8b5d0bc64aa45f547ad8f5a447417ccc750ad24f4461186dd2792327417c879906fa1cac43d87490e2e34dc3148c97276631a29e4cc2318ea15a43cc93c9193e1b7432a837d0e562204441874b0e9a308c1be8c910c6255de2be83a9094e0b5c33c554d85e21b0442c42f998ea15a417c93d118461c9c1be954d2ba62eaaaa6c2a529f70e6480542f9990231a46118c750ad21e6417c93d1aa2e327a17cc6dd05f149c636e93d093230df461147f78992151429647998f322eac32687adaa36327a3ccc799273a26443cc816d0e7e327c3258c75018a15a48df8c690c8617dc61182210dba1eb425387f705aa15541b792708f5b2644110879902da1cfc64f864b18ea03142b491bf18d2190c2f685f909421874b0d82d705c62a245ae80990f5926463cc816d0e7e327c3258c75018a15a48df8c690c8617dc1728991094e1fdc168836f0aaa444c43d909f18451fde0b685f70bda097c5ae8a890132155487695768f331cfc64f864b18ea15a43218c230f321fdc4c8c2e5018a1284a7c861d0486586a3ccc73f193e192c63a8569018a26444c78643237e31a4af881c929f60fa43cc807101da59723ccc0c50ad2072439f8c9f18461b741be81670f323204264954ca9f715a4a7d849d083e059c25a8070abe31cfc64f864b18ea03142b4898f132204ecb2d849d096a57c2b2dc13b0e7e327c3258c750ad203144c8898f0c860fa4b2d80712cbb128417386090cf1596e61187f7894e324439f8c9f0dba0df43fb872c8937126c24f80c50ae5))))) (q (q (q (ReplayFast.packedGroup 6 0x103c2068df887574cc4704410d9b96362408682d70b12161c68583431a6e21d43a683aa821b16242c38d0b0d6e317414d879b1302183435686170c0a162c34c8677083246e4a5e83d509f2116c25c810d053a43645c5834f20a2304c43782f103ee32026c4cdcb0f364e5c4c085870b16362498c8e1f08320f5425c91b31be94c669cb89810f36183430284a70cee4c6403690e31be94c6601d88471be946e62c3858b27f1387e6ff85b51b4137d66af85b51af536263cd8d89297a01a48d98d6e9b130a6c6c4879b13020d0c30686ad0c2e161c302858b0d3237d4037824b069e0f5433b8daf08ae116c27c829d1a3604341378b8716822d5435b82f1263234da6fac9811b961e6c01d86ad0b0e162c34c8df507aa387c22b84b92371387e30686050cee211c6b74df58f360f3c2b18dee9b974e5c4c085890096280c6fa8e1e8537091c2c685870416213ca09831703de1e6c1de939713021834302858906a2372ca1f8a071a1a317c14d84190cee0b8c5ea821506f20e646cd543f8c461adca5f8d369b9716342c382470416504c18b879b272e26042c489fb1a160a6c2088dcb1ba9171e0b085c6a72f16242c693fc8f371e6c4c086050c1a19d4784867301de092c35093970b0e47a40b4943123591e6e4c086a10d3250fc37f45d58f361752a1fc9810c1a1814a1f841f0ce550fe0b4943f1302183430285890b1a162c34c86730cea1c8412580ef044251cca38832b005252bc5018df59b5216d46fa543f9302387a14dc6050c2e50fc306807105d653bca36829a9b97372c6cc568786324adaa18ce1f1bce16546c85211a42235ea99fc60d0c2e181417382cf01c619e24c0c9810b12163412782210c1a185c99f82cd05aa0384a1890ad1af950c630686171afa50c470d533f9302185c30685890b1a093c110933f0ce20b3c0718d7d2be706b4856533f9afa372499f8e1a9303378c12795f306a626049f2cba106e22eba6f1c3991bc526066be860d0c0a5a1c4c091bd0cf126062c383510c0a2604075884f27ca4da44ba8a072a522662b43c06923655a1612786a10d32370c6e45683849e0d4caf9c1651af94b9e97395f327715a06073967fa8e242bab1cc5870b1a3b02b16c6150b0e18142c5916708de0f526e6d3dd07a9372630686050cf1345e68b8dc9088a3732a01d4031a7557860768678ab2716342c5805d2b255616121821e9f573eac697555d87fe510aaa9c06100ba0bb2a96c3bd09f5541635086990e0551b601c86170c0a0a7c10080e900e1503e22d83d4a7cb0ba417591aca7af13b480c53d382b2074a926c46f01ce469a26ac4d51a6d1ebe82887af2a554846a078d5ca413257c2cc51cd85e60c128d5cd911b6e09bc69151278486449a892c1dd1ac1440e2c4858b2a59406620d94bc9e13161c2c682871d830914105447b8cae11ea751d58511793986173962c931b182c3098674930303acaa9497d883e46aa49fd0eb25b91e9e3d387b091fb1b6464f484d81ca0a723fcc1f7022e3b0232dc5611fed17362a286fe8b8f0c641a9459790ba1fe443045338bd217ac038427184e2262228ad0171d4211d48094507a032405423a8ea284e309c429a8533130a14544bc804b008e3c2480a850722da452c41485968a2b016c02b85330a9e14548f589948a6714d41388515132a1c2c02a8015008a011c37485330d3612f4356955d1146484446a91c90391165e02580450aee40fc253849d12f9145628a897904e2012c02285350b8e25f424e8435094e12942bb865f0cb620a42cb89988b8f09c40258047085e545c4cc864b222a446c4c28623131a171c17c86d924be47344c0451584e2012c02285350a2a12744be84a90a11145629a84a70a132034b1c42718a1225f432a850912fa09c44ca887712f2012400b801500a6006488292fd10d2452c8e389850ace14542e6899922d60be2406d1130e9245b434192088b2f4f4c17c4271901a2634284897d0c6221dc4bc85970d9a09c438f45978a6a431c4c0427184e2129c284897d10ee25e44c48535109a15144c242718a1225f443b89790caa20344c6804b008a14d424f90c713021384451967b101a263429a850912fa21dc4bc80450caa012c24f90c71302185421286250c62160438580491092151499682f90cf2261417782d70dbe45d43c388210d7e1fcc3d5893f2a2623f404c930d0b2e09c243bc6550096011421a9124901b14244be801b00b6178c42091a12c9651b2284c80d131214d488189951cc21a0c33f86b9130215149eb89850aee20b4414880b205614248fb83df10ed440e40689890a6a440c2a2898527ae49342bb53d789524ecc4bc524d9056444cb2451038e16203436285871312015c02d85350a9e260428a90db27ae1b1400c84a70bc6440c380867b21260c2c14395049cc320344c48535249a25e49d9967e90ef2664b3e82f8901b21dc4ca847300b6015440684bb094e262429a91eb27ae260243bc98d0c461adc43b867d130921de2a295e9130120364c6880d132a012442482f910ee1adc4c48535249a25e48b185cf27ca20f443089850a8a54244c0487790ee2662406d68113321b0c29a89892cfa0be402b804b002e0054022805b0c62578432987210ce619e42e790e3014620342a789810ad623540c3914f2296228c9a988290af205c473084751e2d) (ReplayFast.packedGroup 6 0x1a46b280a9051653ba36ac6a10b0e162c34c8d111f564f5c6ba8d6509e25a1ca4c8704879f36a46f383cf0daa332c27894bd00d250ca665cde701561b546668ccb0c2a185c048803b0d421ab435786a70d32343c08591f12b26348602b81dc9a1f02ac36a8d0f264606ac69081891a71343e66689bb0d421ab4294884d0a5d33368dc803b0c1a185435686af0b0e162402585bf1bee170c7c484a109e2148c0854ccb9a1e03440168de70daa46e46a989bb1aaa00f4055803b0d42183430a86ad0d5e1a9c34c849f1aa211d46658ccd0a5e47c46ce8d3c999b18546f391b90c1a127c01d80471f12333409e81d6999b35640d58570999735448dc8d531376355420586a10d5a161c2c4858b09e20f64a4c94370882356c2978d3d029e140c6658d8719991b5609293930c2a161c302858b07aa11bc07691c90d5a52f434c84f90c0a18542c3858b07aa317c237412580761ab42c3858b00da01ac02b806502ce52f409283d48273185c30a809100761a8435686af0d4e161c30285890b1a162c34c804b082237dc7c483d508de12c4241813903aa04f483c93d723e104e60b38138879f02ac6f3860d0c2a161c2c4858b01ca370c36a85bf082237dc25083d50ad226d423183cf03a91b566f38dcb1b5237546f380e50b0e162c36a8463271a0f5236ac0e5239218546e1860d0156127c6e28d56879f00ec356806d00d6015ca5e81258daa1ab434c83cf09f2057ca3981249aaf355c35086ad1bc205cc0b8852f03562bea6f0ce0502e605c46388afb0a0606ac6a34dd59baa379a640c0e5190137560728e0f1903118c6404dc58b0e162c6ea8dc51b86118c6fd4dd58b1211cc2df84751b97372c2318dee9b9b46cc3824dcb8b0e162c6e2c3d500da50b26e1c5870b161064a074da99b52386a6e0cdfd08ea37c26dec6b70c4648226ddc15925f536a68b78d7c9b371a8434c824d1b86015c8c74d918d5a161c2c58699083a3734a4c4d8989fe15c26c3c5d1095935b69ad809a9a8731ac0ba8b1492330ce448c4d0d89d6158265ec45d2a013206054884f0ac5317e0af91ba97bf069ca414b978346075a5c5c0ed27a527e610a8892909b06ac0eb43278d5e1a6478483272685175614894588b270b541a582d0865f0df45cb42dd8fbe44c2166c60d0c2e011402482d4821b0dec1b88b08818304340608c8106620e846d4834b1b6d04362c982cd065e2e841718b552c720da42c38c59021a1abc34c82dc8b271a64166884f2c722d542c38c59021a1abc6c88d7d03ee2f7ca1a8328859b18342c480c10b1a0dbc30b832f17420b34110806b00ce449408680c10b1218341b78617065e2e84166858d044201ac03383a128710cbe9cc80c1821a1a8430686050d3203046be87032bc24722060cdd701820cbc62f80c10c0a1a6438f8cbd049a3c244b989750b0e316408686a10d5e1c0c2f489bb23a2379c2ea8c31078a310c27585928bab043435086990e0603044b986050e3e32f412689750bd247444dd86711e121abc2ea81630b270ca48198bde865f161c0608c5905ae0cba16ec3251f1a2f7a060cde30b262e2c16e80c08bab185430293ef08da51c4051434b8b12163411f8220865f450469b42dd85c60da2060c60d0c2e0cbc0608d0d07360b7416781ad038a35e216ec5890b1a08845a0806700d607746bd41fb8ac235d2060c59317160cbc6a186af021a36641b380c11b120b740fd81490c2e18141a58d6306d221340ee42dd8b9e0434350869905ba361a0fdc6af021a36641b38d89018207ea16ed3d70e0907ee2e7810d0d42185c30286990e0a4f5c0fd8369285e0a720fdc5cf0b0e3d049088d611aba35b44fc84090baa07ec16e932e9b3355cc4a94d89821a1abc34c83290183185c30691e50d5a1abc2c4858d0b1642ac19082cf059a0e6c06081bf03724caa6a1c30117160d9c2c94d4182ea05cc5114d0d8c1a185c1668b411bc1342e0ba929a97ab18141954bd384aa384a197c32f17162f542c38bd30c461adc5d782f5249605cc5284b8b9716213c08686a10d5e161c302858d0d321c7c38092310e0617acb2d8b410652058c9a99473267e378a65ec10d282d32060868dc0982706b40ed4b8b8b26213c1b14b418b1216344c0c2430441164e34c86051b8a1c842c98d41073606a46b24593930204346dd86170d5e161c30285890b1a1a6419b8d99044242ac12190cb064a360c6ea8b41181e30545f785932b01260608683451b750cbe2c4858d054a08941cc8d9b042a04346de83451826260412c85871a160cdc6a1832f0d5e1a64b1b87d10f563204686884f17162b1416d862704e6555c0f78cbd065247aca1b4c818b12163415282250732366c2c382151a1654a44c04c5daaaa438a4c0c2f9042a2eba3cdc06d00de0d4a086c79b13021a8434c9061021a43343cd43ab82ca0d4c03391b28537387c6f5422f9bea35ba086c79b1302043450391e90076161c2c589bb08360f5430686150c0a08bc9268676821b260430686050ce6161c2c5879b021a106c1ea8dcb00762604117c60d0c0a12e48d38674821b372c9cb8981053608bc3cd803b0c1a161c30285890b16043420885bf0b860f542398441095e19dc42383ab1ae6317427884631ae235746af8031008234bc68881532c79317612586150d5a181434c846f09f2039c86c43ab8756)) (q (ReplayFast.packedGroup 6 0x6c409c86ad0d4206ac29780ab00761a9c34c81f323e2016c02c88b711460b3445893ff113e0f7c1c28dda83e71ab434c8139190213e209cc9bb0c2a18142c3858b08360f549c3846e81f3379c62f91b901da03e2092c14b26b103e63568699239213e205ac58908e616fc01d85870b1635bc23a8d711af210648dc8dc3297a0f5468884d3088252dc3b08775102a02d49eb8d73080203e469f8503029e150207cc0ab008e03e47c481b7257102d626986a10c1a1ab434c8d2f09f24dc469f85170ade15c40e1873881670f3c6f380b3016a35bc09285870b1610441ea85c30b1237dc2df80ab0c1a185425085231a7e04e42318d748273110426986150c0a344423794b709e21d84b178d2e824b35bc2c485bf090635e205acde70b0e162c05a8419237203b46e183d50882049468d8a2d26b9049620c85890b7e37dca5e8dc301da46e405586d50272067c2a29408816b02ac6f3803b0d42183430a86ad0d5e1a9c2c48699024a08bc02585bf1bee02d425089b50a4636440f9422f8156183430a8587093e2a7c30a860d0156127c2c3858b1bce049420e949900761a84454822f2d0a475c6f3841d1152173c245962d1a1d08be055860d0c2e09341218daf1b3e0b3c1548a42824b1834302812502be438c33b412592be02ac1178d331be6161c2c5884d1a3600bc092840d0c2a1834055849f01aa00f42c386050b12110423794b713762a8454f87611bda17440a98754845f00ec350860d0c2a1ab435786a70b0e16242c58699009616fc2088df70b8612841ea89b50a464f740f9d16f23e10496055860d0c2a1ab42c385890b161a646f585bf082237dc2e184a107aa134c4da85230882351405a8d3527ba4dc468e87770ec652da05ac60d0c2a16242df84a11bee15a42c3858b08220f542e1860509e24fac36a40b3879e02ac6f3803b0d42183430a86050d320f740f9822f0166049424f80b527ae22a438286772876211a05ac0b3024a37fc201861507ba1834055849f0c2e162405a8ddd0fc20d2c14d8da105aa0ab45de47e18c1a181433b40b59a6a185430680ab093e16242c680b510a20a6c55040b5805e37fc01e80ab1b62349c11c8ccb0fc237e40a987550ec2344c05a94431a8a03c40d4922c9a27161c2c584d307b237ec2208463296e34723f0c1650c2a161c302858b083626ec3f09018999737fc11c86150b0e18142c5875d083626ec80c81670fc30f54269846f016a0394a0e8d448ebb1a8434c8704824b1ab42c3858b0d3210648dc80ed297a0f54220875d26ba0644092959b09f104960af875d0b0e162c20c83d508824d740c891da816b052cb2140b387ba02cc06880d3024a370c3388d148167161c2c5841d07aa11041ee80b30ec21daca5b8125237203b46e186711a2a1f8405a8a2d83221b523f0c2a50552449c68941258b0e162c20e83d50156183430a81248167161c2c5841d07aa11041ee80ab0c1a1854059819126ba1d74092c49f1a3a118c09288a9091609341218a2d1b620aa46d0475d9b86348a059c3dd01561d743f080b300ea28b48dc80ed0da902ce05583dd0fc21d742c3858b083a0f5422094990d4202cc3b4875f013a28b407690ad23ae076a516c5870b1610741ea860d0c2a185c24f8d1d08c622a40928a431996122a3f0c41d0076366a3aec41d00760a94893875d1b420aa46cd8db08ebb0a948938dc30ce21d740168d13055234523aec75d01da0a94893803d1b2a1f846cb823707ce566c6d147e181da42b23aec0ed007a0aa4338875d215a36b23aec22d07ce566c6d943e7880253c2117c5870b1635c420c91b91b8652f41ea8d11088200b403a80d1013a4d743b0875d03221d9c05982a5045e449c6af82a90ce23582117c7750fc2134c01e8d7b080628b46b993d71a5e4dc469f822f1ac6054411d8754845f4e5c6bd840307ba08bc1f384ff246d28b6201803d0d5a1a6429a94f309f2358ca128d5d046a53f495c8d3e83e70f741e780ab0c1a1854253849f03e6379c6ba83dd0b0e162c54f8a2d0b9e10748b38d0f9b7a2a8a516c58915421834302822f069619da0f9cde703e6257e0728c81024a0772426d43b07a907ce6f383cf0c2a0f7430680ab094e127c0f9884d137645bc35086ad0a5236ec74e8a9a909b161c30a86050b1611bc09283d500d2511c70741f38c2a0f7430680ab094e127c6f388a9007618147c48d0f03e611bc66641f39bce0f7430a860d0156129c24f88a900763e246878d3d0d421ab434c86af0d4e47c44af8a2d01e2035401e89bb03e6347c70381590b0e16340d58819251a03ac1058db304de362a0f9c4d3109a28b42c38a9f0b1a34e4a2d822703e6082c6c64d3d8d4202ac356869911521abc01d86a723e20564a5e9019153201a440c85291536381c29b8a9c9a1f0f7435086ad0b0e162c9eb80f90a5e2a6c68784f1297a0f6454c8a9d2292110429b819126ba347a687ce050a06351a4afc6150c1a127c2c38a9f109e2a8c31186b71a7a057c4af8587153e213c55186b70c46185c3028d0e9a7b161c54f884f15461adc31188a91bce00ec35086ad0c2e1abc35386050d3247c40ac871310e2364c687c59d03de438c14e4ccd8d5a161c2c5869907b20f5420d84f89997090c16746d5824a074a1e7cde71b520f3c36a8d751b8618342c3858b137650a42318d9107aa) (q (ReplayFast.packedGroup 6 0xdf417884c12a6e540c43d82112262233226bc8b511721fe40fb88510d7a160402f806106a6135c44e47f990a200dc01c87f889af21440a08037007200ec36e8345278e3afc26b8f86917322e44a786c3116a21440a0805f006a00ec030835312760df4464894b226221fc43d8d93222624a42e790b1128251a44bfd14f128524a642884d300be018c380870711c71ba42a748c98dce176c8e248b9916a214435e814120a221a4815917b127522d601d88b51082251a45ac8c3119209ac428814111a227d4318870b116a268c47188b91252447c440916b13e6430c4dc8c9f0dba25a2494c851006a00ec8a794691371238e0a088510d8243bc4b448b59192234442888e3116923a6b2f916c91c700dc01a8117013238aa468c3d311a1232601d884111d225a2452d05312524102428c03700762144464944d12fe238c1e989df23d6268c2618141114a45b24bfc03b108225a2471c8c910a2230c468881502820df401d8037289a238c4ef48e982820df431590530d7621bc38887c313e659e4108884891c705048cc88d790d240ac8aa48d1807621044fa48c38076210446148b9802200ec30593f1131522be37385db0dfd214646888c910a2050401d8037289a259469b896f23d6256c44e842b09864454322896b1f0218c447a93e3094e1882428c03b006e51340a0885113b634dc4f591eb134210ac2618551114b447c440917a90a3235c43d888122261d2c69b88b923d600ec01b944d10a222948e388ae90a300ec01b944d10a21b1c0b988e309f614d42bd48e3897a45b44bb48b9807600dca2689e32226130c2a988b902e6264a464c96111ae258443d904b12fe3e7446448d1828221a481588d122f6258246bd17b0281234646b88d091bf1d2c2bd48d782821b74434902b06fa1cb2468c03b006e5134434902b2296050401a896523ee2574a3491c712b52336424890891933e0448145ab8c5e16aa461cf81120d1e1e21591148b5b00fc90d418b807200ec368862f0b5d05060c581410b5a26b43c391eb14091e1e0c58141007241544fb803b006e51344f384c3006a1adc31193d9138116b60c58141007600dca2689e713de471c36385ad09f614d483f45ad8316050401d8037289a279c26189730dc6471c40f911f10e6230c02e80390d621e1c27b8d990dfa46cc2d68bd313ed230e17895f5140a0f4c4fb88878b0236123c3c18b028222f422085630316050427086a3007600dca2689e7238e20943c686c700be018438183532a26265c488817303b1050668e8141007600dca2688df0d8e221c47483d311c647ac2c088cd11a2235c17a86e3238e1e1c41286bf231223247ce95131185221e0a080390076221c8cc8d37118649ec471488789860504434914b0aa6344c4434983866e3c324b3c1931ddd236e7408ef303263c8a455d2d306c5223635884fa83b73c4c73a8ee682831b94330870d242e1ce41b7805f00ba06440ed800f007600dca268141111a260c9d78956911b00ec01b944d032215c445588db12ce05d4428882523124c3c4c388f5253a22324c3c05f00ba01840319513112e562449d496782ea003c0068191030e158c02f805d0322076c78e48dba3d62f549d3890d258623d2455c175007600dca2690630fa6447c45591eb24e6154c26189e2915700ec01b944d10a3154c2aa84c30856267a0c5c18b10a11ece35c8f0e8f27398c2a9418b9a3a062c02f805d1156236c0e9800f001a05fcadb418b8dca198402f805d001e00340ee8d1b1a3a05fc68f85610d86485c39c8d1306de4b3c412914b0f1a1e4c8c488291a2a062c4b3929d130d062e386805f006e018c3d98d4d033a2ef40c5854f205e144c86d8f1705de11d41ac897a9a3f00dc01a8d109a37346c68ec3950fa9346e02f805d03ba003c006817f110e4ef44504d1591a255a44664d1382e605c44684d119d7238fc78e4d0f86161c82428c9d510a23a8c4cb88bd006e003c0068ccd82e606147554ccb82e65042640c64105392f4e8e78f76938351a44e0485192e627544288a052a2624444cb84c11f3a1f4c88f855302e622f2428c9d5102a27dc69b8869229600d401d914f1bca21444e04bbd9e3613647544a2d87be43c24ddc98b07a6264a4afc96907a625ba428d4691359213635c88478c562f4a03ac07501a235b4b2a481580762102365c6bd241d0f4e36583d28dab55ec43492dc8a831044b1844e3805a00f4a0a440da1ca4b5410e43d587060dd45d743cf89c613bc359434b8dba29a2166c2cd0d8e2a02166c6c909a61b0c1b3865a8537472427d422f819e077210bc6dd05ea060a0f9c5890b16531209cc3af07c103d610b813280834e5c02040b581ea510a020c0430082367a059c0b31afa379c01d86a10d3204e40f9822f083a02d2117c13923d107ce6f391b91c2904e60b391bb13764f5c666803b0c2a181423780e502ce16342c58d2b008a01fc01481d50d5a1abc0d381a1021503e68d38700816b1c0c0b2968500aa0772059cde7079e02cc05a8de701f250eca5e40f99bce18542c386050b1603e409c815f09e207cc1ea942d08dd07ce09c93d7083a01a435086991b9904e60eb858908e616fc6e080ab00761a8435686af0d4e1a640d581a5045e07cc09c805723e108be35086ad0d5e1a9c34c805501ca47c209cc6af0b1211cc2df8dc1034a) (ReplayFast.packedGroup 6 0xb6c0c285b8806b0f4c0a080110026018c01a86590dd6499c8c985bb248100d644d85cf00ba10a40a08011001a0d84134955307a61c2c01a803900c618c4b2795170ca619e442b861f235623d417a87cc913710a40a083612aa6087c1e9488586e258123e5c71f0c7e0d8a388c17509861e4a2ddc397204e15ac1f842af84b20aba2dcc037006a38ca214c3d3028210a4216c3970fa910a61e986e50d86018402f83530e06004400782ff0e16018c318964f2a36153c2708363109e1aca1e9c02b028224dc01b803b07a627548f5944d135a279c8e388210f5610a44a995131222555c45e442980560f4c4ea91eb135a00ec01b944d13ce471c4129189028210b449b43d3805600d401d8429135a270401583d313ee050449b914f085e20844128ead23122444a898953085b515c4cb4429898200ac4f783d313ee1b0c8b683c509821af40158821103e364c40190b1231a136c2e789e70a6a4b921b6d63b21da453a161c2150b75087e31886530ce9084e0c48f2683170bcc9a4402b86da0e0401582db0426062c36e896f0db21b74015826b028218c49e7896a84271f7c887402b8056062c9ed81f9921a18d4195402b86da19340c5802b03f20964879896e83f3062c4c9402b8f961c44318870b06da018cb27847d00560be449e81f90b9e0e8c4ab41f986da18c43268e2105ae0b0c4ab402b80c61c2c31887cb2c9e11f438883d3006a00e401d889b053a26342e7802b28d22292015c36d071a193412c917d106a00440308141043e00dc01d88b500561b6c36c85ef134a2784858944d139500ae1b6838d0c9a09649a6917d106a00ac98d934910fe1a141799187128222144a3894b085a10a42cd85b9042607e244dc36d04b20e34031870b0c62593c23e884f07a6193401a803b04fa226c32a94690c3e22d4212934c91370b5c1b68259071a18c4b2783d30e16193445288b5269a109430f866711364d241798941084e250a44dc36d071a193412c934f0dae226c8ae48b5802201840a0821f06da22d417993490db217bc31289a4916b25043128946914b0db41c6864d0ab61cbc43d9113209642344bf894490a3536c9e8447d8ca2176c765884929524f8c13e90d508fa11349e847cb8e2223cc318836d02820e049e78909226221ec825908d11f11c461b6864d06c223e412c90f311e90db60c5814112660db43e583610e2223c23e5c63125b51c460a0805f00ba018403193ff1236273c3888141006a00ec325892128d2247c0b992688e23582448b44d78c621b34390436d8282245402f805d00c2018c48d93ff139e0bcc26b892306da21ec82594f489af050402e806300c2017c9ff891b122a00dc007800d022e33321b6c8c90e5907fe1c688b4831700ec420818b11a221440a081ff122a23c449681f7028223c43878035007222441b68e4483ff23440ff89071a6e21a4815913711e907fe0c584d703fe1c448298869205644dc4b441ff84a61934428805f00ba01840318d37224221c46c981ff0132110c820889683ff34dc434902b226e21c43d5885104a618a413b81f71275062e468885108820504029818b114a23c20c5c8d110a2110402986290c9a062c483898b04a622e20c5c8d110a218a435b818b211e23e20c5c6b70f9634dc434902b226e255a029c053001e0034009818b03fd2346468803b24fa2144314814111fe246c4c5864d07021adc92a86dd12ad23fe01d927d10a218a40a089cf116a24b4a93891691a3135c47f88d10c9a3e44428862924aa1b6c36e8965006e00eca26896091ff1adc35d871091a33e44428862909ae050448a89230d764b1c464c141006e00ec36d944d124d230e32894a890a32144343870f065522d612c962090a318ac01a803b116a25dca348850916b18ac12a966d116922e61c68e3a916b050401a803b123e273ca348e3b0c962482452c92d1236245c35b920a90a3446c4bd47af8f5e268a388c9450316251a26bc4d70d72050448b838100c2004410e803b1082212485446878c6618d447f45ef8076210442489f289af0df403081410022087436e86b90e2a21a4815910f2262212449743ef85e2221a136c3c5114905067c083ef10a209b435e86b91376135c0a0895f0d922144269805f00c65824325864511a226e44f985db0dce46042a786fe84db05047c883ef0e220bbc13683d310a2050434385ef0dba5824395898b10f61604a9b468785de135c13688510282192c32288b52cca1a1c4b2895d230225aa45ac89d131d1a1e0a086dd05de1a1c428489d8d4a1b2431885db1a1e4572136c26d10a205044b7899317125824b32864b0c8a278c4de918113f916be01c803b0c7216ba388c4d72ae60d0c2f7814106fa1b74428814109820e9c83e87d88bdf21440a08957113a13040b9965f0aa509b6828881510d2452c3158851028243048a7826d12d2277c4dc837d0e2246044f9426da0a221a443887f30bde21448a58141229e257486089650b0218ac01a803b28d246044ad896b078a44b4215864504da448a2f7c8510282414443a874d09ae1b741be85ef05de43a4ab947f9807e150a1f7c851028223d41be87f9121a1ae446190fb0cae2424a8490c1295224041f789048ff323e447a82f510a20f4c48386bd02820df436e868789821a1a26bc851028222d42c086bd09ae3e0447988f50dba)))) (q (q (ReplayFast.packedGroup 6 0x1f74396872f0d1217dc3218551229625ce414957682d31b0c2ed8ecb27c655e48ae86ff083e05a402e496f8af64efc1d3496da7b625a24b5c17320c525a6440887312d225ac4b691450e5a1cbc33f85ed0e2625924b6c88122a925ae440909e92d3220484f88810e5e220443985ed12d24bd43964969910244c462d49659896460461c4961a7b61582114c8010f721b0408b8229277e13724afd5671d8525760b991fe817b12d405e423f849a08fc692495b8d9a13ea4abc09902e6591c1ae4953886a4fbc0708df7093d253e31687ab0fe60264822494b8dca1c0a4a3c3770e5621ec82587490e2a1a1482d494586fa573a430c861221a47da4a1c5cf235d250601880330d7e167241dc83b208124f6348835c82f70c247bf827682b703dc0ca817a8187056c0d480c2844b088c112806f004e0fca006c00d12f924ee00696848a6700342994937801a52ba499c00d18e9169e00685a6925f0034964492d801a46da494c00d299d249e00694de924700348d34921801a424248fc00d23dd246e00691f0922f00348994915801a4442488c00d227524360069108805300340144071801a01c2484c70d2bc5241e111928f04861c1a482c6ad0d461aa434d96029207003420f918a9203053409948ff82e6429247cc6bd27951496292936c91eb1afc66543e782c64e0a1c5c04307cd060e36d8182815b0e2c05648f3806235fa478c6bd2a11234636d8c9c919b1ae4af448c98d6e4a9a094d3d7025122f63119526821b0df408648b981be57ca40cc159103122d62c48da49123193484b44df886a55aa21ec6bd09bd08a6360889082730ff409c4063887a018a0efc22903bd22960689654914318bc81c43258d920c9244dc6cd24792246179931490bb1afca08483f8d765462419c171192d20561be952e8f9b0dc494e47b7801a108c12691d08f5f1d2482582f320b24aea375c6e925d11a1e36d95d68cb31b0499345efa2d64b8c4b645dd8dde55e22d7c4c90b5d0e962648545074917363018609093d16ee0258045008e399423a8eea8b731a5434d852e8b5f012c02385450b571ba429745579bca4f14858453da38e47f442e40c7ac9646942578633086a19542c585890166525c1de849f28d24fbc06382e328b11496006865721561b9c2ed8e9927ee434c36485a689f3058c27588e309ab058c9c244998932124430f43298d920ca20a2c517253104fe0ad813f028a149408240cd8986573a008c633118621242c487191d964f8c0089659219e4fa2064d1ed019a032425d80890cae53521f0c00d14990f3e0b183cf270500163b687eb016200141f0444382c248e2094c4ed02c6106c2a786fb0dea1bf4a5681292736133ca5a4429aa020294147946480a3010c29e853700a10f4e26486e922550e9636384f886571ba436385cc84e733bc0fb82730f72420ca9993b884e733bc35f9341188502d612a82f303ee1afc313887110de21a46c987ab0f76420c820827324c209dc8e6830906ba102411b818902a202d2136c021004a06120fcc407078d050606980d71c4904d65998af107122c0207cc15b018720cc36496508123053c09a406384ce030c04840618fa6462488f887522a2155a02fc00d00e2469c126870080bb0034077909101f1014e7aa8e7108ea3d4a01dc62f0bc64daa01cd29d232a552a015c18904f1004e35c92012a7d00463198651096e1774339400d8026050401c803b00220034029892c801b0504008891b122e0bd4015800d0c461adc9258173112100ae0a0801112360dc448b40118022017413688f8802309b402e802b0282004403087d52a2e087447a83970ad615b446689052ce6240202ec05d06e60de44ab405d902a0504135955305b6003402e898b09aa255c03081410022087401587d52a2e0e5c0e191f51f31017640a825305b600340a0801100c2017469b821d12d20abc2f7405d802621a443a90830e9a0d5c1d282ef068655ca029c62f0f6d00ae009802b00ba11040fc805313ed017601580130d92017c02e806100c626b42d791ad03f300340158997028224dca948972801b07e4006899312de01840a08011043a24cc157884913f907e6006814112660b6c0fc426d8c6a003419540378c061ce201ac61d08d9004e01a800d0026253c0a08915007621042ed89470656252c35b86330c6a19b4324894111e6094c16d955b2242110c7e04035801a004c01a8141122a0cac31a955311e60b6c7e740358026050448a800d007200ec2e78035128e0cac31a955311e60b6c9e44035807200ec2d54013801a050401d8841002624cc4fa86bf065618d4486952b03ee1ea43dd934112dd004e009803b108200d401b9279138d00de01a8141001a0cac31a8037124609b44784037801a0cac31a803724f2240a01bc6bb2a5607dc13687a90f764d044b04035801a0cac31986bb007621040a086870f5e247a009c03b006e513436388410056050402f805d0022004c0308063043a0d4c42483f5006a0f4c4b98de923590f4e030800d0dca0cac8e286350b9e01840a08011043a00ec42083d3107e17bc1d1896887a701840a08011043a23d41d188cc806b01840a08011043a212401d8841001a00e44968917125e3df4195863511e1003e9dc81f721062da2006d3db006a017c02e842903ba05041b09553001e003448d88f91142) (ReplayFast.packedGroup 6 0x1f4c1ac426786224f6a129ca8504a62a2c53486a50d3a099c2fd91eb14fa1a3438191d30a6a09d45418a7f238e12a440d468d84a62a2c18593da8bf7099c1298a8b14d21a9434e8a810bf61c0c18587228bf72a1429a82752b3e29fa13ac6a522b61abc355869d0ada40bc50894530d19099e1298a8b2a2628a45428a69079a2a3431d909f0fba064443f911f0fea1f1c3fb8a810982453c2a885ff0be217dc2fd8267147e0b6c13a47f784a62a2ca898a290d621a748f58a7d0c5a471c541856923a6151453f830f09f60ef4a6547c7879a29a4546909f10fa1f0c3ee911f0dba094c545900b1c320e641338a8123d61f1c53e91c71505099e1e687dd223e29a484f887b0dba094c54588a305de1a7407a914f2a6e29f453f86bd23f618f43318a870622099a3e3c6a505de474c95687f68c77075c1cd8f66861b0f2c0144253879a29a41298a8d213e21ec3a491991a6e28a4a868a8684a71a948ad8253150615ac3ea87350e1e228c17d82fd0d5e1aac1cb81d71ef2158c48a938f24ad094e3e38a7f0faa29a417d82fd0d4a1a7427f8969061a04c450894d1147e456c39a964904a618ec5144969828e070c8ad430da7aa1a94a68830c8f8f29a417e86a5204e40bc50881470d1b2a0c09893d4861b28fc53486e309861c3c1e686b10d5e1a9417786ab11923c1c54385630ac2481c82a85cf061a1f1c4b482f88d030a941cb463b947e29a4410911f230e21cc69b8a870c7627244d685cf1e8e3ca417c42538c56094c217864f0d02209c410887121be1a0c82846818d1a1a049ec4d27970e0be21e6c3cd14d20dbc1be87d515190f361b787d51a4d099e17d82fd0d5e1aac34e8915079a187c13389269a5724542364d2786e20ddc53d4d25861e42f2691c4c3244e592268fc2550c56599c1ab4d1b82ea452c841928b2061169e36285a69a2b1b0498541698dce05a21f0c16501da0f82158c6c92a6109d63d587b52c0e09d49ae82b09a274acc89b400d808a0032104c1e50411343e30a860d093d3336273856087c711d4a55876f07c5168e2d194dd28c51e5607484192921079e2d181e70d6613241eb42bd83c60af4024841d0b46434c3ca891507651fbe07987ee9997059c2a74c9d86ea45cc0ba956e8d0f0bcc35d8686992f597c93b4c75a5424c3a24dc6630935316e36d9064949b007c526422183d60882624cae516022b4c9738b2c987305cc3c94bd5a3e6272c1fa4bd39a822c225dec56f20052e1e10a9670970b531c27d4b838dba1b6436d8c4896fb071c0e580c50add28ee1798a3a96ef06247594b6f81c201c25b4cf3f1cda3b7c785833705a52d9e5b08a1b02e62c025b0c17502e22a125adce5b1e72062476b4b4f8a8a132437487e728de1fdc297856922052cf61de93b501661f1256ac6d92445293600e82fe94770bc460f4a358092090c0384a05a5a205c4aaf882484530bcc2608173280e08a24fec93d10f645aa4fbcfeb2b4a3fba4face69278527ce35e906f2a9d003e179800e93df04243599259030927ae36187238e46279e8fd855e907758ec1e2883a894b18243018045009612924f1d44d0a820f4a4f0c6bd0d82303a4efc6e90fed276e06285c484e730045b98273190914ae374852b0dfd27564ea95bf19292756ae6838d07122e6a19ec6dd0679273e0b9897a9397009401382fe938f51c4a398184938301bc035854e8c0309543168600937b0b148f6861e91eb045c47a493da096444c0b995110aa617fc49e48a191021d2c83b44798d8211e2418c38f02ea20c241ec2fb0415190e932881e88ef2d3c23b8b8716b6190c4d18b848f1f075c7894477aa2e22848178b6716fa15ac56a8b5b02ea26f43c7882b107a11dc2be49bd885e444ca888a3491432ddc4508b3d137a347456a49bd969e0dec4e0817516b52286a8b88a10ad626f2450cad5138e22845b349c7a05e26f2450c8a1146925be0b995612a21190e5be89c713962e1c1bb86c30e1e190cb2f80af0e96220c3a689cf16ee1ba44b749cfa4ee28d24e5c6e52a3653444de8b3c938f2b540ba92f090d715f44358716937b1b941528b771dd20e5c4de8a34938304c4261819b0f1e444c2a948a182e234b4412918916b61f345a74477894e12a45b087d51142458c1b793e30b9e06745c1847708ea16dc3708b4e937b1f541b789c106d226f45a749c189862d6c5a781730f9a00e45b089c100c22e124e0c6c323f526f65ad82f5098605cc3e6818300721f4c5c38b61223e308c8f58b671d862dba4ddc06506a521661bd82f1098604c442c87c125ed26e610e824104861c024d6d12904392696401930293470df436e82f5102a541cb3149a18492093c19445cd896a0b9c05f85cd0cf1267e3148a3b238d265e179888693270ddc395904d261d0f5e20e83b507ad263e0e192b8931718c43298672930f5194a58497f81be513a4bec37d205a45ea3b2d48d088a1d924bdd2510fb903d6aef87dc815f1f74396872f223e4be2003c55724b6431a001c63b26d5000611580070ed602bc000800301e913b60b184ed291d055e0d5815692ef06c48c7496d8dba1f7488f84c10aa217dc2fd872b2a9a21ea4b4c6e70bb2259636287008fbb413c321c8810e5e1f7432188810c961cb484f86db12c91f7632188812262427c62d435f85ea05cc1af464397d625a44b6871d1102)) (q (ReplayFast.packedGroup 6 0x388e83e88289c4324f41bb887b015d2c4e93c8b0b11e22c4a70fc117140938663198e13ac8219e425c85329c1f403496e4e098c4611da701cf47175d26c62f185eb0b9e14cc8d68e031361003e313800e816b21c405a96609c0f0e041b98a8c88d711ac23740e1808a0382301c439019511ae21b846a85831844301846f08e213a42b042b5856a0b0430f4e058e161ba42a486c30212017c6ffc01503090176374854900b918663bf885487c70ffc1f1421384263b12303c6070c3211b25b4c56b24cd26e60b9889c87cb0ebc1fe83e483d707ac4dc43d584de2da41ea4dfd9cee3bac0c98f169bd33af47218f231bd23bca6e2c1751b8937ee42a80050f0137a642a91cb291517360478184817b195405e41698c6205a2292c6570b99110e024852481fb03f42214d3582964e8a687cd0f1bd1164e30685928e77052c69a45a38492168a2f3c6550e75000e2f3800291371aac44d405d883e01726fac02f24fd0f567a1826f1c690dfe1bf83d49b6351946d84df18e1a37c26f9c70b1be31524b284def86ea595a6f6c56b22ad081610283649bd71b7452941cd838e145c0e642258b8208921c8c49d072237a630a860d0941379e20a83f280033d4474080d30001378e36387008ec703643b14db19b6242ba6f0d00b1fc60e847e64ddda0123f841d08fca97330e045cc4ddba6a25104a3b9459086a58326eac3bd01660b2416284528407011c0e488888007080c001473d8e7a570a6e5c36906ce0a441944d8581aa036c745408b937a022a3e5c7cb06cd259636486fd069e0c5c6c28d94876b0ac41da89649b8b13043c945fb8bf629b24b2d54526ea25926e1c167231d362e71a8e231c5a362c7184dc19e763b640c48e5c9adf3c646b78eb69b771c3439a954092d3058c4b442098412187a000cf511d0236cc77980011e9936ce7ac8ef3066e3d326d8c641050a187a6d7c43529ed36b614293a0921b01149d4807f1219358e3208d631b5313a42364da58312393a6d1c6c325d5368673f8f2103263bc26cfc2bf20453676073805e9b373c8c77981951ecd13be27783ce9b33029414b94649b2f0a2caa34d958d661c0418591c481c3038402f45e18bc201c26c8c14d1b1500d63058034907b406441e4221a15608841944d5baafe06140e5483d8c0a1854234432386464342186c915061a356a191c83d064536367e983a11f6d164e30b8592921b1abc356890c852b434419186af0529362e19b80009b0f0bec1944d8588360ed4a5a428d851a3ffa1e7c3cf062635b26bfc24d16dd343e4da8d0e9af70c8414e42a18c0a185c150496992d251ba147c27f051e187a040c08101f606126b9c70d2b3935c620a83f685270a041494d6f831238f26b6c1632441358e320846e95ef0434575837715ed3586a399471030d357e33082ce9abb3be47e883391f350a5614a94b28f4318243d04d5b805224441dd4d59805e00cc0168e28929325249b78d5882a30544753814d1d5d1f163e283f2921b042c48647c58b161f1221dc4a10553127421d83f483b7076c1548e6b03323b726acc58d0d6500f601e8e66922f245c2974d57924e042a132c60b04ca097c95f411f805e047a0a8c15102963b8a6aad47f26aa064434047638eee1d8ca454b6f808a2dba6a6c0cf1a9a01140384d53809201c26a8c7390ae524a685f94e9072d092e494849e848b091412583229a9b353406c80d51c45353671e80d11cf1351e8f9849e9a8b09141258328883b10741d893609a7f197c61192ec9a7b088485590b49a6701246994d3981a6035c7114d3581e604da699c9270052078c85a41438e0a15342a281429a5f215498e937094ef00cc9174a3781be07724e4c17314f51d9620283af0ec926b6302861508d925a618983ce8edf11d4a2f876f02710c5636483150d65259e4b38fb104623e2a4b3c233046e3e0a061c1a92362030a482c51d1209245e0db852891bf2f94603838d17212276260897a8ddf1bbc297485b9ce63c440c98ee49087216c75842a983b6065c0ca8e6480030aa400047f79e3e259c73e47f5835a4c822dbc73703621ce2188ce8b08ea3f0a13ac6e51dd2075c37281b122b5084e1098e4884cf544c13382530d4a1a7413a8a73146622cc31893db113a00ec12a8f9d06162aec55c87d10f9e1c0431391870b9e3d1c52483111552475c299959105ce461454e431185de1af426092b084eb09d434e86a527b60c2c38085cf0e0614d444e826704a60f3417d82fd05de0c442db8a7b144e09549a380ae8b6f16dc5628a370f8f46a482691908b6f00ec2db8a390d1b237c3ee45b78dc218c412a8f9d0fa21f4c8c49187223e220c7a3919114a22b044608a230c4e56445528917018a16dc2fb9175156e474c2b4914d0d9d16de8c385830b6e581c1ee8a97095e53da188c2670076227412983cd05de0c445138a7714ea283c12a862718460d5c53695910fa10c4612983cd0d4a0bbc188918906ae3e749db94d114110c463ea869d0d4a4f6c18587010b9e099c01d889d0c62094c17d82fd0d5e1aac4128311111228745048a1f072e189c12a8f9d0fa2564450a902f125e286415a91c7234a284a188c843104a546c61194d1276e45c43e885fb2c920c4451845fb95423d1c5214311885e59245588ead148d09d634e86a527b60c2c381853504a60f34177817511be) (q (ReplayFast.packedGroup 6 0x2c7a235c8db1662238458984b926d10eee889874921e9081600185490a8a1ba410282750776194c8ad951b0c62087c28b81810cf217ac00688db17d62374621855e8777000c10286c3205e1c342a486e90a6a194c8ad951b0c6237c486d954105de0eec32986310cf2129c774836f1b8a206c260914f22da23646218b0a8777087c2f586530c6219e4006947d04ea14d41388c4311b615fa102c0030e1a15242a286e90a6a08141dd86532a2e02e428b86750cf21bdc2f584a717460034aa0846b11b62374284853309722c32235c8db16490eee10280030e1a152437485350ca63ba4a8b902f06de143c05c867908d6129c70740b9aa2e144c461850f0ca651f43748ee90e1a15242a286090c1618cc31a959706ca0eec36490db072e0c2c17e82fb23ca1c044c080290a6602e4167446b88d651f433a8679265a0bbc2608dc50f2623ac58e8b350a660db425c8d4288d751f429a82711c323222102d51b000502f631484a910d5000e05e85490a8a15e400182050c623b2c2358c7d163e1a34674446b8c623b2c29a89c908d6548c65f8baa88d723742358b18840b15141028c7d2a462c7a102c545040a548c6418e310da5081657e88051649000e2bc80bd0a92000c31882051d96130436a83830d16573c823827108d631ca345c68b0db2371417c46d59d962c044708b2f06ee1b64ae7846b16351a363228ad4840b15e429a8e2b0af2151405e800313da2fac102855e8aff2be48638b02840b46943468afa800708142a485470a6a15fc73180028aff10bc2bf8383206a324c91f881c8aff38c459842058a8a14d4102857f070656648bc80f518d515fe260857f100a49e457c457f960e23a458a4205a34a15d41024579817a151429a857f164e321467686d519e618c45f581810abe2ab42bc8b648dab0dd468586850ffd15fe05e85450daa15fc5f581810abe2d968d2857518f2075c5c4457f97d60604239857516ca3254599837502ea130421785591e6609541ce855f0afe2e025c4cd411e3d2d9629a959e8dab02f45b28d09192a1b545994b658a6a45e429a8ca12b322ce24a2c6bb17f91ec636e8944840b158481040bd817a18c47658beb0a8a08143d88b6518fa33a41bb8b89198646942af4b898db2585443d91132c8a2aa25b2c6311d962fac2a285351392157c8d28cc518de27f454c49c98c623b2c4e447b1840a02f43188ecb17d6151437486c30a922e2460b855f234a26dc54e8cd518e6310c0b982290c8a13041bb86572ac62fe45dd87b106c22d9495a8c34982f18c47658c1718770ddc61d4c438c62384a61dc4c1229e573c412868b0db246241ac81731575305e3188ecb05f2130436c8e9b2b9d2e2610280bd0c623b2c29a8b890d1b0ddc29a868c97130be426086d913e7388c2bd49ed8c623b2c29a89c9927e0ddc716493f85f241748b54205817a2fac31885450a6a08146428ced0abe2ab42bc91a5198d15e60b99645127a209441591890af255b4253915f1789081605e86310a9208144f88c95076a3364235c6551c8a19d21dac6c30dd22afc114957d181a20941b0918917023e746294205817a18c47658beb0a8a1ba438586c30a6a08142af91a519ba2a9463c822909822fec61d82f50f9a1f3c95886bd076a336a102c63108d608122bfc6310cae4b4c2bbc44d0cf111ae8a7882522964624414846b0aee195c2bf86788aef29443e68ba088d755b485189c8840b18c476582f9229e20848a59187105215e461384a70cf619e42e786571c0502f605e8545040a0d9c1b4950d08d6339c5548c7d19d605cc885446b8a8a11ac2bb86d3100b57c41bb80af2cbe21ec2a8874922a11b4e2a28c6f2302469417c8c63220a45aa2bbc5450a6a3974641446b9c6214d464183772cbe1f7486f874b0d121a4481f8577269232c42538bc30c66457a102c545190a33cc1b38369155a54346778d3710d2420c3e68c42817b15242a38535040a1b4c05e8c17000502f610286d30a92151c05e846a8da714d48d2846b1cc645e45518b89137231da235cc7919be2a94260817300c255a461d420586ce0da4a8685450a8e14d4369846b040a2afc64a8d05197605cc4f946d39c8645e45c48e2c88d70d9c1b4950d08d6342455f8c951a0a05cc2178623002511ae1b383692a1a18d42b08535127e453c412911f22961e34439882908d64b74563446b82e615e40c684a7012611aa001c4c100061ae496e886f10d2200c81584db077a21041aa837722621b4c8c08cb68da732941e28cd286ab568c63340039972324c4f68cd70caa460468385830c8a1b641aa8d03007618bc2f180030cee12d4038435589821af41e2862513e61b4c26d83552c0e2012731d1a519ae31cc35c905f186915fe253857e9c8b46142994c179c8a497c84e92790dba21ec0578377182d391629a8e451cbb0ddc3464e4598d62e2407a4e43a29e38c4b2f8c929c7f453c64f965f197f1b6417c49b18c665762102d14f2b2a447c65f887325b9000e0018204894b0dccb1b40bd8dd219542b480bd136219d431a84a506ca01c4364834f0e0102f605e8609230926c64d88a070a6538f623886789c7734dc31192bd10e138961a78070927f328449f914e876b00ec4208e25076938d602381c89c63445c88c87149c5b41748a24e2b87061a32714c34512f9389637e89652581) (ReplayFast.packedGroup 6 0xf661ed83d900de5142214c0ef085124fe11d9380927303a449c9500885310a41478939a4da117a492cf1f032a3bba34bc6970d3e1c12489c0e926c523be5c1872c91bb1ae435b86bb17fd23663158e08918f1b6c36e8c44909b2d6464b8b74907f443c5d3481d85e656ca40dc537218d1ffe1bb915510f6412c3a48d1e8f5f0d44712472f86a20d3c25b46f78a661bfa25bc4b9096e01c236ac06d26ad1b4e2ed90aa8d1b0984014468ba22e40ea303c7cd18a517769d98ab88b9b18d489a45bb8c12184433c457f9e663b440c48e528a1f19d48c28a3480bb1954257805d2349142630384712b3913be6ab830c895315842b184e928d111f679e8e5f03123b6a23cc0a106190ed622f867887233b3c79881891ca10d96277932885ff3aec72081891e3d032607180c884e3194ca9a424b8a8256a42df423f8cae57fc33a41cd8e5a21ec8258749039a08fc3d78d1f167d08fe60593b916fd0736aa18c9281eb108c20f8676815b107ca6c405f8c6638f2001c00300be0154752405f815a03d42a38545000652f430686150c0a1a642a486e90abe310c9f7805e81eb15142b080ad9c2a000a02ed4cd093d014e81a909d0bee21ec397400380a6000c2a286e9015a143c11f80f50e161b0c31886b303020bbc02e8ee906de092c13881cd11c1092e3748ee9000615242a386c300be0b9c1cb405d8dd2143c35982ef0a26145c2a2857500ba27c413888e106ee07366e289c480bb19542a486e90a8e03846e1800d0b4e092c02f805d05ce19cc1cd85cf03b60732125c6c90caa152437485470e320174070824b0d6508fe05685131186014c2a285690ad603d417f8271136e271461d823e85ff03d436180ad0ad6000c2a486e90a8e0034284423f992a0ed466c4187a3125302056c053000615242a286e90a8e545c11f81811b86061c006836906c61b0c3188df30d9e038405687f7237e2c0458f8b1b18762cca11fc6e92a2e000c2a4854727ce08fc1b4870b0d8618c407084a90cae0b94173959d1c6a01c211fc2e905d600345b7947328e2011c0c281c8839b27546244187808e011400a801711c2061c3fb40f5800615149f380b98ac23de2056c5490dd208fc32885dd12064f8a029c00305ae15242a286e90a8e14d405c870d0ca63ba4a8b8ded205e367c28b897701ea1b0c318954100a6544c171800d04e2073446e89b3015a24920e6c8db1112232c23c88d880a71c34a8b86c321b62fac3298ded0c621ba4aa0854507ce40bc7748d9f0a26143c1b785490a8e073417282e705720ad4a398d9500e251c442b86fd003209c405182ff04ce35bc1b288dd1366258c0b785bb1306014a1b2d5b5118a236412a817312bd07361cb8ee881eb02e43748ee90006194c6f680f505c60e5a07ac0b90dd23ba400185492a2e25dc28b86531bda40bc6cf836f0e1a15142a383650d92436c1cb82ef05ca0b9c0388d6104e203d44e88d0b11b903d646d88eb109a231205cc00305ae1524374854701721c2c361863117d603849f380f5039a0b8c006847d073a011c0c081db11de231c473838105b9073607a800301724f9c2a486e90a8e1b0c07085450e160f9c0c081cd06c637cc2bf837711b602bc1c8887b127a285a1c8c3770a921ba42a386c301c21c2c4dc965f04ce22248a790db00ba0e4450a457f8a921ba42a380e104e2017c6ce82e71e460e740ed90371421073605c80f50302000c9f385490dd2151c3618df3039a350479141cd81c209c4584805f03b60b9c1ce40f58a8e152400180f5001a011c05c870b17d61b0c175828b05d206449f386e901c215141f384ff0abe381422081c90a1e36543388d4d1bd103d607a80b90a8a000c2a48547039a15fc254865705ca0b9c0b48071115a27f44e6457f8d8618c429a827100ba4f8c49f41cd81ea000c05c93e70a921ba42a386c301c218c4385857f06c612a432b82e505ce567403881cd008e0dbc0e490db1372099a2bfc0030172152437485470d8609c428440f581721b0c00185490a8a1ba42a380f506c20034460895504e208a44ec40f58172151437486c3000615242a380f513b2142602f82e7095103d600180b901ea2fac9f385490a8a151c28482e505ce01c448982551c0a157c460948910ee05cc1b7895f1385142605c84a980062fac9f385490dd2151c36180e10c621c2c2a28399039a594c084959d0b9a0d8c2af86670cd211b44b2915c81eb4f9c31886e90d8615242a3827100be017417393e3175e0be41cc90a727323d2461340b9800615242a28547017203d4284800d095215e617282e700e11426138880513a112a6254880516ae2e9c8cc8381220202ba254cb7119062f0c3269609188103d62a38549000602e41b482e905d6003449b827111860ddc40280f51c7e26a443b89be88d7460417c40b9800615242a2854701722764102c00d06d102e600185490a8e02e41b482e32a1a00344fd82711272281c46086bd06e609644ae40b986ca0b8c00682711272281c4aa8373107d003617482eb00e1000e10280030a92151437486531dd2545ca8d851701721b0c13a8631043e36ec33c85eb001a12a432986310cf2087c2f5800d04ea236c329947d11c22cb462188f9162102e600195170a2e1ba4774902f0ca651f4a8d82050a92151405c86750cf21bdc2f58ba31b76003423584a991b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8443828e87117b0d0c19e8c45218230f2303ce870c0e086c46386870d6e22f4a8693b306d224ae2b18fe6917b34048a991308d0f417c627864521f6571c626950d1699181e10d80ad1d0e1b2446385599092176c37382110e0a0d0c19e8c4502e62f3a19ec2f52c6a0cf210dc21b118e3a1c287c50f093b417cadc95148437086c247905f0ab1086e24e80ad04351566622868717b1086e42485db0dce1b1c10d870506a63a1c1b381651eb5143e35d8c090c8a251a24ec8c713aa1274287855917362f3482f86450d6e58245e5950d167515660ff93491c6e18a43118cab05ea30b49d98c4c8a1f21249b6803b0a1e07fc9a486232669143e5cd88bd1795127624e82f305ea2f6224ed3492a2a1aec5c9421798a20e2410b449bac122db2247c6b9128911a635c86b719cd114eb3a8f148563130c01c41eb815242bc49c93a108a618cc04284688307123c81240ad8a6a2e2405686e50ada53440f582b10ada060c6648c87188a10bc0b992a10f99060e07a818287ab0dcc2ac42b1955e2a745398a85149259cc55d41eb8faa0e5442488c328f607ac01389c123f107ae2a584cb03d5060e6398c1f05f21b8c4e1415181ea33dc5898c4481eb130c0b98553104a4624ab68ba6815b2e240568abf155e1b6c0a88183211203d43188beb27b62704361870b06c6099c2b7855f2306592c21a91a5095e1bc424e8245818a0bb207ac63117d61c2c4279513150a297c0c58a490cae0b8ca9280f510ae54d20c1c0ad02a22afc55786db03062e244e6853523d615bc5498655098610ac0b485511576207c88f8645101622048b2910f0e5604bc524836f16f90546056815112a902b60568cf913a2181c102c4c3232d07361a282f106f255420a8c151139a3de20a8c54b0a9a2e242b1856f09522e8c8d240ad83062e244e6856f0caa07343858beb0c6205a48c18bab040a02b42af854f234a10d4257815d2aaa126c5be89b5056902b60e693db171215bc32a8169175608141b1863123062fac361870b030627340c8854d0ab6138427484eb2bca2104897884d015a05443788d7f2756071c1b783990af22774411898882a31954b3d8b6f0c3e1a9437a8983065102b689791830caa11cc33a850f0cf238cc37886fd015a34e415893ab02a20f546c5420597d64f6c385884f040a157c8d2827d29ad0816318918317d615342ad820505c624ac0064205a3aa460c32a95350cea143c05685332c2624aa0e6c9cd171215bc0e6820506d23d72102cb890ade073432a8183139a18d410290890e32460c2a781631a223d7414591a51aea59d2102cb890ade27349dd854b0a9a2ddc8d241cd8ac213ac2b184a90a9a152c27491a50c6621dc21a800d2d0208149f785792b7a0914605884917560732605d5c12b992ffe1b38f5c97f3195c5e1c2e32a692eae36d86d919e92dfe64391c718cd0f6e5d48823178d060e1ed8a8507b62afc557816d06ee060c17a8a7287b705b41ed8b7f19da4b3c41291890c0f181c64a4b7f971215bc32a83db037609b45bf8beb02d2157c5828435095e58a25bfc16d17562dfc5e14bbbab0e314a1edc16d171215342a586c7177633e42b784c317f22fac8f584e109d232ec2a98841104a0f6c3c681d917012fe65dd8cf9098605b46848553223e21cc5fc919917012fe65c48bbb19f2130c0b68553104a46240dd81bd233e2f44ab68c9497771b1c2a5854d171205b45dd8beb23d61384274856f108219540b483db109a2fe464382f9183e19141be88d097f32e0c1bb926320c50f6e8ea83db05d2271a5ddcb890ade27345d58bbb1ef12f3e36d9161220e17b4b314bc396b2324c6438eb521d646625bfd04906ee33dc5bf92df12d52eee2b184a9297646925d5cb89037606f40b6919f1756321cafc8ba89757412467b90f9179d2e9eab48b9a9747039c5d18533001a592caa34ba390ee509a5bbc87700192dc67898b771c710bee1b3836905f607f419449a78732572a1edc63117d61c2c427951316e24e741ed86f10bd6567410689a687b719ecb08898d0b9a0a741ed963e971327347bd4b718e3253ac9bd867b2a6a18349964b6f8e020d3c6ca41eb8d8e153438c88490dce07ac9be4b6589d63fda4e6c9cd16af1bf4a7293e70cf52cfe378867a916b36fc6948db51a922be445a49cda7ce27340d891c929ca4e1c84495170b762c6c59f865707312cfea9a86790c62158c1b48ff496374fb43198da8963320541a2938896270bd49624b0b9d2e3f647de8f031f522be60698d9095ab3f241d08fde939b4f9c4e68de0946b1b2486889fb8d4a1c024f8cf2b1d92062472649cd8faa4e1c9f389cd0ade4f6c2548d8d1fcd27b62e2915e939b53944e687d527ce15bc8e49387211227b438e918493db158c21a8d6306d127460b98c94925727c449590731311119e2338d990151119e2338db0939b4f9c6ee49c99bc627024e1c3df1a4524964928f64937318c4706466f851a19bc15a82ec936f1a64356952d016526b605983bd135926a62c2946893070794760498180ee01ec71349658d461a6c33886fe893b19542ed8d4685530aa424e94f892c7182430886768553195425094f90bb60aa21bfc37f15ed257e37c94a292bb182c309867692030ccc4804955957a2afc55790c11551127620b849c842f33dc6498c5102e6085a1edc0670419) (ReplayFast.packedGroup 6 0xe041ed8c8d0d862fac9ed855b06c6339430384c10ab233421edc38107b518ae2618c3887b72fac9ed855b06c6181c1ed45118cae4b4c171883e87b7130c3d3868705e60f6c0b987b108d30dcc3c9438188d218c428883810c561b6c396888111061d2c3a695770caa19662b794fa8a2314441ac438187020ddc5c7451188d214447108be48a2311a48f587ac88d31964714887108d2388460e44698db618c40b484690caa144417c864522d62204441874b0e9a55dc3c38b988a230bcc1bb93cd0fb225ca234c469174a1e1c36d8b99019a3182234c6db06ee11a40c5884d0a2121c632c8358909b22848fb43598cae18c49ed816906c63a6417183590bd259ac33c46598ffe19645f581690c0e156c2b78f7b28363b6c08b8ce313fa31ea41fc6310aee2faa32cc6590fff0d8c9ed46598db6130c64b907d105215f42538bf923d61a1c36d883f0c0e19623e5c36325fd1efe36f8a2c8f6705cc49e8eb5105620942be878d094e063404995588f631a1c5e2465990fa21ec40191130cb2592463745c986e20d142e447ad8db6325c5f184c30a6e27ca3d3cc850d0f196429b89a482d319440b446438c86453a0c3c38d030e58da324d40118f10fe66b883f88c5f32d464682f304aa255a315cbe51722237c0b9889112f5181e32a84350e164f6c427828d234917f6317950e86b3213c32a870b23aa59d4062960d05c60d64b09420599422e34179825502e608141ae4245848a309a2f6cc151192303a054c0a7246602a223dd1390ce50fe68cd83f886f30de432492b487b7130c66383db02e610bc32b93db02d220843c9836319e21fec1b7864708f5156636082f302e655f411486d70bf908fe361823e8a23208c5dc43d584b2329c65a8173098610bc1ea446988d247dc43d911307b5143e3648bec807305cc01c449d8d92127225fd0ab2c2500e61b88038893b1ebc381432f87020cba234c6db20e62ec20a8c5811c7503d635c86b718fd026604c8c23015a2a745578099150a054455d80f50fa9054604c865302d202b404c8abd02a20e545398a492146462443a80ad116602644998011157249bc54941518faa026207ac395149259cc53940ad8132308c04c8151015a03d46398c870ca611a40b482f881eb02640a880ad01e9126e171919f2c465494a3b90ab0f4103d624d87d50d860e544a5834301ea1274622449b8ca605a2234c6e5085e130c36186ff0aa2173c84c41518132126c0a842c3a40a11a20a8d5170faa15b41b7839502a2321c6398c1f0586352cb24449d990e33d44428bc685870be41618ba889370264056849a88d305cc23485f10aa9126ea8b87d5036222bc00886c9091f158c5ff44698e2621a48a581730aaa154c2ff86910a210c1e090810a8133026455f8a85060e11a41bb8aaf0db61cb443d904b2a2628cc7ce8a7288d302645428a5f05e62afc55786db06ee1a4c0c58a490cae1cb4261887b110e412c55c966f14660b8ca3e430781322af45578abf150a0c1c3ff8a32860f02645428307157a2abc55f83772cbe455486091c710f62aa4549874920ae5742183c099157a0c1c52f43558d4a1c0a183c6bb01322afc81d8aae848b1b8ca64421b885e43f4b2441ef8db61eb443487170bda458204cc0ad03de086c2478c95190e31f436d84bf0d8618c445782f901320c1c60f8e870f6231cc32a84af2c9610d48d285cf0bd646bc4a98244860f1b0c45782f90b0631f4a898be7183e28ec1a283068133325463e86c3115e0be432293db0c6212fc36d8c6709362f9ca898b59183e3a1c04c849d1752195caf283550b9e178c64790b1106a40ac23443558cae26243398e610e0e0c5c3d7803b23061064209835518e60f7c72a449daaae1e9c95a449b915e0be42c186c1183e28ec9499316891f123c67c84c313a2314c17a83710f25123e10d81ef015a1b0c4578bab06ee325c6708cf5098205cc322956310f61caa10dc1ef23d6086c5bf911f110211a664a917b183d0f6e0b98e468563130cb0b421b83de1b348f580ad115e086c67c8c53197627441b882b0843707bc4638e870436544c426825521ee19144118cf4843707bc74393db0c621c2c1b1821b109e195c74c82e304be54942f4867905c212ecb3a961b06b3110c3d0421b97560f6c0c5821a847f1f2ca61421b992e300a10bc0c513b608fa0f7c217192a321c64981ef218231f20f7c217192a324c10d8e8706b2323ca86803b10824ecc5ac81ef077a319c3158717129e21c21accc87192a235c69b421b842e307c64a8c870db6324c5f38e870d76086c647803b276607bc63393410f7e57d210dcd3721f621bc17c87c31e4a212210bc21b042e342210dc21b19f2123c1b78359177633b21acc48f06de086c62982f508d221a484189d106b1123e10d8cf918a6123c3d98cec891f086c629846910e221a484190a317a2195c247862f007621049d981ef077a32ec4a78b8105c654341b3953c891f314c234886f19f21b8c17a8d050b021adc2618c1088d334dc68293b325fa32ea10dc46904362eac1b7848f0d0e1a14a8393cd2cc5123e1b7850e88d3086c1b780ad08d2231c42485db0dce084424786c9117a1c12247c48f093911a610d80ad118e0dbc3638558843702b4463821b0c0e251474386870d7211a461e8ce92a1a191424d49458d92231c42485db0dce)) (q (ReplayFast.packedGroup 6 0xb5419388b490e335f43068605236601a402a80ed01d624ec33b484daa0a1ecc4268d7d136e02cc1de86150c0a46cc94a855f16b521366be86af0b0e163407291b30eba075c14880008f6735f48b78d7d109a1a8435686af0d4e1a640eb81ab0f6521366be86a10d325774381429193420ca48688291041508c6118822b1b0120fe00081d2895b005c02b812688bb03a422e9674866318c439040a9895a0cc405482d317411f16a1891ab08ed1ece0eb8373035e246a3c3c1b703011c8e32b92288e3b4db46c3821c8df74ddc69a46d18f020242248c4910caa1224a6686788d2b4c7469a45778c6615dc30f43599cb20d6479b437f86fe3d9a083c6ab020e57da279c653076904b609684f3244114c638e853088ff195430f847f0cf1196e00f8015003a098c497457d8c6a194caa480e924250b7e20382de8933117485d44799d1e3bec0c98f2a88a7158c23c856080bb51a421a8df700b90e862b081e70ac50dae32986550ae90d962b089b72741079ea3484f12b5d02e616284988003196c1d5800081530d94229400180023dea050c13b1d1900060508363000206947b040018152028400083630741000600080a10cb64adc0b0832b169e1c2c1b58dd88153196caee80010cb602a400185450df61c8c36840a980021ba405480a101721c2c36183630e4647ec37f909309922cf44ad40b981520284000836b1eba1b442be85628153028432d922501520074a4a836b1ec1028605c80a1034a06f432d90bd00021a542b5884f0c7e4bfc00187870dd21b0c37f870b2b3a184c3338f67053a079c7b595328f0f1b0c38586e9099227ba34ac0a1034a0d9c7b040b980021ba405080b90e16213c361810926f115f62648694817302840d2865b00024de41b3810709a23de46eb8dd90ac2257c19540a18cb60eac00085690cb602e431f87870dd21b0c97f823f00061bfc1278e8d0b921ecc2af86e90d8618fc97f80030dfe093c2e48e8d041e213c38585690ad647840b4851102560e64a068837038e007c044843901420f5c835861f053a19a42be47b3899247aca26841d106d02e6000865b0f0e02e478a8f7909921b1c2a293dd0ac51ec619585db0dd21324a2685452c491e1e95b81611d1a0caa32dc65b0f0e00023d6c6e90d864bfc3d3c0030e051e1e37486c323a61c0c001872286ab1a741aa465b86ce00048e9865a86630cc46ae8efb066e3e82368c5611eb90f461e886d109f516b60a685ac8e6b1cd47e2476fac7e12ec20c895a8e6b3f0c7458fc10ede3c9a122c60b1fb904ae290851b048902a605491eb025513d6297854109e91cce17183628663357419983311de91a5636393dc8d0f1c2c0739547109e59d2324c5c12b0904ae096812b00ca527231cc0e9130d18be4ef856086cb0a9c1b244ad9fa212b47da4603850a0a5c30f45ed9d423c147d78fc915f23f7a124ce4b01d6092423245e18d2a1a6c29645df9f763a547eb8f0115f23e9a2e4c13b06a516b619985ac8afb569c301846c8ab30df436e8bad24e114f62ef85e08a0b508cb1544ad9d1e3bec57c8fa086cb0aac742432f8dc2190a169c377065d090612090e483e709b41f984130b7e14240f989ac84c3098448f4245882e1f12049d44d0b7e0f4a000c0932a2e024c28284ad0faa2fac36193db02d20d8c427809306c61ccc0de81c3038a0e5438681911de6091438087031eb217ac1b2814d04463c541698000848b024c1b181bd0ca61c349d282450b8e0b4a282c3671ec212b604984ad2a2d140617a862a895b024c0d887d488a73e5c74443db98be057c871867887430f6c797424987420e42107c0671375082610782490c7208221edcda51d990b4e3868735037a36b478a42b185e618aa122d3a506a6171c03284528003365c00042058daa46ea049c20501260f6c5f782b101323054603922b0586130c600867f0d0a4ecc2f6420585620f6c0498c1517ee267c603409387b6024c1588cff0d760b0c646409385620d9c04c83db01264aa435d886f10e61d2c2bd857d0a76081423982450ac63fd46e78f5d035e06940d58e911e5a3bf406a82d30a0a14049704245856202641ed83670126081431984ad276614f464d84c30b02188c122453d8d760b0a256c5610f661e9a102d2a910d2452cb24864881273284261820505e605cc3c98553173e20943c6818d01264b5a234c6572bb50f6e15883db08d212b40f78bf5238e447c440917b17b911a61ed82b1180a454c23444ad83de1b6c158809907b6130c83e88290af615f4205853b13221b6c261907d0fb211045ee894d12a20df44be83490752036c2564469a2f62f5a1edc2b11c520f6c95488692056420cb2e81ef18390f6e6258c9718490e062b78ff485630ac4056437380aa34821acc1891da90ac61c083db06e6301c5f78bf7056205cc41291892ada0d645ca437387020dcc1ed862f16f632340b98cb508560bcc9ed816906b233f45e4945728421f4c312911f19f634b41ea865519a10dce1c083db0c6205a41ac837287ab00ec143947c86e70dcc6368baf05f2471c29e8825229631e43a688290caa4e64abb437385e60f5432a846906e6515c3e990830e961f64abb446982e617245d043d587aa31a45df84c302e611a21eac3d5176d0f6e1c083db180e2fbc26181730aa620948c4956d27b62e54288836287b7) (ReplayFast.packedGroup 6 0x13243064893a23e471a40eca3f112629441bb8a49144a2014527881d148e22744a28a3d21de0e64522900b23d615a44a88a42913b29244498a510fba447c44e8a4523d642cc520481d947e224c528837714921f744078807223e20145278a2509861b6c8e3872d148221ec8f5881d148a2274877817509b91f9e26486e90a8a0e94306852f06261f9a4a8c89314a2292451f83770fba1d2c83b8a40929f48142a8478f86ea1e3a449ca3d129e291c37193c1147e0bd451288931846290c261893314961604608881f2c91253ea8d93c08fb7130c68d44dd898644f429b931f09b917e61d487db0fb2412c81585f8929b0b2c49e492b927a27c2234c373128d0a7e187860c8153251c0d781b1000250ec7418373125618d44a680a906a21ebc24580ed048a0a7a054c191128e3a0c000894d036206bc0d5892b0c6a49ac20687d508d202a24a6d3e7236a438c0af891e92573a0c49593e7236a438c0af8949864643442f1958292574f6c3ea8949125624f69cc893c92933a0c32b919d2452176c461895d090608124a3d3db0ac63d724a2c17302ea282a49ec2d327c91a36131868c800b035423a8004819707240e58395019524ee6a084b1151924e612282ce89431954250492f951a0dc453d4929846a3e3a21dc655087505460a88a4692470ad433c4559825e156248fc35521a1246e3f091ed233d242654c8a6f2ce62aaa46fc6530afa579246bc30b2125054655a8a9b1506054455848c9810e538a2a7c3670a9e0da205cc17102e62c1a020c0410171124602084908cb7010432d445d80821172335c0410cd518e60208638820f01040834577808215da279c04109e50176020805c825b0104096457d808215f223fc04108fd082602082088c07010430144678082119a0f5c04103d5126e020849a918f01044dc466f808219ba18ac041062910a60208428851f010414748bd808224e22e6c0410b9914260208508916b01044b442b580820ad21dac041076922ce020954881170104045428d80820a32450c0412b1d0a4e020829291370104ace43cf80820f3a448c0411ae521c60208d6c90cb010449440c38082030a431c04113790af602082bc90b30104afb40f9808203e209fc041027d135602084d48193010406448518082242227cc04109f11bae02086ea87cf01041f3484f808259d2426c0412c3d20f60209570906f0104a70483380824e9a3f0c0412a490c7e020831e8f8b0104a6b47b380825192240c04109010ade02082b682130104084431d80820c723aec04121b91bf602093e88d670104974410580820412357c04127511ab6020938e8d4f01049d0445f8082117a350c04111351a6602091c08d0f0104870461f8082219230bc04121711856020861e8c1b0104359460b8dd21272304ca7f134629b22c3c1710b0d181631993e28bc355ec642459380821954305861d0b25168e32b96328b27124424f458d8b460ca22c5c027003e10fa2c4d1d302c20caa2c3cd2d252e20ca2a7c63504be0b8c6bd92d68a57048c0b54517aaf6598a258c17117a5114e0b9904882c301040b0923b12bd108e69981ec86cb0ddc534424384860882193c37714210c9602086f9027d061e326818685ab193487340e18a8e0382028c3ff00a10a463048850848f1b9469f41438d8e050a101c6e310b107ee2588952823f011410140ef8d8e2e12070c5e10a55033636f80cc818303bc20f89228167069c95c404180820dcc6be40419afa02cca728040816754146be91bd008302cc6be93e7008202cc6be81fb0182185c35785870c0a16349c38e83053e082c1928290816701046e8804127b635f405983bd0c1a185430b86a70c0a158c236942f06c901066be80e129ca0102070c6a10d32038438080e10082091c6be93e7270e0b52070c0411afa183430287b70cf101066be86a10d3201040768dcd1afa01041f0950480831a8434c87031afa46d43f086a10d321c0c08f8d7d018216242c6893b1ede0104b41830106320c5c9fe80e083f71bf40fd42d58c2e181414e80b3077a161c3e2424781660ef435086ad0d4e161c34c8247062e2522150c9f9113d0a4615080b3077a1854302846d0b0e345c6c18a9514ae07dc515423181ce19e208fc0b3080a101c6fc40e181660ef470594031c0236dc69d815301b608c408f40c78002075a060c0c70182539416a40c781820b549f38dc88183359416a80c102c6031c20f800301c103066b28d751af20a4489780c70d42183490c93ad1ad21ce4060859305a50a462c4858b05aa000c58280c70b1a50ac65e8015003a213c22940c7818e07ee30686050ce5031e70d82d50846031c0b180e105aa1bf430287ad23a607ea070c54f09d635d2063c2d50dfa18343578605018e000419483270cf1031e16a86a10c1a031c6b2912f00064eb46a840c785aa1bf435785870b1a0a4416a89b50dfa1ab430280c70a2e1eb48e988370d0e158441e40c7a80a0b5421186a10c2e1a64063854d0d0e47ac2b88d0f01c2037403f836710c51a1e16a84230d4218343028699284e367433c40c78c1a181433c8d750c1a1a1c06385708d0f1a1c2b242d585aa35f462f8d7d0d421a643ae8705236603ac6e4475d8d421a643818d7d236601a402a893a85ab183430b86af1afa1ecc42688710eba075c0c88001033e068c0d083291682))) (q (q (ReplayFast.packedGroup 6 0x18d43868a1b205e090459886c317d6544c3d6878b16022b9409f82290f620672120c1351666545c27f95ad085e23844998b2d0faa0dbc50d862311fe2c0209aca1b026a09045988453160109069ed816906c22cbc5808ae50db219145b38992826b04d45804235865615ca09acad3026a2cc457891a9231221d48cc413595a6286c5f58169165e160c32281350ab6180458841358e4e04d4569825505ce2d9cad5835a844b026450d42138cd219ba0efca7d02ea284a094c003211100ce7a8803303ad03f62de8493272900ce0198f50816f0c4c306404da32a515a019c19110a23bdc7e681a5035e06c47938e8b1f7e03dc0198f9905960ab419c804d0ed61dfc3cf89011b4e077c7d98ec51f0a0c6c000881c809b06444288ef71f9a06bc0d28f2703623efc09480331f3201347e381671d160ab4165807b0f2a511445280b7019e361472489371f8a3f0c20f83df29422124498404d86723a2c15684ff029e140c31b8fc30f061e043d1876d288a01346c282191f8a16c4a7f40339f9a06c40d78213006607a48ce403384260a94024812909fe214477b8fcd034a3c9c07b81b11f7e06bc7458795032236e401982251f8e059c66594a12392134c3638e49114a1dac3ba877f12023ecc37a90e506a6490c18089111a6a183407e8ec4844b04a44288ef70a063f0c3ca8fcd036206bc10985c521ca526c33a403384260a9409488511dee3f340d28f27035e3a2c0d8803f0f2a06441fd82251f8e140c7e18413082e10447e28fcf1f82361401994450ed653cca7e8fb3046a09047c2826505a108967e681b1035e1e540d28f271d163efc20f841b082a3f147e08fc3075e527c1f142139f9a06c47df87950446464c49e41299f9a069479381af1d1601ec4288ef701ee06c47df819102523f1c04887810eda084c7e28d8528be5184a2280b11f863e641528473044a3f340d28f270322214477b80f702523f1c04887810eda06bc74582131f8a36140d88fbf00f651847cc9445054a3f3c988936d1f09084e7e68191034a3c9c09482131f8d04a64288ef71f9a06940d88fbf035e3a2c3ca819102ce14c409480ed04f104a60c88fcd034a06bc29881671e4e214477b87951f8a04a402589370a26528484490c91c920c447e0844502de358c8f583691f710c46289873309da1dac30c8ec482533f340d78fc51b0a214477b81a51e4e03dc0d88fbf1d1606446dc8fc30e6a0c441ff845b1bf61e04762890102523eca298c41f0836105439a445b8eda1faca3f945f027239247e2845b1f8109e66a980711f320b2c15689188427214477b80f701221df43b980ed02da14d40ee91b32876317c7d982131d8a4dc409282791f963ee42698f7306023e1422b933d0daa1954298867486230c440d78fcc8f2b3a0c7a8445b8f2a195422d468989120322109cdb90d12084a42ac301000121460eb81ab1f99211e0ac8bde820304040cf928080df01bc11383f1075a29da399d449249e3a2c6c2847326650b260849378858b072c0e49423058a0b2422f445b9b7203a422d884e8d133f2c24cd42b197a126432dc6350cb50c0e079937f06065932336c173139e1f743448691223e54442ff85f72c010d7e1c486dd0fba447ca8885ff0bee422c1af458b8dba4b1a106c58b04190a3e31984350caa46943d9828f27e919760018a888c87198439c463781ee0ce409942b98cc619742df420f9266083c817839705722c0c57d8ae115fa21242c082f10c861b8417c420fa05e1b94386836f05ea18dc1cb82b9041e19b449982e311b223744238acf119a2b32107d1d30d8e42dc09f820f2c161ec2336d02f0cda2c9458e8ae70d82453c171884909822142336c6e50d861bfc336873325fd214617a881f104a4ac48c48f9d15ad1f365f48be311f22f823c8c6530e1a1f8417088568f171a1c4fa4695838a479a0a3c69510a9041608281468e23132436688508df7286ca8b86c58ad60262252c4af0c090b9e63e82e7094a33b44e28c3d1266339ca9486c51781129617389a318790b9e2528bfd0d922714675863102d24bfca898ce916da1bec32287110dd2000c3d686ff06860d441a786cf187a221425b853317820b9c8af47119552338404c8c5b163d1bee2528bfd19d618c4554816919d21b2467686530dca09d44488c3d19da12945fe8ceb2a262db412a91710fa21ed41bc8bc129a256d458f44a586021bec3ff86fb094a2f04318964f0a22157a252c6fb033a33b41bb82f30c9a12948c488832cd2338431881690f5a33a41a1888518791bee37d8cea8d8b1b94a6886c48df732ac95d88750e9a30f41b89070833b067458f837505e61bec661902f0e22338237dc6fb163d0676180819c8df71bec3e9911f02ea34b237dd28515511b1658f8cab0a2d1766841902b2cb9172e36286e90bb2172c28986fe891f12f43064393a31245c20cec0011551066e35d8715072644fa0b7ca910f9a32d44a88bb50cc2251458781d702de2fcc0cd8c6503023274ad084251155066e3e68cb5128a075c247816f9522251458783010faa319461595890fa61e443c5911f02de0dbcb2292d12aea56340cd819d0df635523e6c7cd18c91a0634087d492a30a943ea8397128b1b94a8b86530faa16dc0de8c651522175e0b98f228b53175c2d447cd98561b74548817320ea1f3244ec6e90d8e) (ReplayFast.packedGroup 6 0x36842f1847682db2394465950d1189047e0258019002a012402b8055008a011c02c805b03b623b48b5887b0e924aa469b88cb11ca54348cc88c4809700540258045008e047c0ed88c311cd047e00a80490032012c4618a0311ce17bc43d8749073e10448cc890a802b522400c870f002a11a41b4804908220e6200ac87702da134c08f84ad008e012400c870f00ae015400a805900b61584688967f082250320b6c877008e01140e48049003215bc2d789b31c622762024c05700aa011402380490322075446d83fb00931f5437295172cfa0dcc0e994d1037a047c0248f4d1e4605cc0b641d386e60dbc00c80570092011c4678f611e9a3bcc6d983370fda45fc01d88e4815b02b409a4019808a011c00c837303a609a420d88ea84d301140e98373008e072400bc0171bfd074e00c804b118627fc0e9897104d20b742b6856b072a26544df89e52ce624d216ec2690732006402588c313fe281c32289710822243cb04899484d300641b989710faa281c1be8f6683a73b4c022801911d6011c1b988da8037012402280470829006600b8015003205f402a805703a6011402388db023e005c00a801902fa015402b81d30bae235200ccbeb00aa015c02c805b138e0dcca4480190ab6047c02a801500024f6c1b090af095a3c5200cc11f08d2157c2d780ad00020d8400a801906de006c1348395091e12441af87dd12f2224c4c2401b80aa015c02c805b138e011402383730392157c2d786310e16005400d82dd087e15bc249c6530c290b7608f804500aa015c02c805b138e011c1b981c90abe16bc056804b118618c43858c2308fe0b5c24784910bf20b7417c4491823e266428089e8891f047c4ac866d12e9114e80e96772029109e8408728882b3b8473781931e19104612f82e30cae479218dc6db2ba905fe312831a82db0be44ac82151239047e02b805503ba05b408f93db117505b60bf88a308220dbc08f88bb00ae0154022804700b2016c44f8427111e0d8444b834508a60e6420a887b20964c3c0b681c9091b1c2c5f5845b8cae0d4a229c4112cfa0e5445b88851039109e44f817f114610447ce87d123121ed444184152cfa0e5445b837910391056208836f009623044619131116d104600b801506e60614022804703b65224444411f882a01140238373023e106c444411f86e6047c4608415008a011c20881c92a7622dc0b6836f0db24aba20dced30fed105608f88c1082222dc36c84150b5e497c4564415882a047c2b74415823e230420888b722d621ec43b880d114d104602588c287f7064476942a1809601140238dfc823f59f445b805700aa077408f88b107f6545c2b68411115252241ca82a12ce110461fd81bd0fa90fee02b805503ba05fe4448ed3008a011c46d411f80ae01540ee8017002a0114023811f111205fc46d411f802e00540c8856b030a047a1f5c1c3027d0fa621786850d22253a1f1c6e526010bc617782f10a1e18321b5c3711625098e36489270c190986320861504c60982129c2530d650d6e360938a86a718d45fc8e990fc20b8c76582e10842215a19ccec7074d0c962e18592863713042159248862705d48509095223e21cc81e4311a57221c429642b18d4a0ac211ac383184d00de01b855b0d9a0dac11a85750e220cc4a6983111396293421f88ab072d0c46318830b0f5908d61b586cd0e1608d402585210c2e0fa41f585130c6213242d386a10f5908d6385889d0ace1a9411a42cb8922236a11ac63109921c2c2a282350a5e0c943d640638f66018a01bc2cb006e18fc366854525121c2c1b183130dd500de366854525120b2c01b85750e161ba444e8687062616bc1b187e709260fac246868d0c290b2e2a286cd0e4a40a426492452512150495c85aa806f1b34376803723d646842a282b1a512263c13c40378d9a1bb401b871e855b1c2c44e4279899213d2114c229044a2abc04c8a8506ea09e452f8a73260e1f048258b67261d09e6a898a33045208945428375155e29cc09882f50dc63e743e791890f86202c441833f06860ab455f913104f10ab6364870b0dca252c29a850b04ce123a13cc169157508a611491d30d9a1c2c26486e906560584a2685cf0a8a47ac13c8135055a2afc1c1816923be2aec2a08b79027e14a2114c27905ce27ac5b395ab04510ab613c902f153a0ab417389eb098210bc2a88825231208a609a8b67150a0dd411442ada05e2a748f58a93084e1c4437682791dd2099c1b78a5f16ce31d4542427983221bec13c82e723d613243668abf0e161ba42a2889d23a60cac177834302c251341568569153a1074325852f0ab229ca156d1d30656093c385889d0a8a1ba48f584c90a5a0f4c2e488d70a8109e655f827914922fac0b48abb0db2134c2af8c9f10da2a7213cc6e90d864f6c0b4800315761bfc2e78d1314e50996410887f20cd09068798a7284534c3c8318a5f06c228ca0ced1770e2504d6578822927b62cc41208b29026a2ccc4708933165a1adc2c0819d15a62c042618f9e84532c045788a1b033a0da4361863106c604d459987d506de1b9438682f50452183418587ad0c562ca2114c4bd16ce1e4a0cec19d165204d459988e112662cb4a8b86350e1a15c41148b310d6e480c588828f094a0172114c13516661f541b78a1b2a262c041588ae4833b04d459995170dca)) (q (ReplayFast.packedGroup 6 0x40bc37286610a6a083c2a6854b04cb0a8405f867b0e02095e25a830c817f01c425a80bf0a4a435c49c420f8986017412b929f246a2022101c41100da0d7a07ac6b50d921b0c9018202817b02f417c86610dca1ce4a6892150e1a11042b885cb01ea083c0b48c77192632641b68c82841f172c26486c723a6151444e90b707d60ac437783ed0d42158a07ac5710b96110438780f50d8e151444e8563056103d607a8360817b198490a86e50e72534438685b105e2083c2b8826506c21ae417380bd18dd099626491d30656151444e83eb0a5e04ac2df830f2899083e10782650cc21b9439c836f29a2322c6128b0718ee1b843238c9320ee20bc416882b0ff61f0c88991d921be34b46f286910326320c952833e841f0bc433086e50e72534490a870d04ea0cbc1078afb0c62022c0c087ad07d6236a107c6610dca53442d882f1065e09d439c92150e1a110402e84a50c62022c0c087ad006e0fac36788db0f9a04d41078b0310762b22197c57124290bc636386c30d921ad434d85830dca1c341b08c2518ee320c178832f17d90d86314871310e61d2c93c82e720ee31ba101cc25160e080c5f6426589fe198490a86e529a215c2045c631118e022c33c42579836431c610419b8b9e176c2cb82f881c70dbc3ea40b5850a117a03ec1d7030212c478f40758d7a483426d400ba2da131c262842b0aaa192c13288270fe61fec005907b00ea4762005c07d04b2095c005408b81c6022a007c0b5195e30a40078bb30336194c1b08ca307a205bc6f6839729a50f46b398c6286c330a40cd8c23205e2c346548131205e0f420cdccb3033632c42458c628337003c5d98cb3016a32bc36c93db03362fc41b08c6316be0b6c1578c288337062c631400f816a32bc0cd8ca9095a003c6598645151e0004586838302e22342007c491196212b45f886e52a2e1f5402e86c3091a0dbc6568c63001e2d7a248c4ad17e230a435d819b195202d4657858304061242256c19b1952318c2568cb306ee208c54744ad895a123c65844ad8dca0174a688cad161a188c28b419b816a066c2478cb118c6122c659873f00ba2c3425288d90a2d123e31886ce8337318c0cd8cb30e7e2c345f880b5091e129617186350cae40bcafe448f86ea02d46578b5f277209543e8805d205e32b465195212b21066e5f8848f161a30a40cd8cb1093b157c5f54491891e2c3205ac49119661f541b7951702d232c44619493108232b42ed8c6309362fc4311899d2576547c05a8bb31d322d7a24dc8c30dce176c36488af0e02144c4e0908906a224da248c1691962230c614837d2926210465686230d6e162a1c7d0470d220e3c955448f80022a3a245c80505cd11a612283e113190f462af8f7926463c1a1d1c6850cfe4ec2193c3271442087c51183a310d240ac8bd8a0e864f0c9c40e83d1141a087c5118a11087f0bcc0c34327864e0f443ff43278e16087c12f8327142a1f141cd816909350c9e31f825f05c6195c38583272c460b3c4318bf8864f087c51183d1141a0c9c8a2887d0f860844b3c8a0e87a30f44a898a0887a3087c5118169143e28443229609141d0e8e1d192fd14250e8e8cc8d37141228741d1905725ba285a1d1d2a914190c9637482ef874a0caa02ac0550d59087e38682ef0cbe075c1928435043e46941468f60843f087c5108a09233221a48418a111f3a283a192d51705de087c51085671432267c50942ef85de15c4a8b42ef87460c942e782ef043e288438684c90dda1b1c8e9854502c251341e883bd087d0e8e19282ef043e1c3450986e5074628642b183a589921b1c8e98161074910fe6de8a1c8747087c51092030d6e017450e432585de0c941958a18864b3624a8b42ef942e0bbc50c902f142a453c88f8873043e288402e871b14390bbe09a8a170a6e087c510870d2a2e017450e8d3724a621bc4398a1310161d2c319803520da285425387bf27c6287a10fc6e500ba18c45f5832523d6284c32987370e72135c01b8a19238e20943a6881f098615c438686cd06de28740b48a1f0dbe087c30684cb09c21334a6383432c32460c23f9185083610441b1421f85de099c4438a0c81830f8c6f1898b0182087a192c55f142e017450e86bd0ca61cdc39c86310e1a130401a8a150ae2453c40f87ad25fe05a40018a1f07c617a41318a0d2626283a01ac7c5095e0a3c1928034841f1bb48ad86530faa01743188beb27b605a459087ad00062c8c1f185cf0bd2098c5718aef041e0e8c41c867915ba1e4456742638c620d443678397054209a200ac01504c5098600a8260841f0054107441b802a1a32060c0150181105600a860a8823005424e43e1802a0f821fdc0150a790e7e00a872e86e70054277435f802a1bda186c0150f5d0b7600a84b6854300542bc400d802a0032134c0151885076e00a953883ab005418641d3802a169a0b6c0151205047e00a87b680e30054299405d802a24ca02dc015124d016600a848a80af00544904055802a2452025c015122100a600a8028809300540384047802a13c40908d2a808b1c3437686b30ac1006e147805c80333ad42aa842b02dd005e29d857a802b0dcc00b80150092015c02a8045008e016402d801911b623b200cc11f06de012c00c80150092011402386d90c8a43ec395887b0e924aa48cc816d0542006c1cf85b50822) (q (ReplayFast.packedGroup 6 0x7660808f608187030c3c381979ec206ac95c8ecd1e5e36940c7c0e51031030e0c78e931ec206ac19380c31fd2065c0808f2e8187030c03390ac831f3d8406f8818831b3facae4876482433f5411981211f1d062e205817b26ca3fba06bd0930ac9025e7f583c9007e3fec7f58503029e100c28f80971f72100c01683e5027216c42da85d108e63e8c98293f301a23a4a04bc403005a035c04b41219faa3764116823704763e8c7dc8ffb057a009409041038086040ca248fec824321149ba82bd05fa0484868417f85121684b2d417b8802101c7f683b11fd505e63b1936682df0ebc1fe83c682a70794140965a82a313fc05640e981d2012209fc3b1090a1164a4d85c103d20edc30a41178d8e04fc8e9410baa36075c09a8b6125dd014e4f5848d0bd2098c1b1401382a220740a982e304be18d432b80530322042c08b8abf0e1a545c372805d0fc20d4c74c847f157210945b085710c46004c1d282e682a72a14114836900a606440c081751e5d05465428151054a014c0c8842c82a3096455f864d0481014e02982e7150a04d411281510ad22a743628abf0216176488e8869152634dc2ee4053950a04d40a886c5157e042c1bb805282a3545c55f8117950a042c4d18a72822b1b1c37491d30656477c0b089e282273d8c0de8f7482230804024410f8ac613da085c2291579003e0078ac081eb2a0c53882f506e2042c55a80f5156e342c10f86e500ba409ca68815082172a0c087810b1039043e07a8ab72a2e4f6c36186e50e1a2a0c68e848d14e20c9c518836304aa099c30684bd10cd03d6541810f1462095407a8169156619148798a70821f2a0c07a810f0caa1c2c1bb816927b6181ca898ab307aa05bc8ea8a5d0db244c4558884f031621fc31286bf103a364c74c92d9009903d655a80f51505043e08783771536544c0b48a311566160c36c811102de47ac64f8aa68223095454d862d22b1043e385872714ba043c40e865717d64f6c1b183d50a224b4c5e18e9908ba17ac106804c821f10fc55b410b821629745388345110a05a4559410b8c620a94a898a3105b629c415793cf156503d64d18a70813715cc7bd409784724c1204ac70b086a19548d2828d06c501f6085802880f312bc32a863308f64692026c2e304be57b2007c58f001e013400084b10002060403c870b006a01f203cc56106ce3cb2026c079001e0254434804d1a6e2b1a026ca8d14ce4f6c1b186070a222a9440e804d229d02565468a6700f2003c260858f2296420cabd90df28ae0c9c552881d269602543ff8560812b181c2b04079990a2ab4000817303022c9c642807587361e3a007c075001e321203ac117078a1304007817f151a000468a893b2aca2002007c09502fe003c2ca8097100201d46598a970982345203ac09710021fc404a800f0b2a05fc0fa859100620bcc03a826b0d7e10ac07a84c1261a34540a984db088e036420788bf0ea21d7ca1e809b00f2542a07acaad00022c9c94287d3223e4b2a04bc0f502fe025c8a58de4812f420c8a58cb3152e3eb42ff8110801f003c2ff80972296043c6598a9702231304ac5410f812e2d7407ad08322962ab4000838712dd025e007825b04ba17cc0bf82f3012a1afc41a87890f7203d42ce8941259a0f0c1df8aad13ae05cc18483050226043c11d874124ea1d1a007c17f012e13040078aad02e63eb43e9911f2165025e04b817f106a03d49668aad2c2e46547d640f58f720bcc659960f152d025e0bf90831f5a2a5c0bf90831f5a2d745564075812a05fc35f858f0b0209cc2608097135e26ac5b18c6d0c4e07dc179825511ea01d40bc91dd24c209dc11c811101ea027408a8761061221743cf87bd0f7205dc6c990830eb616749dc83c10e8a1d6419d82a7031d05e617981f709821afc3d487a50f76265c841830527720cd4618411191ea095417981f70c4e130435f87550e8e1d843cb817b0222063413b87a90f4a1fa43dd899721060c141ae93b902f20cd43a7818f0b3a07841e08740831f16cc10c418d91ea03d404e417b84aa0bcc0fb86270d7e21740bd8179013901d6260840f081201d207ac077086603d204bc58f04e602540bf818d1702025c0c7881b16f5063e36185cf0dd24f6c00186fe831b07dc5ae409796e649e45c64095831e003c0bf8aad00022c9c642817305e618944e989d70d7e17841ba88350f1250642cc859b031a044c08783c3077e07c40fa8095012d063e2ab811782fe2a5c0008117140a2c5a0a9c4c1078a10f40a984da82ff30045fb8c0d02fe14d429b8c070dd2155c2e79279260230520bfcbf7181a0db45fd84c10b1e27840bf86cb094e173c93c8c150c62195433940f58982095417984fd06b900d601a8574817b295454182531501001e33086e50e720dbca6880bd205e017410788d3026a2bac57f8b03238e1b8c26180f51042207c412911f22960fbc00387f30f1a1d34439882915c234dc583951315920c9c224857b0c4207641d3818f09560d246fa420f817a40bc37294d1041e09d40c095b71505083e37294d1041e03d622086c30d8e17d407a420f817a40bc33086e5242a534413282b10a6a083c2a6854b054202fc33d8701131a1224a408d5e85631b943868105115e1bfc4a585e91d1a2f540b285e484cb02f481786e50cc20ac437f894b0bd20d4413242b1817a) (ReplayFast.packedGroup 6 0x1ddc3ab806f0a063fb427f8f61236a00cc11c822b032d01be08c8ff31ff23d840108e9300563bfc00a8ecd01e601bc3b8877b027e0242037c02b1dfe0054766814b01e63d84028c11b023a0c04063404f9ff23d840968077011201447f6841302323fcc0158eff002a3b34079814b007e376407684bb0c66110402784ff0a72493c1f894ff21923fac1d6865100de29dc1e3861500921f5c0b287791faa047411b823b060228047dc8ffb04f60822027c08900563bfc00a8ecd009e5294697404f80a23fb40768089082604647f9802b1dfe0054766814b007e013c04e8097034a42b47ea8237047602b47dc405180ee04647f9802b1dfe0054766814b007e10042818ff90112025c7b080ed00a23fac06180d708820cb425140d781da12ec0549148818704647f9802b1dfe140c20080150fde3b32044c4a702323fcc00a8ecd09a6572426c8ff708ae035c4fb407781e200ac08c8ff31dfe01dc7f6850308e6005476680891ec203b40a5803f012e01447f5851f0271025e0179304811304647f984011fda01de2418ff8804300847fc40518832056a010c12d02323fcc0108539009d00860448fed012e3fbc7b081af22de037c01580151bb23cbc0108473121a393c0618151025a04647f980151d9a00ac77f815b01e6052c017803f031201dca218157075a0142010c0df02323fcc0158eff002a3b34af39351004201cc7278da5031a030c0ab815b844e04840b2804882af03cc0a5802f007e53f415140c381be451a04bc1191fe600ac77f80151bb212247b081af26a21a2472784190842572404b40899ec2030c24a8dd901be205c0d7897f2bce479c72793211e5e02240ab84130d11055e0158eff002a3b34079814b007e37647f78ff702a20ae430a846129261504269859f0b4a055ca214151823200ac77f80151d9a052c7f595c9088a05e2096c1191fe600ac77f8013025a3fe42818fed02a2030e7b080151d9a205c4bf80c282a300ac7fc8f611d263bfc09f812d02a2004a09fc199026f54747f4412d82323fcc0158eff002a3b34079814b009e04b409b822701e214fc4098773023a0c04a538f60826f013c08c8ff300563bfc00a8ecd029600bc3fc412d809e04647f9802b1dfe0054766814b005e00fc2a18fd502323fcc0158eff002a3b340a581211fd6572429f881110261dec3b9873b068e4d7a027c1191fe600ac77f80151d9a03cc0a5804f0816101c207840102f63fbc7f58ffb1fda3d841f08fd5025a04dc3c187c9027e28041a6413fa8c6115c7fb412d80563bfc6ec8337027e3e8a08ccff9023245bc7b041199ec23cbc09680f102323fbc00a8ecd02ce063c0ad93871b49056e797802b1dfe005476680f30296046c6c787710ece1e1419381af03623a4c7f4807b03160e140ad418f80563bfc00a8ecd01e6052c01f8191032606547498fe928821fd44bb88b91c9e369424a80331faa03647f682372ab9062e06a9444825b0a947b0812d01e200ac77f80151d9a03cc0a5818b1d26075c0c881a51e5e51143b587750236215408e418b835e5212096cf6102323fbc06780d52b3606bc749400587fe0012078c4d301e10466a728f60813b3cbc00a8ecd1bb202747fb40ad8ce23fea00acf61031e00547b0802b1dfe0464797812d019e03ac06f80e500663a4c7278193005a062c7f9814f0816076423984751fda493c7f580ad0efa1e043af876d09c6027c16c9444815b005408c8f2f025a033c7b080eb0066037c74980e51c9e00b40c58ff308160764239806908ea3fb41f8802700563bfc0c9806701ee0244056944528ba0a9410e8fa2815b3d8409680e51c9e005408c8f2f019e03ac01980df1d2600b40c58ff30816076423984751fda493c7f5844500d20fc41d6802b1dfe064c4c0876b0ed21f943af81f9291a14dc05641d980563bfc0c980f726661dac3bf94fd28aa08e41158fed032f3fec86b8fa283173d840968069002a2d94665415792523fea096d4331ec104667b08119030100567b081d71ec2005408cc1a51ff100567fc8f2f02323fb47fb85210a3600ac77f80f7002a3fac0c58ff3080e13fc7b0815f1bb204b40ab86c9062a024430b8f8f0f020c3c7ea822f26fd04660158f2f03160f742dc819709a604620cbc0151fd600ac77f80f703163fcc203814f09fe055c6d5418b96ca062a0c7cc5f1fdd062e2a38dd907ce3d840af88e2802b3fdc2788f611bb24e7c012801d01fe506c374801482af3d840158eff0322064c83480df1d2504667fb89e70ac1040e361856081e325847fb402b80563fe2061cda51e5d027624c8da480573d840d581451ec206ac015809d1c9e03645c58fee805700ac727809d831e3d82015c0c31faa3fcc0aa81d9032e3cbc7b08159035600ac7f685230316512c0ab802501e23b349b28fef013a05e42228feb02060484a21409d805a3f547f9815509a6572408194490242524c7498751088253b2015c1d91e5e01dc01680c31faa3fcc0aa81971ec206ac021840103c20e2c3ab87530ec21ddc3f1943d013a09ac22081e509a64ae476695c9005604647c78301267a0f649fb8ffb0b1e3e8c2da85d283cb030c7ea8ff302aa1004016804303c21d5c3bb81d91e5e3d840d5936725723b320f0c1d91e5e01dc0cb80c31faa3d840ac81ab046e08ec95c81211f723fec0c680571fdd))))) (q (q (q (ReplayFast.packedGroup 6 0x64c62c818d188e38c461b91532302062a0c9c193031a546c623419398420c4c579418d832631640c681ef18ad064e0c68c57032611dc46c8799233230dc4348c2322962bcc9398c20832718d40c986530e1a29d43ea95170dca1b1ca8e889b1e4605cc6104193987e31340c6922b18ad06366268193187e14dc318818d184229d40b48c550dbe13fc3678e211386316461b8c230239064e0c6951308ee308453a91eb185e05cc984418d94ea2fac5ed800115e60634617842b193a30820b8cc4d02e2063e62c8e21184105c6374902f186e10bc0b885550b0e20945ce91890c860dbc610928512d62f6ca898476831b156c70f8c3e831745ac62a417f8d5e236a0bdc0e5116505b61bb8a2882b724bc1be836482af0c6478a4151895e36ba0a5c4e702c10476386951702d204720a3c0010015050e0a388551a5d04fe36487050dce088209ecb6b194d04ee283901108a6330209cc63308d904de386849282633e9438b403d807e00f2097c93d29f504b69d98476823f1c64147411d803615c208dc55b02330da4010410380ba11da005c11914ce040c52c800b14b637ac64f400b8026047408d8a550232299c0818a59085e225444c8beb02d24f6c1b1855b14c6597c135917314ae160c005411d8236295408c8a6702062964217816914c60ddcb2f85510db21a44a83411b8232299c0818a5914ca4474345911b14ae29743118a6127660472081ca550232299c0098103100a2992081c10314ae047c2ad811a82070464533810314ba130c8b6911f1102464452941038232299c0818569064e047452a8831006e2992081c103064e0464533918114c645ac43d911320960e3c52a41038206277c08e41038206460453141038232299c52986dd027a04bc08f916b10fe21f48c387c3025a0f7428c852710a6173c52a82f507120cfc1a18a890286040a096c11914ce45ac43e87c314a61b74097811f14aa0bd41c4834107a608542af881d086a421208fc11914ce047c8bd8a52823f047c5f58a64823f21ec3a4909d1a6e441452d8a612766295a08cc119023e347440e411f823e297408c8c2314b2294c0968b8714c504b6529811f14aa0964096801114ad04b608f8a5d238e0e4c412401b8c66006a08cc327023e297452981310e1a545c37281d7025a299408c81051de504b60eb86e50faa545c193811f0ca61c3404586c3020a4eb446d411f8dda047c532951b0056047208fd02f14b2546c1938a5507d24bca08ec11b14b604745338a651bd6497a08ec11b0ca637b42b080fc8237296c0098beb27b6047408f95170236159c193855f14b229541b1909b0243144440e411f82d2298c52d8a670db2025464f8a58812b4f6c5f580950abd04760b48a6327b6296c0098a5d0a6e1b7c08e8a670c8a1ca4213887d094e200c40587bf14b2195404a85fd14ae4874530411da7b62fac52d80132a2e046c2af80950ae1046e611951b14b2297452986e30a6e270c0b48a6282331b1c52d870f0ac203f42b68a5911e2017453040fd83ae3de2079c93d201103c60d081d681af1a744fd40d58d92080a069c70d11bd0346386857c818712e406140b38dba02ca017c69b005d030637280c080c720dc03140cb8d520982064c6e90a9201b409d95c48097012c1b940c381ca2c6a059c389067902b63018294813b184414840978646178c51a40918a961534024405780ae05b4383408986aa1a74352811f0e0101ee93681ea80a31a74446404f8ace1c3408b87b0805700dc8ad4015802a00ac35781d71aed00ae01581c1108e3dd2015c02b035e3de2015c02b200e00ac0e5801528b2013c14580dd00a101be374860c80a346cc56a404f802a013c6e986ae809f00540158f5d009e01bc028870d00ef24f46ef406f802a3d7402794230056197c49e8fe680a351dca11843528b2000406e81dd2366057c14a404f8cae00540288e1128b251dc3208001009e037402a943300020bf48d990d080a306bc7ae404fa4d60aec0f6402b802a01fc06e804f035a07140df802b0732005402781ad1eba005402781ad28ee07140df8051018a0b146ea82bf058e516413585d51e963bb400083011e9e3da47b88f45080a036c479814d02963d5c18c8eb880a3005402781ad1aed013e8d886ae8057308c0654015802a013c78e40159ef2005401580df02be304a027c02b02be28da00ad00900563de400a804f06020c8418c8f951fc202cc78383331fc208cc07b819526e5013e0af80df107d00ce37487a6805f1a8c264831c8057344401581af16b500ae0eb8d1080433d8401080cf1bb200ac74980d501a2034c7f78e4f1f7219a4427844f085100ae6ec802b0d5e06bc7fc402b8042376472780d91fde3fe40d7848922920322010c02f1faa04b408c8ff300a214dc7fc8f6100423a4c0158eff002a3b3407991b50066013c0c881a5036202447978fe90f0201ec155921e809f075c7b0402f802a046402895c9025a3fcc29b804f1fde3fe42058f6100563bfc76680f3005e0d0c09085ad026d01467b0802b1dfe005476680f30296014408c8ff300563bfc03785031fda13fc0278fef1ff2102c00a8ecd029600bc01f8dd90eee1d5c03b8fd5060608b411b823b1f1e3e8c7dc8ffb03c6170432480fd02fe4314159861480ef00ac77f803f002a3b34017814b02323fcc0278fef0816) (ReplayFast.packedGroup 6 0x12f47ce8043a32a437a00bc0170083003c3ff4017802e002c3858007156e099c44e4017800e03d413387108017010400b800a8083001c07a8267055a00fc54087c714dd00fe01f863d0d861c8402084d3000e003c385836301ea0c0437480030f5a1bfc18f835103260354a8d839f23be056c1eb804300eb438c2dd9294808706447bd8f6703863bcc0928ebc808300fc31e86c30e42075c193964f09a6001c007870b06c603d40c086e900061eb418f834f01f218f43858f6b11b6366c2288864807f134c24e40318fbe1cb2003c3cd000d00ae3388706800f00ac3188007002613fc0078beb27b605a43ea801906c60c9c0188a39158a29ec7ce87d10fa61ed488f8379238e592440e8a97154a031408d811f095e592c0a885852b4d00c618084c30db61f74396965f11d2201c407887b22ea412c2ff85f722e2289c5358075023629ba015c007001e28a4015881d02d21f5417c8a8d0db20b5410a8a688057195c00384ff02d21f5417c8a8d019a191453f911520161094215857314fa031425789432c95005e00783010ffd001e00386db00261cb443f87ab09861f744078031223e003c2a885ff0be200ac00b4031808600fc286402b806200b413b888a802f004c003808b063605dc3ee911f0986154421984310bfe1d2c00b96490056064436d872d10f6412c8e3880f0e4e1c2c318917106ae0bdc3a1877d026614341ee839914da29acadd804102a1022e00980070fba447c2618551084a59248e384ff001e1c2c53e8a7f0c7a592c8d2865502d2093415a81fb05d901d636d8f9d07461372015c0070e4e13fc0eb809a800f00ac0038399001e00ac0038a3900262a3453d86e31f3a1f3c3e9880b223e471c54b91eb155a59248438aa507ba4cec0a8400789fe01d41ca832702ea001c08e81de80eb003c3188653103a0e5c61180950d920cc4372816903a601d40458a691a4e29fa04ac00f0f95022e40e93b70d1e428c5138a6d031a193c313821a80eb05a43298631098613fc38587d300ea447c2e7855107c6030433a8673084a42244e082128057130c0078553104a46240158a3920c62a32015c4c30aa620948c4882125e2308c1ca881d0f6a003cab68a2914d229fc1bc842f0c9e0be4756899b0b522a1a007c08b03ae003ca898000801f022c0eb800f2a26051a007c00f0a222074015843f1c5229a2015c02b103a381c546945721061f648388a7a801f022c050800f01ea0c0401581d70132056c1d580951fb629ea050c00f01ea00ac0eb809906de025454b8a7b238e0d1419c40958fba447c8e38a7d163229aa045c02b001e022c05080af06de3dec065812101ea1b6c396887b22260254246881c812b471c04a41218056003c7bd856f015e1c2c4198398819702847bd808b00562a34007856f060208fc0658607152d032e015800f0ade2adc38591c7104a4624a2b881d0cc60d4a057c0a10056056c7b340a18056003c04583010002026a045c02b001e0284a8980010ae602bc0458f64815f0004015839a8143544c0054095952e10fc53e402b801e1b94a89802b000257bc0cc95168057545c24682472a2e123440e81692a26002c00780f5002608fc01580c10ab6173c03a945714fa066c53f40758fa21f4c8c3911f2c9217ea015c4c300560bcca2b89090f9e1f4c1ad911f229e2a82015ca8105f229a436081cc801f01d40159513001e272c04a879b02d20fca04ac63f0f5900ae015800f0d4a1ac4297800327b500aea8980a1005501d601595130ad201d405089de80eb544c04a402b81960e6c01583270196544c0058def00ea2a340eb8f65006e02bc5404075830205d403a40cbaa26032c015c181005503861cd810d1eb500ae007869d25d6003ca89869d0d4a1ac407081210056014c774412183ae0484145884b0242376c0eb839b2c4e0dfa090c1d7073604345b840e18e160c4401b883c801f544c00780e10e221bb438586c3107a18fc6d1806f0002075c26884cf083608fc2af81811e2a0a2c27940e1801e544c31f8da3205e1eb400183e3049e032c2b58b690b92038438440cb80160684193406f8e1601ba007c70b113a032c24e95130002048437493e1001d02be26080130fba25b4057911f10f6154482585ff208629a2090d5130002051c0f482f3030e04820f4ca8102d2025417c88fd14fd032e24e870b073604340f287c5086a1c2c30980cb00df1b0c03741e583ae15d47b241e386160d520f0caa5158a0f7c55b41d98d4a1bd486841c1a68a18e2086c10d15ee0dd411a408b81162ba41ba8bee831f21a403040a1a7b618c436186e900061eb405086fe822b13243858545031e04520dfc6571245022e1bb838315c100660c8837524ba0e6c5f593db03220dd492e863103ae0604361870b0dca194ca8b808b2af605d43c48e6b072e0a941a983630602014c26991eb006e22842b88019020a38bc23988251dba4d548c4876b2ad2418c3ba8a271a6a55d2029d5170dca2fac318870b0abe04743d6831f07361b941cb90bf27b618c4361804f00061eb402986fe8343545c18086e503224f6c7748363033312341cb40618e2a1c5c34186850be601841ae4197861622720cac40b29f902de36480b683271b24185860c831f15a401b40638cc6018a0c6cc4d14ea063c0b8ca750316315c0c68c470ca637b40b88af28317)) (q (ReplayFast.packedGroup 6 0x28453f864b0e5221ec3a48d3727662a1a09dc0a115020d2c92f413384b20e34326917c825f195c31a825f17f218e4026412d9d320062094c2fd060d049678292872035048609084eb024a385c45a8020824b50cc07580ed167d0486844943281d3539c14c91e32b624cdc21080e8823b02649ee803e821f03247af40238966095a00fc01f0046108a003c007021d02e600380b8808b001c022411b800e153a08cc007074104560038d0c8207001c31740f9800e0bea06bc0070951034e00382c0819b001c6e540cb800e3332064c00706d103160038b2a8183001c66740bf800e2c7205dc00715bd02be0038af48147001c53c40a1800e2a2a04ec0071585026e0038aa28133001c2b04095800e2c92045c0071671020e0038ac680f3001c5834075800e2cda037c00715cd01a6003855c80c7001c58a4057800e2b62029c007166901260038366800b140c002403f800e158a01bc007234500c60af8f5c801309140419486800b001400486d08057005473d401b800e2d4c00d8869229600ac5a38a272c8a2d0a015c031205e00aa018c007006e2d245aa8b5300622d2c01f8b4723022d448b5887b220a1d245a280419a6e04b201fc00716a6446c88e88d927662d1201bc00716aa2d4c0188b4b24be1b645a891811c622d1a018cb55000e07bc5a9402b969600dc5a2803100562d1a01bc00716a6480c35b810280631c34005c633086a12bc3ea8605037e002a015c00716962d4c02e88d903161adc33e401ba33234dc97e92dd08ee2d149d98b488033001c08c400f800e0d9c010400b8c66195403c40078e16001c007800b0032194c03d827500821b9406a8beb09aa1b24318889b1e29006602093db001600ac00d80190ade00c48e48f7a806301049ed800b0056006c00c856f0c6200dc018803e806f19e432b812e806301041a887070bc62fac9ed80310016078c015801b003215bc38586650aee054c194815f1ef500ae374800301a9006e020800b00364f6c5f58631001e1c2c015856f006e00fc1a895550062195c30f80490ce2113438382b7239205740e7404980820d44035806d000e002c9ed8beb0d9218c400786730bfa01240f18f7b02be0ca4105939d08f90126003870b09f24724378889b05fd00fe0ee8f7a806f0104005801b00564f6c5f586310e160e6415a865705ca00dc03880490ce6113420f805712ca157c18c876e806f0104005801b005605a49ed83990c621c2c15a9025057e15bc5f5806d013a19c4018855b08a23dec8e4941f02be04ea018c00f00c500ae007808b00565552005c16900d201940188037006a002c15090e3002f0e647b3400b82d201049ed8065006200dc5f58017006a18c401f855b001646142b780530732195c33c82051ef5014e03483f70ade001c0078f7b264a03b406f8e531e6a04f201ac06500d20dbc01a403f8e16065c3d64017806e0194018806700824f6c5f586c90c62157c09482dd03c6005c8718075230a09a433d844b07ae195c037893d0cb1005e032806902d23dec00b81bd1ece00d649e8657054202ea00bc06700ca2fac2af93db025201a43188f7b002e50dc2e380330e0e15bc01a9184802f0b747bd8beb000e003c78a811f2d0215bc225801700dd00de03293db00821b2431880070e16194c13a86e5113600dc247875d04d2213478a403780821b2438586e527b618c4329889b04ea2fac2ad80d300d2001c01b8157192100de003870b09f23c52018c63100361f54a8b8053072e00dc01f85708037006c020400b80821c9c005801b8062006c032806903ae18c48c282a1073a0dfa00dc16927b62fac3648631001e1c2c018918301160c34019801b00c500c61cd810d03c900669ed8beb001e022c8d280628017010400c93db17d61c9c3648631001e1c2c018856f0dd21eb4001819306a21bfc06a91df0992134428e85e907ae157c1cf800b00ea00d4134805f0cae5164a054035854235fca05403182d21c9c318800f0caa15a401a802b073200c403cd1a503f601e2018d3db17d618c4007855f0062022c8c28c5d1ecd022e31891830caa2fac385830d009201c4383867501ae13e46a2402ba7b62fac318800f0e16031401f80650c3e00aa031c0310abd00fe8c18655054202fc8b4403186a200c201ac63123064f6c0b48beb001e1c2c1b782d300c6031410b80a3054200ae1a8802b0abe00c62a6812303c61c1c2c680ee80572fac2ad81511352592a00cc04117d605a401580350abe0454018836f00320b4a015c04102d2001c0158099006238841be8c1d13223062015d3db02d22fac36486310e161ba43d68003019200ac0c986ff01aa477c2af83d7097201d47bd40318e4e18c404c8b830062402c47782d70732220432b874b250619e201ac655001e574c26f807880571c2c37487ad0126052c195401982d22fac3189183018a574c10b855f022a0a8421d83510a9a00aa00bc55b0c62001c007870b1ef600d428e8f1528b211540e381bf0731002e9bc8508800f003c0058017000e546c19380191451001e0058007001e28c200bc00b000e003c51880130016003c3858017145e22741338040802f005c005800f02da28a426087dd223e15442ff85f721e6289a00bc00b001e28e2005c00b007e001c007870b002e2a9c5408aad0dda1b0c81789eb15320d8c019819314de) (q (ReplayFast.packedGroup 6 0x1ec06a81ed03aa0f9a012cf79004a18cc62f939107b5009e015800a804b009495c800b03ae00aa012cf7902be00048718025004e00bc374803b0642032405b861b2bd900ee000815f005e1ba43648dd3053e1ba40af80010d92374c6c6831d1fce06a44ef4027802a00940af90e300020644a8b80270702317c154402782424fec0af90e306420c644b38c5f03ba3f2415480cf1cb63c1480b901b1d423e4c016826f032a00143b09013013e092c807402582be438c00a80010d9206c40d580a90faa0c8401d8025024e009c2b7812100ae01448cd8c5f2c51009e374800304f10096000831903561b2401280ff00ae15a437480030cba16ac2ed802680af000418c832103621f540af90e30d9215bc090865500a250ec62f849f07ea51ac2ed870480a31e840644017927a005a024ce83287601640af80448043068c5ab80212391009e6f383f3082e1c1200fc027003d0116aee80cc808331c40608c331346334201cc6530dca224200dd007007e450c0e88441200e01042698039086a179c24b84871c3a3c0c79990052006053c00d8ffd09e2118c76881791ca5006e803900500363c0c79981d101be46cc0a784d308820ef4a1980511da205e4729846721a2003a01cc04109a607440c884410072401c00d8f031e66401407b804520025154281877d01161e74768816f09e23ff2022c0df249e50ec0ee83f102be1b1c1dc84fa8083026480340398206401a019c0c921a1008606f80eb00ce00fc0108181034a067c9ce8191019210342f6402180260394124401b924a072c00540199eba344405a82970381002e00780fd00161b240108019008a0c2c01940198736043492e400b80722bfc00c8039001607bc584870d013200fc82b8b030c461e6400d8833085900e60058049064d002e057807900820df440a87d90752010405786dd00f20bd401c934901760df434990ff07360b5c02b80750c8a5824879800b04a218d4b11919f042242ac3fe829d0b9e037403f93511362029202bc0410dba0bd49a480bb06fa1a4c3e185db10921b9c10880b31fca0d0c03786c90e0a026c3e380568137467c2d194851ad6246a031c6f900c501863868060812b1334094408b8322050a017c6a9005d020e1b7894c80c71bcc0b040618c6613ca02ec6330769014e611873c80930b0c0b986830092154a027c9072bf64a3c4e48222808300e4045400b8016015a01cc041018a130ca8b857100f202bc34080bb009e018c01c8326809f12bc0304041aa2e159c00d86ed00f21c3402e8053008201bc36480af05ea020c2648589009d020e04a849b0982453c35e92a300e901063ea836f2a2e01e418082f300820254260879301720c9a020c6ed0e1a0bbc363878b009d006e57d80bf15da0dac193400b8016075c04c80c91eb9002e00581d701920382005c0410016006c5ba8b5906ea05d43ed818e80c31c34a8b87d50c664a440df401b877620ac005857b003614d41bd86c700ba252c46c834302610106085800b01c6026c18988fb11ee13fc269871710d621cc43a874b0e9a15ec1d383a90816055411b80db2609002e0508acb013a2b3c02080a11596020c0308adb0e1a21a48a580a300162b32051c0832c922b42050c083133e2b4204ec08315a248ac09a408380c22b6c041809b80ba2362041c06115b6020c8178acc8107020c2178ac911fe0c9a041c06101c62b6a030c1ef15a238c4566801b0dba460456b864522c101268758060808718d408740138146004c050808306ee02ac00c863b00861b9c04e8049103a04b412f82e3022e173c22188612c36026a055c0f50dd2010a036c06d00ca152420a40a181460064021869f0dae1ba4373815b0142207412f865705c61f842128105022e42acb0996232c3602ac0d68183038a2fe42538f6d03c21cc430441178d3e04ba082c15b03ae15cc1cd8f6481471b9402140a18026096408280130142428c8c48875110634dc96e9137155a2b049d992fd152d02860098a7b03fe04ac099862910d229ac96e93b314dd010e00c81170c6a028402195170faa194c40e8013048e0e5c051809b0ad6003c07a86c92ce602742ed8011248e4f42021d5170faa0dbc02e881d0026091c1cb856b01ea04ec0b88a9f2146130c021413b8c461adca94819d07d229b208bc0a1103a0126009811700420124a86812b158254a453d412b84b207fc326862321e6062a08bc259020b020c051864d21e5028638c8657003218d41718bf90fc2097c0978ecb0c724b5c02483170d921c0ca72844305c2584cb1186951ef5004e0508012817b1b9c1fd87008143028409d8a8d0e1a0b3437295170ace15b40eb8019020a060419386350595028609d8a8d014204ac05e86b7022d04ae0508623022f017454340bd94fe04f409d8a8d0dca1c3416680a1119a4f6433e8a81097a03d405e9517022e1514180832b0a5e22bc095413d94fe04ec54680a100ba545c543856b0c461adc33e80f48277028409d8a7d028e29fc09e8869220a10ac8a5916b22ea0be48c080f4828f028409d8a7d0c52052c325872910fe21ec3f98749299649bc1de8841150d04f6050813b25fa29f209dc13b01424ecc54386230296051c09e414b81421b6c36c80f505f2460488d8a7e828f02840a38a870d6e34dc81d886901ea40ac8b5846a828f4ecc09d413d8276) (ReplayFast.packedGroup 6 0x24a7293e728764e1c0108ccb0b76358a004c007002a00040048007002a000c00b801b0002002ca3c80c904da026406b947b0a96230c006801d073206e432b84bf00990076005800f2afe3d9402d803502220ca200dc0d70add005e0038015019200047ba81bd03763d8c8cf893c802b003c0008191002a3d740808b9701e253949f38e8313da24f438e85de802b003c8688099007e151427486ab001e076436480010c66041c16480d708e215bca728f5e8017003c03583510016032400a832321a2178cac181670a9a02647ae4015801e048c04c800b019200c2005c6350016003c3648001002e199c38c80150de2226a00ac6350016005c38c80010cce20dc007801505c624f41a88355003203ec0af81230132044c0be4017801e0d4400b870680330ca414390d0802f002c0b3854d0c6a0054171893d1d3e02647b1400b8c6a005400783510d92000400585db0ca21b9c38281670a9a02646bb889a802b003c36480390001002e00a854d0132002c7ba800b000e0054035800f06a2058c110854d000206f40dd809901063d8a00ac00b000e0644007835100d6000400a81bd037606dc8cf852b127a088c04c85de802b002c003806b000200540d981b50e4624f47b240158c6a003c1a88065000214ac0b580fb002202646bb88588023001c32b8655134d002e007835100d600040808b9702be45bc07881d70442003c1a881910faa020c5854009a6f60332003c1810003002c31a8011002e075c00086c9002a009c04c8007086e0f2c26592950535001e00b81d7000e002400e83988013005c0eb80070012007449e4009804e02640048019002a1f1400b81d7000250ec00d8037003e016c1f993df07e1006e0138099002a005c0eb800b09d200a4a5c81af034e006a014c01703ae000400580071d0618d40048019004e005422886150ca2088c0f6809909ca118c008802b035615fa00fc0150016005c0eb80010012004401b805b0052007c0fe804901f246d46404037802a005c0eb800b0c6a10e4a5c9295035e069c8e4801a8053009c04c8015002e075c0008e8328760044014804b267224b49f391c90b76030a015c05b00f9009e013802b002a001c0048061073203ca015cff7001600441458dc0802b00fc00a8027802e075c00e800700220e6449e8390802b002c00b81d71d0650ec00380190c6a0044072938700b205eca3b91b302b2194c1cc81d101520d5402240078032002c3f080170022075ca1d8e830002001c21c843700b6005402c804902ca434200ac01703ae000400c800b000e195c00482e3004e18d4008829d005607f40ee805502b2025404c8b5a800f005c0eb80010012195c00582e3287600643f08635002205ecaf5829d062e081c1d9802b23920774003814902b201a472580111ab2002c17182a504d600541ac8e5708ca050401e823705bd00ae005863505c6002414e801700321f8406f80ed2c3a1b4c4b140198032387430780170016002417181d7004f06bc0d882d080331c343558017002224f41cc8d311a9e06246e380451a31005e38c8011002e006401f8d108033002c00b86350012006430a80270c7216ea00cc02b0cae00fc00c40178056005c8a180090f8a00dc32b8505007500de0138009002200dc02e8d10806f005c00480110d4e0bfa015c0172a2d009e00b800b05c6545c0134019927a0e647b140178032005c007800b05d20bac00880270dca035404880991eba00dc688402780163a7c01d893d006e3d6a00bc01700331c6400580110cae116c00c8bf8802f1c6400b800b001200443298271003215dc01f400b8192002c7b04025927a3d6a005c00f00223a0c00580e5270e46cc4a4400b8016007401386571d06003c36480090022025c5ab91b5236622bc06f8d3d059d007632986e50b6d002e0088025001200ac9928633292a021409b801d25025164005839b021a11e2015d4592286002c00786c900223d7442d8145120a0472012c1d71085002601586130c36009445e8008804b00940088f148057009430e861b00221f84007802b050a09f4688803b04e200fc04c898d0972115c1cf80ef0bd6024201dc011073224f45b8402b8c3a184c00780250c360044421827f050602b41a880e8804f00441cc892a804b0044012800f004e00ac8da808921a100ae122846929ca247a013c61d0c26003c30d829304fa091423494e503c60ca2012c0c7019200948da8468804b3a0c04b40118022009c8a180cb005615d40088027004a1c64357811880571c643728099022a1b1c648860d061e1e2a012c02700164ae401288da804f00947bd8011004a0004364803f0132045431981230056252c08a80990e0e474c038856f004e039c8c2402b8022026401f80cb0d920c641878d670c1a227403186e52c9615ba013c1190add0096012942f02be438c0088c5f013213c402f4025807e0046012942f004a004401393fb002a00ac0e4856f023e009c008801527f600ac0e480250ade19540548d97019218d41428d770c7254d2013c02b00021ba438c802700da1d72015c00b257200aa013c71906490046012870d0022546c00592b902fd00469fd802727f6194c38680250002014c3ea839500221ecc31a8633005f032405440118dca194c386801101a2029a008c6330022217c027802f097208c2017c6c90d0e)))) (q (q (ReplayFast.packedGroup 4 0xc0028017001e1b240008019001a042432b800b1eba2e5c87181dd2486061200cc0050012000c007800100460e7c4898205128e005e00780c9062e0132002c0090006003c49e8399000a008c1cf8205007e3d8a002c005001b0034004800300161bcc7bd90e30cf5001600b86330009005e0048399127a003401f9006800b002400180150002003c3648109030a021c006808f09420b241a7939d043a21241cc893d000e064400581db027207cc06980990d32024c1859479177a3c0c74b9001000a3fc2006c00f0012000c1a78007001600040d281bd001a02a431982dd0e32005432b8024802b003c364800111361bcc339400d8012001c00081bd037603248cf893d034a3d9a004c0012a2e4eb43ea4003800600241aa800f003200ca004c003002e21240038009001a00040059479001e005400d81bb003a01c400886972b06010c19490d10cee032414096230902232200ec001037600d47b2401b800e000c0048015002e020c7b34015802e00040dc81bd0029005e00780170bd608f4ac18328802f003c11085db027d00561cc86572c26043a006c00f0d921ba438140098006001c005800102022e5c8b780f11d06438c0ee8191001e002486895830bb6090c01a8b0a8013032407c919f081a24f45854003800e000400a80c90006) (ReplayFast.packedGroup 3 0x23c002800d0016049c003800f0d92005c34f86a9003215149228a89083a245a00cc0092385005e00a8001000603ec0c28005010e01cc00581270012001c0c8800f0d92474ca3c856f1cb63f7c80b8f051d4200b406c814d002e1b9c1fc85152026010405881250ed61bc449f901e802f003c3648001000603ec0058127002a474c00280090e060f3c1c040158002000c07d8185011e001400680870016049c004800728ce349405484a11ba622741c0400d8c6611ba002c001273a000c07d800b024e003c01f8633008d000e38c80090006003c3648001000a006400680150592005a00ac6570c66005200bc03f0012)) (q (ReplayFast.packedGroup 2 0x51e462f8009000e15bc6ad839902360e02008c0010016000c07d8185011e001404687190cd6049c19594790dfa317c00481e7097259042b78010801b000c007800128ea00fc1cf8706800b000400180fb030a021c0478009000e00140068015094206f405480c9023601dc32d4015802a000400180fb030a) (q (ReplayFast.packedGroup 1 0x614047808d010e001438c866b065600440048655096a12cc01185cd017a00bc43c4009800a000400180fb030a023c04687190cd6003400581270656) (ReplayFast.packedGroup 0 0x4c00180010102000400180fb0016049c003800f0d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31803 : (runProg 6 (evenMask 217) (s31803,get4 s31803 0) p31803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h45 h46 h47 h64 h78 h91 h93 h96 h109 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31803 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7779 u47 47),(R u1 Z12 1)⟩,⟨Z901,Z4706,Z901,Z901⟩,⟨(R u4 Z1827 4),Z5381,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6670 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R (R Z4816 u78 78) u93 93),Z1107,Z1107⟩,⟨Z2007,(R Z5546 u93 93),Z2007,Z2007⟩,⟨(R u57 Z2916 57),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z4972 u93 93) u112 112),Z1288,Z1288⟩,⟨Z2193,(R Z5838 u112 112),Z2193,Z2193⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7261 u46 46),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u93 93) u109 109),(R Z4384 u93 93),(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z648 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1562 32),(R Z5177 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4749 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5425 u91 91) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R (R Z6712 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z264,(R (R Z3994 u78 78) u93 93),Z264,Z264⟩,⟨Z1127,(R Z4854 u78 78),Z1127,Z1127⟩,⟨Z2027,(R Z5586 u93 93),Z2027,Z2027⟩,⟨(R u121 Z2936 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z476,Z4210,Z476,Z476⟩,⟨Z1331,Z5015,Z1331,Z1331⟩,⟨Z2232,(R Z6018 u47 47),Z2232,Z2232⟩,⟨(R Z3206 u128 128),(R Z7305 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z733,(R Z4486 u112 112),Z733,Z733⟩,⟨(R u32 Z1611 32),(R Z5221 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2599,Z6426,Z2599,Z2599⟩,⟨Z3503,(R Z7588 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4772 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R Z5471 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2789 117),(R (R Z6790 u16 16) u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z321,(R Z4048 u78 78),Z321,Z321⟩,⟨Z1164,(R Z4893 u78 78),Z1164,Z1164⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5708,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2956 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z541,Z4266,Z541,Z541⟩,⟨Z1367,Z5087,Z1367,Z1367⟩,⟨(R Z2266 u60 60),(R Z6194 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R Z7399 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z749,Z4550,Z749,Z749⟩,⟨Z1720,(R Z5270 u112 112),Z1720,Z1720⟩,⟨Z2649,(R (R Z6530 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3574,(R (R Z7666 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z4793 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1967,(R Z5521 u93 93),Z1967,Z1967⟩,⟨(R u117 Z2847 117),(R Z6886 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4096 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z4938 u93 93),Z1211,Z1211⟩,⟨Z2163,(R Z5754 u112 112),Z2163,Z2163⟩,⟨(R u57 Z3014 57),(R Z7189 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1544,Z5132,Z1544,Z1544⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6302 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3375,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z833,Z4602,Z833,Z833⟩,⟨Z1787,(R Z5328 u93 93),Z1787,Z1787⟩,⟨(R u124 Z2701 124),Z6594,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3620,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z911,(R Z4733 u78 78),Z911,Z911⟩,⟨(R u4 Z1834 4),(R Z5398 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3976 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R (R Z4821 u78 78) u93 93),Z1115,Z1115⟩,⟨Z2012,(R Z5554 u93 93),Z2012,Z2012⟩,⟨(R u57 Z2921 57),(R Z6972 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1313 u30 30),(R Z4978 u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2210 u47 47),(R Z5852 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4396 u93 93) u112 112),Z657,Z657⟩,⟨Z1566,Z5185,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3451,Z7515,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4754 u78 78) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),(R Z5444 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6740,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4008 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1135,(R (R Z4861 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2032,Z5663,Z2032,Z2032⟩,⟨(R u121 Z2940 121),(R Z7053 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z490,Z4220,Z490,Z490⟩,⟨Z1338,(R Z5022 u112 112),Z1338,Z1338⟩,⟨Z2236,(R Z6090 u47 47),Z2236,Z2236⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7349 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z737,Z4508,Z737,Z737⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5228 u93 93) u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2608,(R (R Z6446 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3530,(R Z7602 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4777 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R Z5476 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,⟨Z1175,(R Z4907 u93 93),Z1175,Z1175⟩,⟨(R u121 Z2112 121),(R Z5718 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7128 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z546,Z4291,Z546,Z546⟩,⟨(R u32 Z1399 32),(R Z5092 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2278 124),(R Z6222 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,(R Z7414 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z753,Z4567,Z753,Z753⟩,⟨Z1736,Z5284,Z1736,Z1736⟩,⟨Z2661,(R Z6538 u30 30),Z2661,Z2661⟩,⟨Z3586,(R (R Z7682 u46 46) u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1070 u93 93),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1971,(R Z5527 u93 93),Z1971,Z1971⟩,⟨(R u120 Z2895 120),(R (R Z6916 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4114,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1221 120),Z4951,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2173,(R Z5769 u112 112),Z2173,Z2173⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7194 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4346 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),Z5146,(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2445,(R Z6314 u16 16),Z2445,Z2445⟩,⟨Z3384,(R (R Z7464 u16 16) u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),Z4620,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R Z5334 u93 93),Z1796,Z1796⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z6628 u64 64) u128 128),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3641,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4737 u78 78) u93 93),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5410,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R (R Z6692 u46 46) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R Z3982 u78 78),Z225,Z225⟩,⟨Z1119,(R Z4840 u78 78),Z1119,Z1119⟩,⟨Z2018,(R (R Z5567 u93 93) u112 112),Z2018,Z2018⟩,⟨(R u57 Z2928 57),(R (R Z6997 u30 30) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z450,Z4186,Z450,Z450⟩,⟨Z1319,(R Z4995 u112 112),Z1319,Z1319⟩,⟨Z2217,(R Z5970 u16 16),Z2217,Z2217⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7297 u16 16) u30 30),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4404 u93 93),Z705,Z705⟩,⟨Z1571,Z5199,Z1571,Z1571⟩,⟨Z2573,(R (R Z6398 u64 64) u128 128),Z2573,Z2573⟩,⟨Z3465,(R (R Z7538 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4759 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5453 u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6780 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z303,(R Z4016 u78 78),Z303,Z303⟩,⟨Z1153,(R Z4870 u78 78),Z1153,Z1153⟩,⟨Z2060,Z5670,Z2060,Z2060⟩,⟨(R u121 Z2944 121),(R (R Z7072 u16 16) u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1346,(R Z5040 u112 112),Z1346,Z1346⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7366 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z741,Z4512,Z741,Z741⟩,⟨(R u65 Z1689 65),Z5247,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3538,(R Z7639 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R Z4783 u78 78),Z1023,Z1023⟩,⟨Z1955,(R (R Z5492 u91 91) u112 112),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6852 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4066 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,Z4912,Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z5724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2980 121),(R Z7142 u47 47),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4307,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),(R Z5097 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6266,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,(R (R (R Z7433 u16 16) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z757,Z4584,Z757,Z757⟩,⟨Z1755,(R Z5297 u112 112),Z1755,Z1755⟩,⟨Z2670,(R (R Z6554 u30 30) u46 46),Z2670,Z2670⟩,⟨Z3594,(R Z7688 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3877,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),(R (R Z4804 u78 78) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1976,(R Z5533 u93 93),Z1976,Z1976⟩,⟨(R u120 Z2904 120),(R Z6935 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z4959 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5782,Z2180,Z2180⟩,⟨(R u124 Z3086 124),(R Z7200 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4364 u91 91),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u32 Z1554 32),Z5155,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6326 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3412,(R (R Z7475 u16 16) u46 46),Z3412,Z3412⟩⟩,⟨⟨Z873,(R Z4672 u112 112),Z873,Z873⟩,⟨Z1813,Z5353,Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6642 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,(R (R Z7760 u30 30) u47 47),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z942,(R Z4742 u78 78),Z942,Z942⟩,⟨(R u68 Z1857 68),(R (R Z5420 u91 91) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z248,(R Z3987 u78 78),Z248,Z248⟩,⟨Z1123,(R Z4849 u78 78),Z1123,Z1123⟩,⟨Z2023,(R Z5575 u93 93),Z2023,Z2023⟩,⟨(R u121 Z2932 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z461,(R Z4196 u91 91),Z461,Z461⟩,⟨Z1326,Z5002,Z1326,Z1326⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z7301 u16 16),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨Z722,(R Z4420 u93 93),Z722,Z722⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5210 u91 91),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2581,(R Z6410 u30 30),Z2581,Z2581⟩,⟨Z3488,(R (R Z7577 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4767 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5462 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z6784 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z310,(R Z4042 u78 78),Z310,Z310⟩,⟨Z1160,(R (R Z4883 u78 78) u112 112),Z1160,Z1160⟩,⟨(R u120 Z2072 120),(R Z5691 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2952 57),(R (R Z7078 u16 16) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z523,Z4252,Z523,Z523⟩,⟨Z1358,Z5056,Z1358,Z1358⟩,⟨Z2247,(R Z6158 u47 47),Z2247,Z2247⟩,⟨(R Z3259 u128 128),(R (R Z7392 u46 46) u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z745,Z4530,Z745,Z745⟩,⟨(R u65 Z1700 65),Z5259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R (R Z6492 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3563,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z4788 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z5498 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z6874 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4080,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1183,Z4919,Z1183,Z1183⟩,⟨Z2151,(R Z5737 u112 112),Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4316 u91 91) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5108 u93 93) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6282 u47 47),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3357,(R (R (R Z7443 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4588,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1763,(R (R Z5320 u91 91) u112 112),Z1763,Z1763⟩,⟨(R u124 Z2694 124),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3614,(R Z7702 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1102 u30 30),(R (R Z4811 u78 78) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1998 u47 47),(R Z5541 u93 93),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6940 u16 16),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4134 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z4967 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2185,(R Z5801 u112 112),Z2185,Z2185⟩,⟨(R u124 Z3093 124),(R Z7238 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4376 u93 93),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u32 Z1558 32),Z5163,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R Z6338 u16 16) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨Z3420,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z885,Z4691,Z885,Z885⟩,⟨Z1817,(R Z5366 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R Z7784 u47 47),(R u1 Z13 1)⟩,⟨Z903,Z4708,Z903,Z903⟩,⟨(R u4 Z1828 4),(R Z5383 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z4817 u78 78) u93 93),Z1108,Z1108⟩,⟨Z2008,(R Z5549 u93 93),Z2008,Z2008⟩,⟨(R u57 Z2917 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4150,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z4973 u93 93),Z1302,Z1302⟩,⟨Z2198,(R Z5841 u112 112),Z2198,Z2198⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7262 u47 47),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R Z4386 u93 93),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R u32 Z1563 32),Z5178,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R Z7508 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z4750 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z5426 u91 91) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z6716 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3996 u78 78) u93 93),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R Z4857 u78 78),Z1128,Z1128⟩,⟨Z2028,Z5653,Z2028,Z2028⟩,⟨(R u121 Z2937 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,Z4214,Z482,Z482⟩,⟨Z1335,Z5016,Z1335,Z1335⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3207 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z734,Z4490,Z734,Z734⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5223 u93 93),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3505,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4773 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R Z5472 u91 91),Z1931,Z1931⟩,⟨Z2806,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z323,Z4050,Z323,Z323⟩,⟨Z1165,(R Z4896 u78 78),Z1165,Z1165⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5710 u112 112),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7114 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4270,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,(R (R Z5088 u91 91) u93 93),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6198,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3319,(R Z7400 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z750,Z4552,Z750,Z750⟩,⟨Z1724,Z5275,Z1724,Z1724⟩,⟨Z2658,(R (R Z6532 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3575,(R (R Z7672 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R Z4794 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,(R Z5522 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2848 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4098,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1212 120),Z4942,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,Z5756,Z2166,Z2166⟩,⟨(R u57 Z3015 57),(R Z7191 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4332 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z5137,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6306 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3376,(R (R Z7457 u16 16) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),Z4614,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5330 u93 93),Z1788,Z1788⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R Z6598 u64 64) u128 128),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3633,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z913,(R Z4734 u78 78),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z5401 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3977 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4824 u78 78) u93 93),Z1116,Z1116⟩,⟨Z2013,(R Z5557 u93 93),Z2013,Z2013⟩,⟨(R u57 Z2922 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4172,Z436,Z436⟩,⟨Z1315,Z4991,Z1315,Z1315⟩,⟨(R Z2212 u47 47),Z5856,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7293 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4398 u93 93),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1567,Z5186,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R Z7518 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u4 Z976 4),(R Z4756 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5445 u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2762 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,(R Z4010 u78 78),Z281,Z281⟩,⟨Z1137,(R Z4863 u78 78),Z1137,Z1137⟩,⟨Z2045,(R Z5665 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2941 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4228 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1339,Z5027,Z1339,Z1339⟩,⟨Z2237,(R (R Z6098 u64 64) u128 128),Z2237,Z2237⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7353 u30 30),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z738,Z4509,Z738,Z738⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5230 u93 93),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2609,(R (R Z6448 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3531,(R (R Z7604 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4778 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R Z5479 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6835 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,Z4060,Z330,Z330⟩,⟨Z1176,Z4909,Z1176,Z1176⟩,⟨(R u121 Z2117 121),Z5719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2977 121),(R Z7132 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4294,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1400 32),(R Z5093 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2282 124),(R (R Z6232 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3337,(R (R Z7419 u16 16) u46 46),Z3337,Z3337⟩⟩,⟨⟨Z754,Z4570,Z754,Z754⟩,⟨Z1743,(R Z5292 u112 112),Z1743,Z1743⟩,⟨Z2663,(R Z6542 u30 30),Z2663,Z2663⟩,⟨Z3589,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,(R (R Z4801 u78 78) u91 91),Z1076,Z1076⟩,⟨Z1972,(R Z5530 u93 93),Z1972,Z1972⟩,⟨(R u120 Z2897 120),(R Z6917 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4116,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1224 120),(R (R Z4952 u91 91) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2175,(R Z5772 u112 112),Z2175,Z2175⟩,⟨(R u121 Z3036 121),(R Z7195 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z595,(R Z4350 u91 91),Z595,Z595⟩,⟨(R (R Z1551 u78 78) u93 93),Z5147,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2446,(R Z6316 u16 16),Z2446,Z2446⟩,⟨Z3385,(R (R (R Z7467 u16 16) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z4666 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5335 u93 93),Z1802,Z1802⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6630,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3645,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R (R Z7827 u46 46) u47 47),(R u65 Z23 65)⟩,⟨Z924,(R Z4739 u78 78),Z924,Z924⟩,⟨(R u68 Z1851 68),Z5411,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z3984 u78 78),Z228,Z228⟩,⟨Z1120,(R (R Z4842 u78 78) u112 112),Z1120,Z1120⟩,⟨Z2020,(R (R Z5570 u93 93) u112 112),Z2020,Z2020⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z452,Z4188,Z452,Z452⟩,⟨Z1320,Z4996,Z1320,Z1320⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7298 u16 16),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z716,(R Z4414 u93 93),Z716,Z716⟩,⟨Z1572,(R Z5201 u112 112),Z1572,Z1572⟩,⟨Z2575,(R (R Z6400 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3467,(R (R Z7561 u46 46) u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4761 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5455 u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6781 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z304,(R (R Z4024 u78 78) u112 112),Z304,Z304⟩,⟨Z1156,(R Z4871 u78 78),Z1156,Z1156⟩,⟨(R u120 Z2062 120),Z5671,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2945 121),(R Z7073 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z514,Z4246,Z514,Z514⟩,⟨Z1347,(R Z5041 u112 112),Z1347,Z1347⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨Z3256,(R Z7367 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z742,Z4516,Z742,Z742⟩,⟨(R u65 Z1692 65),Z5248,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2622,Z6474,Z2622,Z2622⟩,⟨Z3539,(R (R Z7642 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R (R Z4784 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R (R Z5493 u91 91) u112 112),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6853 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4067 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R Z4914 u112 112),Z1180,Z1180⟩,⟨Z2136,(R Z5732 u112 112),Z2136,Z2136⟩,⟨(R u121 Z2981 121),(R Z7148 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4310,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5100 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6270,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R Z7437 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4585,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1760,Z5302,Z1760,Z1760⟩,⟨(R Z2690 u60 60),(R (R Z6556 u30 30) u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3595,(R (R Z7693 u30 30) u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z175,Z3878,Z175,Z175⟩,⟨(R Z1098 u30 30),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R (R Z5535 u93 93) u112 112),Z1977,Z1977⟩,⟨(R (R u120 Z2906 120) u128 128),(R (R Z6936 u16 16) u30 30),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4126,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z4960 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2181,Z5788,Z2181,Z2181⟩,⟨(R u124 Z3087 124),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4366 u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u32 Z1555 32),Z5156,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6330 u16 16),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3413,(R (R (R Z7482 u16 16) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z877,Z4674,Z877,Z877⟩,⟨Z1814,Z5354,Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7843 u46 46) u47 47),(R u65 Z27 65)⟩,⟨Z950,(R (R Z4744 u78 78) u112 112),Z950,Z950⟩,⟨(R u68 Z1859 68),(R (R Z5421 u91 91) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z249,(R Z3988 u78 78),Z249,Z249⟩,⟨Z1124,(R Z4850 u78 78),Z1124,Z1124⟩,⟨Z2024,(R Z5576 u93 93),Z2024,Z2024⟩,⟨(R u121 Z2933 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z462,(R Z4198 u93 93),Z462,Z462⟩,⟨Z1328,(R Z5005 u112 112),Z1328,Z1328⟩,⟨Z2226,Z6002,Z2226,Z2226⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7302 u16 16),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4474,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5215 u91 91) u112 112),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2582,Z6414,Z2582,Z2582⟩,⟨Z3489,(R Z7578 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4768 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5463 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6785 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z315,(R Z4044 u78 78),Z315,Z315⟩,⟨Z1161,(R (R Z4884 u78 78) u112 112),Z1161,Z1161⟩,⟨(R Z2078 u112 112),(R Z5692 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),(R (R Z7079 u16 16) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,(R Z4254 u91 91),Z526,Z526⟩,⟨Z1359,(R Z5066 u112 112),Z1359,Z1359⟩,⟨Z2249,(R (R Z6166 u64 64) u128 128),Z2249,Z2249⟩,⟨(R Z3260 u128 128),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z746,Z4532,Z746,Z746⟩,⟨Z1706,(R Z5261 u112 112),Z1706,Z1706⟩,⟨Z2639,(R Z6494 u30 30),Z2639,Z2639⟩,⟨Z3566,(R Z7656 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4789 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z5501 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2844 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4082,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1184 32),Z4920,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2157 u46 46),Z5742,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3011 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4322 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5109 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2391,Z6286,Z2391,Z2391⟩,⟨Z3359,(R (R Z7444 u16 16) u30 30),Z3359,Z3359⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4594 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1764,(R Z5321 u91 91),Z1764,Z1764⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6574,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3615,(R (R Z7704 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3882,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,(R (R Z4812 u78 78) u91 91),Z1103,Z1103⟩,⟨(R Z2001 u47 47),(R Z5542 u93 93),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z6942 u16 16) u46 46),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4135 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z4968 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,Z5806,Z2186,Z2186⟩,⟨(R u124 Z3094 124),(R Z7248 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z620,(R Z4378 u93 93),Z620,Z620⟩,⟨(R u32 Z1559 32),Z5164,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6342 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3422,(R (R (R (R Z7487 u16 16) u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z890,Z4692,Z890,Z890⟩,⟨Z1818,Z5372,Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z6658 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R Z7788 u47 47),(R u1 Z14 1)⟩,⟨Z905,Z4730,Z905,Z905⟩,⟨(R u4 Z1831 4),Z5388,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z6674 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3911,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R (R (R Z4819 u78 78) u93 93) u112 112),Z1110,Z1110⟩,⟨Z2009,(R Z5550 u93 93),Z2009,Z2009⟩,⟨(R u57 Z2918 57),(R Z6961 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4154,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1310 u30 30),(R Z4974 u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2199,(R Z5842 u112 112),Z2199,Z2199⟩,⟨(R u124 Z3102 124),(R (R Z7287 u46 46) u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4388 u93 93),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1564,Z5181,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6364 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,(R (R Z7511 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z4751 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R (R Z5429 u91 91) u93 93),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6727 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4002 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1129,(R Z4858 u78 78),Z1129,Z1129⟩,⟨Z2029,(R Z5656 u112 112),Z2029,Z2029⟩,⟨(R u121 Z2938 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4216,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,Z5019,Z1336,Z1336⟩,⟨Z2234,(R (R Z6028 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3209,(R Z7339 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z735,Z4494,Z735,Z735⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5224 u93 93),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2605,(R Z6438 u47 47),Z2605,Z2605⟩,⟨Z3527,Z7597,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4774 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R Z5474 u91 91) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R Z6796 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,Z4052,Z327,Z327⟩,⟨Z1169,(R Z4897 u78 78),Z1169,Z1169⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5712,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7117 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4274,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1395 32),(R Z5090 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2271 124),Z6210,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3321,(R (R Z7407 u16 16) u46 46),Z3321,Z3321⟩⟩,⟨⟨Z751,(R Z4564 u112 112),Z751,Z751⟩,⟨Z1729,Z5276,Z1729,Z1729⟩,⟨Z2659,(R Z6534 u30 30),Z2659,Z2659⟩,⟨Z3577,(R (R Z7677 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4797 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z5523 u93 93),Z1969,Z1969⟩,⟨(R u120 Z2891 120),(R Z6902 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4100,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1215 120),(R Z4945 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2167,Z5760,Z2167,Z2167⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7192 u16 16) u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4334 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5141 u112 112),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z6310 u16 16) u30 30),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3380,(R (R Z7458 u16 16) u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),Z4616,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5331 u93 93),Z1789,Z1789⟩,⟨(R u124 Z2706 124),(R (R Z6600 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3635,(R (R Z7732 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R (R Z7796 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z914,(R Z4735 u78 78),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z5402 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,(R (R Z4825 u78 78) u93 93),Z1117,Z1117⟩,⟨Z2014,(R Z5558 u93 93),Z2014,Z2014⟩,⟨(R u57 Z2926 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4182,Z440,Z440⟩,⟨Z1316,Z4992,Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z5868,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7294 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4400 u93 93),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1568,Z5192,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6390 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,(R (R Z7521 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4757 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1881 53),(R (R Z5447 u91 91) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2763 53),(R Z6749 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z301,(R Z4012 u78 78),Z301,Z301⟩,⟨Z1146,(R Z4867 u78 78),Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z5666,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2942 121),(R Z7070 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4230,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1340,(R Z5036 u112 112),Z1340,Z1340⟩,⟨Z2238,(R (R Z6100 u64 64) u128 128),Z2238,Z2238⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7358 u30 30) u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨Z1659,(R Z5233 u93 93),Z1659,Z1659⟩,⟨Z2610,Z6450,Z2610,Z2610⟩,⟨Z3533,Z7605,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3805,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4779 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,(R (R Z5488 u91 91) u112 112),Z1952,Z1952⟩,⟨(R u53 Z2821 53),(R Z6839 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,(R Z4062 u91 91),Z332,Z332⟩,⟨Z1177,Z4910,Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z5720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2978 121),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4305,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),(R (R Z5095 u91 91) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2284 124),(R Z6234 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3339,(R (R (R Z7422 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z755,Z4572,Z755,Z755⟩,⟨Z1744,(R Z5293 u112 112),Z1744,Z1744⟩,⟨Z2665,(R Z6546 u30 30),Z2665,Z2665⟩,⟨Z3591,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,(R (R Z4802 u78 78) u91 91),Z1082,Z1082⟩,⟨Z1973,(R Z5531 u93 93),Z1973,Z1973⟩,⟨(R u120 Z2898 120),(R Z6932 u16 16),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4118,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),(R Z4955 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,(R Z5773 u112 112),Z2177,Z2177⟩,⟨(R u121 Z3037 121),(R (R Z7198 u16 16) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,(R Z4352 u91 91),Z599,Z599⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5150 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2447,(R Z6318 u16 16),Z2447,Z2447⟩,⟨Z3386,(R (R Z7471 u16 16) u47 47),Z3386,Z3386⟩⟩,⟨⟨Z859,(R Z4668 u112 112),Z859,Z859⟩,⟨Z1805,(R Z5338 u93 93),Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z935,(R Z4740 u78 78),Z935,Z935⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z237,(R Z3985 u78 78),Z237,Z237⟩,⟨Z1121,(R Z4843 u78 78),Z1121,Z1121⟩,⟨Z2021,(R (R Z5571 u93 93) u112 112),Z2021,Z2021⟩,⟨(R u121 Z2930 121),(R Z7005 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z456,Z4190,Z456,Z456⟩,⟨Z1322,Z5000,Z1322,Z1322⟩,⟨Z2221,Z5982,Z2221,Z2221⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z7299 u16 16),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z717,(R Z4416 u93 93),Z717,Z717⟩,⟨Z1599,Z5207,Z1599,Z1599⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3477,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4762 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R (R Z5457 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6782 u16 16),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z306,(R Z4026 u78 78),Z306,Z306⟩,⟨Z1157,(R Z4874 u78 78),Z1157,Z1157⟩,⟨(R u120 Z2066 120),Z5679,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2946,(R Z7074 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z515,Z4248,Z515,Z515⟩,⟨Z1348,Z5045,Z1348,Z1348⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3257,(R Z7373 u46 46),Z3257,Z3257⟩⟩,⟨⟨Z743,Z4520,Z743,Z743⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6482 u47 47),Z2623,Z2623⟩,⟨Z3540,(R Z7643 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4785 u78 78) u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,(R Z5494 u91 91),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6856,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4068 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,Z4915,Z1181,Z1181⟩,⟨Z2138,(R Z5733 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2982 121),(R Z7163 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4312,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,(R Z5101 u91 91),Z1464,Z1464⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6274,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3353,(R Z7438 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4586,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1761,Z5312,Z1761,Z1761⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6562 u30 30),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3596,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R (R Z4807 u78 78) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,(R Z5537 u93 93),Z1984,Z1984⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z6937 u16 16),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4964 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z5797 u112 112),Z2183,Z2183⟩,⟨(R u124 Z3088 124),(R Z7217 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4368 u91 91),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u32 Z1556 32),(R Z5158 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z6334 u16 16) u46 46),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3415,(R (R (R Z7483 u16 16) u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z879,Z4686,Z879,Z879⟩,⟨Z1815,Z5361,Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R Z4745 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5422 u91 91) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,(R (R Z3990 u78 78) u91 91),Z250,Z250⟩,⟨Z1125,(R (R Z4852 u78 78) u112 112),Z1125,Z1125⟩,⟨Z2025,(R Z5579 u93 93),Z2025,Z2025⟩,⟨(R u121 Z2934 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,(R Z4200 u93 93),Z464,Z464⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨Z2228,Z6006,Z2228,Z2228⟩,⟨Z3204,(R (R Z7303 u16 16) u46 46),Z3204,Z3204⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4475,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5216 u91 91),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2585,Z6416,Z2585,Z2585⟩,⟨Z3498,Z7580,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4769 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R (R Z5466 u91 91) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z6787 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z316,(R Z4046 u78 78),Z316,Z316⟩,⟨Z1162,(R (R Z4887 u78 78) u112 112),Z1162,Z1162⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z532,(R Z4258 u93 93),Z532,Z532⟩,⟨Z1363,Z5067,Z1363,Z1363⟩,⟨Z2255,Z6170,Z2255,Z2255⟩,⟨(R Z3261 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z747,Z4546,Z747,Z747⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨Z2645,Z6498,Z2645,Z2645⟩,⟨Z3568,(R Z7657 u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4790 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,(R Z5502 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2845 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4084,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1196 32),Z4927,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2159 u46 46),Z5746,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7173 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4326 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5110 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6294 u16 16),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3372,(R (R (R Z7449 u16 16) u30 30) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4596 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R Z5325 u91 91),Z1765,Z1765⟩,⟨(R u120 Z2698 120),Z6578,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3618,(R (R Z7711 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3883,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1104,(R (R Z4814 u78 78) u93 93),Z1104,Z1104⟩,⟨Z2004,(R (R Z5544 u93 93) u112 112),Z2004,Z2004⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R Z6943 u16 16) u47 47),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4136 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z4969 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5810,Z2188,Z2188⟩,⟨(R u124 Z3098 124),(R (R Z7253 u30 30) u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4380 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u32 Z1560 32),(R Z5172 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6346 u16 16) u64 64) u128 128),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨Z895,Z4702,Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z5375 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z6662 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,(R Z7773 u47 47),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R (R Z7791 u46 46) u47 47),(R u1 Z15 1)⟩,⟨Z908,Z4732,Z908,Z908⟩,⟨(R u4 Z1833 4),Z5389,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z6678 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3974 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R (R Z4820 u78 78) u93 93),Z1113,Z1113⟩,⟨Z2010,(R (R Z5552 u93 93) u112 112),Z2010,Z2010⟩,⟨(R u57 Z2920 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4166,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1311 u30 30),(R Z4977 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2204,(R Z5845 u112 112),Z2204,Z2204⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4394 u93 93) u112 112),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1565,Z5182,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,Z7514,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4753 u78 78) u91 91),Z970,Z970⟩,⟨(R u53 Z1874 53),(R (R Z5430 u91 91) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4004 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1134,(R Z4859 u78 78),Z1134,Z1134⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R u121 Z2939 121),(R Z7038 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4218,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1337,Z5020,Z1337,Z1337⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨Z3211,(R (R Z7342 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z736,Z4506,Z736,Z736⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5225 u93 93),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3528,(R Z7601 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4775 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R Z5475 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6825 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,Z4056,Z328,Z328⟩,⟨Z1172,(R Z4903 u78 78),Z1172,Z1172⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5716,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7124 u46 46),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4290,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1396,(R Z5091 u91 91),Z1396,Z1396⟩,⟨(R u124 Z2276 124),(R Z6218 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z752,Z4566,Z752,Z752⟩,⟨Z1734,(R Z5278 u112 112),Z1734,Z1734⟩,⟨Z2660,(R Z6536 u30 30),Z2660,Z2660⟩,⟨Z3579,(R (R Z7681 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R Z4798 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,(R (R Z5525 u93 93) u112 112),Z1970,Z1970⟩,⟨(R u120 Z2892 120),(R Z6913 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4104,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1218 120),Z4950,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2169,(R Z5768 u112 112),Z2169,Z2169⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7193 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4342 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),Z5142,(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2444,(R (R Z6312 u16 16) u30 30),Z2444,Z2444⟩,⟨Z3382,(R (R (R Z7460 u16 16) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),Z4618,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5333 u93 93) u112 112),Z1790,Z1790⟩,⟨(R u124 Z2707 124),(R (R Z6626 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3637,(R (R Z7737 u30 30) u46 46),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7812 u46 46) u47 47),(R u65 Z21 65)⟩,⟨Z916,(R (R Z4736 u78 78) u91 91),Z916,Z916⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3980 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,(R Z4839 u78 78),Z1118,Z1118⟩,⟨Z2016,(R (R Z5566 u93 93) u112 112),Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R Z6992 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z446,Z4184,Z446,Z446⟩,⟨Z1317,Z4993,Z1317,Z1317⟩,⟨Z2216,Z5966,Z2216,Z2216⟩,⟨Z3158,(R Z7295 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4402 u93 93),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1569,(R Z5194 u93 93),Z1569,Z1569⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3462,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4758 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5448 u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6764 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z302,(R Z4014 u78 78),Z302,Z302⟩,⟨Z1151,(R (R Z4869 u78 78) u112 112),Z1151,Z1151⟩,⟨(R u120 Z2059 120),Z5667,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2943 121),(R Z7071 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4234,Z493,Z493⟩,⟨Z1343,(R Z5037 u112 112),Z1343,Z1343⟩,⟨Z2239,(R Z6110 u16 16),Z2239,Z2239⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7361 u30 30) u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z740,Z4511,Z740,Z740⟩,⟨(R u1 Z1663 1),(R Z5234 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6466,Z2611,Z2611⟩,⟨Z3534,(R (R Z7627 u46 46) u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4782 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,(R (R Z5489 u91 91) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R Z4064 u91 91),Z334,Z334⟩,⟨Z1178,Z4911,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z5723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),(R Z7141 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4306,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),(R Z5096 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2290 u112 112),Z6260,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3341,(R (R Z7430 u16 16) u46 46),Z3341,Z3341⟩⟩,⟨⟨Z756,Z4582,Z756,Z756⟩,⟨Z1749,(R Z5296 u112 112),Z1749,Z1749⟩,⟨Z2666,(R (R Z6553 u30 30) u46 46),Z2666,Z2666⟩,⟨Z3593,(R (R Z7687 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R (R Z4803 u78 78) u91 91),Z1088,Z1088⟩,⟨Z1974,(R Z5532 u93 93),Z1974,Z1974⟩,⟨(R u120 Z2901 120),(R Z6933 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4120,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z4956 u91 91),Z1235,Z1235⟩,⟨Z2178,Z5778,Z2178,Z2178⟩,⟨(R u121 Z3039 121),(R (R Z7199 u16 16) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z602,(R Z4362 u91 91),Z602,Z602⟩,⟨Z1553,Z5151,Z1553,Z1553⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6322 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3390,(R (R (R Z7473 u16 16) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z864,(R Z4670 u112 112),Z864,Z864⟩,⟨Z1808,(R Z5339 u93 93),Z1808,Z1808⟩,⟨(R u53 Z2722 53),(R Z6638 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R (R Z7837 u46 46) u47 47),(R u65 Z25 65)⟩,⟨Z938,(R Z4741 u78 78),Z938,Z938⟩,⟨(R u68 Z1854 68),(R (R Z5419 u91 91) u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z243,(R Z3986 u78 78),Z243,Z243⟩,⟨Z1122,(R Z4848 u78 78),Z1122,Z1122⟩,⟨Z2022,(R Z5572 u93 93),Z2022,Z2022⟩,⟨(R u121 Z2931 121),(R Z7006 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,(R Z4194 u91 91),Z459,Z459⟩,⟨Z1325,Z5001,Z1325,Z1325⟩,⟨Z2222,(R Z5990 u30 30),Z2222,Z2222⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z7300 u16 16),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z719,(R Z4418 u93 93),Z719,Z719⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z5208 u91 91) u93 93),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2580,Z6406,Z2580,Z2580⟩,⟨Z3481,(R Z7568 u30 30),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4763 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z5458 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z307,(R Z4032 u78 78),Z307,Z307⟩,⟨Z1158,(R Z4875 u78 78),Z1158,Z1158⟩,⟨(R u120 Z2068 120),(R Z5688 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2951 57),(R Z7076 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,Z4250,Z517,Z517⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨Z2243,Z6150,Z2243,Z2243⟩,⟨(R Z3258 u128 128),(R Z7388 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z744,(R Z4528 u112 112),Z744,Z744⟩,⟨(R u65 Z1698 65),Z5257,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z6490 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3550,(R (R Z7648 u30 30) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1036 53),(R Z4787 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1961,(R Z5497 u91 91),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6859 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4074,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z4916,Z1182,Z1182⟩,⟨Z2145,(R Z5736 u112 112),Z2145,Z2145⟩,⟨Z2999,(R (R Z7167 u46 46) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4314 u91 91) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5105 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6278 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3355,(R (R Z7440 u16 16) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4587,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1762,(R Z5318 u91 91),Z1762,Z1762⟩,⟨(R u120 Z2693 120),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3613,(R Z7701 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R (R Z4808 u78 78) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1987,(R Z5540 u93 93),Z1987,Z1987⟩,⟨(R u120 Z2908 120),(R Z6939 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4133 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z4965 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2184,(R Z5800 u112 112),Z2184,Z2184⟩,⟨(R u124 Z3092 124),(R (R Z7237 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4374 u93 93),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u32 Z1557 32),Z5159,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6336 u16 16) u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7484 u16 16) u46 46),Z3417,Z3417⟩⟩,⟨⟨Z882,Z4690,Z882,Z882⟩,⟨Z1816,Z5362,Z1816,Z1816⟩,⟨(R u53 Z2728 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R (R Z7849 u46 46) u47 47),(R u65 Z29 65)⟩,⟨Z966,(R Z4746 u78 78),Z966,Z966⟩,⟨(R u68 Z1862 68),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,(R (R Z3992 u78 78) u91 91),Z251,Z251⟩,⟨Z1126,(R Z4853 u78 78),Z1126,Z1126⟩,⟨Z2026,(R Z5580 u93 93),Z2026,Z2026⟩,⟨(R u121 Z2935 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z466,Z4206,Z466,Z466⟩,⟨Z1330,(R Z5014 u112 112),Z1330,Z1330⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R Z3205 u128 128),(R (R Z7304 u16 16) u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z732,Z4478,Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5220 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2598,Z6422,Z2598,Z2598⟩,⟨Z3501,Z7586,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4770 u78 78) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u109 109),(R Z5467 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2788 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z317,(R Z4047 u78 78),Z317,Z317⟩,⟨Z1163,(R (R Z4888 u78 78) u112 112),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7084,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4260 u93 93),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,(R Z5081 u112 112),Z1364,Z1364⟩,⟨Z2264,(R Z6174 u16 16),Z2264,Z2264⟩,⟨Z3263,(R Z7398 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z748,Z4548,Z748,Z748⟩,⟨Z1718,Z5267,Z1718,Z1718⟩,⟨Z2646,(R Z6522 u47 47),Z2646,Z2646⟩,⟨Z3570,(R (R Z7659 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R (R Z4792 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R Z5508 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4086,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u56 56),Z4935,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u46 46),Z5752,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7188 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4328 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1473 u61 61),Z5128,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6298 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3373,(R (R (R Z7450 u16 16) u30 30) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z5326 u91 91),Z1782,Z1782⟩,⟨(R u124 Z2700 124),(R Z6588 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3619,(R (R Z7727 u46 46) u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3884,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z4815 u78 78) u93 93),Z1105,Z1105⟩,⟨Z2005,(R Z5545 u93 93),Z2005,Z2005⟩,⟨(R u57 Z2914 57),(R Z6944 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4142,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z4970 u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4382 u93 93),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1561 32),(R Z5176 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z6348 u16 16) u64 64) u128 128),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3425,Z7492,Z3425,Z3425⟩⟩,⟨⟨Z899,Z4704,Z899,Z899⟩,⟨(R u4 Z1825 4),Z5376,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6666,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R (R Z7775 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31803 ok31803)
