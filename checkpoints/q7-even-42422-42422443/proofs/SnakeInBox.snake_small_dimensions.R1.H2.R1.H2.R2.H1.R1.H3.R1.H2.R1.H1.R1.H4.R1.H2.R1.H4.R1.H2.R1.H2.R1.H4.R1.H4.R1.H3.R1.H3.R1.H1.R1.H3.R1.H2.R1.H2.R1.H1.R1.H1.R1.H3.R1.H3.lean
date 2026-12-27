import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s11454 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 13490512069) (lf 3375481) (lf 6936696432321592819738)) (node (lf 5436219409) (lf 16913268957) (lf 131950321729620) (lf 5436219409)) (node (lf 157232310468622) (lf 1974509) (lf 8053768220) (lf 157232310468622)) (node (lf 31339638464533) (lf 3211529) (lf 138546787336276) (lf 31339638464533))) (node (node (lf 188423) (lf 130306960629957) (lf 3473791) (lf 14765211674)) (node (lf 46731190542357) (lf 57731139018789) (lf 125353252028516) (lf 46731190542357)) (node (lf 10773132748219717271556) (lf 1974385) (lf 131949449314332) (lf 10773132748219717271556)) (node (lf 101716906541208) (lf 3375413) (lf 8456699994) (lf 101716906541208))) (node (node (lf 1384601) (lf 123709085573325) (lf 8926511132) (lf 103365233573926)) (node (lf 10805780631) (lf 66527500754985) (lf 1008901980485435420) (lf 10805780631)) (node (lf 1433771) (lf 8121131093) (lf 927840487741177908) (lf 1433771)) (node (lf 16980091061) (lf 3260741) (lf 14765096972) (lf 16980091061))) (node (node (lf 81000833945388945089052676) (lf 12544308436063486623764) (lf 1026919680013271092) (lf 14899707964)) (node (lf 18143888236565) (lf 614443) (lf 1080976068271767580) (lf 18143888236565)) (node (lf 97318524477583) (lf 208915598835772) (lf 1135006070466347060) (lf 97318524477583)) (node (lf 918844288368394372) (lf 3539291) (lf 990879888884105236) (lf 918844288368394372)))) (node (node (node (lf 1204359) (lf 15638077641) (lf 3187075) (lf 87971265249306)) (node (lf 14026940559) (lf 1843297) (lf 8926511188) (lf 14026940559)) (node (lf 6509830173) (lf 2072813) (lf 125351037190172) (lf 6509830173)) (node (lf 93091568025196665124454420) (lf 3195149) (lf 1135030259721961556) (lf 93091568025196665124454420))) (node (node (lf 1368199) (lf 1695823) (lf 95666571690012) (lf 990888685782564896)) (node (lf 83418980840614172431630340) (lf 129757943210180) (lf 131950321729638) (lf 83418980840614172431630340)) (node (lf 3288670247) (lf 13577312605488510992432) (lf 8456699932) (lf 3288670247)) (node (lf 1414163271698956314) (lf 3391803) (lf 125352782266468) (lf 1414163271698956314))) (node (node (lf 1812045835) (lf 132506252353741) (lf 927837189676056622) (lf 14765391920)) (node (lf 12416458905) (lf 131957033566408) (lf 95665565057052) (lf 12416458905)) (node (lf 12685025445) (lf 8389566517) (lf 98964502904884) (lf 12685025445)) (node (lf 3825606689) (lf 3457357) (lf 84671925010446) (lf 3825606689))) (node (node (lf 927820697673220230) (lf 1777753) (lf 1135006071070359604) (lf 14765654096)) (node (lf 33537051025421) (lf 1663147) (lf 113257751363612) (lf 33537051025421)) (node (lf 8781442908838841073806) (lf 16980476092) (lf 1135019264605585484) (lf 8781442908838841073806)) (node (lf 56630151028807) (lf 3424613) (lf 12751896596) (lf 56630151028807)))) (node (node (node (lf 172037) (lf 6107553867) (lf 3416479) (lf 990893083426488346)) (node (lf 1543675923) (lf 123710025212065) (lf 131950321729626) (lf 1543675923)) (node (lf 123156108083344) (lf 7584210991) (lf 138546787336220) (lf 123156108083344)) (node (lf 103366241058964) (lf 3162391) (lf 131949851967572) (lf 103366241058964))) (node (node (lf 1253511) (lf 131406606508239) (lf 112155286536199) (lf 103364830920736)) (node (lf 10256777027746147745798) (lf 129757741613220) (lf 8926511224) (lf 10256777027746147745798)) (node (lf 3825606697) (lf 1085498367919390896) (lf 95665968021550) (lf 3825606697)) (node (lf 499741) (lf 3522875) (lf 990873291277369356) (lf 499741))) (node (node (lf 11476770955) (lf 5839167571) (lf 95666438078510) (lf 12752191544)) (node (lf 6107144219) (lf 1080992018976014504) (lf 98961818288156) (lf 6107144219)) (node (lf 12684927117) (lf 66527500640313) (lf 98964100300852) (lf 12684927117)) (node (lf 4765294659) (lf 3424599) (lf 103363622961166) (lf 4765294659))) (node (node (lf 1140973581) (lf 103971162662587912732344344) (lf 112156226453509) (lf 15571058792)) (node (lf 33537050976269) (lf 8389533805) (lf 6040485916) (lf 33537050976269)) (node (lf 11216124826914795094032) (lf 25636626542) (lf 112158642487372) (lf 11216124826914795094032)) (node (lf 927851487757353094) (lf 3457387) (lf 990876590483390486) (lf 927851487757353094)))) (node (node (node (lf 1220741) (lf 12249124497688531386436) (lf 3359103) (lf 12751945754)) (node (lf 10403111059) (lf 827491) (lf 8456454151) (lf 10403111059)) (node (lf 123156108083344) (lf 8523735087) (lf 1135032458745249820) (lf 123156108083344)) (node (lf 1515577) (lf 3490079) (lf 123153758814298) (lf 1515577))) (node (node (lf 1646725) (lf 122609439662223) (lf 125353251864604) (lf 14765260832)) (node (lf 5972893717) (lf 66527500755045) (lf 927837185984806940) (lf 5972893717)) (node (lf 12416589993) (lf 679987) (lf 8412634130898297126964) (lf 12416589993)) (node (lf 8389107741) (lf 3522881) (lf 990879888347234316) (lf 8389107741))) (node (node (lf 13624270987) (lf 48933972369429) (lf 98964972666932) (lf 108864268189756)) (node (lf 10403070090) (lf 892971) (lf 98964099989532) (lf 10403070090)) (node (lf 1062946280492531852) (lf 1693419987324829752) (lf 1008905281033994292) (lf 1062946280492531852)) (node (lf 46734412161093) (lf 3391835) (lf 990876590349172756) (lf 46734412161093))) (node (node (lf 3288473613) (lf 190221619118106) (lf 112159112544332) (lf 3288473613)) (node (lf 2214813711) (lf 8389501005) (lf 8053751836) (lf 2214813711)) (node (lf 417811) (lf 3514795) (lf 123151745499220) (lf 417811)) (node (lf 5973286981) (lf 3359091) (lf 96767089967126) (lf 5973286981))))) (node (node (node (node (lf 1138821) (lf 14027399367) (lf 3408249) (lf 855771900465643546)) (node (lf 9731956877) (lf 15034212558) (lf 8926462036) (lf 9731956877)) (node (lf 1318945) (lf 16980484325) (lf 138546787303452) (lf 1318945)) (node (lf 33538661720085) (lf 3260681) (lf 8456454228) (lf 33538661720085))) (node (node (lf 581639) (lf 8707800064226900869260) (lf 3506559) (lf 14899429402)) (node (lf 46732801187861) (lf 107598678076773038304280644) (lf 1135032459349426276) (lf 46732801187861)) (node (lf 10773348927599102173188) (lf 62129856913489) (lf 1135039055815114780) (lf 10773348927599102173188)) (node (lf 172627352502314) (lf 3424565) (lf 138546921832538) (lf 172627352502314))) (node (node (lf 1646745) (lf 132505178595533) (lf 8455946247) (lf 103365904662576)) (node (lf 10805780629) (lf 66528037642341) (lf 1026916379263352860) (lf 10805780629)) (node (lf 12685025451) (lf 8121131061) (lf 98962086985780) (lf 12685025451)) (node (lf 16912982196) (lf 3342661) (lf 999881590177972238) (lf 16912982196))) (node (node (lf 918813498284261508) (lf 12544308434414017740820) (lf 98964972814388) (lf 127555966140476)) (node (lf 18143888236557) (lf 13355938164704931299370) (lf 112158239719452) (lf 18143888236557)) (node (lf 105015240155279) (lf 208915598770236) (lf 98964503199796) (lf 105015240155279)) (node (lf 1026930679425286276) (lf 3318163) (lf 87970862596116) (lf 1026930679425286276)))) (node (node (node (lf 1204363) (lf 8560262142083443769540) (lf 3219847) (lf 990882088310046746)) (node (lf 10805715085) (lf 53332287299617) (lf 8456404999) (lf 10805715085)) (node (lf 794657) (lf 1941709) (lf 6845841436) (lf 794657)) (node (lf 103366442524836) (lf 3260685) (lf 123153758814292) (lf 103366442524836))) (node (node (lf 1630343) (lf 122609573945547) (lf 98964972404764) (lf 96767761055776)) (node (lf 83572884127876) (lf 129757943210148) (lf 1135039056419192944) (lf 83572884127876)) (node (lf 3288670245) (lf 1085498367919587536) (lf 138546921832476) (lf 3288670245)) (node (lf 172626681348122) (lf 3440955) (lf 131949852033136) (lf 172626681348122))) (node (node (lf 2885787659) (lf 8265082710607389065360) (lf 95666437783598) (lf 14899609648)) (node (lf 14563942553) (lf 131957033566376) (lf 1135002771930857500) (lf 14563942553)) (node (lf 12685025421) (lf 7852564565) (lf 1008905279020679220) (lf 12685025421)) (node (lf 175925887434800) (lf 3375445) (lf 990879888481452046) (lf 175925887434800))) (node (node (lf 7600842263877932630150) (lf 66526426882133) (lf 98964502642693) (lf 14765719640)) (node (lf 18143888187405) (lf 130857723052202) (lf 1135020364117164060) (lf 18143888187405)) (node (lf 8781505959783715651726) (lf 139104060407996) (lf 112158642438220) (lf 8781505959783715651726)) (node (lf 56630687948871) (lf 3457381) (lf 8560172037099036901396) (lf 56630687948871)))) (node (node (node (lf 303109) (lf 13893214411) (lf 3441021) (lf 990895282449776666)) (node (lf 1812111379) (lf 123709890961569) (lf 8926462042) (lf 1812111379)) (node (lf 15033704600) (lf 8523735143) (lf 8456454172) (lf 15033704600)) (node (lf 12819308695) (lf 3375389) (lf 138546921832532) (lf 12819308695))) (node (node (lf 1187973) (lf 122609573945487) (lf 5637373957) (lf 122058542678048)) (node (lf 1677910037) (lf 57731273252903) (lf 138547391611004) (lf 1677910037)) (node (lf 7046832169) (lf 958547) (lf 918833285667848244) (lf 7046832169)) (node (lf 1024061) (lf 3350935) (lf 81373255860236) (lf 1024061))) (node (node (lf 13624254603) (lf 6107603027) (lf 1135002772535476270) (lf 107764488110136)) (node (lf 6107144219) (lf 909421) (lf 98962086723612) (lf 6107144219)) (node (lf 15906349197) (lf 1693419988130267224) (lf 98964502954036) (lf 15906349197)) (node (lf 13356277955) (lf 3178841) (lf 122058542530574) (lf 13356277955))) (node (node (lf 2214731791) (lf 103972048106303450790821912) (lf 112156226453511) (lf 2214731791)) (node (lf 10478020867438799962132) (lf 7584194637) (lf 123151745450012) (lf 10478020867438799962132)) (node (lf 16174686383) (lf 3129471) (lf 1026932873280389196) (lf 16174686383)) (node (lf 4899528773) (lf 3285391) (lf 84672461881366) (lf 4899528773)))) (node (node (node (lf 1351813) (lf 12249124496039062568972) (lf 3383707) (lf 990899680496353306)) (node (lf 1220629) (lf 843875) (lf 123154228822112) (lf 1220629)) (node (lf 1351717) (lf 16175194319) (lf 125352782102556) (lf 1351717)) (node (lf 8120639541) (lf 3195173) (lf 125352782102618) (lf 8120639541))) (node (node (lf 1253521) (lf 8781587041621250719886) (lf 131950321729564) (lf 14899478560)) (node (lf 5972959257) (lf 57731273498665) (lf 95663149137948) (lf 5972959257)) (node (lf 385067) (lf 1666395640378834994) (lf 918833288083767348) (lf 385067)) (node (lf 4094074909) (lf 3547567) (lf 87970325725196) (lf 4094074909))) (node (node (lf 42333143932939) (lf 46734814781461) (lf 98962086723589) (lf 114361826410556)) (node (lf 1269906) (lf 909411) (lf 1135006070465789980) (lf 1269906)) (node (lf 1062952877562298508) (lf 2072701) (lf 1026919679140855860) (lf 1062952877562298508)) (node (lf 55530505183301) (lf 3440987) (lf 84672327663636) (lf 55530505183301))) (node (node (lf 5435957261) (lf 1558295504352788506) (lf 8926216276) (lf 5435957261)) (node (lf 2214780943) (lf 16175177957) (lf 138546787287068) (lf 2214780943)) (node (lf 1482805) (lf 3547567) (lf 6845841492) (lf 1482805)) (node (lf 7047028805) (lf 3391859) (lf 103364159832086) (lf 7047028805))))) (node (node (node (node (lf 1204357) (lf 14027399365) (lf 3424633) (lf 990879889286758426)) (node (lf 10805715087) (lf 1835231) (lf 138547391594580) (lf 10805715087)) (node (lf 2214830097) (lf 1941733) (lf 8456421404) (lf 2214830097)) (node (lf 93091568025198314593337380) (lf 3293449) (lf 1080987063388209236) (lf 93091568025198314593337380))) (node (node (lf 1171591) (lf 8707854109071898132620) (lf 3539327) (lf 127553684439066)) (node (lf 83417800140907063963435012) (lf 107598678076773038304280612) (lf 125353252077668) (lf 83417800140907063963435012)) (node (lf 15369412773) (lf 62129454063665) (lf 131949851967516) (lf 15369412773)) (node (lf 172627352502298) (lf 3522869) (lf 1135030259722158176) (lf 172627352502298))) (node (node (lf 1646761) (lf 132506252353743) (lf 810743599364210734) (lf 12752126000)) (node (lf 12416393365) (lf 66527500738633) (lf 95664357097500) (lf 12416393365)) (node (lf 11879669901) (lf 8389566565) (lf 1008905279020630068) (lf 11879669901)) (node (lf 1564846) (lf 3162439) (lf 82472901722126) (lf 1564846))) (node (node (lf 5301985295) (lf 48934106488855) (lf 1080962875541815348) (lf 14765555780)) (node (lf 33537319477275) (lf 1941675) (lf 112158642372636) (lf 33537319477275)) (node (lf 131403519221903) (lf 1711436585663037500) (lf 1135006070600597556) (lf 131403519221903)) (node (lf 1026932878649892996) (lf 3514795) (lf 101165002326036) (lf 1026932878649892996)))) (node (node (node (lf 1335435) (lf 1663051) (lf 3375485) (lf 990888685379911706)) (node (lf 14026940557) (lf 123710025212121) (lf 138547391594582) (lf 14026940557)) (node (lf 6509830173) (lf 1957999) (lf 131948912263196) (lf 6509830173)) (node (lf 103366442524820) (lf 3178773) (lf 125352782102612) (lf 103366442524820))) (node (node (lf 79791760605869320014184452) (lf 114912858300559) (lf 98965106622492) (lf 101165807632416)) (node (lf 98966046916740) (lf 1062977070777794724) (lf 131950321844336) (lf 98966046916740)) (node (lf 3825541157) (lf 1085498367919587504) (lf 810743596478529582) (lf 3825541157)) (node (lf 1548349) (lf 3473723) (lf 138546921832568) (lf 1548349))) (node (node (lf 9597722763) (lf 8855446076609906933904) (lf 95666437832750) (lf 127555160834096)) (node (lf 1269787) (lf 1080992018976014504) (lf 95665967710236) (lf 1269787)) (node (lf 15906349233) (lf 7852564533) (lf 98962892341300) (lf 15906349233)) (node (lf 175925887434784) (lf 3424597) (lf 999887087736193038) (lf 175925887434784))) (node (node (lf 927837190414786694) (lf 66526963769431) (lf 98964973010996) (lf 14899937368)) (node (lf 33537319477269) (lf 1941613) (lf 113258154016796) (lf 33537319477269)) (node (lf 1450033) (lf 139104060407996) (lf 1026932871938129996) (lf 1450033)) (node (lf 98530627489893313900199942) (lf 3424615) (lf 14765162516) (lf 98530627489893313900199942)))) (node (node (node (lf 565253) (lf 1679437) (lf 3506557) (lf 103364428267546)) (node (lf 10134659219) (lf 123709890896033) (lf 8456454149) (lf 10134659219)) (node (lf 15033704592) (lf 7449927759) (lf 123153356161052) (lf 15033704592)) (node (lf 12819161239) (lf 3490077) (lf 8456454230) (lf 12819161239))) (node (node (lf 1253509) (lf 131405666967695) (lf 5637373959) (lf 12751994912)) (node (lf 3825410071) (lf 13208364209916567371846) (lf 810743593928343580) (lf 3825410071)) (node (lf 7046897705) (lf 958515) (lf 918833286070501428) (lf 7046897705)) (node (lf 4094074909) (lf 3375425) (lf 990876589812301836) (lf 4094074909))) (node (node (lf 10403045515) (lf 6107619411) (lf 95666438127662) (lf 12752224316)) (node (lf 745499) (lf 893027) (lf 1008905279020367900) (lf 745499)) (node (lf 846773498378748044) (lf 1693419988130267192) (lf 8855446060660679245876) (lf 846773498378748044)) (node (lf 1613893) (lf 3277145) (lf 14765113358) (lf 1613893))) (node (node (lf 3288473615) (lf 190221619183690) (lf 1080976069681348684) (lf 3288473615)) (node (lf 10478020867438799962124) (lf 8389501029) (lf 125351037141020) (lf 10478020867438799962124)) (node (lf 1080961229026295952) (lf 3162371) (lf 112158642733132) (lf 1080961229026295952)) (node (lf 5973286983) (lf 3457393) (lf 999887088273063958) (lf 5973286983)))) (node (node (node (lf 1613957) (lf 114912724082829) (lf 3408255) (lf 114359544709146)) (node (lf 29139004465171) (lf 1876069) (lf 125353251881060) (lf 29139004465171)) (node (lf 55528894275619) (lf 16175194287) (lf 8053899292) (lf 55528894275619)) (node (lf 8120639529) (lf 3309861) (lf 131949449314394) (lf 8120639529))) (node (node (lf 1384593) (lf 8781650092566125297806) (lf 8926461980) (lf 96768029491236)) (node (lf 5973155865) (lf 66528037642343) (lf 95663283355676) (lf 5973155865)) (node (lf 352291) (lf 8389599349) (lf 918833288486420532) (lf 352291)) (node (lf 8389107765) (lf 3178821) (lf 990895281510252556) (lf 8389107765))) (node (node (lf 42333143965709) (lf 48933972254741) (lf 98964972716084) (lf 118759872987196)) (node (lf 1269898) (lf 909355) (lf 98964502642716) (lf 1269898)) (node (lf 1062952877964951692) (lf 208915598835820) (lf 1026919679543509044) (lf 1062952877964951692)) (node (lf 55531042086981) (lf 3473755) (lf 6051252713483388846100) (lf 55531042086981))) (node (node (lf 3288604689) (lf 139103322218701) (lf 125353251864660) (lf 3288604689)) (node (lf 1812127759) (lf 16980517101) (lf 8456405020) (lf 1812127759)) (node (lf 31339638579237) (lf 3383707) (lf 131948912263252) (lf 31339638579237)) (node (lf 5973352521) (lf 3424627) (lf 14765178902) (lf 5973352521))))) (node (node (node (node (lf 1138823) (lf 14564270277) (lf 3449251) (lf 999887088541499418)) (node (lf 11879456911) (lf 15034212558) (lf 8456404997) (lf 11879456911)) (node (lf 270365) (lf 16980484301) (lf 123151745499164) (lf 270365)) (node (lf 93091568025198314593337364) (lf 3326217) (lf 123153356161108) (lf 93091568025198314593337364))) (node (node (lf 1237127) (lf 8707854109071898083468) (lf 95666437472284) (lf 990882088712699936)) (node (lf 83418980732527781374738436) (lf 107598678076771388835266596) (lf 125353386295396) (lf 83418980732527781374738436)) (node (lf 783718705347707014) (lf 13577312605488510992464) (lf 138546787581980) (lf 783718705347707014)) (node (lf 172627352436762) (lf 3359035) (lf 1080989263351119972) (lf 172627352436762))) (node (node (lf 7379454317793767374980) (lf 132505178579145) (lf 918829990421299246) (lf 107763951239216)) (node (lf 14563877013) (lf 66527500738601) (lf 1080959575597105180) (lf 14563877013)) (node (lf 12684976269) (lf 8389566549) (lf 98964100251700) (lf 12684976269)) (node (lf 4094107697) (lf 3375437) (lf 990876589946519566) (lf 4094107697))) (node (node (lf 783705509597364358) (lf 1540279456911474758) (lf 98964972961844) (lf 14899773508)) (node (lf 15944730714125) (lf 1958059) (lf 113255738097692) (lf 15944730714125)) (node (lf 105015105872015) (lf 16980476124) (lf 112157031825484) (lf 105015105872015)) (node (lf 1630279) (lf 3375461) (lf 103364025614356) (lf 1630279)))) (node (node (node (lf 106501) (lf 6107537483) (lf 3391869) (lf 96767358402586)) (node (lf 11879587985) (lf 123710025212113) (lf 125353251864666) (lf 11879587985)) (node (lf 10805772432) (lf 8523751535) (lf 8053800988) (lf 10805772432)) (node (lf 101167217803412) (lf 3277077) (lf 131949449314388) (lf 101167217803412))) (node (node (lf 1187975) (lf 122609573945543) (lf 112155286536197) (lf 990895282852429856)) (node (lf 98966248267908) (lf 127558718357668) (lf 138547391594616) (lf 98966248267908)) (node (lf 7046766629) (lf 8892402629997261095088) (lf 8264952088618760306734) (lf 7046766629)) (node (lf 499765) (lf 3506491) (lf 12348842040) (lf 499765))) (node (node (lf 10403029131) (lf 8855446076609772716176) (lf 1026916381478387758) (lf 103366441533496)) (node (lf 237595) (lf 128108407095464) (lf 98961684070428) (lf 237595)) (node (lf 15906250893) (lf 7852433461) (lf 1080962874132348980) (lf 15906250893)) (node (lf 175925887369248) (lf 3539285) (lf 87970459942926) (lf 175925887369248))) (node (node (lf 927837190347636870) (lf 66526963769429) (lf 98964502642695) (lf 1818844)) (node (lf 33537319477261) (lf 7584194661) (lf 5772050460) (lf 33537319477261)) (node (lf 7583703087) (lf 25636626542) (lf 112158239834188) (lf 7583703087)) (node (lf 98531217821732469624815622) (lf 3457383) (lf 14899380244) (lf 98531217821732469624815622)))) (node (node (node (lf 1155205) (lf 44535388872717) (lf 3539325) (lf 122058542628890)) (node (lf 10403094675) (lf 1013430876934635680) (lf 8926511194) (lf 10403094675)) (node (lf 123156108083344) (lf 8523735119) (lf 123153758814236) (lf 123156108083344)) (node (lf 1564823) (lf 3408159) (lf 123153356161114) (lf 1564823))) (node (node (lf 1384581) (lf 122609439694991) (lf 8926216220) (lf 990899680899006496)) (node (lf 5972893719) (lf 1908841) (lf 918829986595848220) (lf 5972893719)) (node (lf 11879653543) (lf 811059) (lf 8265060178308352278580) (lf 11879653543)) (node (lf 8389107765) (lf 3408193) (lf 84671790792716) (lf 8389107765))) (node (node (lf 11476787339) (lf 48933972369477) (lf 918833288956182580) (lf 107764756545596)) (node (lf 10403070090) (lf 893003) (lf 1080962874132037660) (lf 10403070090)) (node (lf 1062952877965000868) (lf 1693419988130136120) (lf 1008905280631341108) (lf 1062952877965000868)) (node (lf 55530505150531) (lf 3359067) (lf 6936669407425293664276) (lf 55530505150531))) (node (node (lf 2214731789) (lf 190221619183642) (lf 112159112495180) (lf 2214731789)) (node (lf 2214813719) (lf 7315693645) (lf 131948912214044) (lf 2214813719)) (node (lf 434227) (lf 3416479) (lf 113258154065998) (lf 434227)) (node (lf 7047028807) (lf 3482023) (lf 87970996813846) (lf 7047028807)))) (node (node (node (lf 122887) (lf 130306155323533) (lf 3441023) (lf 990910675612794906)) (node (lf 29139004497941) (lf 59930430971941) (lf 1080989263820882020) (lf 29139004497941)) (node (lf 55528894308389) (lf 16040714415) (lf 138546787434524) (lf 55528894308389)) (node (lf 8120639513) (lf 3309873) (lf 131949851967578) (lf 8120639513))) (node (node (lf 1646737) (lf 1712209) (lf 138547391594524) (lf 101166076067876)) (node (lf 10268893333) (lf 66527500755017) (lf 95663551791132) (lf 10268893333)) (node (lf 352267) (lf 8121131109) (lf 927840485325258804) (lf 352267)) (node (lf 8389107741) (lf 3195205) (lf 103363488743436) (lf 8389107741))) (node (node (lf 9887580933094851559428) (lf 12544308436063486623812) (lf 98962086723591) (lf 14765490236)) (node (lf 10403070090) (lf 811051) (lf 112155823800348) (lf 10403070090)) (node (lf 97318524510351) (lf 1711436585663037500) (lf 1080962875072053300) (lf 97318524510351)) (node (lf 97926681115941660810297348) (lf 3490139) (lf 6789122476433113088020) (lf 97926681115941660810297348))) (node (node (lf 5436088337) (lf 15034196172) (lf 8926314580) (lf 5436088337)) (node (lf 157232310468630) (lf 16175177933) (lf 6040502300) (lf 157232310468630)) (node (lf 29140480991253) (lf 3178761) (lf 8053801044) (lf 29140480991253)) (node (lf 7047159881) (lf 3539315) (lf 14899396630) (lf 7047159881))))))
set_option maxRecDepth 524288 in
private def p11454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ac1ff826703aa0ac426281eb0972052435c4403841e094c39082f703ba1b521fdc4c9083612dc39082f307f61a4426182c3097612fc0ee8253041e1b521fdc4c907f60af426243fb897e12ec12984c509920a6c39081c1096a066c0bb83fb08060d5236ac6d504e91c8e18983dc8e431c8c184836903821c8425a472389960d1c25d4721869e12ea373c6e70841073e08381cf06e1055e092830502ad1c46388841e8e3f0b0c0f746e787c60ca21cfc3050dcd019e026808300c61c5c033838584260c7c38f4171870a0e7c0b8424f843e093a37ec0410df91c7e18586f28e3b0a24089471b8d120ed40e64095812a02aa1b6c30906d9087e10e821f05d504b60968013004202d41ef4719812e02aa049c09301ce029a38bc04d010601a238ac11506e10cde19b871386e219fc0d1408f811e045a388c3cd06a91a363468678873b0e741c243ed820e145a09cc6a707da04e2387c04d00cd1c361e6841e8e1706ec0e64709818e02ba383c08500d91c1618c83708e07028c0c34701867a0d82376c2f70dd91bfe0bb81af03491bf601d81748437083c10d46fb8146098a37cc3df07aa09ca371c0d50dc51bde0df86f48dc706cc37146f5868e0d82379c14105d51bc606a81a88ddf094c13b46ed83ba0a9a1aec35d0dd71a741b9436586ca0f62374c26b04bd1b9e09282aa8dcb1a8413c46e386ca0692370c21305051b7e170827a8d9b094436646dd824a0c1415846db82ee06a236cc37908460dca36bc41d06ee0d721a2c2f5068a0d7236ac3dd062607ba369c1130c691b461af86ad0349106e13e841a8bdf09742f746cd84d6099a365c30306cd1b1e0ee83fe80df0cfc15c835480ab0154037469985720fd617b83f487ff0ffc15a418b824a062a341c41d0d4a0ad2339c69906bd1096058839106fd106e183836688230154034440b85f20d72204c69906c1101e1838368880b084413a43ff84be0f0c1ed43f9868209bc1a943f7841e09e21fac1dd03dd0fce1368352835704ec0d543e5810e01b21e0c26b06a50ad6107867280b3009402c42a383721a0a09cc29b0569032609c80c88243004c09040d7809e035a0f7c2990545029600880a483bf00540ef405f801e017a030c00f00c102c601080b08153004405441238026048a053c011014d008e01181ee83db008c0f6438788360e1a1ddc3f307810e2e1f9838a874b0eec1d2439987ca0e621cac3e507290b8e1fb82e287c70fdc1fa43cd880e10121d1c40707450f0e20383cc87670ecc1e1439f87c60e7a1cec3e307390efe20583be80031024000433b87fe0cea1c3c3f9067500b61c3802c870b0e140164381870200b21bfc37f00590ec61d883bb084a0dc21ecc0d5034a0ce40d382e105ba0dc420e841107b209ea152c29905490a9e14c82a6847b00943654227848608f20f8c2ff0d8d05ae17f8226824f05040b5402b805607c2014c029024d018e00b8062815b006405640ab803202aa035c02500d501be012806e8d170064345406d804a01b2033c02500cd01a60128068815f006405741e1803a07820f1c01d03c5079600e81e48d5f0094366437586021aba000c37500010166033805700b20baa367c6310cb60a2c32e46cd811208b4365c05900d11b2607080eb0b6908f618d821304791b1e18d824306611b161a283190d2d1b0e1a282f506bd089e00b801d0492089a1d4c1cb076e10441d486788d83005c00d815a8d7f084433946bd863206cc34b46bb837e10aa33cc13b0cf1050e0a182ea8d730c6c12283308d6f095413b469786be106634b84188d6b042c31846b3882e0dec0e546b182ee0612357c017003605cc0a081588d1b1a3419d432d802e006c19682e702b1129618e817306590fae34483b486270fdc1f542b586260ad21f4c3e9080e104a1c8c4090721032606484a487f710441fd833a894f0d341fec40707fa0cea1c4c40b071112960478046870700b41c183d481bb1294253804681b7037400580da82d705cc18e816a8d430ec41dd83e0824304f409043d1880e0f421ebc3d70612158234dc3bb07610f5e185853b0d42103420d83d70aa2083c34d43ef87ee0fba20cc41906e11ab6344840c8d27035416581a505c21a4a350c2ed06ba0d14182855a8d37035413c440f83d60ad21efc38300590df62a883df081a0df41eb86a10d350fc6187836e85c70fc4171437786ee103a355c41b07ad1aa6089863a8d371a6c13b46a786260dc21efc361068e151a1bcc37907bd1a9620883d88d0f1a1c1ec43ed87da107a1e4c3f707911a8e13e830706d51a8606884d88d3f0c0c155469d8d2e10621f6c40707d91a6e12985468d330f5c34bc41b08190e0e1f9838283e3074c0f846958192043a1e2c08b021d0e6e205839a822f032408b43a788120f121b2c3a7075e0df41bc840d07be09dc13c833305ae0d92032c06502011a4e19c827a8d230c0c1b4468f881a0df41d383f903460b7c19d42d585aa0b6419d81a30d1b0ff420383aa8d170254056468988360e9a343c37708390ee618b836e839f10940e7837b86f60ee2342c30906d11a0e067867b8cf60df42068361066a0dcc340c1a50cff107433ec411075119ee20c83728cf305dc0d1467785a60dba33ac34303360d5a339c25304e90b2e06a81a685930ed408ac41b0831044e089803b0229011616480450595) (ReplayFast.packedGroup 6 0xd7235bc0d10d33036c310434383360d0c1aa40a9871e02a2342c2b705590bfe17f868485c7083c171469786961bb2205c34708151a1e17f873c87eb0d2c1fa41878146061a342c24906610c0e181873682af06b40ab41a38276068a341c1b1036614aa340c51709b90cbe0b9832e8cdb06c40d784ce8ccb06bc0c2464f836206bc26944db836206bc26d44a586021292193c30f064d069606981a487f70cfc1fd4601879a0b7a2ccc3d90cfe0dca18ac2bd0629156606986e682d305040b4455581d216ea2a5c2d30d2d14de18f86f2844f0c6c113436f81a218041b74261868209820abc14102ad14be1a0869880d71adc343836e809f013c0354257862e095a16bc31902761c4a12bc0cf0d020dc20bec2c305de0d04210841f04ae0c4c1e682a502fa0d5212bc2c305320d04210841f06260f3412b83fc8597035416583af0d360de420b835f05ae1b1a26ac30102b109d608a868904e904de34486f0801b04dc00643ab810a01a21a8c65d0cc60d4432743a585fa0d9a0c8c01b0032064216ec68306e508362cc8259074a083429781ad09aa152c12982dd0755135629781c107490b7606987110e420b7426a452f8d0a0e92106c259041a14dc28bc1c10d0909760f285ed0cd6097433241178116045a26ac41d06e10eae12c84d48677066c38541cd839a0ed408a8372841b0e94106859904b20fc420e86a50cfa19b42a5825309aa1d0c38f420d8a2e08342ac82590a9614bc09d8319049e1352106c5170b3208341d242df87561552106c34105be094c1068177035e0b6e16d833b07fa1a6c2aac41f04e908362aa831d01aa1b6413d820d0de50b7e2a58259833605dc0d7874904b20b6e16f82da8e93107c1b945998ab2145e1d280db0b32145a300c6870ddd16663a381130a0e06c408380cf0382180228bc0db02261d0428b45598b32156438185168e8f1b6439447458cba195c12e85e6844f089c0f8466d860e19b23a1c1af036213523a0c107019e182239cc19b030d0e96140873901b60e94283422585fe090c112473f8d421bba39ec2430426088a39dc20503c91c0e0d8842d81a6094c1a08177085a1c0a39cc1070226036c06786048de70c2437946df82de1b7a103c20703c919e60cd86788e6f007400d82b0810f094c0434735819e1c9a130c25104c103ce05180f28e67034c13d473181aa033c289472f814611b2396c72d0819095e1a9825707fd1c7e069871e8e5b1a2435581b30d25102620486be81e7041c06880f28e570c1415644b9837e12e2394c0d50ddd1bfe06a870f06471a8437f42f383ba0d2c14c820f05e60c4c1e482e307ea0c8c10c47278276069a381c19b0e051c960d8813b0e23034c38886a1034d0f061a083c08e431a9433e871f84f60b840d3435786820d5a374c2510dd110b621683a08e0705dc3814267835e099a38cc6ab0d121a4a388c0d30e1d10b63558689085906a60d4870e84c309ac1304259868209620aac01b002e055234ac241044b084c112403d807a1a52387c2530dcd177e08385de8dcf083c13d46df86220ca236ac03f0086043a1abc26b06ad1b1e129827a8d630c041984677856e06641aa4667856e0ca2208c16f07750ede19e83b7076a0ddc08a867706bd100e38883f087770c3c17783f105861b9a1d4c40d05ba1ac2127c1b108210236046824e866f06bc1d441f583ea0eea16dc2db066d021e1a586c6801b021c00643ff85de100a18ac31507fd0806061871883c708040f140838106199a015c201005519e60d7816f075113ce279857901a606c416b82d9034e0ebc1bc867884cf0d0c13346b18d12068a33cc57901a609e2336c1c106d112e608381cc8823034c1d881a683531a840d442d385a60b6438943bb816e074413281df077609ca0c3c1af030d0db6044823308210cbe180832e85f70c6c10982ab85fe0baa0c3c17702ca12e40c3422785fe084c11380598222021c02c423d8186043a0d2c1b5034908d619e869683c30bec15541d384721c5a0aec291022505560aa82e502b90126073804880d7022c031406183a608040f0404980920182026c04d0106018a029c09700d50146028805305d507f600880b903fa19b2116c22d046a0baa0b2c1af0cf1058619e835e82bf07041b6411182be059417540c785220442055c237047901ae06380aa805308e4208400d82c200a4006806a87bf00540fc83de8cdb0f7c1c780a6873b020c38740bf8092017a04ac0bf0129048e1ce81228ccf0134035403d807a00ec0d045ef818602ba263c0a3072b06940798395075d131604b80ac89731a241d044b783361c44353442d8dbe06a2023c42b085a011a214c4270852011a062c0c5015d103e046824a859b135428380d50dfe0ebc1bc827704a613ca020c04300820b321eac3e10d3606921c1c0cf0dfd09c61c1827083c7074c0f143bb87760f520adc30b02b5100e19f871e87ff0a6c20743fb85860d4a1e7c6670bde19b21d2c0d50c410aa60ea84ca84eb0dc416e81a284b30e8c1e683fd030e09641ab426783361ac20eac3fb098e0bf413384bf06d206b40e082b709921c8425a819b02ee09d426182a90556075408d83cf074a061213ac2b90989075625d825309921c840ea825f04d612f2133c4bd083612dc1fd84c705fa12fc10784bb04a613241b48403098609d41ed83d10e42)) (q (ReplayFast.packedGroup 6 0xf341aa82b7065900ce00b801d0dba04ec250843d000606cc361840d0d12069c0688492800b000c2d580050a2a1ab4067843a800b05bc00181b30b560014361835f066a0d1c0d183ad07c6120423e831101bd001600b841706f6072c0cc82108007001400184b280370ba411140178006165a002c003000a126c01a8033006e12c428b846d0342066c2208119021a18b2002c303000600d4019803700720374002804700061152002c0030962000c0238033006e00140ba801708f2000c2208517067e06c400d847b000611b42ab8738803704ec00187110911001619f801b02de001417e815506cd001621d800508ca12040cd818682ab09f40aa848108ea1244392843a82ab0c0c01b803905fa0b3c196401b803609f40aa800308f207742444155803a191a00dc303074a000c01b803905a212b4161864c802f09f40b5400382aa005c00180050321000e001801b0822055418180170cf20014230401b802e14541f880170a2a000c0b78155060612840238033006e05d400d801d05de10841f1863d0dbd064600b800308ca00640da843a82ab06440de81548323005c0238033006e05d206fc01b003a1cdc15782ed0ccd005e06f8003002e06440e3c2fd06d10646257815502da0644123846881bf037c0dec1ad0006005c09d8705083a19f40d380cf087d037e0e081ad00060064001813b063210ac127845c803305dc16b4003802e011c2298485000500160238033006e07040ba81548007011c2258047006600e401b80350852111400c80050006028c06f844c802f005c1ae833d068e120a0adc0a304c1005e0e3801705f2056c0de86bd069211620dec15b008e112a00bc15b038e06f4180801b003a005c17a8459069211f41568483056e12dc23f401788b20d2436b8016838f056c0de801b003a0c041588191035a071c17a847c838f011c22586c508f906f60ad848083570d1c35f4017808e005c00e870506e2111c18b86870891056e023815b08a2106421e415b82b606ac0c8415b838e056c0de86ba838f011c12c84448357011c0d683b702b609642228211033205fe25c842682b71a743824159861e0ca2037c41d0cfa0e0a023c159008e01bc1ba815b02fe0c2c1828475093e0fa415c84a882ff0dd40ad81ab008e05040ac806f067a1b040d6817f093e1b0c20681150d4e12a20bfc0350032006c00e8037055a1b7415b81a108ca066c2f283550b5e194c31f817f04b5056e0a081ab008e01bc18782f102b61b040d6823482b706ac02383050e4e06ac023806f093a071a0acc06f008e06ac00d801d06ea12040e382b705861cac23e406f808e120c1a38017003605041ba851505e201bc205835f08ee06b40ad406f86ea145439081aa808f005c00d804706a601bc24184770282056c24981ad038210f4129846701a605dc1ea406f86a60c0c023826302b206ac12c806e82b30c0c0d580170036118422b814106ea0c2c0ac846502da0eea131c48506a5011e1a9804709060c0c037c47d03560e1c1b9841f079a01bc23f4047860612142468341008e00dc01c8485091a0c0c00c801d04c6117424780a303ba0dd42e782d10bd5098e18182630e061182131c2b507b60f0c1ee8313068214bc37980a308c5011e01a8033006e00e421c8437008e0a640ee8253056a1bb41ed83c307fa05fc131448d8606128423384930696077412982b507b60f0c13180a3087912160e0819086a712bc242835304d612321a9c485095e0d040d5801b003a0dd425583f10e3e107c25183cd060a1a141a944258042109224ec2bd0939173e24882c3091d129e14c84a6893f0dd424f45ab85da0bd41788737093d169607e85f489b7173c2fb80fd0c11125e0d984da87ab0f5413b40df81a6037c2ed41ab891216940d685970a2e12cc37a840d0d5606ac24b45a5832211b40d784890032155c2f3459d821618221c3c1990336084422c425b8802096c1c345978962122401a803708da06842ab819b088200d40198019021e177a063c0c3018d07b60e881ec8197022c065810e847b021411e4337836a06dc295424783360cda01fc03f048e018a1f6c10b07d9163e35986c28b0f022c11e45578e5e1102201c5650a56028c2c9428b8c7219ac145866886c706cc1b141c78a420cf4178830f07e2100c0e384208a430bc439081608a2b167429085ab06e6107435280d30dde163a079c1bb01e50cce0d8859885bf03e42e941a5834a165a16dc3a305bd094612882da834b145406981a506f20cca2a5c1b501a61b6a0d2c54b0b4a069428b8556834b0ebc28a859702ee06922a5c515082a1bdc2c343a98bf60e5e07d85d086730d3c051818884f31b6413c43338dde161a169c339066606cc13dc2d30a960ea41af4211803600640c741ab81aa1b8a032c0d5042201941cb86a50cfa09ec19c81aa8d271a2435586930b050fa61f483f480bb000402e837e8c7b191c150863c820b041402e80f48e4f0d14390c40d022a0fc21f4c3e90815071e1f181c706511bae0d986ea84df09bc10646eb8dd61b0a38fc3f10e1a0fea389c71908191b8e13b83390dc51afe33986be8e17044c30346f384a6077413146ad83661c9c35681608de306cc2cc44198632106437b469d8d3a1bd21b0c1b306c119fe1b9867f0e4d05f60be83f08ddb0ad439186968dcf066c0e6435d85e2) (ReplayFast.packedGroup 6 0xaaa012c177035e0b6c036401b857a15ea004c3850119001e17d82430062010400d4003800600bc0048007004a009c06c410984a60a8a020c1e30081010e26c80cf0a8e154439f855107ae053c2b0804306d606b40b4404389b2033c0b7855b029e15842a88109034a09f42a3853b0e1e010c0b5410981b613640678289021105be0a7856109b2033c0b7853b0836036c0d28109802e0424385416f89b2033c0a785610d2206b42a885470e1e05ae1f0869b02d30f642b1414f89b206fc1be4139852201aa06cc0d901f1038e03380e2825b04e4096862a807308cc01c412d822604b409c862a805708bc01541398272040c06d81c88273065c322412d8c960a4432440a9812204b40c080a88063084c18d814f03e100be018802f021d04c618f802a82030694106813681ff116c22f84d30c9e041c067867f0a5a0e1429f83170772095c0e78421084607340bc813107de0e640cf80ff020201d42a6813902e20c54212413983d20afc09c41538522045209bc13702a6151428b858882a706bc125858a826f13cc070857882330dcc38683f8811b023426084bf0226036c06a859c811b133415481b3097a07541b9808d083e10741e683770d86130c1cf84c9056e0f0425d40e98a1a1664292400581aa0d1c0bb81b706be001420682e1026d01ae08a806b01d2046427881690a25046608a806b01d209f428b80d50232054c36c86ee82a7035426f866d041e1b941ec411982a61392074c0db019e041c3018607038a0a3c138406b822a03a408c811504fa01ac27881698a2e134c12c850e80d701ac27b84e10dfe145c26b406b87e2107435280d500d61bbc27740e984fa03a4272851302a713f437f8680828f05dc2634143812a08d208ac11902861444278851303661bd420681150d4e142a0a1c119028614ac3a384fa82871bc408c85290e5a05b208cc0db0e81045e068827681d3041c06d87310c1103960e1861481c306cc0b5404186360b94174804081af0c741974041808208ea062c3b909d1030e0ca81690389025e1318632811b12d40d384ca811306bc3734059836619ea028c1af0111010e17b8174808308dc18d823300b20cc201fc03f002e070402080430116045c08c80c30421010e020804300a2025403380f880a3010c04b80408087036c0b14041807e044c06d8222807f005c0e08280802f005c020803f048e1a2c02840178086005c01f868b0362044c31885fb00ce0e5a021c01701b6044c14080e88083036c00b811301c500fe00b80db0226018a00bc1c3022600fc0218041015e031413f828704260e1406b81c5002d014606d811301f101060288041055e1ac4370814280a3010412182828087036c0208113050e0e140e280e0808309fc01fc1c301b6044c365803f00a21c2405780430082088c0a58147011a0a2c0c881a502de09ea046c08d04620932028c0db0226058a01fc1c301b6044c11183090296051c15781530d62014410f822b007d038631a85e901c21862071c0e501c50abe18d828681e309f4183869481df0c8c37740e581ca155430440e581ca03bc2db40638362018a076c01d01da16ec07885e282a7051c0a982ea849b093405740118022004c2ee42ad82e60c7417f42ab8a2e150a071c6310b7e038c30a41b98372034c1b242a382ee0d3c346427b841a1612138c31d02e61ac2031c5e70c62038430a400b8016018c111424d808600ec126426385be185a052c0b90149096e19b81b90ac900fe01f840e84a30cfc1aa406b861e01aa112c24305f6089417381450d61087e10f8330811305dc30086748073022401c41ab85ea06aa127c10b0da5092e2cc857883e7160415184f083a31cc430340d78a6e1bf2011c1d103e6008a04cc09901ad02c61c68391016602c200bc0170c89012603d8048848f1c5c1ce804d042614da11ac63b0c4603dc2ff42238c72170407186208423070c0a8818e803b007431840ed81de03b42d941a38346188a073c6210bda039c2e041ed875218c20b1c5ed0c720384310406980d218820a6c16307c903a60a680e90c5d03ee3348649064a19c207cc4db01f2172407d85f281f303e407b85c48393072430741df83da18e200dc2e5003505360a685bd01c6184a0a6c0e503bd050e0a6814283db1b242ec80e30b61077e07785b481d316e40748604829f05140a782ea839318ac07b85f880930e3c1c580488163024405841a38392068c07b85c28393181c0d185cc837b0d3c37d4097812e035a0d3c177035e0d2413d41a381f216920d0c3b10705064606780d50a0d061e203827e82ff0d2c1a7855c82eb07741ee83db07920f0c10d80f101b905be307861d064a18920b6c33d06c105ae389836282ab0d3c0bb825081d705dc2534029810a00a2064c1b90e6900560098015069a0a9a001c0030191037e1a086e881bb0d2c37940bd83e607b2040c347059501b60bb866480d317f407e85d4808f0ad439183f480731abc0368069049a092c02b831d055500de0e881f303bd00d613683fa806702f40408270803b179c07585be802f18d40e48650800b0d1c33986c68007000c02380050366005c1088199003a113c361841706f605fa00ec017003a1b72002c0030066005c002801d0dba06cc1088199006a10e425c83eb0e6900d600b82110332000c19e830103661b0c2c7841302da))) (q (q (ReplayFast.packedGroup 6 0x40c0b1401d816a02a2007c067044608f407340038006008c02586308007000c00781ed0e3a0072001c661003a0a2402e80210cb2000c08986ce8007017432e800f0bf60a2402882330e2e00e42df820504121d140014021803a017400785fb004218c4367836d0099008600e8239051202140e98029075602ac2df87070c2a015c01082030071008632d865f004204c4175822100c1008602e800f0bf601442f380b30cae1d1410b8048803b00840078023003a07b2011c65f0cc20a4402d402180ba197402885e70cbe003c2fd8091004202940bd802d02020a44330402180a200842f3800f016217ea010c05d0cba003c2fd80510bce024405980210cc2099432c8055014e0e3c01181fd07be00ac32d40238cc200dc011863080ab017432e826b00be069201bc10300ba197400785fb04ca196433081ed01ee08e430a8655006e015202fc6610272197a02ec05d0cc20a3432f401d80a2019c00e405382160402028c051001e17ec029861500c6021402f40638cbe01440638660806f05340b380370259017e07e85d080a70804028402b8056195a028c05300a2017602d865e80a301ac007866100a20a5c1b681ec80b7061c14040538c2a18c400780f70bf50146318800f0bf6014c026c0f70c29012e03b804d0b7d003e0078660806f04a4320400f801e008e0ae865e801f1ad404a800f006e197c0c68022806f064c32a402d8cbe008e03582cc801f0254031809901d9003604a8062800702dc13286570cc607dc00780210096190c001803703ea0ef41d983a7004602f415982c104521904006802c80070084331865704ca02dc025864304d207dc00781e700a20e9c1e9827306a20b1c1bf8077000618c2028c04b0c8607dc0078023017a0acc15c82bb0452190437c800d801a01c42e8404b83ee003c03c813307020dfc37c83bf074e00dc15c8022800709a4001820b0096023a026c07f00fa01cc32d86430ba20134185821d028a08b4088808280970a5432f40498092024a003c0070b19011e28d80010a25011628280438086140c37884fe8087145c268850104b213ba00ac29500d5004e2ae86cb0ac900262d486cb0b5900160b9814109a9000600480db01a2001400080450d06070c02186130272004c11380150bad0116000841b0012034400b811301b601b2021c6830502070c309400989ba00140038253053a05fc00082990a52010c13780450d561a242028165001213b2022c19b07420f2c200826704be0a841ac4043835e092413882a30119005600380a3080606ac2a040138bde0452002c0db01aa001c00080050026096c07240138026009c2af401381aa03ba002c0070002137429282ef004e0014295400780020a7400984fd0b26001c0138590800f041c003827d055a089429880650aed001e00382270089004e2a481b705ea05dc1a680d50da10006023804300020a8400a83cb002615ac27282530379004e00a83cb078e011c00082a10086047c14f801302ee0d34107805b04a6086c0de80dd00a2097c10c807b030607fc2218381071202fc02f804b0351016e27e80d300de0e0a00ac05b002a010a02dc04300b61aac398870e80b71a24355856b09ca152c17080868003016c17080010d5601742b584e5010f094c399405d8002010c376801589fa06d4349400180b604f409f82d9008605dc023834d07ce0e4c1d0805d054e005434b81db03ae13f424580d3036a06240c2809f013a04d4000810506fd016e021805b04a6009427e80d30a9601be1d7837907ed016e02d804307ce017434b84fd0ab21a842a5405d874205dc2b584e5036a0ce202dc0430d12152c27280430d12152c35582b509f9011e0238025008613f40da80d302ee0bdc243848b069a1c6408383e707260e540f782a501ea027c04e81db03ae047408f805b00b9011e021804709ca03cc0dd87190725010e021853c80a3094c0ee80dd0172097a021c2f70a920774107846b08de0a6415a8047010e1bb41ee83db06f20adc09781ff07920f0c20a82190436037411f807b01720e041cd812105c60bcc186855f00860d142b2404385fa0caa003c007050d00c62f7806a804f0854013851700a200c405d80888063010c03783f0804f145c10a8051004e00c426c850f018a107433e81af07b100c61f8841d0d4a00c412c872909a502ee187836f0061022601780fe80a3009c06d873100a2044c143806d87da181a028c27d0e621a62022c113050e036c0e84027804e01141c281c5049e0402022c6a301e2052c120827d06421b2c02280fa804f009c0288517004a1d1c29a4051804e0c3c02881a109c5014612c8024804f13942ba85170a7a06ec013404184b214e2019c33f05860bbc210841f06260f8c1e680eb07fe0a94193815907f6094412a81f9023e00ca018c0310a2e014409b830f06e2107c1d183cd0082133c1a182b7058613d434f811b04cd014628b813709f2010600b810d0d5100c620d8024805f041c1f882c906750096017856a80330cfc0d7817703360224028801904ea009405d83b50802047c0e5834300fa0b140b8402f8ace006c353802f0ad206e426f402f883a19f428b85330706137a00dc58303e615fc278801b005e07042a1402f803606b4013c19b020e1c6c1c1401b8afe160c1b9841d06ee05b42c0841f079a071c2be801b0686) (ReplayFast.packedGroup 5 0x6c2724013805a009c009810103661484074830102e61ae2016c02d0a51009e046813b0366009c27e80810005009e04681b3004e1034380802d8366166428740138512004c01c402b8022007c15e83f1083e0f3401083c10085009e18c8714802f005c27e401b80220be4070401780220d1c2048512801f063c33b81e08007144c007801b037e125424c85a10e02000c209840d07860f34344859504d609841ab83c101be056c04d80a10332067415b81fb0aa6063c1cf81510292166c06d87310b6e04b41fd80c900f205c2000c001002d00960008526804700042884021800213ea00fc0010a3d006600084ea802b0004291401380020a02008c0010a55003e00085a28017000428c400781b600040038153001e01a2003c00102a6008c0608095078a039a000c0010226000414280070c75002602986a8800f014c000c001000e145c00580130d4606b40088009003a0054013851504e200f404640158a2e002c00080110012096400e400984a60022008c01304fa000428b800b00820a2400880148027004c0008517001601041448025002a083c0154015803a13d427c8433086a006401983f08027002c00982dd0001004e00085170082007c00980010666002a009c01d085e138c218817d0031000628b800b00820004023855d0376041c01640098db2045a003c0410016145c00a830906d606b41ad85990002001c0098009085a011a005c41b001601ac28b80310272006c02082930daa07941e7400b8a2e0104010803b0642002c025402182be010401080270076002c2b8856f005e14d201dc51300760072010c01b0042153c12c8514809711c42b685710a6a11cc00c856e8083145c0204049819e188a020c6910d9606b413e8041003a01242cc801b02aa0112024c51309ca1bfc27e4041819e1b2c06d81390c4500f628e84f90536042201dc50f04b2006a01cc11300a618e201bc1b3067a0b543478160805b16342ae80cf028d00ae0688278802f070c00b402981c603e2011c09502c500862cf80010b4d007e0208572803b13742698747099d005e24b800280231adc00d400b82be1b2c10a830906d6002c0118067029605440088017009e022c36a803d0196043c0f280c1003603442e3860d0c16186c2ec86110c3e17c403a81f90039005e010863880230c241b5802302a2052c0af80670016008410a86cb005217842e586290022189c05080a3003e01d4095802b0c6e1cec1038297002d00ae0ee81d9024500a6011800b042a1b2c36a80cb04b9008e06d80e7001708540af85ef0015008610a815f02060084005c4c5015e02b401d800a802f005c337402181b6)) (q (ReplayFast.packedGroup 3 0x3e0468165003a003c1cf400b83d61b34010400580220094005801f0d4e0ae420f83cd0009003e15b800587820082000c003004a00440028373083e0f340008045001e0adc1cf800b0572007a007c26d07e60d6419a833f03320b5c00581ad031500160008003004a00440468005002a0fc420f83cd008a00d4005839f056e0fe401040058006004401284a5056e046401040038366000c009859909ce06cc01680130a4203a400981b30dd61664284802702e60c740098059019a00b41dc841f079a0b4c01b8177003a000c19e8125001e001438b8587024e030c07c40138366000c00b84ec8007009c0098003070a) (q (ReplayFast.packedGroup 2 0x12400040038006025c0cb81a28007050c001806703be0002001c06b001100060018025002201140028373083e10741e6867d001e000c0128011008a00040028013001600641b9841f079a040400b8015048a035c0b982b700460d0c2cc81570039002e1b9841f07a2002a00bc00300560092009c003003d) (ReplayFast.packedGroup 1 0x80db00060014089800a800b001c00240038012044c01f80028017000400680290001002600380db0009000e06d8002800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11454 : (runProg 5 (evenMask 217) (s11454,get4 s11454 0) p11454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s11454 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u68 Z1848 68),Z3858,Z7297⟩,⟨(R u4 Z353 4),(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z4574 u106 106),(R u4 Z353 4)⟩,⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R u117 (R u86 Z2783 86) 117),(R (R (R Z4873 u78 78) u107 107) u124 124),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1302,Z3352,(R (R Z5766 u106 106) u109 109),Z1302⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1967,Z3884,(R (R (R Z7394 u46 46) u64 64) u128 128)⟩,⟨Z453,Z2576,(R Z4682 u124 124),Z453⟩,⟨(R Z885 u22 22),Z2859,(R (R Z4898 u78 78) u124 124),(R Z885 u22 22)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3563,(R (R (R Z5836 u109 109) u124 124) u127 127),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z2058,(R (R Z4046 u78 78) u127 127),(R (R Z7596 u64 64) u128 128)⟩,⟨(R u68 Z577 68),Z2675,(R Z4777 u78 78),(R u68 Z577 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u57 Z2949 57),(R Z5372 u127 127),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u86 Z1544 86),Z3637,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u86 Z1544 86)⟩⟩,⟨⟨Z250,(R Z2159 u46 46),Z4290,(R (R (R Z7767 u47 47) u64 64) u128 128)⟩,⟨Z653,(R u53 Z2735 53),(R Z4845 u78 78),Z653⟩,⟨Z1161,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z5415 u124 124),Z1161⟩,⟨(R Z1760 u106 106),Z3741,(R Z7078 u46 46),(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u68 Z1863 68),Z3866,(R (R Z7306 u64 64) u128 128)⟩,⟨(R u68 Z367 68),Z2454,(R (R Z4586 u106 106) u127 127),(R u68 Z367 68)⟩,⟨(R u15 Z762 15),(R u117 (R u86 Z2788 86) 117),(R (R Z4877 u78 78) u109 109),(R u15 Z762 15)⟩,⟨Z1313,Z3373,(R Z5772 u106 106),Z1313⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1977,(R Z3984 u78 78),(R Z7430 u46 46)⟩,⟨Z464,(R (R Z2607 u113 113) u122 122),(R Z4694 u115 115),Z464⟩,⟨(R u4 Z976 4),(R Z2881 u64 64),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u4 Z976 4)⟩,⟨(R (R u29 Z1472 29) u61 61),Z3591,(R (R Z5861 u124 124) u127 127),(R (R u29 Z1472 29) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),Z2070,Z4210,(R (R (R Z7684 u46 46) u64 64) u128 128)⟩,⟨(R u68 Z589 68),(R (R Z2713 u115 115) u124 124),(R (R Z4781 u78 78) u124 124),(R u68 Z589 68)⟩,⟨(R u86 Z1113 86),(R u57 Z2953 57),(R (R Z5381 u106 106) u127 127),(R u86 Z1113 86)⟩,⟨(R u32 Z1623 32),Z3675,(R (R Z6931 u64 64) u128 128),(R u32 Z1623 32)⟩⟩,⟨⟨(R Z329 u79 79),Z2242,Z4306,(R (R (R Z7839 u46 46) u64 64) u128 128)⟩,⟨Z660,(R u117 Z2751 117),(R (R Z4856 u78 78) u124 124),Z660⟩,⟨Z1178,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z5670 u106 106),Z1178⟩,⟨Z1771,Z3778,(R (R (R Z7144 u31 31) u64 64) u128 128),Z1771⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u53 Z1885 53),Z3875,(R Z7349 u46 46)⟩,⟨(R u1 Z389 1),Z2484,(R Z4634 u109 109),(R u1 Z389 1)⟩,⟨(R (R Z806 u78 78) u79 79),(R u53 Z2810 53),(R (R Z4881 u78 78) u109 109),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3422,(R (R Z5785 u106 106) u127 127),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u68 Z161 68),Z2011,(R Z4003 u78 78),(R (R Z7452 u64 64) u128 128)⟩,⟨(R Z517 u27 27),(R (R Z2611 u113 113) u122 122),(R (R Z4726 u124 124) u127 127),(R Z517 u27 27)⟩,⟨(R u4 Z987 4),(R Z2909 u128 128),(R (R Z5276 u106 106) u127 127),(R u4 Z987 4)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z3596,(R Z6744 u46 46),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u65 Z207 65),(R u57 Z2086 57),(R Z4242 u124 124),(R (R (R Z7704 u31 31) u64 64) u128 128)⟩,⟨(R u15 Z603 15),(R Z2718 u124 124),(R (R Z4790 u78 78) u107 107),(R u15 Z603 15)⟩,⟨(R u86 Z1119 86),Z3072,(R (R Z5394 u109 109) u124 124),(R u86 Z1119 86)⟩,⟨(R u1 Z1663 1),Z3719,(R (R Z7000 u64 64) u128 128),(R u1 Z1663 1)⟩⟩,⟨⟨(R u4 Z335 4),Z2264,(R Z4481 u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128)⟩,⟨Z669,(R u53 Z2755 53),(R (R (R Z4860 u78 78) u106 106) u109 109),Z669⟩,⟨(R Z1205 u22 22),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),(R (R Z5686 u109 109) u127 127),(R Z1205 u22 22)⟩,⟨(R Z1814 u115 115),Z3806,(R Z7184 u46 46),(R Z1814 u115 115)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z1945 u46 46),Z3880,(R (R (R Z7369 u31 31) u64 64) u128 128)⟩,⟨(R u65 Z424 65),(R u57 (R u53 Z2512 53) 57),(R (R Z4647 u109 109) u127 127),(R u65 Z424 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R u53 Z2821 53),(R Z4892 u78 78),(R (R Z810 u78 78) u96 96)⟩,⟨Z1394,Z3465,(R (R Z5822 u109 109) u127 127),Z1394⟩⟩,⟨⟨(R u68 Z167 68),Z2021,(R Z4026 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128)⟩,⟨(R u4 Z561 4),Z2668,(R Z4773 u78 78),(R u4 Z561 4)⟩,⟨(R u68 Z1013 68),(R u57 Z2928 57),Z5357,(R u68 Z1013 68)⟩,⟨(R u29 Z1510 29),Z3619,(R Z6789 u46 46),(R u29 Z1510 29)⟩⟩,⟨⟨(R u65 Z214 65),Z2140,(R Z4274 u106 106),(R (R Z7753 u64 64) u128 128)⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R u53 Z2725 53),(R (R Z4796 u78 78) u124 124),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u86 Z1125 86),(R (R Z3077 u59 59) u64 64),(R Z5402 u127 127),(R u86 Z1125 86)⟩,⟨Z1723,Z3735,(R Z7064 u46 46),Z1723⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z4510 u127 127),(R u4 Z346 4)⟩,⟨(R u15 Z707 15),(R u53 Z2761 53),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u15 Z707 15)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z3337,(R (R Z5761 u106 106) u109 109),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u4 Z1833 4),Z3833,(R (R Z7237 u64 64) u128 128),(R u4 Z1833 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u68 Z1851 68),Z3859,(R Z7298 u31 31)⟩,⟨(R u68 Z361 68),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R Z4578 u106 106) u124 124),(R u68 Z361 68)⟩,⟨Z758,(R u117 Z2784 117),(R (R Z4874 u78 78) u107 107),Z758⟩,⟨Z1305,Z3355,(R (R (R Z5767 u106 106) u109 109) u127 127),Z1305⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1973,Z3885,(R (R (R Z7396 u47 47) u64 64) u128 128)⟩,⟨Z459,Z2581,Z4686,Z459⟩,⟨(R Z890 u22 22),Z2865,(R Z4899 u78 78),(R Z890 u22 22)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3566,(R (R Z5837 u109 109) u127 127),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u68 Z172 68),Z2059,(R (R Z4047 u78 78) u127 127),(R (R Z7651 u64 64) u128 128)⟩,⟨(R u68 Z583 68),Z2677,(R Z4778 u78 78),(R u68 Z583 68)⟩,⟨(R u86 Z1104 86),(R u57 Z2950 57),(R (R Z5374 u106 106) u109 109),(R u86 Z1104 86)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),Z3641,(R Z6914 u47 47),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R Z276 u78 78),(R Z2161 u46 46),(R Z4294 u115 115),(R (R Z7768 u64 64) u128 128)⟩,⟨Z654,(R (R u53 Z2736 53) u61 61),(R (R Z4846 u78 78) u124 124),Z654⟩,⟨Z1163,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z5416 u124 124) u127 127),Z1163⟩,⟨(R Z1762 u106 106),Z3756,(R (R Z7081 u64 64) u128 128),(R Z1762 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1865,Z3868,(R Z7316 u46 46)⟩,⟨(R u68 Z371 68),Z2472,(R (R Z4587 u106 106) u127 127),(R u68 Z371 68)⟩,⟨(R u32 (R u15 Z768 15) 32),(R u117 (R u86 Z2789 86) 117),(R (R (R Z4878 u78 78) u109 109) u115 115),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3376,(R (R Z5773 u106 106) u127 127),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2005,(R Z3986 u78 78),(R (R Z7433 u64 64) u128 128)⟩,⟨(R (R Z488 u78 78) u106 106),(R (R Z2608 u113 113) u122 122),Z4714,(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z982 4),(R Z2906 u128 128),(R (R Z4903 u78 78) u127 127),(R u4 Z982 4)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3593,(R (R Z5870 u124 124) u127 127),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z181 1),Z2078,(R Z4214 u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128)⟩,⟨(R u68 Z590 68),(R (R Z2714 u115 115) u124 124),(R Z4782 u78 78),(R u68 Z590 68)⟩,⟨(R u86 Z1116 86),(R u57 Z2954 57),(R Z5390 u109 109),(R u86 Z1116 86)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3707,(R Z6942 u46 46),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩,⟨⟨Z330,Z2245,(R Z4309 u127 127),(R (R (R Z7845 u46 46) u64 64) u128 128)⟩,⟨Z663,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4857 u78 78),Z663⟩,⟨Z1179,(R (R Z3208 u125 125) u128 128),(R (R Z5671 u106 106) u127 127),Z1179⟩,⟨Z1782,Z3780,Z7150,Z1782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u117 Z1900 117),Z3876,(R Z7358 u46 46)⟩,⟨(R u1 Z392 1),Z2493,(R (R Z4638 u109 109) u124 124),(R u1 Z392 1)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R u53 Z2817 53),(R (R (R Z4882 u78 78) u109 109) u127 127),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1373 91),Z3451,(R (R Z5788 u106 106) u127 127),(R u91 Z1373 91)⟩⟩,⟨⟨(R u68 Z164 68),Z2012,(R (R Z4009 u78 78) u106 106),(R (R Z7458 u31 31) u47 47)⟩,⟨(R u4 Z548 4),Z2623,(R Z4730 u127 127),(R u4 Z548 4)⟩,⟨(R u4 Z989 4),(R u57 Z2917 57),(R Z5353 u106 106),(R u4 Z989 4)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z3613,(R (R Z6747 u64 64) u128 128),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u65 Z208 65),(R u57 Z2089 57),Z4246,(R (R Z7711 u64 64) u128 128)⟩,⟨(R u29 Z609 29),(R u53 Z2721 53),(R (R Z4791 u78 78) u109 109),(R u29 Z609 29)⟩,⟨(R u86 Z1122 86),(R (R Z3073 u59 59) u64 64),(R (R Z5396 u109 109) u127 127),(R u86 Z1122 86)⟩,⟨(R u65 Z1689 65),Z3725,(R (R Z7006 u31 31) u47 47),(R u65 Z1689 65)⟩⟩,⟨⟨(R u4 Z339 4),Z2266,(R Z4483 u109 109),(R u4 Z339 4)⟩,⟨(R Z675 u46 46),(R u53 Z2756 53),(R (R Z4861 u78 78) u106 106),(R Z675 u46 46)⟩,⟨(R u86 Z1212 86),(R (R (R (R (R Z3234 u31 31) u47 47) u59 59) u61 61) u64 64),(R Z5695 u124 124),(R u86 Z1212 86)⟩,⟨(R u4 Z1822 4),Z3823,(R (R Z7187 u64 64) u128 128),(R u4 Z1822 4)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z1949 u46 46),Z3881,(R Z7373 u46 46)⟩,⟨Z440,(R u57 (R u53 Z2518 53) 57),(R Z4670 u127 127),Z440⟩,⟨Z864,(R u117 Z2835 117),(R (R Z4893 u78 78) u127 127),Z864⟩,⟨(R u32 Z1407 32),Z3489,(R (R Z5827 u109 109) u127 127),(R u32 Z1407 32)⟩⟩,⟨⟨(R u68 Z168 68),Z2026,(R Z4034 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128)⟩,⟨(R u4 Z564 4),Z2670,(R (R Z4774 u78 78) u106 106),(R u4 Z564 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R (R u57 Z2929 57) u59 59) u61 61),(R Z5360 u124 124),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u32 Z1512 32),Z3620,(R (R Z6792 u64 64) u128 128),(R u32 Z1512 32)⟩⟩,⟨⟨Z237,Z2145,(R Z4281 u109 109),(R (R Z7758 u64 64) u128 128)⟩,⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R u53 Z2726 53),(R Z4797 u78 78),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u86 Z1127 86),Z3158,(R Z5405 u124 124),(R u86 Z1127 86)⟩,⟨Z1724,Z3737,(R (R Z7067 u64 64) u128 128),Z1724⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z2320 u46 46) u61 61),(R (R Z4558 u106 106) u109 109),(R u4 Z347 4)⟩,⟨(R u15 Z710 15),(R u117 Z2780 117),(R (R Z4866 u78 78) u106 106),(R u15 Z710 15)⟩,⟨Z1288,Z3339,(R (R (R Z5763 u106 106) u109 109) u115 115),Z1288⟩,⟨(R u4 Z1834 4),Z3835,(R (R Z7256 u64 64) u128 128),(R u4 Z1834 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u68 Z1857 68),Z3860,(R Z7303 u46 46)⟩,⟨(R u68 Z365 68),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R Z4582 u106 106),(R u68 Z365 68)⟩,⟨(R u15 Z760 15),(R u117 (R u86 Z2786 86) 117),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u15 Z760 15)⟩,⟨Z1310,Z3357,(R Z5770 u106 106),Z1310⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1974,Z3886,(R (R Z7397 u64 64) u128 128)⟩,⟨Z461,Z2582,(R Z4690 u127 127),Z461⟩,⟨(R u86 Z908 86),Z2878,(R (R Z4900 u78 78) u127 127),(R u86 Z908 86)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3570,(R Z5850 u124 124),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u68 Z173 68),Z2064,Z4190,(R (R (R Z7659 u31 31) u64 64) u128 128)⟩,⟨(R u68 Z586 68),Z2680,(R (R Z4779 u78 78) u115 115),(R u68 Z586 68)⟩,⟨(R u86 Z1105 86),(R u57 Z2951 57),(R Z5375 u106 106),(R u86 Z1105 86)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),Z3642,(R (R Z6916 u64 64) u128 128),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u15 Z301 15),Z2198,Z4298,(R (R (R Z7814 u46 46) u64 64) u128 128)⟩,⟨Z655,(R u117 Z2741 117),(R (R Z4848 u78 78) u127 127),Z655⟩,⟨Z1165,(R (R Z3183 u46 46) u61 61),(R Z5417 u127 127),Z1165⟩,⟨(R Z1764 u106 106),Z3763,(R (R Z7127 u64 64) u128 128),(R Z1764 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1871,Z3873,(R Z7339 u46 46)⟩,⟨(R u68 Z373 68),Z2481,(R Z4614 u107 107),(R u68 Z373 68)⟩,⟨(R u32 Z774 32),Z2806,(R (R Z4879 u78 78) u109 109),(R u32 Z774 32)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3412,(R (R Z5778 u106 106) u127 127),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u4 Z158 4),Z2007,(R Z3988 u78 78),(R (R Z7443 u64 64) u128 128)⟩,⟨(R (R Z491 u78 78) u106 106),(R Z2609 u113 113),(R Z4718 u127 127),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z984 4),(R Z2907 u128 128),(R Z5200 u109 109),(R u4 Z984 4)⟩,⟨Z1500,Z3594,(R (R Z5872 u124 124) u127 127),Z1500⟩⟩,⟨⟨(R u65 Z202 65),Z2081,(R Z4222 u109 109),(R (R Z7687 u64 64) u128 128)⟩,⟨Z599,(R Z2715 u115 115),(R (R Z4783 u78 78) u127 127),Z599⟩,⟨(R u86 Z1117 86),(R u57 Z2955 57),(R (R Z5392 u109 109) u115 115),(R u86 Z1117 86)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3710,(R Z6943 u47 47),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z2248,(R Z4310 u127 127),(R (R (R Z7847 u47 47) u64 64) u128 128)⟩,⟨Z664,Z2753,(R (R Z4858 u78 78) u127 127),Z664⟩,⟨Z1182,(R (R Z3209 u122 122) u125 125),(R Z5681 u109 109),Z1182⟩,⟨Z1787,Z3787,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z1924,Z3878,(R (R Z7361 u64 64) u128 128)⟩,⟨(R u65 Z415 65),Z2495,(R (R Z4645 u109 109) u127 127),(R u65 Z415 65)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R u53 Z2818 53),(R (R Z4886 u78 78) u124 124),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1384 91),Z3456,(R (R (R Z5795 u107 107) u109 109) u127 127),(R u91 Z1384 91)⟩⟩,⟨⟨(R u68 Z165 68),Z2013,(R (R Z4011 u78 78) u106 106),(R (R (R Z7460 u31 31) u64 64) u128 128)⟩,⟨(R u4 Z554 4),(R Z2634 u59 59),(R Z4768 u78 78),(R u4 Z554 4)⟩,⟨(R u4 Z990 4),(R u57 Z2918 57),(R Z5355 u109 109),(R u4 Z990 4)⟩,⟨(R u29 Z1506 29),Z3614,(R Z6775 u46 46),(R u29 Z1506 29)⟩⟩,⟨⟨(R u65 Z212 65),(R u57 Z2095 57),(R Z4250 u127 127),(R (R (R Z7740 u31 31) u64 64) u128 128)⟩,⟨(R u29 (R u15 Z615 15) 29),(R u53 Z2722 53),(R Z4792 u78 78),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u86 Z1123 86),(R (R Z3074 u59 59) u64 64),Z5399,(R u86 Z1123 86)⟩,⟨Z1712,Z3729,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1712⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z2316 u46 46) u47 47) u61 61),Z4498,(R u4 Z340 4)⟩,⟨(R Z676 u46 46),(R u53 Z2758 53),(R (R Z4862 u78 78) u106 106),(R Z676 u46 46)⟩,⟨(R Z1233 u96 96),Z3317,(R (R Z5706 u124 124) u127 127),(R Z1233 u96 96)⟩,⟨(R u4 Z1827 4),Z3829,(R Z7199 u47 47),(R u4 Z1827 4)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z1954,Z3882,(R (R Z7387 u64 64) u128 128)⟩,⟨Z446,Z2560,(R Z4674 u115 115),Z446⟩,⟨Z873,(R u117 Z2836 117),(R (R (R Z4895 u78 78) u115 115) u124 124),Z873⟩,⟨(R u32 Z1412 32),Z3495,(R (R Z5832 u109 109) u124 124),(R u32 Z1412 32)⟩⟩,⟨⟨(R u68 Z169 68),Z2027,(R (R Z4038 u78 78) u124 124),(R (R Z7511 u64 64) u128 128)⟩,⟨(R u4 Z566 4),Z2671,(R (R Z4775 u78 78) u107 107),(R u4 Z566 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R u57 Z2947 57),(R Z5362 u127 127),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u32 Z1513 32),Z3632,(R Z6844 u46 46),(R u32 Z1513 32)⟩⟩,⟨⟨Z243,Z2151,(R Z4282 u109 109),(R (R Z7762 u64 64) u128 128)⟩,⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R u53 Z2729 53),(R (R Z4798 u78 78) u127 127),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u86 Z1128 86),(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z5407 u127 127),(R u86 Z1128 86)⟩,⟨Z1729,Z3738,Z7068,Z1729⟩⟩,⟨⟨(R u4 Z351 4),Z2388,(R Z4566 u106 106),(R u4 Z351 4)⟩,⟨(R u15 Z716 15),(R u117 Z2781 117),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u15 Z716 15)⟩,⟨Z1290,Z3341,(R (R Z5764 u106 106) u109 109),Z1290⟩,⟨(R u4 Z1836 4),Z3837,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z1836 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u68 Z1859 68),Z3861,(R Z7304 u47 47)⟩,⟨(R u68 Z366 68),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z4585 u106 106) u127 127),(R u68 Z366 68)⟩,⟨(R u32 (R u15 Z761 15) 32),(R u117 Z2787 117),(R (R Z4876 u78 78) u109 109),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1311,Z3359,(R (R Z5771 u106 106) u124 124),Z1311⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1976,(R Z3982 u78 78),(R Z7407 u46 46)⟩,⟨Z462,Z2585,(R Z4692 u127 127),Z462⟩,⟨(R Z966 u115 115),(R Z2880 u64 64),(R (R Z4901 u78 78) u124 124),(R Z966 u115 115)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3589,(R Z5859 u127 127),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u68 Z174 68),Z2068,Z4206,(R (R Z7666 u64 64) u128 128)⟩,⟨(R u68 Z587 68),Z2681,(R Z4780 u78 78),(R u68 Z587 68)⟩,⟨(R u86 Z1110 86),(R u57 Z2952 57),(R (R Z5379 u106 106) u124 124),(R u86 Z1110 86)⟩,⟨(R u32 Z1617 32),Z3671,(R Z6928 u46 46),(R u32 Z1617 32)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z2210 u47 47) u59 59),(R Z4302 u124 124),(R (R (R Z7816 u47 47) u64 64) u128 128)⟩,⟨Z657,(R u117 Z2745 117),(R (R Z4851 u78 78) u109 109),Z657⟩,⟨Z1172,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z5667 u106 106) u115 115),Z1172⟩,⟨Z1765,Z3775,(R (R Z7136 u64 64) u128 128),Z1765⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u53 Z1879 53),Z3874,(R (R Z7342 u64 64) u128 128)⟩,⟨(R u68 Z377 68),Z2482,(R Z4626 u109 109),(R u68 Z377 68)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R u53 Z2808 53),(R (R (R Z4880 u78 78) u109 109) u124 124),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3417,(R (R Z5783 u106 106) u124 124),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u68 Z160 68),Z2008,(R Z4001 u78 78),(R Z7449 u46 46)⟩,⟨(R (R Z492 u78 78) u106 106),(R (R Z2610 u113 113) u122 122),(R Z4722 u124 124),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z986 4),Z2908,Z5201,(R u4 Z986 4)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z3595,(R (R Z6529 u64 64) u128 128),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u65 Z206 65),Z2082,Z4230,(R (R Z7696 u64 64) u128 128)⟩,⟨(R u29 (R u15 Z602 15) 29),(R (R Z2716 u115 115) u124 124),(R (R Z4789 u78 78) u106 106),(R u29 (R u15 Z602 15) 29)⟩,⟨(R u86 Z1118 86),(R u57 Z2956 57),(R Z5393 u109 109),(R u86 Z1118 86)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3715,(R (R Z6945 u64 64) u128 128),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z2254,(R Z4311 u127 127),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128)⟩,⟨Z666,(R u53 Z2754 53),(R (R (R Z4859 u78 78) u106 106) u107 107),Z666⟩,⟨(R u32 Z1191 32),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z5684 u109 109) u124 124),(R u32 Z1191 32)⟩,⟨Z1789,Z3789,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z1937,Z3879,(R (R Z7367 u31 31) u47 47)⟩,⟨(R u65 Z418 65),(R Z2506 u128 128),(R (R Z4646 u109 109) u127 127),(R u65 Z418 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R u53 Z2820 53),(R (R Z4888 u78 78) u127 127),(R (R Z809 u79 79) u96 96)⟩,⟨(R u123 (R u91 Z1386 91) 123),Z3462,(R (R Z5820 u109 109) u124 124),(R u123 (R u91 Z1386 91) 123)⟩⟩,⟨⟨(R u68 Z166 68),Z2018,(R (R Z4018 u78 78) u109 109),(R Z7464 u46 46)⟩,⟨(R u4 Z555 4),Z2666,(R Z4772 u78 78),(R u4 Z555 4)⟩,⟨(R u68 Z1002 68),(R u57 Z2927 57),Z5356,(R u68 Z1002 68)⟩,⟨(R u29 Z1507 29),Z3615,(R (R Z6778 u64 64) u128 128),(R u29 Z1507 29)⟩⟩,⟨⟨(R u65 Z213 65),Z2138,Z4266,(R (R Z7747 u64 64) u128 128)⟩,⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R u53 Z2724 53),(R Z4795 u78 78),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u86 Z1124 86),(R (R Z3075 u59 59) u64 64),(R Z5400 u124 124),(R u86 Z1124 86)⟩,⟨Z1718,Z3733,Z7058,Z1718⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z4502 u124 124),(R u4 Z345 4)⟩,⟨(R u15 Z706 15),(R u53 Z2759 53),(R (R Z4864 u78 78) u106 106),(R u15 Z706 15)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3331,(R (R Z5716 u106 106) u127 127),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u4 Z1828 4),Z3830,(R (R Z7201 u64 64) u128 128),(R u4 Z1828 4)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z1966,Z3883,(R Z7388 u46 46)⟩,⟨Z452,Z2573,Z4678,Z452⟩,⟨Z879,(R u117 Z2848 117),(R (R Z4896 u78 78) u115 115),Z879⟩,⟨(R u32 Z1413 32),Z3550,(R (R Z5834 u109 109) u127 127),(R u32 Z1413 32)⟩⟩,⟨⟨(R u68 Z170 68),Z2030,(R Z4042 u78 78),(R (R Z7521 u64 64) u128 128)⟩,⟨(R u68 Z574 68),Z2674,(R (R Z4776 u78 78) u109 109),(R u68 Z574 68)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u57 Z2948 57),(R Z5365 u109 109),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u32 Z1516 32),Z3633,(R (R Z6847 u64 64) u128 128),(R u32 Z1516 32)⟩⟩,⟨⟨(R Z249 u22 22),(R Z2157 u46 46),(R Z4283 u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128)⟩,⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R u53 Z2732 53),(R (R Z4839 u78 78) u106 106),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1158,(R (R Z3180 u61 61) u64 64),(R Z5414 u127 127),Z1158⟩,⟨Z1736,Z3739,Z7071,Z1736⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z4570 u106 106) u115 115),(R u4 Z352 4)⟩,⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R u117 Z2782 117),(R (R (R Z4868 u78 78) u107 107) u109 109),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1296,Z3351,(R (R (R Z5765 u106 106) u109 109) u124 124),Z1296⟩,⟨(R u4 Z1838 4),Z3841,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z1838 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11454 ok11454)
