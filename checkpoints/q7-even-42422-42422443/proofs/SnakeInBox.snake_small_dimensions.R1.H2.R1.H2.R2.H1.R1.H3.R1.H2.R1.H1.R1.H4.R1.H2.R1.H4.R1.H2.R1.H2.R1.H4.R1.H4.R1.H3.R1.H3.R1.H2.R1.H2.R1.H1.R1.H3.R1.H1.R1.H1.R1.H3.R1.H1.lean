import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1153049059767681072) (lf 90117)) (node (lf 15637815465) (lf 13825065014) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 7600977394952135344186) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022420480512458788) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 14630649946) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461164236816) (lf 8486529206778466173004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056419) (lf 1044959920871243838) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 126452897726518) (lf 14161207443) (lf 14161207443)) (node (lf 12416614552) (lf 963864885774172204) (lf 12416614552) (lf 12416614552)) (node (lf 9224371956382669815962) (lf 9371954915616207143002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 7305658328797149446158) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1548449) (lf 119854821228549) (lf 1548449) (lf 1548449)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1022407284896333838) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 1153011675298037792) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3457381) (lf 140751985377336) (lf 1597575)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 1026922976333430842) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 1022439172344627238) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 14630838362) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837768498751226002) (lf 15436021862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 9298122896727891165262) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 140751447810128) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 102263641997370) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 918833285130797108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 1035951067114553440) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 140751985033230) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1135032459349426276) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1026922976333217846) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1022407285298987028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 1153024869437767712) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3457393) (lf 140751985426494) (lf 122887)) (node (lf 130304812916909) (lf 138552156323916) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 981886981401952314) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 846777893270290488) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 837764097616855084) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907479) (lf 1035947767908483156) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072827) (lf 1153002877862707212) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1144026464598868044) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 837768494254080052) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479630) (lf 1144040757645934694) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293455) (lf 1153030366190682132) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 1144052852877934716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 8053751862) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1022421579084578838) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 7231952429390097743908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3539321) (lf 140751985573968) (lf 1253511)) (node (lf 16040468623) (lf 15435874388) (lf 16040468623) (lf 16040468623)) (node (lf 8781587041621250719886) (lf 8043708269816829296716) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 936852083230507068) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 918833288956182580) (lf 11879587985) (lf 11879587985)) (node (lf 93694038668630720082395158) (lf 8043699245025388494892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 8486484176279750525014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975096895) (lf 8191291194421656813580) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 981886983751221386) (lf 138547525812308) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17047216314) (lf 98963563380788) (lf 17047216314) (lf 17047216314)) (node (lf 17248821465) (lf 828739303894351884) (lf 17248821465) (lf 17248821465)) (node (lf 3244315) (lf 8191291199919214952470) (lf 3244315) (lf 3244315))) (node (node (lf 3825541159) (lf 12080037940) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1026943867054456886) (lf 14564270279) (lf 14564270279)) (node (lf 128108407095464) (lf 1022418281220735008) (lf 128108407095464) (lf 128108407095464)) (node (lf 3359055) (lf 6936804530807277813808) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 972880885953560632) (lf 155659)) (node (lf 3959775267) (lf 15033172022) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 918836586081779770) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 1022431475628900388) (lf 1958091) (lf 1958091))) (node (node (lf 2885902347) (lf 12080701492) (lf 2885902347) (lf 2885902347)) (node (lf 97318323159184) (lf 125359358771296) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085573265) (lf 1035940072535146572) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 1022431477776384068) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 8053506055) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 981879284283686956) (lf 1531963) (lf 1531963)) (node (lf 2072795) (lf 1035947768579670106) (lf 2072795) (lf 2072795)) (node (lf 17249059068) (lf 6936804512115580141582) (lf 17249059068) (lf 17249059068))) (node (node (lf 1548429) (lf 1026943869403299936) (lf 1548429) (lf 1548429)) (node (lf 13624729795) (lf 1035926877858742324) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 846754801915494414) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 7010555469509138186272) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3424615) (lf 972881985733640252) (lf 1597587)) (node (lf 33538124849165) (lf 12483231802) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432139) (lf 8043744288718243676218) (lf 14027432139) (lf 14027432139)) (node (lf 8389500973) (lf 846773493613166640) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 1089656) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286629) (lf 16912449648) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 9298140911126400680014) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 127558584303720) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1008905279020384308) (lf 1548349) (lf 1548349)) (node (lf 12913288357932668993614) (lf 9372081019704308629600) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260681) (lf 5903633724897170210836) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 126452897874022) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 927853678659469366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1022420479438716948) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1171591) (lf 3391859) (lf 1153035866970128452) (lf 1171591)) (node (lf 6936768500368374268044) (lf 119860592590926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 8486511182484352008250) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 124809066774584) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 981879285827190828) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 981879282806997036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110882003) (lf 1035953265466703956) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 1035941173053407310) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 8043699249423435006004) (lf 16980091067) (lf 16980091067)) (node (lf 193520556818464) (lf 138546787582064) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227925) (lf 1153049057888632852) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1035945568885194806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 140752723296278) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 1153035864822644772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 3391869) (lf 140752388292702) (lf 1253509)) (node (lf 12819161231) (lf 17046683732) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 927853681478058060) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 999902478013808700) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 98964972896308) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 918828890037256236) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 9298167937122211463254) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902398014) (lf 1153049057351761932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319067) (lf 1026938371710943318) (lf 1319067) (lf 1319067)) (node (lf 4228325425) (lf 8265105214304626065460) (lf 4228325425) (lf 4228325425)) (node (lf 17248821409) (lf 1022421578413490188) (lf 17248821409) (lf 17248821409)) (node (lf 3211553) (lf 8560289131788860375062) (lf 3211553) (lf 3211553))) (node (node (lf 7046766629) (lf 12080283700) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1035953265466703926) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1022424878290599968) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 8560118009296671146032) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 1153025970560024632) (lf 548883)) (node (lf 11611234467) (lf 983094) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 927843783457488954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056363) (lf 140752723410980) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 1105974) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 138553498501216) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1144026463994773580) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549813) (lf 140752723673156) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981044251920580612) (lf 139646903238710) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 1008900882047959084) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499271372) (lf 1135026961187209306) (lf 138553499271372) (lf 138553499271372)) (node (lf 17249042656) (lf 7674737325460087685134) (lf 17249042656) (lf 17249042656))) (node (node (lf 6509830161) (lf 1144037459580928096) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 1144013269855305780) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022425976594284558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 7010591498306157215776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3359083) (lf 972891881338437692) (lf 172037)) (node (lf 90673421238057828838834188) (lf 13690896460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 963872582355566650) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 124809066709040) (lf 15906676909) (lf 15906676909))) (node (node (lf 1215980696489771014) (lf 16912449543) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11363464596172608782372) (lf 139654889193596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 186922681647172) (lf 1026933972255146062) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 1044959923018727518) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214797333) (lf 981896878013235276) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 98964100005940) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 9371981942711529554020) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 138547525812336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1035940071326974006) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 124809066479636) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139271) (lf 3539315) (lf 1153035867104346182) (lf 139271)) (node (lf 8707709974640019669132) (lf 13825343566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 1026922977138868282) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958095) (lf 140752723574840) (lf 1958095) (lf 1958095))) (node (node (lf 5436219409) (lf 94566926450732) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 1144008871808253996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 126451354222676) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065690684) (lf 6936804511016068513804) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1270046982567772170) (lf 1144027564110495822) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091053) (lf 9298077846437966217268) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 1022395190134030348) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391))) (node (node (lf 10847144912192706764806) (lf 119858310889516) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4899528773) (lf 1144031961552699446) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1022420479841370138) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 1153018272770555942) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 1071961176731369614) (lf 126458199326806) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 9298122895628379537484) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 140750105632828) (lf 2056437) (lf 2056437))) (node (node (lf 3422740499) (lf 1144013270459334708) (lf 3422740499) (lf 3422740499)) (node (lf 8120639543) (lf 927836088755142700) (lf 8120639543) (lf 8120639543)) (node (lf 123159866572952) (lf 9298194958719975735382) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358953151) (lf 8191029986742780477454) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684845197) (lf 117656804786262) (lf 12684845197) (lf 12684845197)) (node (lf 4094107681) (lf 8486484157588052852788) (lf 4094107681) (lf 4094107681)) (node (lf 141302345375905) (lf 124809066414092) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359011) (lf 1153022670011826202) (lf 3359011) (lf 3359011))) (node (node (lf 11342766245) (lf 125356405981236) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 126451354222646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909355) (lf 1022439171941974048) (lf 909355) (lf 909355)) (node (lf 3424597) (lf 1153024870511509552) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 972891881070002232) (lf 1335429)) (node (lf 1400971) (lf 113262180548666) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 927843785336537146) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1022421580158320678) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 13825531982) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 15301804132) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 113257751412814) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1044959921408114758) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1144008871808729132) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 8191291195521168441358) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 125353251962980) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 102260219002934) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 140752723230734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 1153022670414479392) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3285391) (lf 140751985410108) (lf 1220741)) (node (lf 95119232770189) (lf 125358016593996) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 8265123232001670463546) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 140749300523056) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 810742494416699397) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740197) (lf 8043591158634331406380) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1135020364117442638) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 5903597691702104670220) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 112159112495180) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 7896044232040197341236) (lf 8389107765) (lf 8389107765)) (node (lf 140202699612367) (lf 1135032458745413732) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 972878684514353172) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 138547391594616) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 981897974504865846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1022408384944848918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 1153049058693939232) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598041) (lf 3424633) (lf 8560289158177139441734) (lf 598041)) (node (lf 12819243175) (lf 14362001492) (lf 12819243175) (lf 12819243175)) (node (lf 122609439662223) (lf 1135009369001164858) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992432) (lf 1022421581634715708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 837764096744439852) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 139646433362004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050861) (lf 1153022669072302092) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627475) (lf 8926396500) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 8486430114392524308532) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 1022405085738827788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 1153024868766679062) (lf 3293463) (lf 3293463))) (node (node (lf 1035920284480454790) (lf 11543642156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 119854284357686) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 1022407286104293408) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391821) (lf 8191291208715307974694) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 3288703017) (lf 139652339056726) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192721) (lf 9371927886321861476428) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056439) (lf 1022424880303865918) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 113258757996598) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 1144008871808499756) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844702937114) (lf 8486511200076538052698) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203773386943) (lf 7674566188674247294990) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684894357) (lf 1008926172358901850) (lf 12684894357) (lf 12684894357)) (node (lf 1441185969646010400) (lf 8412724202890844700724) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 843875) (lf 140754333827084) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 1153030366593335322) (lf 3227941) (lf 3227941))) (node (node (lf 11879653541) (lf 138550545711156) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 138546787516470) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443)) (node (lf 3408215) (lf 8560226095687728234544) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7010609525898806263864) (lf 155653)) (node (lf 15637881001) (lf 688182) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 8043699252721969889338) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 1022421580024102948) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 11543085061) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 14630715482) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858317001) (lf 1026932872743518284) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 140752723623998) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 8926396470) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 963864886311043116) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101288653) (lf 1026940569324912730) (lf 15101288653) (lf 15101288653)) (node (lf 9408965512754617893054) (lf 7674593210272011567118) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684796045) (lf 119855828107354) (lf 12684796045) (lf 12684796045)) (node (lf 13356277955) (lf 1026919678603984948) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022408384407977998) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 1153012774809681952) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3506533) (lf 1153043562746331192) (lf 1204363)) (node (lf 33538393350181) (lf 125356808634426) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 102262635135034) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 1044959919260631078) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 15301910628) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8265123242996786741326) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 140752723771472) (lf 8523800631) (lf 8523800631))) (node (node (lf 83573018345606) (lf 102263507845178) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150619963546) (lf 927840484519755828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 1035951067651424352) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 8560289127390813863950) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 1144039658604183652) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 102262098051126) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1022408384810631188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178809) (lf 7674701306558673305632) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3482023) (lf 7674737355146901635140) (lf 188423)) (node (lf 130304007577741) (lf 139651667968076) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 9298140900131284402234) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 1022421581366280248) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 837764097751072812) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 9371756731943835041836) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 1135026961187029076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089211) (lf 1153003977374351372) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 113258758045774) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 9297996781644673400884) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1135033558257041510) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 1153035863748902932) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 98967589650476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 139646433132598) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 1022424877619511318) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 1153022670682914852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3187075) (lf 8560289163674697580624) (lf 1384583)) (node (lf 12819194023) (lf 917588) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 8412643151291691417676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 1022431477239513148) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 98964972666932) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 8265060173910305767468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 981902374027870294) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826438225983) (lf 1153035863212032012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797013) (lf 139646903238740) (lf 10805797013) (lf 10805797013)) (node (lf 4228358201) (lf 98964100251700) (lf 4228358201) (lf 4228358201)) (node (lf 15101272225) (lf 1022418279878557708) (lf 15101272225) (lf 15101272225)) (node (lf 3277083) (lf 1153035863883120662) (lf 3277083) (lf 3277083))) (node (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 123152819290166) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 846764697520144416) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 7010591507102250238000) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 8191201146618365050936) (lf 286731)) (node (lf 3959775243) (lf 15301640246) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 918836586618650682) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 124809066610724) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 442373) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9298194953222417596492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1728691) (lf 124809066872900) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 9060679734) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638710399003) (lf 981879284820557868) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843405) (lf 1035947769116541018) (lf 1843405) (lf 1843405)) (node (lf 141304291885280) (lf 1153022669206519822) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 846764701211852940) (lf 123154362925152) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161600707) (lf 1035926878395613236) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206660) (lf 1022420479036063758) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375405) (lf 7674638256163890004000) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3457383) (lf 1153025970828460092) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 138550948364346) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 8265105217603160948794) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 1022420481317765168) (lf 7315497005) (lf 7315497005))) (node (node (lf 11611021453) (lf 1106040) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 17046683760) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 8412724217184495861838) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 17181638755) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 927853682484691020) (lf 1677910037) (lf 1677910037)) (node (lf 4094124085) (lf 1026919677798301748) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195727) (lf 1035953266137808996) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 1135033558995271782) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 963882476215304246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1022421578950361108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 8191246169420499304480) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3424627) (lf 972891882009526342) (lf 1237127)) (node (lf 8707709976289488486564) (lf 123159127523406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1008908578629353530) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 118759604838456) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1008900880973873196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 125351842578516) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915598884972) (lf 1153009474932572172) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269787) (lf 113258758275150) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457250336) (lf 1144052852273938544) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 1153006177068728342) (lf 3277077) (lf 3277077))) (node (node (lf 10846928731713944436742) (lf 113261241024556) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486466157489772093574) (lf 117655261069366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 1022405086678351898) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 1153043561404153892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 3416479) (lf 140753059381352) (lf 1384581)) (node (lf 855780697633505422) (lf 119861129461846) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 9298086866831360507980) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 1022439173821022268) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 98964972961844) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 9371864818334892130348) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687640) (lf 8486529212276024311894) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544365527102) (lf 1153002877996924942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094669) (lf 1026938371845161046) (lf 10403094669) (lf 10403094669)) (node (lf 4228325409) (lf 963869283820683316) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441489) (lf 1022424876948422668) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244321) (lf 1153049058022850582) (lf 3244321) (lf 3244321))) (node (node (lf 3825606697) (lf 117659824472116) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 125351842578486) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1022425977802244128) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 1153022671488221232) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 972885284000137272) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 16912449590) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1022418281623388198) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 12483338298) (lf 13624254603) (lf 13624254603)) (node (lf 3691405347) (lf 139653010145376) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322158224) (lf 1144026463994839116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443547829) (lf 1022431477910601798) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 139646432886791) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 9298167914032467279916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1144034160576168026) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 972886380693209102) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455625232) (lf 1144037459715145824) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 46734412128323) (lf 9372080995515052818484) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074085041039229124) (lf 1022431474152505358) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 7231952427191074488352) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3391851) (lf 8191291220809935880252) (lf 303109)) (node (lf 90673421238059478307602444) (lf 117661435084876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906513101) (lf 963872582892437562) (lf 15906513101) (lf 15906513101)) (node (lf 16980484301) (lf 1044959919931719728) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593089371192508422) (lf 16912539772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363464596172608782356) (lf 6862999537914772619308) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 186922681647124) (lf 1026933972792016974) (lf 186922681647124) (lf 186922681647124)) (node (lf 1693419988264484920) (lf 140752723886174) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3825410069) (lf 1026932874152804428) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1144013269854765108) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 125352379547748) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 1153009475469443092) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 139646433361925) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 112158239719478) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1044959918052671508) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 1153035864554209312) (lf 3375425) (lf 3375425)))) (node (node (node (lf 204817) (lf 3252619) (lf 999917877820375110) (lf 204817)) (node (lf 8707709976289488437388) (lf 13825409102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 1026922977675739194) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 140749837393976) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 94567060668460) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930803) (lf 837764094328520748) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804250415255) (lf 126451891093588) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 7231952416195958210572) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1270064574753816586) (lf 117656804573268) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1135011022429913260) (lf 9371864822732938641460) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321425) (lf 1022398488668962828) (lf 15101321425) (lf 15101321425)) (node (lf 3211543) (lf 8191102048734865047574) (lf 3211543) (lf 3211543))) (node (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416071) (lf 1008926169741606966) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 1022424877887946778) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293511) (lf 8560118003799113007142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 1071961176731336846) (lf 14362214486) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 8412697194487219961932) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 140752723607612) (lf 2007267) (lf 2007267))) (node (node (lf 3422773267) (lf 102263507337270) (lf 3422773267) (lf 3422773267)) (node (lf 3825639465) (lf 963864884029325356) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 1135024762163953750) (lf 1794139) (lf 1794139)) (node (lf 141304358887647) (lf 1153003977508569102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269901) (lf 117656804851798) (lf 1269901) (lf 1269901)) (node (lf 4094042145) (lf 981883682330198068) (lf 4094042145) (lf 4094042145)) (node (lf 9445746397715736690848) (lf 1022439170599796748) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424547) (lf 972880883940294682) (lf 3424547) (lf 3424547))) (node (node (lf 11879653543) (lf 126455917625396) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 126451891093558) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 1044959918857977888) (lf 811083) (lf 811083)) (node (lf 3473749) (lf 1153025970023153712) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 8191291218610912624696) (lf 1138823)) (node (lf 12550758563) (lf 12482936890) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 927843785873408058) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389533805) (lf 1022424878693253158) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 1089620) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 138553766936676) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8043744299713359953998) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 140752723689542) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632912558071889926) (lf 1008908580038639674) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124557991190806554) (lf 1144008871808794668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 1026943867859796064) (lf 53332690001999) (lf 53332690001999)) (node (lf 3416479) (lf 8560226076996030562318) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 125351842578439) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 963872580610506806) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 140754333843470) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7010609512704666730528) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1153043563014766652) (lf 1351813)) (node (lf 103915728511141) (lf 126457528238156) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 8412697184591615311930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 140754334122032) (lf 7584211047) (lf 7584211047))) (node (node (lf 927820697673220230) (lf 810742499852582956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 8264952087519248678956) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470535) (lf 9372081009808703979598) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 112159246712908) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 8043618184630142189620) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579599) (lf 1144039658134372452) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211535) (lf 1153022669609173012) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 138547525812344) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 1008919572671742006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1022413882503069718) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 6936768495413189017636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598057) (lf 3449251) (lf 1153043563685855302) (lf 598057)) (node (lf 11879637135) (lf 14630469716) (lf 11879637135) (lf 11879637135)) (node (lf 131406606491791) (lf 1144016568390123578) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510795824) (lf 882808887701962812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 1144008872412823596) (lf 10805715085) (lf 10805715085)) (node (lf 65425170178103) (lf 9297996777246626889772) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571222) (lf 139646433427540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050813) (lf 1153024868095590412) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627467) (lf 8926462036) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 927840486801653812) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 1022407284762116108) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231))) (node (node (lf 1384489) (lf 11543707692) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 119854821228598) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 1022408385615937568) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440973) (lf 1153035864956862502) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702993) (lf 123159932829786) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 8412724216084984234060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 1022425979815510078) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 8926167094) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 8043744281021662281772) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 1008926170815397978) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 8191075022739054264334) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319061) (lf 1026940570734198874) (lf 1319061) (lf 1319061)) (node (lf 1441185969645944864) (lf 1008905280094470196) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811075) (lf 1022398488803180558) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 1153035864151556122) (lf 3260709) (lf 3260709))) (node (node (lf 12416524453) (lf 139650057355316) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 139646433361974) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1022413883442593828) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424599) (lf 1153035865627951152) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 7231970454783723536440) (lf 90119)) (node (lf 1400875) (lf 14362001462) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8265060181606887161914) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1022424878559035428) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 11543085063) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 138553095848026) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573325) (lf 1026932873280389196) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 140754334236734) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 9060614198) (lf 14161240211) (lf 14161240211)) (node (lf 12416516248) (lf 8265123224305089069100) (lf 12416516248) (lf 12416516248)) (node (lf 1843419) (lf 1026940569861783642) (lf 1843419) (lf 1843419)) (node (lf 141304359002337) (lf 1153012773601722382) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1220749) (lf 1135026961925505114) (lf 1220749) (lf 1220749)) (node (lf 13624713411) (lf 1026919679140855860) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 6789194540624220913696) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1153049060304551992) (lf 1335435)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 1135009369000935482) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 140752723427366) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661834773) (lf 139653412798566) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 981897975981359182) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 140754334384208) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 98961684086836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 123153356292192) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 1153043559927758862) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 1144039658738401380) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 102262634922038) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1022418280415428628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 1153025968949411872) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3506545) (lf 8560181070686570725444) (lf 319495)) (node (lf 103915460010125) (lf 13825114190) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 9371927876426256826426) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 1022424879901212728) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 927836090298646572) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 918828887084285996) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 1144034160575987796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056411) (lf 6493974566855176880140) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 963883579015348302) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 9371783757939645825076) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 1144040757646000230) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 140751985082388) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 11543167020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 981902372551442486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 124809066496022) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 972880884611383332) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3219847) (lf 1153043564356943952) (lf 1646727)) (node (lf 11476983951) (lf 983124) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 8486430127586663841868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 118759873077308) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1026919677798285317) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 8412634126500250615852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 981902374564741206) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544902529118) (lf 140751985016844) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797005) (lf 139647037456468) (lf 10805797005) (lf 10805797005)) (node (lf 4228358193) (lf 1135006070466052148) (lf 4228358193) (lf 4228358193)) (node (lf 17248821457) (lf 846753702403866636) (lf 17248821457) (lf 17248821457)) (node (lf 3293467) (lf 1044953870872936470) (lf 3293467) (lf 3293467))) (node (node (lf 3288670245) (lf 112162266251316) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1135030259721961526) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 1022420480244023328) (lf 893027) (lf 893027)) (node (lf 3178833) (lf 7231952435987167510576) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 1153024871048380472) (lf 548875)) (node (lf 10994520700901422022666) (lf 15435874358) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698504387) (lf 9298077849736501100602) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1022439172210409508) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 1089590) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 15033303136) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 9371981929517390020684) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224480056518695862450) (lf 1022439174357893188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801155093) (lf 138547391594550) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 9371927868729675431980) (lf 33539064422427) (lf 33539064422427)) (node (lf 2072801) (lf 9298194960918998990938) (lf 2072801) (lf 2072801)) (node (lf 141304291885280) (lf 1153024868229808142) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1318945) (lf 1135030260326170720) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 98964100481076) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206628) (lf 1022421578547707918) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440941) (lf 1153018272367902752) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 1153029269363392572) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 139650460008506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 8412679170193105797178) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 1022424879364341808) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758734477) (lf 16912449541) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 16912449656) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1008919574282502222) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783959) (lf 17181728984) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 112159246417996) (lf 2214797335) (lf 2214797335)) (node (lf 4094124077) (lf 1035926877187260468) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862875) (lf 1035953266674679908) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326217) (lf 1153003977911222292) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 1144040758250029158) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 981896874993221686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1022424877485293588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 1153030366995988512) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3473779) (lf 8191291226307494019142) (lf 1368199)) (node (lf 8707655931444491223180) (lf 125358150811726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 9298167921729048674362) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718415) (lf 1044959920468590648) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 94566926385196) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 1035922479140749356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 125352379449428) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065690684) (lf 7674638245168773726220) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738707987) (lf 113258758340686) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971885) (lf 8412634130898297126964) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457250336) (lf 138001326563388) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293461) (lf 6789122477532624715798) (lf 3293461) (lf 3293461))) (node (node (lf 10847144904496058220550) (lf 11543412780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 117655797940278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 1022418280818081818) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 6789194543922755797030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1153049062854688862) (lf 1646725)) (node (lf 1071961176731369638) (lf 123159664394326) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434573) (lf 1008918473160163404) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651140118577370775602) (lf 1044938474623098940) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3422724115) (lf 1135006071070359604) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 8043708252224643252268) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374549144) (lf 1026938370838528086) (lf 119311374549144) (lf 119311374549144)) (node (lf 115457101795695841518534718) (lf 7305586271203111387150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684845205) (lf 1035945570965700694) (lf 12684845205) (lf 12684845205)) (node (lf 4228259873) (lf 8265123228703135580212) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 1022425976460066828) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277089) (lf 1153009475872096282) (lf 3277089) (lf 3277089))) (node (node (lf 7046832169) (lf 119858847760436) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 125352379449398) (lf 15638077641) (lf 15638077641)) (node (lf 1007727) (lf 1022431475360464928) (lf 1007727) (lf 1007727)) (node (lf 3375445) (lf 7674692308155511570480) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1153029269094957112) (lf 1138821)) (node (lf 11611234443) (lf 17046683702) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 8265069188806141919290) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 846767996055027750) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 12483354682) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 9372081008709192351820) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 124809066889286) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 139647037456438) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 9371954890327439704108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034775) (lf 1144034160576233562) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 8560181040999756775438) (lf 3195139) (lf 3195139))) (node (node (lf 123156108083344) (lf 1035953267547095140) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042021443) (lf 918836583665713206) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 124809066430478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 7674674284960909033504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3457387) (lf 8560226102284798001212) (lf 565253)) (node (lf 103915728511147) (lf 119860458373196) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432077) (lf 9298122885732774887482) (lf 14027432077) (lf 14027432077)) (node (lf 16980484269) (lf 140749300326448) (lf 16980484269) (lf 16980484269))) (node (node (lf 1216014781417381894) (lf 17046741118) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11363464594523139899412) (lf 7527082324569524437036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531270608053633044) (lf 1035941172046774350) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161144) (lf 140754334498910) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 3825475609) (lf 1035940073541779532) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 7527109350565335220276) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099727) (lf 1135032458745348196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260685) (lf 1153012774004375572) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 139646433361927) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1144026463994478646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 140752723279892) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 140751985180704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 335889) (lf 3375481) (lf 1044953874094161990) (lf 335889)) (node (lf 12819243179) (lf 138552290541646) (lf 12819243179) (lf 12819243179)) (node (lf 113813078204559) (lf 9298185936127558189114) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 140754334187576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 1135001673023848492) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 8043618180232095678508) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 1144040757645852756) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598770236) (lf 7305739392490930634764) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1270064576834265106) (lf 125353251864660) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 8043708256622689763380) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1022399588180606988) (lf 17248821471) (lf 17248821471)) (node (lf 3227927) (lf 1153018271696814102) (lf 3227927) (lf 3227927))) (node (node (lf 15503532199) (lf 125355869110316) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1026940568519524406) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 124809066528794) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342663) (lf 1153024869840420902) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 1071961176328683662) (lf 14362280022) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418129) (lf 981896876469731404) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 140750105829436) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 94565516869676) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002698) (lf 1144031961552978006) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887615) (lf 1153006176531857422) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1548443) (lf 1144031962157006934) (lf 1548443) (lf 1548443)) (node (lf 3825606689) (lf 981883682867068980) (lf 3825606689) (lf 3825606689)) (node (lf 1859683) (lf 1044959917515800588) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 1153024869035114522) (lf 3178789) (lf 3178789))) (node (node (lf 12416524455) (lf 12080513076) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1144040757645852726) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 140752723378208) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 1153029268558086192) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1153035866164822072) (lf 1204359)) (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 9298086856935755857978) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1022425978204897318) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 1106004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 8412679181188222074958) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 124809066971216) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777027746147745798) (lf 1008908580172857402) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911276699) (lf 9372080991117006307372) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1026943868396666976) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 1153035863346249742) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 125353386180708) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 981886979388424246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127239) (lf 1022399588717477908) (lf 65427989127239) (lf 65427989127239)) (node (lf 3359031) (lf 7674692299359418548256) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1153049060572987452) (lf 1613957)) (node (lf 97318390243469) (lf 13691125836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8486484160886587736122) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 846777891659677752) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 94566925910060) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 8486313016404165951532) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470487) (lf 1008923970718318676) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007707) (lf 1152999579327774732) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1135019265209892940) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008928926708973774) (lf 9372081021903331885156) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244303) (lf 1153024868632461332) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 139646903238776) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 113257751363638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 846759199962005526) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 1153018272636338212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 1153049061244076102) (lf 79791760605869320014184452)) (node (lf 12819243151) (lf 15033172052) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 1144016568390189114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488242360368) (lf 1022424880169648188) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 98964972421172) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 9371783753541599313964) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 8265123247394833252438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 1153025967607234572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111115) (lf 9060679764) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705591) (lf 927840487338524724) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 1022408384273760268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1135026961187029046) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1022413883174158368) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 140751985229862) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 125358956118106) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 1008918474770874444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 1022431477373730878) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 123154362794038) (lf 10403111059) (lf 10403111059)) (node (lf 94300641405253634983526424) (lf 8265105209906579554348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 1008926171352268890) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106302) (lf 1153009475066789902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894349) (lf 1035947770123173978) (lf 12684894349) (lf 12684894349)) (node (lf 1441185969377509408) (lf 9298167918430513791028) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 811043) (lf 1022399588314824718) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 140751985131546) (lf 3309861) (lf 3309861))) (node (node (lf 15637749925) (lf 12482723894) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 139646433427510) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 1022418281489170468) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 140751985311792) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 7674692312553558081592) (lf 155655)) (node (lf 3959791659) (lf 14630469686) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 8412634134196832010298) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1022425978070679588) (lf 1958115) (lf 1958115))) (node (node (lf 2885804043) (lf 11543830572) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 139652607492186) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 1035940071998275660) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 1022425980218163268) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 8926462006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 8412697176895033917484) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794253) (lf 9371972930014716657754) (lf 1794253) (lf 1794253)) (node (lf 141304291885280) (lf 1153018271159943182) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1548437) (lf 1144034161180262490) (lf 1548437) (lf 1548437)) (node (lf 14161584323) (lf 9298185932829023305780) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1022418280012775438) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6936768493214165762080) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3408231) (lf 7674701321951836094524) (lf 1597579)) (node (lf 33538393350157) (lf 12483166266) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 1144016568389894202) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1022418282294476848) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270329483268) (lf 1106032) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 29140480991253) (lf 983152) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 981897976518230094) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 124809469689950) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956486) (lf 1135009369739460666) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227823600260169882) (lf 981883680853508148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 1135030259722092640) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 1153049057485979662) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 126452897808486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 1144016568389681206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 846758100450377748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 1153029267484344352) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3359091) (lf 8560226106682844512324) (lf 581639)) (node (lf 130303739076749) (lf 117661569302606) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 8412724206189379584058) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 118759604641848) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 94566926155820) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 94563637575724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 1035951066443415636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056379) (lf 6789122472035066576908) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 1008919575289135182) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021037) (lf 7600977391653600460852) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818512) (lf 9372081023002843512934) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195157) (lf 1153043560330412052) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855876) (lf 102266124582956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 1008923970718318646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1044959918186889238) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293509) (lf 1153024869706203172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187973) (lf 3375485) (lf 1153049061915164752) (lf 1187973)) (node (lf 12819193999) (lf 16912449620) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 927853680941187148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 124809066807356) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1026919680013271092) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 918828889500385324) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 9298140915524447191126) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902529086) (lf 1153043559793541132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684894363) (lf 1008923973335646294) (lf 12684894363) (lf 12684894363)) (node (lf 4228358177) (lf 1144013269855010868) (lf 4228358177) (lf 4228358177)) (node (lf 15101206689) (lf 1022420478901846028) (lf 15101206689) (lf 15101206689)) (node (lf 3178785) (lf 140751985098774) (lf 3178785) (lf 3178785))) (node (node (lf 3825541157) (lf 113261777895476) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1144037459110920246) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 1022421579755667488) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 7674674293757002055728) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 7674701319752812838968) (lf 286739)) (node (lf 1417387) (lf 917558) (lf 1417387) (lf 1417387)) (node (lf 14698504331) (lf 9371864826031473524794) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1044959919126413348) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 442375) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 15033368672) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 112158240014412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 1044959921273897028) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 138547525812278) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576115739) (lf 8412724198492798189612) (lf 34638576115739) (lf 34638576115739)) (node (lf 2072781) (lf 119854821408858) (lf 2072781) (lf 2072781)) (node (lf 17249059040) (lf 1153029266276384782) (lf 17249059040) (lf 17249059040))) (node (node (lf 6509830169) (lf 1135030260460388448) (lf 6509830169) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 1144013269855240244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568224772871192612) (lf 1022424877082640398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457325) (lf 6936804522011184791584) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106501) (lf 3309929) (lf 1153030368875036732) (lf 106501)) (node (lf 90673421238059478307651596) (lf 113263388508236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432133) (lf 8486466146488078221370) (lf 14027432133) (lf 14027432133)) (node (lf 15906676941) (lf 1022431476434206768) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 16912523388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 17046683768) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 9298167932724164952142) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 17181638779) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 963882479503720524) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 98963563135028) (lf 8389107771) (lf 8389107771)) (node (lf 123710025162959) (lf 9298194966416557129828) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178765) (lf 1153006176934510612) (lf 3178765) (lf 3178765))) (node (node (lf 88253503491431971867082756) (lf 138547391594608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 1026932871938015286) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 1022431474555158548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8191291205416773091360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3506547) (lf 8560226107782356140102) (lf 1630343)) (node (lf 8707709976289488486540) (lf 126457662455886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 9371954898024021098554) (lf 114912858267791) (lf 114912858267791)) (node (lf 2089199) (lf 140749837197368) (lf 2089199) (lf 2089199))) (node (node (lf 5436088337) (lf 94567060602924) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 94566053494828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1144039658134208596) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915598884924) (lf 1153018271025725452) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 50031738707979) (lf 1135020364855738446) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 918833287546896436) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 127558583541864) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326229) (lf 1153009475603660822) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 117659287601196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1135024762163740726) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 846761398985261082) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 8560081975002093977638) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 1071953479747289230) (lf 125358687682646) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 8412679180088710447180) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 1044959920737026108) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 8265069181109560524844) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905540248) (lf 1035945570093285462) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953199) (lf 7674521152677973508110) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269909) (lf 1035945571099918422) (lf 1269909) (lf 1269909)) (node (lf 4094107697) (lf 8412697181293080428596) (lf 4094107697) (lf 4094107697)) (node (lf 141302345441441) (lf 1022431474018287628) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326241) (lf 1153018271965249562) (lf 3326241) (lf 3326241))) (node (node (lf 7046897705) (lf 123157382692916) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1144039658134208566) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 124809066577952) (lf 909387) (lf 909387)) (node (lf 3391829) (lf 972880885416689712) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1153030368606601272) (lf 1204357)) (node (lf 1532075) (lf 112162668904506) (lf 1532075) (lf 1532075)) (node (lf 59928820162629) (lf 8412643141396086767674) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1022420480646676518) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 13691314252) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 15301738596) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1008919572671791182) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 1022439174492110918) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 9298194935630231552044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034767) (lf 9372081016405773746266) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 1153030365788028942) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 927843783054671926) (lf 46734412161093) (lf 46734412161093)) (node (lf 8707908163813707907236) (lf 1044959917650018318) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 972878685319659552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3506539) (lf 1153035866433257532) (lf 1155205)) (node (lf 97318390292621) (lf 123158993305676) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 9371909862027747311674) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 140752723509296) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892722831) (lf 17046757502) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447603) (lf 810742496564248620) (lf 103916265447603) (lf 103916265447603)) (node (lf 186922681532436) (lf 113257751642190) (lf 186922681532436) (lf 186922681532436)) (node (lf 206716307046456) (lf 140753059471464) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 10268893333) (lf 112159112429644) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 837768492375031860) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612375) (lf 1144039658134306916) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 1153018271562596372) (lf 3326221) (lf 3326221))) (node (node (lf 125905692565667) (lf 139647037456496) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 963883575726948406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1022405086409916438) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 1153043561135718432) (lf 3440961) (lf 3440961)))) (node (node (node (lf 598033) (lf 3408249) (lf 140751985492038) (lf 598033)) (node (lf 11879669903) (lf 139651802185806) (lf 11879669903) (lf 11879669903)) (node (lf 122609439694991) (lf 9371972912422530613306) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510992464) (lf 855787289937690684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 1135001673158066220) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 8264979109117012951084) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 8053981268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050869) (lf 8560117989505461846028) (lf 17249050869) (lf 17249050869))) (node (node (lf 1270064576834265098) (lf 126452897726548) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 8265069185507607035956) (lf 4228341815) (lf 4228341815)) (node (lf 15101321377) (lf 1022401787203895308) (lf 15101321377) (lf 15101321377)) (node (lf 3277079) (lf 1153022669743390742) (lf 3277079) (lf 3277079))) (node (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1035947767908483126) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 1044959918455324698) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375437) (lf 1153030367398641702) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 981896877006602316) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 140754334220348) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 112159112134710) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 94566053740588) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002650) (lf 8412724223781565628506) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358756543) (lf 7305631307199385174030) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805747853) (lf 1008926172224684122) (lf 10805747853) (lf 10805747853)) (node (lf 1441185969646010416) (lf 9371927873127721943092) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 140752723214348) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 1153025968546758682) (lf 3195173) (lf 3195173))) (node (node (lf 15637749927) (lf 12080578612) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 8053981238) (lf 6107537483) (lf 6107537483)) (node (lf 1007659) (lf 140754333990944) (lf 1007659) (lf 1007659)) (node (lf 3359063) (lf 1153030368069730352) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 999917876880851000) (lf 1335431)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 963872580610719802) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 124809066627110) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 14362402902) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 15435956326) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 8486466157483194499150) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 1044959922079203408) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 102263507779642) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029098) (lf 837768490630168628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 9298185957018279116896) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 999917874062278670) (lf 3547567) (lf 3547567))) (node (node (lf 87650737709102135901454371) (lf 125353386246244) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 1008908577555300406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 1022405086275698708) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408183) (lf 972880884342947872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3441009) (lf 8560226103384309628990) (lf 1105927)) (node (lf 103915728511117) (lf 13691191372) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 981886980865081402) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 1022420481854636088) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 94567060127788) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 810742498980167724) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 117655797940308) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 5903624713299868942348) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1135019265344110668) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 8412553066105004310580) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144037465621479638) (lf 1135033558256975974) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260687) (lf 1153025968144105492) (lf 3260687) (lf 3260687))) (node (node (lf 6641602578041397330052) (lf 1144052852743716988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1144027563506122806) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 1022420479572934678) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 6936804524210208047140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187975) (lf 3506553) (lf 999917878491463760) (lf 1187975)) (node (lf 16040583345) (lf 15301640276) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 9372080998813587701818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312604388730732592) (lf 891816086956720188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 837768495663366196) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 7600977387255553949740) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 8412697199984778100822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 1153030365653811212) (lf 2089087) (lf 2089087))) (node (node (lf 14698373275) (lf 138547391594580) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 1008905279020630068) (lf 17114325179) (lf 17114325179)) (node (lf 15101272273) (lf 1022413881831981068) (lf 15101272273) (lf 15101272273)) (node (lf 3195163) (lf 1153030366324899862) (lf 3195163) (lf 3195163))) (node (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1144034160575987766) (lf 14027399367) (lf 14027399367)) (node (lf 128108541313192) (lf 828750299010629664) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490125) (lf 1153043561538371622) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 126458467762266) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298454544) (lf 9298167931624653324364) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 124809066823742) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 125353251864630) (lf 12013723795) (lf 12013723795)) (node (lf 12416614568) (lf 8412679162496524402732) (lf 12416614568) (lf 12416614568)) (node (lf 14967070875) (lf 9298167939321234718810) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099733975230) (lf 1153011674090078222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319053) (lf 119855828041818) (lf 1319053) (lf 1319053)) (node (lf 1597507) (lf 9371954894725486215220) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1022405085873045518) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 1153049058291286042) (lf 3162407) (lf 3162407))) (node (node (lf 12416589993) (lf 13690830902) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1144052852273938486) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 846766896543399972) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 1153043562209460272) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p33000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46fe031801f038544de35c913690eb1b4440d47a58d7221d2390c7210f4946f631086cd8d721b328ddc7990f1f210c3c751b986b622f28dbcfc71e7a0ab480651b587f241c28d9c039007636a470082ad1c7d46c63ae81508d9f1ae436751af846a185286ac4a10a4613da43ac6cd21aa21d23f1c8430fc544de89b87a4a35b0a3c15842a185421a328d5c2b1104320844218798a353081c1969156a34f207c42d878ca34b0a3417482e2a13b427433651a3835a38028d0c1dd1c4546368c6805ca33f01748c680a6a33b42543d947ff8ffe21dc4078546a337436c20e51999086208205ac0410169465e32085a28e4f214c393805c8edf1fac0c987b10edd1f9e3f3805ca2e701748b981aea32b18842bb82cd059606a4194858d0d9a464e40f885b10d9464609d807a8ea3218c3a8517f828a45fa424c86b109219b2394c72900b946160c991850ea91d1e4328746a31f0174050918da3061c928c5c0e902391cc609e812282af055c398518985ca21ec3d0c85b0f41212e42d884b0cd91e564358794a30f1d9c39cc8630e714616429876aa30721943985181828e45fe070807aa2fb038c03d4b3f86720cbc59f517b8e6221943a9517980861d4c08e5177872212c28bac05d036245ce3bb87248e531ca408888390e951f9e39388530fcd45c602482748ef3214c3bc516f81b201ea837d06f06ed45b60a4807a89d713ac838516b83ca06ba8b4c0e3032a01dc2494833868a20ca8b3c29f053a100288bc6c30c9e445a3d7c7af0f7a20228b2c6c30d56191c37e51638d7e0d74891516181c2065289dd13b0df91fee42d87faa2bf039403d515d8f7a1eba415c8431055437e35f835d21bd21d643a87a50dcf1aec37386650625456e4088548a2b3425443351578d7e0d5c86f51558942145427a515381ca12548a8c0790511453e36386dd0cee0c7a3f0c8770fc1453634f86410dc9452e06b80baa2930ecc2d1514788e6152a8a2c5d9228707fc1835141832605443b3875d90c61d72867d0cf00b944fe25084c4a27b1b1c1af87008e431c843c5513b8cfe0c7a41ac63d0dc917ee41a85fa90d31ab437d44058d8e1a2c14e829f080a140238dc71b10d144e6236865aa1e31af431390f0a26f1c8443386cca26b085c30a5133829644c6363821706be193c381867f064d44be363821706be193c18f867f0e0544b610b8345225718dc056824ea25321dc3ff46eb8d761baa893c6450dd54496434886b0f69448e35186e8902f1ae443a88790e421c6c433880122451c7638e8816a24713e4275c5e70d95139e273807709d544863ff87211076196a26fc78b045d136626f867d09b1447e20584070059447635d86cb21ca446e35d869f0c821b9a88cc5810c920f0c35785aea1e70ffc87946d58c4e1b5288bc35f0df944560fb81f10b2920c639088310bf5444e2fd886710ee20c2403c71d100d4446313910f8a4a1aec36588670e421ffc43a9086a21b21ac400510b881e1016206802c88031014200802ca21311b421051078dca12462488800a20b026c1c681050059440e31b834521c1440613e8658a1ff16cc2d250fd8b06161401650fb90de1f7642187dca1f3196487bc86910d620f287ac6d1107543ce31b90bca1e321d439088670d9543be31e90ed8d761b9a875c27d0cb543a62bf868f0c5a1652873c0ad0499439686a88749053216c4144301860217ea871c5fb100a210c41a50e1815a094286fc29106251b9635d86e4a1bb13d421090db8ffe21dc3eb50d982920c1a416c7cb1059435e3ff90d590ee219a869c0f5022d434632590a2a19f20e439442d1807607c40d081c2858f0b1c33b82d0a19b1d1c0abc8650ed105560ab800902a903ee07d80f90d19432e14b831ea19319fc34584d6a18f00e40a0807aa18b169c1f190b0a18706840e050c1a17a18543628160a17f07cc0f8824aa17b1b1c1098614a17705241f790b6a17319241ff8614a15f083c8574247806e091c21b80aea163013485850b7809a07d403d50b58c9e0d82859c20f0c6e100c30a50b183b200ac1e450af8c9609ba856c04f07c601ea855cfb90caa3eca854c23f0511429e0b18167059d1dde4328776a14707c48514001801600040d78625036542960a28194a14701340d081d88f97218c3e550a18d8218b434786dca13f0fb403d46d3a13e1b4c43387210f4a211c18985f50cd9427e2f285e90cda0c4c84ec84b10b61ea284dc06f09d120de3ef85fb0e3a20da84cc4990985425e3288466a12b21dc3d25093a102151a248c71b10f1122e24580730921424623583f5084112a62548500a0ff15dc312907ea11f0ba41bc508d852e0b3a845c7ff09360e6c39087ed0961164e2bf8592a1131d54429873ca10f1aec32283f90dca198c27a47bb91020dec38fc71f0f754206368880ea0f71b142518535081214023d3c6bb21021c84433907b0f4e1c6c43c86eb0bc61b32842c879210721ac3d350818d761e9443a83150cca1ba283fc1ad0b1d41f62358546a0f70c5c2f486cca0f30fa42ef50778d761ffc40087210e36219c43c86cb0bc61b92419c21306451f9639c88630fc90c06435883285ff0c0403a82fea0eb1a6c839c2f70d6941c635e849b09e941be3d986d190ee21d2255c62906761b42254c4a9095600b21e6c3890799176603780750511175e2eb80790bb1) (ReplayFast.packedGroup 6 0xc52945c13d024d4a263cd866ca50f0ffc29e48538bfa181442952858cde19dc37e860b063d4a0e327821710a54a060a384f124ff01cc0ca527d828a0c1293dc1bd105d49e60378494a4ef0a5c16552758d5a1c0a90cc345243149ce09c8122a4e306f43188598a4df01bc278526da3c6435c43b526b8bce1b2a934c32d040e0c5a933c6510c29499640687a8a4c70b9c35a5261852e1a3292fc21706491f9e3f3847ca4bb21e492dc71b0d95496631086caa4af084c8655255893641da929c3c308b949469288548a49b1aac32386faa0ef47fc83b84f510f24932928c811101e1c6c36886cb0bc61b92927c6d109ea49362f786e4a49716c41d885a8a493201c27b5247a1ca1b32922c64b0b51490e3fa8870a483139c830523f87060f128edd1db10e148f6366923ba2b20c5291cc623093248ae1cd84b1083a1f743f9520f8d36483c83883b1100648ac2d452378c8e1aac2d785a9246b07dc2f052339f663eb42208efca4630ec422e439d873a1ec402e522f86920d82916c8590d621fde3fb8854a4572034914c5b10d610e9631783a50b2547d631691f4a44f0e6c8b552258e36215a911c13b024548860a484eea43f0524278521d8406176a90dc5b50d6548661098324a42f080c2ef515ba3fe456a90ac3410649484e39292118f0e072a907c4a120e2483626187fb1005482e10b831ea41316d4870c62321c145ae8b58876a40f06f4164520590f2443443b5203a1ae1b32900c6290d9947fe886871b09d547f61cd91fb893212c28fcc7150e7547de08f87510e3147d63478592a3e702548a551f1812a02ea8f7c3f7108147b63278868a3d7193c38051e98b16479e25891e58fea208a8f1c6270d95476631391d923c3435c36551df8c9a21a28eec4cd09dd476e38e8546a3b312848cfc3f709e9465e32685330df546560fc81c6a31708042ed517f87f213d28b5c4b122ab1fc440151498052048a89dc0fd0245448e26c84d7094e048a870c39b0b15437610085dea1ab193437d445f8c12117a7eecfdd0b42415a854c3830791421e389871890ef0fdc838486b805e467a432c6b92329218e35e90dc90b71ae436944eb8d7213aa254c6c509512166352914890a71b0c89d48518a4a421a427c043231521362bc9196908f07fc8bf48438d764352420c6bd22a920e6019916a89571ae4255482f8c6e4382412c6bb2245207606e90a8862f1afc18b458b8aee162a087c031021d168e2bc85a2836300cc0d841b3806606ca0d7c033035d0e7e01a839e873b00d41ce40a5805e0292050c02f0141028e01780a2814f00bc053411f8086047a08ec0430239046e021811a8163010405840b3808202ca0e6c0450399073e02281ce839701140e541d3808a074a0e8c04503a104460188110876f011c1db43b9808e0ee21dac04707690ef602383bc8777011c1dd46e98d761ba22d2c5790b491f6643587d88fdf21ac3f7481990d62072396c8770e591cae43b872a8fef21dc41247e990ee1fda3cec8770f39004e41c80128f8b20e43e2478590721e123bdc8390ef51cd641c87348e7f20e439f47d190721fa23e7c8390fa11c5e42987168f87214c3e1478390a61e0a3aac8530ea91d2642987488f7b214c3e7479b8f7a1e6a3fec8190ff91fd640c87f48fbf20643ef45fb908617ea40fc8431081067e42d819e901b216c42c479790b61e5a3f8c85b0fe11f2642d881e8f631ec43e447eb8f621faa3eac7b10fa91f06406882e8f2320343c84787901a1e1a3bec80d0ef91c5643287148f1321943e0475f90ca1d7a389c8630e251dfe431877e8cdb21443364773909e19b23b8c84d0cd91cb6423866c841b1e24106419f8ee6067a395c771033d0176396805c8e4b1cac02e47238e4a017238cc72300b9004e38c80128e2f1c5c00947158e2a004a87fc39b0c46108c04f82510352163a400c63b0af243fa27ec87910d6200427e51278d76449a189c6bf06250c6e35f831a862b1afc18a43198d7e0c62365c6b90d951bb635d86ec89f31af427c44fd8d7a13f227ac6bd09e913de35e84f689f71af427d458d8aee16322c7c5770b1d025e02480968e63012c398514b8092452a419c6c7106544f6327913c90d31b0c43451158afe4452869c03921a5432e36390caa18707c486150c583ee4312123c0df048d076602681d88793013c1e443c7809e0f1a1e2c04f07890f2e02783ca879b013c1e646ff8d861bfa37ec6c30df91c0636187008df71b0c37d47038d861c0a0e0c03b03810c9e36383268a031b1428041a78b0a069a1c7c583071d16be2c085ae824b012c09241278096049a05dc049017502be01b80ae822f00e408b41238096048a2cac57f0b2916b62c085ac8b5716042d545a98b0216a20dfc03b037d071e01d81c6838700ec0e141c5807607121d4c03d07510e9e01e83a6875b00f41d643ab807a0eaa1d7c03d075d0c7e363831e86431b1c19043238d8e0c8a192c6c70649165e2bf85968b3315fc2cc46dd8d821b728e5c049239546fe01d91be8e271c4c00951d780ba043c3a3872487170f242c1838b0d1947563468107239d474e307821d04361a348e8c4a5094e00b28e7c60f0c1a027487e51cd9f4240341ba8ff0a39703642258097812e02ea8e4c625035a08b28e3ca910a322a128e2c04f09b1470e2bb85791a5d470681183751f6d)) (q (ReplayFast.packedGroup 6 0x327c1f5830520420dd47da4a7180f24c3a11ad1ed249a08d428d846f1b3201dc03c8a0514ea0c1453882f10b7240741f690249b3308d421e91ed249a150c1e58d990926039406c8ff7088a3c1a6ccc23508de3fec828844526fa3c7211ac23508e647b46cc8077024e426c1f583ed07be3ff43278701249a09648358f6720ae3f748b4509ba71641826ccc23508e6104c8f685431b3249047c1c0e5092936662a18ffb092a426c7fe4235993e47b43618543046a3e0c2a2864f0df61c0433d9367271e13bc0378149271201bc12a85d9047e366480e8371206d4e3e7fe906101ba09546cc53678c9e1bec33d8701249a1b0c9c58ffd20c2096412a936707da0f7c51d938d9fba41aa9c5c077024e193c1f583e11ff641447b1937d097e119452353899ff64e1e21a84949f07150c7c68f831f693eb603a84e89f0737d492686c30c9e1c0412c82551f063eb42778149027a17647cc8f4f04860b7430a89ff07fe28027d6c07707de0f840938fb91f5a3d3c2d09169897e29c26ccd367092908d664f823503223e3476580bf26fa3bf211acc9f23da45a49be82351d963bf46cc8f9900fe02cc39e873b0eaa1e0c8c180a5043e176432781270e023d3c12c812f1f06078416e937f8236003c0e54d9980fe07fc059873b2306029410f85d9060908d69be91ed0a86151411a83711b324e1c9a48ee326fe3b929c3cf1d1e424dfe1f592209b333c2c9a48ed8846b1b0c9bf93491b323c7479082351e194dfe3618d771dc63b9476d823581ca0fac24a8493085210cc326861509de08d42ec537d8c9e09743805169a3da150c2738ffc993f45a49268543193e4df432786fb0cde19fc0c0817b26fe4294165906108e640e47a29021055627929bfc07300e203842ef927d20d63ff432a903706de40729bed1ed24ff150c27350a9828e49fc9be4c9fa6fe18dc8b491ed249a1b0c2a184e7015a41a4854864f041e1bec380867b27060f340c0824f04b20a14070819500ee04e42ef906b20c211bc82b8f671fba12fc64f50a98c9a0ffc22e90a908754dfe8f6854309ce4dfc8b48543270a3ff413e906108de272a9c2c0e1270317640ca537fa2d2150c32683ff08c6035485281950bb24e047fe5169a3da1b0c2a180e322d2193486a867b214a065403b8075028e12541ff938327020a249bf53838c6e4afa9c0d02106de060481c537f8a863ff49bec14709dd45a62a19168a6f71ecc1bc5379a0ca4dde32a906ca2eb00cc2dd85b322e94dd63bb81b0a6e70dd480e8545238143e630d90f8a6e33ffc2a28ffaa6df0f54393536d843e06440c7906520463f7c239847706e20114435903b047e3b9a9b5d08f224a4da630d83390d994d9e21584370c294d963288462a6c71dfc0e6533181a64cc2081c1030d19068e0d181c2a6c3043c00480a0a6bf1344092535d8b220eaa9adc42f074d4d660758110a6af0024051535581d204443a28751109d4d4e3bf87748e9b1df43a6535185ba06640e7534980fe4d229a7d1830e754bde08792f702394d361e185dea69302cc9a4873aa69703bc0a9811d0eaa1d829a4d18301454d1e04680d301751b9e36890950dcd4d1635f93430bf61eac43e86e6a68719843349085a1da42141895341842648641a28297053a093c128933f83f2070a87cd0f90d954bd688f92f4a67b07ec0e0533b851a0ba4158533981c2429299bc12d263203bc39e875502394cd62c883ae96871b1c98086c70d824cd4560cb43065a2b0299ac6c70d824cce19b832b15b54cc604680aea65f12c43f78856a65b20343594cc389421264661532b95ae0cec62653298d36145426153278bc643b2992c69d0d362f3a991c6b526431cb442a531f8522216a98ec66506254c6e077811aa6330214059531782820b3a98ace951c3e168475453138efa1c92662c4a109323312988c13b06094c3e03b8304a1530f74854530d901a21ea985c2550c294c260cc81aea60f08f40e053059b660abc7074aff8c4218a457f530186760cbc19c8ab2a5c7084c98092e2a607084c19153018cee0c9297fc4990e594bf624c84b2a5f704e409352f9821e4bde3a38752a5eb192430a52f38d220d0c14b86dd0c0a0c92956c35f25594bc610b92aea5df07a486752ed86be085c88b867f064d4bae31192b4a5d31cd43a552e7842e0c9a972c6970dd14a0e1af9282a5c718d41a386dca5c303f409252df8cc617bc27a52dd851a0b92951c21725454b6e1098345063d4b6643f88710dd6178c36552d7983211ac60452d58c6a1b72969c69725554b46348908ca59f06a42c652cd8c921abc1e185a8a59706b42c652c9851a212a942c6910db9214e94288530db94b1e34c884aa58b17a436652c3841e093a960c20f04e14afe1078614a57b031c05352bb835a0ac295cc49b09ed4ade327835f0e054ad61cd858ea56706f416752b186820a5c92f52af8682432a190c3410641423e19c908ea55b085c88b92830cfe05d419352078d26481a955c6cb21ca1ba2954d1d30649494e24283ff0c92494a953c6930b254a962f984f4a5470c9c0ba831ea5430234016529f8d5e16ba5a0c29116814a7609b8122a53706f42ca52998d5e16aa3f3c3db0fcd4a5e2bc86a710950c8614b8320a52b203435a52938e5a219a948c07900ea13c2947c49909892d061468b40a51b184c12743158522) (ReplayFast.packedGroup 6 0x1ccc3a4810f01d24c446e345b79aa63574098804503c6433c3a5810f01d24c446aa4011814e1ccc3a487c3021e001c008886b073e17242db8c88a24316042bf85d71cde36a46b3857f0b060eb472e82770b02321c20d9121190210647318e6707d63e0a890c57f0b060eb472e8c870b72320c20c8e671cc60524699c3eb09e1106e643857f0b0250bc6968d05190a34cc257863b07ee13ec20c841b2241517e40f8804990f1604643942f0736323ca05c5b31911321e2e085b5190e0e6c6684b838b0215fc31a867306a2515c2eb850f0b060eb430794550d1205cc0548185047a0b3ca2f944b170636841b88e6f1cba2e142c48e00970b15fc2c08b80970715fc2c08e3f1c9a37f4a0582af17032e045c285b91705517e6d486730d120b3ca2583711b49512e343868903fe0c1c030813b020e43f2a23d4471d1e0f5c74f51a1a8964684707545d855e4c22a2bc63506a214343079455049e092c0b980a9030a515a987d30f0bb9516e0988db0a8af515ca2d807900ea07ec2788e48a8b71a1c344857f0b0a19cc0e182cb2622041c87e945980c20c12a2bc6890afe161433982e70596070c03c807509e20dc47335455807600dc1285453818e514604080a0a89f15fc2c2933ea89b050c2784b8d971a2e2a6d0d44d1b520aa46d0544d85560ab4700531785fe4c5c182544b83d2078c6fc5449806a00cc702544787b60f647445173833245ca986d30d2235511606380cf1add4d863a39360a88710e41d65441806200d46d6543f8582501aa1ec655046950461f09410a87737bc74e85451d4d50e60a483e109e150de3ab811ca86b01c40378306a86701dc03c8306a863012c07e90fca85f15fc2c08cd7199b33342d98cd2971b16cc5c6542d818e0204050815782ae064aa15c3d30e4550a61788b28a84f15fc2c082030bba01dc18354078afe1614a034d21a84e34642e08d20a84f16d42dc8d1aa84b42543c95423889e0f1aa10c5891bd1507e096811ca83b19ec34385810b06137426d844d078d506e37b870e969b0bdc5a654198afe16140fe81c2a3d3188c1cd91e8a82f11449a354158a2a128427b54138afe160c1d554118b02160c26683c8a81f0b746db54038072500aa06ce0f1b660ab47264cd58afe16046678cd90b663352a05cdfd0b1239129c3c0df270d502606f848ca80f07ec0e154059bea39441ba8e36a80703dc04790fca8030fb49ffc0e509254ff631e869721d945d63499174a7ef010c9fb8ef2a7f718c42c953f987060eaa9fbc0471e2e3c849fac13d09a24fce1f084eca7e3102423153ef9e0e0dd478553ed8ed21d1c08753eb83ea0762869c13721a506860d081bea653128499453e98cfe19dc2c983832489086e14e821b063d4f9e2cc81fd0b254f9631783a30b314f8e31b8250880b1a2c20244a98c26086c10e84a8a7c30d6c41282f1252a21ea83bc49b0a4a41da9efc6a321d94f7627093db827a13c29ecc34325094f5e42a86b4a7ab491c37253d386d61ad242cc57910b14f4686b84faa79f1b2c86b917ea79b12ac87b9100a7971b2c9e4d2250d614f1e14686a90e594f1629b8702a7874eac32b522d8c7e15e42dc922c880b14042078404a7830f0c35784d6a77f18c412753bd8b821ac285cc58121714dce31282f7035a4dca9ddd3670b194ee61ad90eca76f16cc31d9100a76b4d9c35853b38d621fdc2d153b1853603ec16753afa1da17c418953ad8d664eae406883ea75309f411651ad85ee46b2880c61f22010c462fa831110914e9e2fd8770a74b4c3487653a38a664932944d33b051a4a229d0d19910094e7e29686faa73b0a34396539b8c7a0d649a25399872210729cbc2f106ae46a48ced19d06ed4e563ef8844a72709f41bb5391840e0c4a9c7c5b104ee19628e0c27723814e2e33f82c8a4f749ec43e5389837a18c41254819903220f2996d32d10f54de62e093738b1a4d9c359536d8b82162a9b3c81910ad4b3e8cc92cea6c7051c9afc0e303294c4e36890eca6170a6c08982caa53716cc2c5527b903e1962920c21324f547060d4824aa2eb18c494d5169a1ea195a080c2ad035d03fe08080ff0d1942c61ff865127051d0e3ea87429f973f2c38c509b827a4d7a3b7c0cf0ede11ea835c29d04360c927efc5a103993f7609d81f506053f2e3a8811a9f5b1a4c2cc44658faa1d6a22fc45f08c9327e3238702846b1c943c88282832f327c11a819700ee01e47d68fff060a47027d6c19700f201dc0398c9f046a3edc144864f060a1c0481182591fbe07849b683eb20d1065e64f82351f6e47b49268543032e41a47d684ef20da4de403a806f02923ffc14490230c9e07bc380825926d9065e11a8eb30d86150c0cb8fff1f060394249864d07fe1c04219930a9073078c0228033033245d40e6877f0eea1c642e181b0832f327c11a8fb70322063c8f6924d04fe09f48e08373242e40ec83682ff05460afc7e580331fba3f7c0fa90b103b2416c0cb804707aa4c4c41c4fdd808a066441c917526c61dd27d6cfad0bbd08d68f68c9f046a150c6ccc4e71f6908d68f68c9f046a36642a2906b06ea09f436185431fba124c24a864d21aa0ffc33d9383139e145428389d0a0d7150c9b9922120c13f762a1807100de13bc18290209b3308d464f91ed0a8636647ee854524813f7685583ef1f69366603c8077046a))) (q (q (ReplayFast.packedGroup 6 0x492a61c3a7291a0e1422e54c1886202baa5fc7270e7a02c2082c73d2861040e0828102a97b01fc05f80a2a42348443ac54bb8702520aa5cc199039552de01a83d7219d4cde04280c1025a4cdc9a585172309005e00e801702860fac03d54b587c201eaa3cc08528f152b6040802f019e04b402187190e4652b43a8875d2306046c08e815302a2514c05184a123521ebc8cf415782ae028aa59c769032552c61ef844f07890eee1dd87d500b952be1f28431074d52b60678545008652ae86794a98eda064aa4fc0d9293d529e2259346a94b133c273527fa4fe064aa51c08101964634a4454a1841e092aa4fc44f017552762b18253828e13c2124c2490c0a094aa4dc55109cd526623283b8a92f422408d54958b4e07629f6d3ed03250eae1f483aaa92706fc9fd81c2a92305241f784eca91f01fc058548d87060f741d3548b88621232a44c0cb0832028aa43c08101455216356853b28e9520e1e983b4a30b04b48c2811ca903080c03d547f80fe02fc059536f82920c12856c4bf076922de0fe90ac916b22dc45a807a8e03193438042c3808e4dba00ac015003601ea15cc2c305721a329b0d18326c14d66037839d80e613c2162c04707020e7215dc11705760b14346533588624cd2049c13126b1024604880930c2951f62678452a8f70fac09e84cf09d14d7622180b283e30fa49ae41a183e20682a3cc44101651ca60188728a5c30e042d083b6814b01fc20c80a488a704f4970444b8896114c30a547787d615ac24a54758c9a1c0aa39c65108b951c629d92b68dcf0d6410386e6a3bf14ec8ef546f8d460d6c174906f21d951b628881752141095e12b82610c2908ce07582ad021d08ae11585e9046551ae09e84cf024951a609680ef230a046aa33c457012d519607e8730a8c707740cc81b2a8af080c0fd8594a89711648f8535582564d52866c193219a044284fc0e5213d4d6e1f2935aa8630214058542f8d221a3c0e15305a2420dac72c4e279c4e38ac1ba8e3e9c4f0dc41b98e26a2430dc41b38e429b9b025487e4dcba60a39ba6d5c0c1266d00fe307803e9b47368c6d54daf97ce0d5c6274dab945a0d5c50a4da386b20d6c4fe4da193c60d644fd4d939b4237f471f82af1b4934760608d9280fb1b44374403f84a2513c12740118c6a0d44307857f0b06087c287850d075a00fc008807d1bd234740c28da29a3b00fc1a8807d1bca004431a850d0a1e367c6d58d1d05460abc1558dd9280e37826d5c57f0b060eb46f4860f043e05cc6d1c24f1ab236746f68f8307d637ba664c5b91991367620c80cb014d347601f807d0afe160468e85d71be5347603e8351031602a401f86350a1a183ca2a86870d1237bc68e810721fa3636032806109e1347627386070c1a1a242c085850ce604f49fa84cf09e237ac6f8807907d60c140ec8ded08ba0b2c6ed843f0b422d625c1c1fb262101f631a867306a21434307868902fe05ec128824f289e038485282ca802300fc31a83510a1a143c30794550afe160410f87330e5e1d2439c8b831a3a094412785d7289e00440b4807c80230a8c68e857f0b060eb434485810ce637a46ac8dcb1be605bc1ec8d9f0596363401180951afe02fc6ce80111bde10640a484f107d637b26cec129025636dc6f781252872133c6f580b5088a37c26c6cd8d021e04aca188db69b1b039c07490fd009636da68ec17302fe372a5c1c7330e9200fc31a8351170605fc05481851bca367c0758d1d1bc234ae1558133021d34760a5860f28aa3474a03944b049534766cf80eb0e661d24344867305460b3c0dd810f02564c446db4b839706052c01f863506a21434307824f1ab201f699c807c9707052c31a83510a1a183c04f8251049e513c03e82c12672062a20dc12b01d2046a03ec6350c1e0d441278251289e16042bf86730bae1a2401f850f0b060eb4a2a82cb261605ec6f08de51bd237cc1b18de70afe160412e8c87239e265c4cf85b9133900fe2bf86350ce60d442878583075a1434284860f28aa1b742c0821f28ae175c5c1825103f2513c03e816f0582044c20d8e6f1ba239746b38e3f006a0f640639453026a07bc3998727008a00fc70b825b239d106e31a83510c1e2e0c1289457289e19cc36e850f0a1214340fc807d058215fc2c183ad08360dc4722441b86ce087c1a894570b0215fc31a86730dba175c3078b8304a207e4a27850f0a12143403e816f0582106c2db45bf8e66063c39345b786e2393220dc0350afe160464383d906e2358c6e68e43018e020412c80a11c261ccc02281e30e4e063c68d8d190b72347203ec2a30b0215fc2eb818d0b060eb43448673043e062ca2082cb02964484387942f00fa35ac1ec83671ad209642db80c104ba354203ec70f0afe160c1d6944100fa36b420d83671b55106e1ec80c7262209646ce8da3008604b40f1886b083236bc7c183eb1b6101f6063814b04ee15fc2c183ad0b0204c403e873323061d24087800701d234ac64383d9083616fc3914d2ba622370a03ec131018e052c13b857f0b060eb405380a100fa0014004807f021e1d2c1b38d8d1a56518612e8d8e9a5715fc2c08c8707b2106c86785bf8b7e17346954d8d8cf6181c3818d8d1cf210648a584511cf950be33d86071aea3a3c6d980c7285e029c050841900fe3a7c6cb848b08a20974381542f8262) (ReplayFast.packedGroup 6 0x1c14acf8aacab630854ad6559f841e193c38286c306962aa445788b31426567c34e95b1105e08540d49003153556c652095ad26ce2a6aad7c3f909f554ce1089532885b083cad68637041e15fc93881bd085956b62bf863124e2563cad5539784fa4e5a6a4cd49272e27729b3c39b22164d9c9b655958aee1afc1489594ab5307242d54415882a196a2cacfad2b521652ad5d27122ea56a61f483a682c300a40b055a794560cb44ee52b38d264acaac9c39b2b255696211822506ed4b2634e92c8ab470374057559b82d60942abad59b2ae9568607e9222870b0e14208559f955a0bc4509559d867e495aacdd59b0aaa05d489751398c7e44e2acdc55522615666038806f0609565e2dc865889530d7ca6844058952101419253a193f20bdc5564d49955209f44ee4d359a9234d42da8d3e9a8717046a152e786be4b9a9bcc39b27423f8e24d8fe2a00718649bc4fe387ee13ea7c8d0031fc60dcc7c855958d3a4c8488555938c3217049b688190cb14e869d0858eab23488c09181150595563e1c28614ab1b0e141d6558b83fe0c12ac4ce3d03524a22ac2c6190b82126c1cd83f72b0a162aac3c3770e3e2182ac2d3a109f5560e0d68a9ca7334e642c9558184fa277aabfd54b2abe0e9aabec385074d55ee31784fb07e61852abcc69b0d6955de2d881a90b2955a6ab48b9105d22ff2abac50d156155ce2d784e3246955c60a181169f770cdc7dd4d478b66351aab7c201051155b62dc8d30aad740241b38f96aad30bdc1788b32aacf126c27d5561a91a164c1f19560aacb039414445d58baa07e42ca44ad871a12b288ad11503b1558e01e82170d8e18541c283a722ce45c60269170aac34f9c2ef8592aabf552c03c83e9037e1652aaec61f045d556e88093ab2a15556642b95578d7a126c4245555842618c464f864f256e19bcaaa826d2146445483cc59520f21662aaac631047616542cc90dd87d24372aa9d3ab0d61554618282ccaa9f09d4aa6c0d70511552e2cc93e7037d55261ad93dea59f170430c927b27fa09dc43e92cf04954e2e337938a97332e641ac835717852e66613835b1731551e10b90caaa8b03d409255438a6247b2aa0c6a30da2425487685f122ad0c5e8de8867212a1b44310923d062e19942f890ecaa7f1a5c3518bc0aa7b18842c6510b8b82542a14dc68b0536442c280553b8d2e1ed43d9871b0da24c9c366553986f20b8417186a92309542e34e950aaa6f00ec035803900d20c141635535a62e0b22a99c1b5034d54c614b9218aa5f49ec34b836f2a5554b6109824aaa571704996d32d27f954a6a1995278406178293dc63d0c324ff42e0927aaa4b0cac0d69391284a46b2a91c32b0c3253943909390aa4318f419b827d28dd547e1748357200553960d6820727512006107863b0b6620042c68659039206a413b94e504d9547619786cd10ce42541ac86a322ae17c492353e590ce17c49f2551b8b82545a99fc63727c64cfc12755198a261bea9d6d3ad0cb1453e31a8213229d491e92390eca7230a3c198939099931704664551785da1a7435952f58b024bd2954c6c72551497630d925caa1b186ca86533587d64cd2162c3d105890aee0a082baa7c31a5c9f050cd826243329a6c3e32699474e36391d28717013c1c5486387ee218a10ac34b0429535630d94d48dcf0cb4373533781de4cda8c2c0ef230952b607794ac8bef04b40c943118bee0c429a1c5eb2685545628a915aa2d7126c8b553df8c7a4f7a8bec04b22f908ce0998232a8f30314a3c535d818a4d72970c3d925c1029606280a4a8bb0774a2e530585ce4c129a4c0bf26913f7e0f18fde8203079c08052418682490290dc6992435067e2be819e8e5715f4395550381ba540aa7dc13d29f553a60fe94e8a8f71564a3d551384064362a4ac1f7292951c63569470a6130774984536d8c324db201fc5ff007d21663218858a5c70d1c971530783f24c1aa88c13b024d213e095884e909b1a7c426481d83fe20729fbc04127ed4fe61ee93f8aa1f0f9ca094c9f8d56327a938c69324e148fe1ee923ea18700ec861525da4ba4f7aa70c29b29c11006200916702b20c92a86d24727bd542e17886b2885b4e0c216824ca7cb425418942158d2606f441793e5042a0844016829b02260b3a942c34d2509542624886eca10b178c2f49084aa0f0fbc278516d83fe45b2a82c64b0b59540e0fc823d051154060fc81bea9ff0fb4a7ec2010bc153ee2698124a9f321243cf82e2a9ef0fac27654f58ca24d1a953c1bf254e0702a79c1e30b1253c60cc81b0a9df0ed400680b2a9db036422891f0a9d7194423054e98b22070a3f2c0bf00fe110c2a2935d0fca11eaa73c60b0c26119aa72c5fd0c16092aa60c0df2981427e100909e8133026c04c8614a9c7104ca46443188625232a70c2990059537e266853ca6b70e0c9ad517d827245f2930c6c724c1537619c82f7237a489490d5397865a4e5aa6dd219217a53660ad815921f9535e1fa841ca9ab09f425590f7a1ee196aa69c3df078d525e53c8a570a422a1a139d31901de525a135c2730c1609aa418c5790c7620c2a68c2170645533e2988533148d53360db81a6a99721bc94dd1990b1d48b630c929aa0bf1a949165053842a027278fcf1f20be11048294fbb835a3eeaa64c1530eba1d12a63c3d7070210fc85654c589aa)) (q (ReplayFast.packedGroup 6 0x1b2c4378867103e44a45c58bb1159a2ea48819129193e377e3618acf17e64edc3278217256e44c45f6867b029655ea5d4c355224a2b3a566c61b0d96219c8948ba9159a2eca5d8c61b0d96219c8948bb11bbe440e2898533236a294a6efc61b0d9621b424d86b9193e338414692971541338610b92af13ed2ec61aa912513b52e2e50885551762084c30d86cb10da1e5c5c58339267606a48814b8b8c361b2c436849b0d720d7cace8c9f17164a5c14592da9763186c36588672252579c5d4c5130a6621dc8da8c68959b44cc7f145a5893a2ea456682f10b4a2ec42818b9c9763169417882f71bbe2ec44378ce09763169428182f705e2377c5d886f725e22c9a6efc50306be567459345a58a0a16941788b9c987b30ec8cc95c68b4b186c2d286cb10de141440f82f10c362ec42998bad15922ee413e91389763207c5d8835f193e2f5a5d8c63b0b72440456445a58a0a16925b8c297067e481a2d2c61b0d9621bc40f882b05ee16941af85552b3a327c5b845a58426186c31d85b90d32169432c81c904ee193c1af826c959b2ea424e8acd1762377c2818ad5095644944368355101a55e46178c292bde30f26efcbb10a062e74b05869d24b655e4617910b2a1616c4b02886d0f42140c61e8ddf187a191c8d24bc98c9e1c0a5d8cbc9176214c429693930a5a14c437b959d2c0e4da45934ce1895655525d8c503176221b44069579185e57ec6704bc997921bdc298852d2bfa4e4e4e89607095544962559125272557f6ace8a6b13da55e4912936899c357fc6704bc98d3a58045d8c61b2bfa1b32566cba9093a580c4fe861b2c12186c5d886cb10da21cc406871f2af230bc5668355193e57fc5e44acda7262b32aaac50515912ec630d86cb10da203461795552bf62ec2aaac61b0d9621bc8cc95c710da203461795fb2aa958363188596aaab2fa4aaa912eac1714b450f52758c9e49d28d2cc29187a30ec35685ab22ea07248d28b3aa4b7186c92d8856ac1314c429686cb2c0f21b4406957914d5581630d86caac071a7424e861b0d96580694a886cabff1ab495b555586be5552afec329225d461e8c3819282af02040638156959b2b34afdc6ab256d57de3178592abeb4be408d558f81d6043a9f6c0eb02624fb26b0c031006a12d2617c5b90d321aca5d4c50b17512eae2bf95ab24e218c4327820f2b1d2ea624e8d612bea2eac61789fd093a57dc30d86cb10e61c7c433912910de207c24d8ba9158a18fc8bf95fb2202144c64f85b9176157de0a5849d0c3657dc36555fb86aa4e4cafcc2f713c130be6b095f51756186c36588730e3e21b440686c905e2542c17f95790b7257e49808353185e155480555f98c361b2c436880d05e255e40a595f9226214c451955f98c361b2c0a595f790ce44a443b851322612eae30d86cb10ce44a424d8fe309f60fe4af98ba990e61c7c436880d16422b145d482f72af24e4c5d58355290957d6afa95f92bee27f2afcc61b2be61b2a617c64f0a26271c9c98355193e1c0c3568c2eabef052c14b92e6a7270cec9c955f58c361b2c433912909363f8c27b85132be62e541a0912eabe721b4af8c80d2bd30bc4af0c69d0d69358610f95e12bd257b44fe861b0d9621b4406849b2216542c17f85cd1ac2278aaf7c531193d377e1aa8c9e9ac30bc43cb86b906724b2471e933b0afa06240d885691ac21de46ef873328a557b60a595eb86be20caaf4c61b0d96219c894886d09361ae47f184fb09ee17cc28995e7166a4b245ca55e7868a44baaf0c61b0d96219c894886d101a21bc8cc86c30696193c10795ad2bc2052ca9895e5abc6442c51155e3972a571c5d055e189363f8c27b8513225e301c8858b94854318fc32c402b805200ac15055df88da535aaeec6a91095576e084809f0315576635f829123521aa484e4653873615dc1fb861d23321f742fd90e10ca61072aebc2cb2bab042425955d3a3524994a8555d186ae0c523d9c2f10d3a0a441ab91a90f521eb484a87a1101a201c3d982e52af257447f1477389621fd43b955d1a30a0de224ec49d2b9f143438455cd840e0cac11691bb2359554eaa99100a10f18642bb86bf233217ec9b6820904160e641ca9086ab9718fcada55c98ca2102430a55c787364db2ae2c32b2359570e1c881090969570634d86b0ab7f1fbc25855bb80ee56e603a85e0ab6f187c0d685c12006163433291aaab6b11b432b55b38c7e170430c839b08da4db440cc8190cad567e107912aa33b0cb48ce9390aaeb1764ac55533ab6e3f8aa8fc32b2a3d4e8631d85b92ab54a263d4831122ad4376938917521ba10b2884c5790d32555a6a4c2992a65127e32386ab0b55127638295752b3e12746a48aac893b1c14556821f0e0a28ac55488ad11624e844fc828f0656284c1ab95b52b760de40a5879b0f521f6c18985e90bf2082410583110936126424f849d150a29dc38b850320f61ccc5208a5528a644223cdc357065656d41bb8281051e56e2188c357065656d41bb82812b761a7414786bf0bea0c4433692890f3e215c3cd95b2ab7b043415955bb86560a3c1ab95b5062a0ddc3d482812b731e5c3d0880d235a56ce159810d2b6556de35f88031012212c8ae85f5063556d634e82f7252a1edaad9c69d2a1620e48d243a787ce0e9aacfc7052aea567c55687051a9328ac6a48a12ab3f) (q (ReplayFast.packedGroup 6 0x4d0417f80ab201251dc80355adab0a3f8c401880d24af1ad434e8a0a96e32a3453d95e716e2580a37ac2130d86495c37a95ac96e30b9c5b89428ac071c4436b863522ee200caf6d5ed1fc5579eaf395ff99ee4d9c5e955fda8520bfc804542985ee50a2af3d5e70a26489c54455fb86a257be1af9256abd7145c8da55e58b624b32aeec4730c3a1f6c409883f0a9e0dcc32d865f0bde4e662d89398ab872cd434882ceab7f31445d1839b0d3a1ad461f8857093656fa88ad115142e4454acb87110c9e1b0c10795ad27d21a3c31a8a271442287c4fe89e30c3a11cc34e828d22ee1ad4409883f10ae153caab83730bd6196a8bbc7f1101a1adc35a85b10cc645dc2c955af849206141635597942e289c4fe9367144555ee239854f102a204c8cc880d2bc9489e24d9226aaab2e7c9b38c46a7d30bdc1788b1ea28f451c5d093e9174554e6a19921ea7d356145ce514785e21a748a3849b272730fc9b38c3aa28f1ad442b910d0fde3f8c258839b18754456af587110dae0d4431a821328aa0044361814b02b2056c0b9824f04a209dc0fc864f2bce0d7c14386150a26519cace92a3043609d414581a30392013488a802d223e4fa42d89147141e27fc4f0939305ee1ada8a3c69d05e2542c42b885510be44343ce871d25720b8c53d8a81146a0d9c8a353938c3a217442b881f221a44e47f18bb8a6eb33dc5e9936719f54dae43687f109614b1e963886ca63f057c95852c7901a55e2575c4ab0daa2baa957c5790c860fe42fd52978af24b1a93ad5c1121324242584fad837a3eb4ae192b2a4b70cbc1ab89f4a28304ec8a1449d81d60204063914086f71274364837b0e111b4e19786b906ae0a4435486d285370a6c90ac60d0d192fce1488bf2979318dc0568bc888e30e5c238429b85320a6a86ed4e10d1911c6238841ca10f17d4334831297e712648434beda6760ddc0d48bc984ee09325d4c52123692cc62c4839e959f0a5c90a49098b620e442c9447b87b611ea2d2c345277d14a609984b286f712742d2837b0a522a9a400d15909551e161fa85fa8a530cbc36795f3141d0dee24e85a50a520dec1ab8a1086f70cbc30d86cd10ce4254894886d06f6144c298852d14220cbc35c829122ae17d42fc907119ca1264aee437b8f0a0dec508832f17921264282927519c90dee64f832f0c361b34437881f10ce21cc38f886d0fe220ac3c791990d861ae424d8d61179224245f9864f0c761c0c34a885b051e2cc44008acf040e09f4892955d045a5354418837b03ce04d406583f7175120065f990dd069620045f64bc98522216c34a8bc88f0b1e142828a82a10f1aa442d42b385d20aca3c2c6f5065e186c3668867212a21cc38f886d0f421e5c3f886b90a86126c5088291235257448ab929713b6081410490870f0a27da843c8a91156126c361850b2b6228fc4058a988f0b4dac17482b302620ddc13f82812a72064c0e687850ed9202e1cd84b08ab7013402785ae8a53150c2d2849d065e186c366886d0f422034433909510e61c7c6ef9129101614a42ad90870a860cbc30d86cd10da1e844068867212a21cc38f8ddf10de207c64f89c5141a09f48d6c63b2b2d377e178869d05220d5cae8957906f20ddc1728281230914a6405849d0b4a0cbc30d86cd10da203429483571bbe156e2ad852d140d156e64f864f0ab61c0a6efc357065e186c36688672252377c843c5130a6646d45004ddf993e2f241ab832f0c361b34436880d0ab71ab45068ddf140914a6405849d0b4a0cbc30d86cd10da203429495f3210e156c298852d178a55e481482f706962c9a843c64f193e0cbc30d86cd2be621b440687030d5a14145eb8ddf178914a6405849d0b4a0cbc30d86cd10e61c7c4339095225221b4406879710de466424d89f50a51377e2dc95c08a531b0c327820f0a5246d428985210e061ab4502480b893a1694405832f0c361b342a18ddf2be614145034ddf86aa0cbc24d89f50c361b34433909510e61c7c43687f110de1e3c4e2820704fa49a4aae939106f6031c9f684b2901712742d2880b0a0a0cbc30d86cd2be6281a405c6f50d8612741978355093627d430d86cd10da1fc46b088672252425410f88730e3e20343cb886f2332150c107888f0a5218fc1fc8ddf029a202c4f082f7051e46b41bc837706260acc13f8281041204c40c9908726ea1da2405c891111a56c42858a0b2b6627fa294c891111a087c2a1850b13fe571c43b8a0b2b62278417b828f235a55e41bb83130a5209fc104880b0ef206c24fac69d263d16962d28aa70b4a27d4513520786724696670918d90da1b3a898c7530ebe05424fac5a5093a44c428289f4a2670bc4abc49f586be469489986cf10da27d48c686ad0a624ada4fac2f713e944ce3678867225221b440692af0642182c0a58a81093613dc2898703141e1ab41789132a34b0cec4ec518d901a44ceabc8a72a263169424e835f141e5674af8886d13ea440e19c86ce9bbf126cad74ce18d3a4a525d8c627159b0fdc21045a5893a16945668a28975309f42fc85ef07fa5574880865b01460f6c8c64acd8a0a2b325c5c15f2a612b36566861b17160d7c365886f10ce207c8948ba917b6126c5d88c9f2262052c6ef8fe317652ec62898533236a2ef25d4c2e919c12e2e566835f14220ba4ace89f6959b1414541861b0936) (ReplayFast.packedGroup 6 0x98e34e939c843b0dec131821d14790c46420814d029e0c423cdc6bf05221a7499095e8843b08743cd8a3496e311bc9a448238c8e16a23cdc82319f2126c10f89ff05e21e6c4f2482390462dc467cc9ff272e272266ec63500224afa411c49b147256544ff426386f608741318822975f1b6c8184823951a208c540499b87ce0eba41bc83729ad208e38888230d1e18b44cd8a0e9047208c507499b86ae0a4434e82f1152e45dc0a6814f100647bc188c49b06ae0a4434e95e910ae21543f795570f3a3584259857b0afa0b8c17280450621208e24d835705221a7417895e9152e215c42a814d029e44343f795570f3a47bc6b084b30aee15ec2be82e513360c4638a812b22f1098e1bd821d06222ebc1318823272e281a651c81f1029208e10e89d104c71ee423987111756144c28a851710464e5c61e8a0b0d1e18b41c3857f0c9e1b0c5028a01112228343569485078616bc0eb826904c6425c97a84070816129c86e957e9047126c3dc89d50e222714178879b10460d3c4e14c3d8c7616e434c9552975f0c441bd86f504392d0634785998c5a166237aca09272e274a188c37b0dea0c423dcd5c70b822d048cc866310ba1ac237ac6f50e220d443dc8b7110460bdc1788b268f7329f49b38a068deb1c441a887b92bd2126c5a08a0b16e257e4411431186f629ec1bd821d043e1bd45b88a0909360c423cdc32b0f364a22188d429062227bc3cd87a8952f126ca9946f594124d9c5444311a85228244f7835705220cac1888312843b1bd410e8a170dea087454b8a26964311ac28b8baa952f2a5c37a821d16412eae3ff887696431c44acb89fd05e21b6c4114a978dea08745104387807a00ec2cc421d8e220e1c54b8a3d146a0d24316868f13fe126c34e82f10d6a45dc42b88030fde12c41c885930b622c84835821d2a952c860a584fb139217bcaad4a97947a0d2454b8ae1175a31cc34e85c126e616545a44a978692126c54b82e705ee0bc45908ac5175e1a4414b92770c3e17041648109035212cc8f2858c952f126c1a48a97158a2ebc30f85c10d6e217442b91990fde163496584b303522c8408492d0952f126c1a4869d0d6a215c3f784b302121b5c54b89c914722794564c3372b6d2a5e84681a9200628e20dcc57f037116561af9546870f1c441a48387152e1a3c316859515021c441a48387152e1a3c316859510460bc4503482388e61c44316868f22ee5774937959928ae0c1403b8149104516562ca8cdd093645dc651880310ae3f8c3f7814b096241ac10e8d1a8b2b0fdc30e84730f722b2417382f10b2a187424d829724ee0b24084816f035212cc56787f30fe208143c795dd27522712564d1770d6e1f6c9cc4a9786922a5c5648bd91612340c34e82f10c560e6c35a885d10ae46643f792b5096e06a40d6810925a22dca564c47315920bc45d54ac98c3a2b245ea827d2b8e17043e4883f0cbd2eae239869d0d6a217c38e8bab0a8d2a5e61e8a9710ae328c66ec2f1141d328e35a869d141d2a5e24d87ef09620e6c54b4c3d89362d043dc8ba3a4ae2e561788a0a8f7311cc30e83f70936217442b885f0fba44343f7871d08423f8c259854f013e052c084818d03150e1e388834917462e54347862d070e2c145e98cfb0c3e09f434e82f1187a1ee43db881f101a44e4abc8c2f0d66328c66e95e519f130f667d8b0504fa0ddc1aa95470b292eae289912e8b2b15fc327835f04364a8caa5955f2ac50e1e38883490c5a1a3c2ca82ff285240248bb84e710061ab47f188770296144c835957f2a96557c1c3948d27b9165638883490c5a1a3c14b8bab05ce49dc0b792e68373498414b84a5255216540ad81b923a12e8e5ca8a7b0e220d24316868f093630f4a148ba322ee1a7440186b51fc6215c0a587ef20d612c468dc3912a9530f6388862d0d1e2eac1788a0897570a5c8bb88031fc6052c973421d852e0c9410e84b3096204241c8927727ce566493e80af03152e8e565833716512e565ca8cfb17c6346c24d8ba18d3a0bc41cd932f0d692e56aff849b15122d061cd91e72b8d208e24a90308deb1c4488a86f506a218d44118c0918062e5435e849b0d3a0bc435a88570fde12cc25883911682301c3478b710b320bfcac48b34968304242bb90032aae06a414582a72b85208e38891150dea28841a8882316e20bfc9f48e411c7a49bc2398c3f17462d0424d869d2645208e8a3814b17560bc45d18b9d2bc62e8424d882307361fd42584babab7e1874239957b031a402c42e8bab1879402e35b86b50b821a745d04bab87ee126c42e88570fba1fbc21095db09652dc63618baa8deb1c441a886350dae2dc4a3b958526821bd48bb82ff0f6e200c93795e710660d5437b900b06f1579e0a581691f1e151495c8a34ab0b0b9c17b82f12c062c829a0d5e72b0a54c4419934105fe1bdc0bf900b1f1d5616109816902e6094412781f92bde070c17f821b1f1e1bdc805c545201551de51b8b7196e2283c34e82f10d6a215c88695ed15012dc65b887110dae0d4431a84732b0a1bd417f926f05ee0bc44f0526fa012401ca3b83eb24dd561623995852bce0b9c17b82f1164e580ea98816f24ed579eaf3821302e6093caf782ff2012401cad6c0e528ed5616ad682e705ee0bc4ac2953113c156160a5816f2b0a49dc59555ad88e656b40a595e7aa62))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c5f0839b096e569495a4d018cda40a461cc6ad278912de173839b0f921fc495a81a9058e042425b4a8baa7240324c5c4e7207104de09b95448cdb19b4680898b068e2a2c6158bd31872052c7f188050fba18d410983f7233243fc504835b100e21fc40187f10936346c34b86bb21da17acab14d1b852e346a61ccc2b1a02262c33683470dbe30e438790a098734dd45e94a8b931634043368c2b0dbe1c3c971498b9a0219b41a48c2b151650a417f86df13a627bc19b898a951729ec6808c2b0d2e1b7c336891b052e0d0c3488c39029605bc165908d141228dc0fd835b1caa3f8c18285130a46576c403813b029229b443f84d922360f0c5454e55a40a1ba261cd2b10cd930ae615866d06923402615ca930cda08749414be3a20e21da336c66d14412c3e3188fac8cdb19b4b018be30cda34045e9929506b230e461590a1161e1b743488abb16f2083c9678b7a961f18d45888b0f27fa21d4ae34d1b9f5a2a2261cc66d14f62f4c1fb8207065a18ac9cd8a8c985719b436f870e960b0cbc548466d8cda2a4a3d9c29106ae0bc434e955910ae5782336c21d0cda30e435e849b1a362cf417b82ff1c9e2644aaf8c2b1006556a336c66d1a02087468d8b0517a650a417f832902ea06040c381890f652c161a88b049a3719b45f1c34f1a011ece7b88f991e763b640638131285a1ecc504466d9a020874850866d0d222f8c61c8d1b18952f8e348942905fe0874806832b13dd2f4e48d8a368deb201c43b466d9a020874850891b0cda45e4625466d843a1b7431a891b21422c1437a866d065a4794588466d85220d5c34e849b0d7e39c4aac866d0f3e1ed442b915d1bbe46a458846f58dea2f8a582cbd3160a4e5c67d4d019236144267fc1ff24f92dfe51b839b1511264eaca932a93171c3c806491b8a1e141c48d898b16fe50a4991870b05fe393c729899319fe2df45b6c49b2229264e48d898b2bc6264c34b942926461c2c17f8e551ca20ce45b6907721622d5a5bfcb2906722f924c5c99313162c561ad8a089317246ca1482ff26461c2c80695e7068a264c34b898b162a46945894b159236264c58a8b7d2a42349a58ac91b28524494903498b868a262c565499392360bfca1493230e16393c7298b7f17ce34a4680869d051a0ce424d884b2319264625c84e72041262e5f295ff17c5246e287891a931314948da491b932228241ad891b068254dc4c989d3225a49049a18277131649ec4c4499393260cec548499392360d04a9b93230e162824178900d132644b49a180612b15264e504899326822c4a4c9ca0905e2246c1a093230e164034aba8ff104fa4d046934991a6462f9c4c889931236143c6949343162a0cec9a053438c6e5674896825f27b9347e670886c988f19148764ad790964434952498d8d7657ba48dc507123525de842951c923725dc287960f131a2e7c48e891b189a0d6c68f833b15ae0854623952f1895347e36788670da25524625498d8936143c1ac961124b626349a1879a931b143c1ac83292b2a143c4c6898f042a347c31b820f259e349ab08c35917ca0cbc36788670da24ff45f149779872143c4bb8cfeac1f4c8cb078c4eaaf71264abd560fa6462f9c2878d292c170cbc9a056098c3e43aa03ec07d10a955eeabd95598d7e420caac56078a464952b01ca21252a27baaffc63d2b85579e51095e7151957e631e861b248d4c4e9898866abbb577451055f58c4a163a94ac3590d2e0bdc147832b252a57b63d495ecabdf4d0c336884b22ba57b643d93aea68717d49a155e7a64657745498a910d2e18f430d832f248d578eaf18b7d066e2c4aaf1c33906762aeaaeec3591525576e5498a7b0a4a292aae1c6290676491a1f4c3e9282556fe1f384f0ab7319d427055b789b6136425283c6ab2f060473b5595865e0cb458955898d86193c89a55858d7e50a417f84990d3655e472388570f3621241478b28aaf7215cabc4979989a30ac24c89788643057c19055558d5a14dc37f50b38d86193c85955538a724352991c5070dbe087499195532aaa55ec9418349152155ee2878c4caaab1b7c10e92070c3650a417f8e4f2aaa1b2c436849b0d72558e4f792c91411557e59e92c9173d5556a148bd316da1a74b009368a40f50a45bd920717c5554e991945714414c8e2879553152125de197955512ed33de29b886892f31b249cc932306762b5a4bbc97712f212ac8de8b05042a33daaadc6ad144251c495b8a4b0a2646d2aacd0871091551e4069546978f21b4af9880d2af22f1aaaad5f317a5554e53d8a0924b7126c92d554793de41d4536502989ce40a2a99cc2b20ea2cf2a8dc4990da551de525853b14d9515e14b834119f14cbe99795e8a7cf0ffc21d53dd86960a5c10994db105e06d4200539d87ca0eba9cccc4d173e4d06af986cea6474b44990cbe5065e2e7a968d5e910ae1fbc38d84b1072249c4968832f0f3615dc68f52d1989a496462352bf8d86193c66e834722ce33e2430c2f106ae57a4430871f06f14a26074812b2be916561a18594a4cb574492bd2652bd147965718acb26ce2c3a8bcd555180908761bd87110a1e08728a3c0e92be9445613195e8a1bb11bc28b87ff2bd540c60a3819495930bdc564500b841e20ba720d50707de56e268dcb3d188e2e7ca8d828d0aee1a74aac426384c6215267cc35f2415) (ReplayFast.packedGroup 6 0x143418d498d8d5e49a23d4cce3131a1034693925306360d7498993fd0dbe1c3c94a87a91a134a145b94ce3a62626342068d2724a60d7434e90ed0c8a4ff4652498d86ba4c4c9fe8a628f530bc4929835d2626446c8b193fd0d3a0a446848b0923520cb4ae987a9131a16c43d092cd05ca12f467152538a120c6e929831b26860d7434e931321da191431c85eb2236458c9fe82f119720d7414886bf1a2234fc24d852329f24974679431ba4a64c4c8b1851306ba1a7487686450bd617c49fe82912bd2215c3cd9083092e0c6c0a58501081232e29a1d25314cd4cae286840ca64f2e2c991c6df264314343875253865e494a1d4c38307514c4eaf8887aa5cf11bc32d52dd88e6187432d52d18a26152a5bec85710aa1c6c3688b7ca58f45d49c793888f0b189c3c24d278d3a0a4435f85190936349a95ac46f08e6318a893c51f224d469e36091a6a4bb072492e5205a40a1bb2942c63525094a961b0826ca53f184c13752938a32467a42cc5b910b149d6282840ca4d7147c83e52698786138292ec3c3253d495e32285250dd9494e34e897785220d744bb524b841e09ba3b9c57707361dca920c3b1088d48a62979252a40f4b3451242938afa0a4c396520184264efa8f2d085248d472624d8ce8a34f194466e518da1ca49628aac01d22a933a667485e50bd64c4c3654d1f8736347a8bcc63d2a19456632386ab2b5145560308116a20f144c38150ffa21a126c27d85f32aad430e2bb929324b10e3e1e0838ea12f13c426e5029a212215c6175011903e56d27d2cbd327f93dde09e95069e7f21b4433884b22524a9276ed0830e364b141894daf8c7a4972694c4a30a6a346668c907a9a4f458c56b887b0bd6212a4bcc207066a25e48ac83129a3f17049da936c9a331abc1e193c128ca1382674c6b91092212c43c886d16f9168e2dc85a299c31a5c41a4ad78d7a1b9443d8ad710f132be2c085d71d6d31fe8d391c8989f126493a4c49851e0ad2623c28f040e06b418c942505692f9e425880309e92f96259915509e92f4e2e0869710f62eee40686b0973f425440d4b8b8d220d3c36e4b7f8c16093a5bed3270d95103e3689095275d05760ae840f0a012da691492cc9697148c5364b3da21a1c6c9359566962b47848da4b0589b650e42704a098b8234624c8c69b09321fec40684c3249657024bcc3352401246e1fc920e8cdb19cc2bf90c3059110363368509160a28244bc840d0e160bfca148991068a246c8068b3d067233a248dc97928522c1438582ff14121034336891b02be0d1483d900d0916407458a833918fe32bc2368d26962b2c545a54b2982be4862582c40d1412084c336815f068a0d7c1914a0994122c145948c4c960b246c5048c05160a25e48f192252a65282658284e712f2282259ec97912362d2c5be8b69258e478a582c66d0a1225e45828b3d189a0ce49cc4b058cda14245828be512f250a417f870b16f70d848084b57818650c2582c66d0a1240a2575c6db200d25e63368509081a19b45c58b7f26422dec3858b0509ce25e41978aeb19d12c165bd8b7f26421a7448d8b57160a313462791e30c4e0d6c4368867223a20343688c492a1643b42d88645259a3cfa582cb0516fd2dee5bf8b7b12f20cbc674849926424b442064b7f96fe1c2c206834b17762e7c627835b17a52eee5bf8bbb17cb0d646d74bbb881a0d2c5bf870b17a52dfe5bd84e7081a0d2c388903896f719b438889f48f4f0d643d34b57980a0cbc63f44b78c4612da58acb7b08da2d5a575c4991d561e6a4fad555216a33da4e9c6e70f1510365bf840d13a60d3c1a4960293a727d4206866d0e163b741a982ff2852057c4c889d317ca34a4674835b0d3a338483d887b188e32ba4e9c9f51dba0bfc38594290cda10341a9815f1ee226445758b150d2e50a420683290cda54ec1bc8377019a46144e984ab177621b483d9546977712acae1886d0c8a1e845ab92dd17752baea14840d0652246c5f38d1f15d53b7620681751db93cfe5dd951d18293b764fa840d06820d8438595dd1eee0a8c0c0818703123e9479f90971db92dfe4fa8a92932718ac4c949f58cda27d40af840d06922dfa84bc0c727d92dfe1af92e70c9e19fc38886fc93eb27d43368b7f08192826ac28a6c93eb10341a7909712f210341a7832914da1264504835713ea2a4284bc34f205319b429b871123d9346e1f2845c96ff14241a9498b82ea1402206cb29131619b4206931f2bc52b3e25185370a0110364c5866d081a1c2c98f82ff28524032206c40d09ce57f4a2b898a881b262c336815f20d6246c25185370a02180c309840d064a2b3c33b82ff285255fcac68b7f200934060af907a97c30f0c84b498b9652262a4c9c64507ea4d124c5c9932732262c36f870b13260d645e9c3612055262e4c58b298a1219b24c5c99313164e641ab8a08962714e4a3a498b97a6262c6948be7159757cc8f1498b93264e64327898b28522b2c5898b7d17ca4e4467087a89597478caf9886716522b2c5e3d0952721262e6808d1b09ce262c37b86f1178e2c4c6748be509323994aec4bc7a3c62f1c5f0886d05ce19d424b868b0fe2575a68dc66d0d5a128c29b8be116262f94103925722ad2f8633686c50c4e478caf9886f10da219c4398acb23321f7484a871f040e49a4189814b051614041f9860d0d1a)) (q (ReplayFast.packedGroup 6 0xc5428992b6862b44a4668869315ca0c548ad854910262034af48bd4862b334434982a314fa126c8ff84eb257221dc27a881110da0fec2a387f1096212cc1eb80eb02620c541cf4ae599a219bc5ca93990c8e1a4c9d7899110da2b929d7c69314de14dc9d54ae5a3c612ac57250d79fc6435c8f14ae58cee2b92594c36f0cb12b96594850715c94eae33b86750682057c19286130a014e9e91291e2a737126c43688670fe244a425992b920e203ac087808b23621d123e2c74b0f8a0e7a9c4ca2326870b945054b95972a4e249a153998d262a729c7d0e50d9d4e2666893410d321a4c69b937f99a21a4c5059375abd20d6c5be4b95972a4d0e3498a9497d70b945124b958d321a4c5f5886d101a2e5435a4beb99a24d043498cd10d9e0ca433b8cf917d54d0634c861b0b724f2a5f5cc5105ca2faa995c6450a4a1b92421c5232a12210a668c6910d262a6a666d3f908c1332e6658cd70b6a3342664ccc919994c4e2e08a649a731a445334ce18b7216cc69c42218442108a5e9cbd319c1494634b9250a5ff193422e52f787c20f228f0c6270cc647848cf52cba1e24b6437488070cc64a4a963c0e105114b162208f62a4d30fb4a4052678a3a1a8441a51a58d2e1b928b9c51924a941f614688489ca71a8c9dc4d1783ba45ca671c7550f064dfa65dc797101a4cecabb9516992b2d4c5b34b6d81ba0a225a9cb6d16a6458c1a48a2c96db2d4c19482f1234a2ac25a9c2ff05e2458c5a9926516da1034729900d1c9e57a46719021222a217c19c84e709361c7462f89bf1382345c283815f192a41ec2028cbb0a2641f25b6cb5324ca0bfc1788e53201a393c67183390a0a2db468b526586f61c2a671cb53172657a442b871b0d96186c5c74b5393f6143417f8b530e1e57a442b828d08260bc434e90a11c9e555c2848ce31a252d4e17f8b5326560a34178869d0a8657a442b850f0a1231e4aab870f1c9d2d4e2878b52a4bb004c3b18150a4b7085c9335253894214848bf523baa7a464c92c51c3902a151a87fc32f21fd200640091a8a3570fdc2fd51638636453e1728a68a27312843695109a1d206842d550ffa1061c6c9629156a16b0cbc8859225237932be2bf8cae8cdb1a243364b3187b22cc2814d4cf28ed404636295c899bb1b0466e4fad8c4a4b2a76ec347229d3aae03885e09bbf189496581ad2355349e1958b669a1b188c5bb448d87d61232411c6ab1045342617682ff204133ce37d90b50dfd242603b8908898f011c02184c6989f1fc44068c4e98e331c492c43878c5a0e1a678c5c10f652dde1cd8b7699cf21bc3ee8b76998716d49da920898e316d49e4483787ea20da5bbc46b29ad2bb630c8a978b824ef49d587b2921301bc24745e58c7616e42f248618622200a3d9c63f08de195a3d4c63b0cad1e760568248862318b434787f1101a0c423cdc3910b6247d22f2d3c30d610c563d8874f021d0c4648486b0861b04ac07492f685cb1a7414886bf0f521e741868315081a1c44af4831105ca215442f832f0e3a17943cd853709ce3aac430872c8f371afc1848197249a34fc4fa857925fe33ca2f2c32f0e2232a4688846f032e144c2a343158bca4d043cd831b06f61794186852d0a064934148869d05e20d5cabd879d0f521ecc66190832ab20c541898497029617a42f885010c1233dc6938ca119e231c442e85b920211ece18489f519e51e6e2f287b30f3a4d0454245e586121afc148879d061a0c6c1bd832f0bca14b4926869d13ea349c42b852d0f362124430c49914ed1e6e2bc8a968bcb0cbc3ce8861150a0cbc1958329061a1e743d482f105220c2424d902915da144c2988a7713f2569c52a8aa30c7e191c35589910f3620fc2bb85e5041e4b1c54d4aed86360dec186879d152f49345514861865e1e74554430d8f3a0c6c186840d05ca0cbc55843a18c3a44e2186c5050f3a0c6c186840d06220b941978d16861b1e741ab831b0522150c1868d171a260cbc3678edd10ce1e7c3da8857212a377a186c79d0e121ea41ab82f106361a7414886bf24b6126c3d98d4b19760cac196863f07f2142c5c98b1d192a2a5cad9861d08da0c3469e93a72b5649c47278ea107425664247479d8f520c6c5bb850d081a57a4172885f06560cb438e88610f3a142467381970a26151c2378b55250a2bb2673cd0916112186387850910c1330e42b95e898570d448064b77863613cc188850d18551ece24d87b28f531a7414886bf16ee1ea420687112bd20c441728857065e330c8ef84e71d56212424c8ce719e614e40cb4cc38f521034172832f21fd1ea628287a8962f0cbc91d86ce8f531ea45bb960b06360dec68b91df2746339c6868cc30af21e6a3d4c49b0f52126c92d831b06f62ddc178869d0522458c8ef853327464354693867f10ae420c3f79557221246a48e18e4f162e18c47d682fea2c7496c87fc31b16ee2ac2693c2f12af2542c67985b919e12dde178831b0d3a0a4435f850d081a57a442b8855210646a418882e506520cac3ce850910c2477c27390211d560bfc396869109321b7431a8afa90c32c349428b768f3b1424286870f06360872172c31105221a741ab82f12bd221543ce82e510ae420cabd886124ca0c4c096820b26950c46af48857221a0bc434e82912aae43fc2f9831099c7341c9b38c788f530ca43d9431b8f52) (q (ReplayFast.packedGroup 6 0xc543c2886d101a21d40418671062e3234638c6990d612da634c8c70959743848cc885d0d62198c8f44991831210ea43ad19321c11e1633883150b82020c55545c9abe6496218bca31062e19c450b82e513fd0c5e3488a4101060c5c52144238a620c861bd86fa862f0d7c5188321062a1884338866f0c8e327c289925910da26445198a35290a2c54517408396d2343c289869101060c5c9d58a2a862f020c33886910636284a041c67116d2343c2898697062a19d4310808306360d64197937f062e19140a5850108122802041c3150ce2349498e8b691a1e1a5c04184230a06103428e937518e2172454f44238ce20c5468785131a4a2da4041925910de466421192091596490c93a85c996d2343c2898675140a3464500442396d2343c28993ab142d020e6878b690ce2349428f840d0a06191434b86bb062a0a8c92c886f10ce1b44876808306b627fa110c39b0d2e18f42e0936d2b26206c8cc86d110ba43b41b486b2833721d488d40838fba4664310857707360fd43c290e125d6108c0cd82210b92020c0d78779041949d69d58a24a31b2ee418d8c1296d319c418a869116d22a1498e8a8096d319c418a869116d2284c98e8a0e96d319c46928d0f0a32103429185250a260c543488b6914aa29dc93a8aa30b6a4c325b4c35b062a19c4178831b1a4a343c2929259231a219c2f791292ace052c5b492b114312da618a8d250ce249644339129231a17bcab3814b0d2e2df4310911d2a56343c2918a730ce21a5c5b492b114494dfe1978359248d490e1cd91e3248647ea9b5c5b527654c361ad930d2a154c7631085c124b24be631e869710de21b4433881f101a1b4432c86b306d24ff28c9d19323c5463634b918d21d94b668888a44a4eb194434986750cde4f041e195732599493e05b845e9a4b1a445338d25249e18f4531524f862a18843388697248e54bc5314b29903e2ca2116c231019208b28b9c5c903ce54f27bbc14b24bd348e894924e89231244995487590ea4822687d1731a1e19c418a86911a462f4c62c4d23a4ea3ddc6918879221a466c95c5275a2e619c434b86e90d2249061ad8a12a41f0d54978519b82964ac2691d1730d22348c5425173862a19c434b86211a1e4aac1aa835b25e227f21e0c3c108b9348e3388d2324ea3dda87dc69114813dde3488a670ce21a5c18a8621255634961ad8a029a4719c49f08d23062a4634692880d0ce21a5c374869727a64942692c31510da4962691c6911425343e33883150d220c6c68788790e36284c19791bc9a1f19c434b83590dd120961ad8824993b0d6464e4cfda1ca1baa110c5f90441337e1ad911b1449335e838880725b1327637586e90be24c725fbc15f0a0126364c68f7725991f861cd86230fc12dde0398077032920de074812b25f11f8623588368fb71aec148909d21bd19c653286711506141c5538b77062a188464e86cb10de46643ed8bf70a3a1f84529831514ea28fc69490e1196f16cc5504c9d8a0a2a3a3f0c7db17ee147c5bb8c9d062a1f842838a3e97ef1a44556831524b21f6c553863d10ce1b4465b86e48fc318641cd87e123c519c63ed867116ee337c66b8d2522e61a8c5fb4cdf8fb619c466f8519151d337e66f87db16ee0c5492c88670da254fc41a4cdf96ee1f6c92a8cb78d462842647c61907360fdc43b8473233519c63488aad062a32dc92c8671101628fa338ccdf191e2a9c18a9259245221bc40f86730ce242c455093b713b5337e3ed8cb714ea33463509606996f1f6c66b8bc1195b0d6c6d74c8f8fb60c543488aad0c42443c5294c7d8c7a1baa3edcaaf0fb6294c3268a65062a2ddc3108691054619bc4b490d5232e477caa986fd0a262a3c53a8a8306aa1b2ca8a818f27360cbc5f98a108fb71f6c63e8507150531f65328b77155e193c5cac3150c421a4433789692a322c525bbc69115591f6e3488aad0fb62992583c0e5091d1f8687d95de8fb731bc5ca8aaf062a1a4c348866f0fb6150c288925910de1f748cc85430c42554c2458a3f073611cc8708b77209216c42d993f9104632d23edcb95160e0c543108aaf0cde32dc67e8c7d2aa60e6c65695df0c7e11b41fa87db0fae1f243f090e10b6216cc6478d22996f2abc3379197172a2c1c18a86210a0a329c63b863f08da0fd41cd94d70fb61f5c3e487e121c216c42d98d0b191f4934411851324812e5658383150c422abc3378c8f1a1e2e5443787dd18de554c65b8b77193b14146924c6f8d2225a25cad25906292c1e24d8315147e0e6c9b59258901721b43f8849b10152bfe28b849b0c424f3a572c49b0a2e4f3a4bdc6a312ed0c563498315153125a61bd8710862b1a4c52f83150d2e4dfa275c14b21ad0c565ca9399062a1034275837b2499246e1f181fd0bc113ae2759399062a103429685310a2619bc5ca86470ab63344349891b19be30ec4bd899110da478c25586cb18e62c1c30b93dc923713ac18a840d273214cc29885130cde2e54323855b19a21a4c24d891b185a25a464e93cf0c2e189c57f93dd18dd246e337920f1322179c43686ca89d70c5420693990a6614b42988513172a191c66886930cde13ac526891b14dd13ae3378cdf132221b419786ce862b0c543499388862b334418a88670d96185c25591e30cde2e549cc86470ab61a4c4518a3927ba275218ad3990cde) (ReplayFast.packedGroup 6 0x4c849ec4d19835a2c62680cd1118b6340468c82a30afe34dc2c280111632071419b81ad06923802680ccf11a0134462bf85811a22175c6804d119a3e344468c82a30afe34dc2c28011163207140d68dfd05ee2a9a68fcb8f1a3e33c4680834f1a3134062bf8d370b0234046a04d198e1a0dec66c4d119a2215fc69b85811a82346469c857f1a6e16046a08aa70b6a3494008834f228934e62bf8d370b02350468f85d7154e16d42bf8d370c1e17fc69c9407171e383c0d68b191a7f06241264d39869e34963848cae9a3f34442bf8d370b02350468ccaa70b6a175c7374d11865a0cbc58c80111a95343e07e8dcc9a032a9c2da8eb699ef134422e4cf18afe16042eb4cd58e1a0dec66a4cc3a6b232e61f5849299530fb440446ff8a621bfa650c3eb22dd327630d910e991b10345474c8b8d2e146469193d698e33c74222905098df419482d84411e4931ae8268fd90b42177c8314c678d5a128c5ee4a9788122a5a632c64d07fe119a62cc06500c213ba60cc64523492fe632386ab0ab52fde030806509d92f3e1f083eb08b92ca630d863d0d2e2f3c594836306ca4eb2594cbcf0c3618f434b93fd265a2ca443e4bcf8c364be436648b7807622da1e2c02907892f2e34c8cc2959f289c5678bcb0a0a2f3a5eec04b009e13825e7caab151a147c6808a5097972b3c555850514e614745464bc5a3f202ca567ca2706be289c5e2815f159d2f165e28bcb0a0a2a325e5c51b14e52f16528851328ea102433e8bf6977f0dcc1b6902a976f0b740e74ba981ea4a725d0c04f29692da60af8832959f2b3c3048c3895db0d649c84a978c9a119a489c3ff26c9216e1ef83c88a031b1490a85008537020c36284a30a6e1ab414d8ace8cd315dc31091132379179e89b8318884b199c330866910b5107e21285e7083d20262c0857f0bb91e96103833506b21e923c2c61b0d991c96403887f1012457464e469187ce4f6a338c1fd038117260fa93168b17020c16782cb03f649f2261c08f005911f6196831288f30d6484291e527ca1b321ddc083007600e41664317810601ac01d803900d2554218ac913143903b636d8fee81070c5404183bb0ce211f423c869b09320c5c35e85c90c424964861886f10da219c8cc87f10ff62034894858b096212cc35a86b1277a2ea41ca80ed026616d416a8515081a2a7c3838a5085ab130c89f83b705aa119408d45c98ce211e41dd80830d2219bc4b4911714560c861728a12862f0c842e4847908fa0c5434887850a0e1c9418b924314251c96338847908fa126418a8691152e43ec39291e8952f1a6c31092430d9621b440686b10b6a28ea3c2c5070f0a19c423c82e515da19c423c847d0d360c543488b691a3e490c54b4b698ce21a446328c6b2682319a576c3bb0a7211f4338869b08f20c5434893ab144a2da46618c0c8f0b19c423c847d09320c542838ba1062d172634885c915091c1e1bd93a28b9319c418a85c9140d0c86190867108f20a8c18a847d0f0a103424192430a161c1a3c2c4990d36146c92c886d0b921fc43fd880d09664a3c35a8133228d0c8618a867108f211f4241843d0776020c348866f15da103419095b30f0a2eda190cd11152e14b4323832095db0c54338847d0d361a445768aa8976f1a4418b8c8a972b022c92e4a979a7e120c65c47e18aee1f823ceca072bd6280223eca9708fa11e41dd86710cde1e745e5911705ca30c23cec67108f22e54206879d15ff0b94507479d8776477c23c8671062a1a44337911713ea1e7460c8aff187d2e56aa183ba952f11e40418c6e92270b945024875943e0b94503479d97f20b9462c447d88fa19c418a84790776020c348866f12d21e744899543081a21d40cb4913979e445c1728c3490eb103428985c10c3229dc29d887519522f7434e8a9690eb126c52a917f28be1eca3cec691010611e44b4847d077619c418a866f2aa6193c9cf8cf7081a32849928aec88fb1e742828671077611e423e8691010625a43ce866f2a862f1488b82e518511e76348808308f225a423e8671062a170430c83bb0cde103492c886f10da207c4068cf12a16193c503955319ee2eda23ec47901061a444b4831508f24964436880d10de207c33885c10c320eec151950b0f3a10340cb87b30a2611f23cec4790776020c33791970c9e550c5ca8bb68f0b141c542458b8732171c2c547258b6a2a8a383c317147511f624d87f109620e64259880d244e188492c915b23fe219c0988811107a44a42a392b909ea033c07585ef021e1d2c3e8847d0b8219641ba86b68d270d2c3ce46438e22477a294c63721cd11e623c8a1b1a7219c418a8a63216a280a241c69b0766190c9b54479a8ae0eee0418a6901061a44558831524b2020c5558671191a1a743318c7110ea0c54310878510de46642c583992a7a00cc436880d2b821fc404186930d2219bc39286390c7e14a468c8707081a1adc4899173177e2a9468783c3259a16bc0fb85e109060fbc830905708f20eea5dfc63f01062efa68cc63f0106343c52b92291549343e0418a788e4b19c4646869d0cc61e14436880d0fe221bc40f9199062a0a8c29489130e4914a629486b69227020c48947258c42196432b80d12a7a07942c58399006652dc392874b0efa44040d784b3001e043a646c785279219c2638c67110da20343c28c7090eb)))) (q (q (ReplayFast.packedGroup 6 0xdc40658de91d223a2409f857122c116d60e482f105ee07847028e0703324c240e5827b0f0e38b43ac8b1d1bd216d474480cb168b05fc6b545b58afe1604a7f8e8f0b6a17045f84b1d86e2031c72e841b1ad6060c6d64add8262043a4dbcd1f043e02824d1cd4b18be391448ac3751c59236e0f082dd0395236606080cd1b09219630785ff21f519b689093051c7d0cf62da85b3154d007600e870920ad007600888650cda0d3c4fd8585002215fc0e2886511b2183c344801d06aa0c9c19e89a323264be446d48d9867a268c2bf8c5725f22b72336c33d003a0d544d1860f0d1215fc2c2831f18ae2b7433681c525f22d12336c6070c1e1a24339866d0592347c1364865803a0d5c19ed057067a1c2c1bd8bc2867b0cf400888f110ca0cf40088d1f15a200742bf8bef134639347078363035a2e9c73748658b022fd42bf8b1d17dd0cf62c08bf50afe2fbc00e89a3067a2c7472683691c650cf600e83550c0e183c1dd826c803b160400e8bf50afe2fbc43285b1067a0ca446c8bff0c4246f4437881f122a09dc4db8bfa922b183c2ff857f003a2fbc46c8bff10ca16c419e8329237a21bc8cc953d035234fc2bf801d17de23645ff88650b620cf419491bd10de4664a9e81a913461a243398ad111e23eb459982cd02f2440246cc86500220074568833d0b6216045fa857f17de2ff434c9373174d0cf6432801d122a15fc5f789a30d121614339833d17fe0044568867105922ccc46c91a2867b16c42c08bf50afe2fbc91d81a9067a09dc5fd863b21f121962c0801d17ea15fc5f78865163b16d45fe4865803a15fc5f7886517fe00445688b1d1722383c0d68ba7869e2cca5c8c0110afe161469281c50686325258ec9a31c9a007448a86890ce639bc46c836f253a0b22432c01d0afe2fbc58e8329237a21bc8cc953d0352061c2bf8bef13461a24339940d10ca2cca58ec01d12222454737832f210a2e9a19ec57f17de268c30786890bfe19cc12582c915a20cf4599401d963a2e4462f801d1a4a268c34486731ca23894ab482dd059a2ea46e44c5f8b0216140f981d897274c946f04b1d963a1c225c8cc5f17260d8400e8b91068227ea62fcb1d0b62317a64ac60f0c0e160485192a497232e4458e8c5f8e1234025c8cb910546506400e89a30afe0d141748dfd2b06277a07bc0390b0a160c04a80f700592e4e303860f04da0eec7404b9185d2268c1b08e42963b00741a789a32ad2390c917801c937f32545c848f19c4e55ba1ddc5810b0a07dc0ec401d803a0eec72c48ef830a473a1ddc9a31c7e0eec1b088ef23664212477c9a311e238fc1dd88ef210923c63448e3f0b0219cc16482cb21464c321ddc04b009a36fa00ec9a30afe0eec4df801d00c246fc47881171b2526fe1dd88d9937e004446c88ef15860cb48428b4491b30cdc19588d9210a2b724dfcb1d137e2e4c195908518bd2c7619c8d3c936f18ec32c43bb8b0219cc4d186890592428c303860f0afe16141dd806500c601240e0826f0022462c4db87091b990eee4d186890ce60b2c1dd860f0bfe4c5c1928b1d0d920cbc8a39173049e4c2c8e78c2704ba49947414b1d8d12183c98b83250b0219cc4d182c92146181c58e8c5f0022347c9524b1da62e268c344867305960b241968b1d0022347c0bd8d38963b268c34483bb0ce64c2c87e85810592428c165860f0bfe2c7405491cf049e09745d48e431c320b746e05325a81e376a98bc9a30d120eec33982cb01ee43f42c082c921460254303860f29b24c3e1b08274a61b2ea46df52f985d206b46fe4dbf9b7e0b7470b529d9a3e38ca90ad2151bd5268e4d18a71282549d675483db1d3948566ed85a11be5335666a8eb6a2df1884a6592589d370f647454e079c0a518c70d4d4b8b0216149f54d419d0e16247034d3d91de0cec197916e99ab38942d08e9a935b15ac27849a38b0a15fc6a581fb0382004490a89a30e123ada4d1c5850afe352c0fd81c10022501c15f803b0b02350466a8d3d1ce60cbc4d185b3135a42145124d3d8afe160469e4d418afe16046a08d370b6a2a9a6a5cd4b26421c246a5525d83fe5592921ceb71d22162470852299a8e37ca6a5d2150afe3adc7488e110b12352c69b4d199a6e34645c750858c1e1a2484252158b02080c2bf930e973f3eb45cf9390a4130fbca838075101147e61f791a4a3cb080c65451a58402202268fc57f0b0a347a8cbc3731cb9464e2bf8a9ca2ff460c95e5173806e183c3449403064a451c054811321f945be303860d0d1217fc5a288f129b62b0a8adcd671cba10647315147865e0cec56e513f8afe160c28583aca26f35646ee82251bb1236e46d88d929b1444e34c94dca203061c69c50fb81520942873c07100ea0652861c5810b0613441e44df99bf2162470d50b5a9b20c9a19ec33d234526961f29412934715fc4d289a30c0e183434485ff065e536c62b5085a9b20c926a3d4211bb134f66a38d3ca0b70ab47054e939d263a1c20c8d6ca0af15fc2c085d71a0337346804b7188e62dc2826ce111c6e08946bb4fd99c2239441568db49c4f15fc2c0807300e2176a6e6c5811d6e352c2e085b31a89352e2bf85812ada34ea69cce271bca37841b78ddc9a4b15fc2c2823b1a3f07e40e04d119ce639441b88df49a0334045c78d1118b615fc69b85811a8217fc55385b51a4a) (ReplayFast.packedGroup 6 0x70a0bece2d011e39140be83c68ad708d46e980eb011e391409980b7021e1d2c39a81090afe161417e81c51c5a087c0e18d6b048a0f1e1b78e5c8387020406480a0816f08d46e9808f1c8a02dc0998109006219ec34386890d0215fc2c085850b0619cc15682ab1c0a397401d82fd038650648df81c505a2091471680791d1e087c70d8d6b01920114a2887330e4e0b0c2e38e872846475211ac23502d237a211ac08f1c8a0dac1ba8e791c5a096402c8e1a816f15fc2c081db03de3a3c1f685da811f023c05b8de9046a38b40ba9196839305d472e417183da0b0a0b2c07f014102de0b48234811f08d405b87470afe16140e48d6b006e023c98381711c0a397415781651bd204c408780e701d243f40258dc28393072405b918311e215ac6c7807f078e02822b5c8f10ad608d405b87470092340404a89b71bd204c408780e701d243f46e18add80d2048a4dbc6890ce60514853914291e315ac0e480e5046a02dc3a3867b0d0e014c06380bf021e37a46c780e701d20514a7680951b86458405d81250ada113c26b456b8546450c0a48e8a878f087c92e4235878e37a405b91831ba608d46b5856b1c5a05140e48e8b0ada45822b5c0c9136e51421e3cdd3046a35ac0e480b72306514c10f89b724ba38b211acdd301d623c40e480b70e8e15ac6f48131021e0a8ca038e05078e08d40f491e51d1d0f1e0e485810b060f3c02b91e51d1e171c1ea8c951d0e1d5c1e3873f087a113c98c8d8e91e301146a58e1a8ad715ac71688f1172203ac05b8747021e0a8c15794071c0923c60a281c901be00dc05b877702563a2c6e183eb216e45f470d81fb1c0a05f472e822328b915ae0e4803701d602dc3a381ff0ad6043c0958e8b1b860fac8be456b8b0a15fc9838e05055e2e4211acdd301d602dc3a38de90262043c15194071c0a0abc72e8235103a38b211acde90262374c01880cd0e4e1cf45a280311bd204c406687270ed600dc0e481090d0e1a242c285830092023401681070276064c2a18d331d1507260188d4b1c36011439d81c91c5a077c56e8de902623a24478856b0e4e1cf411a8373043e26dc72e8d6b0c1a17fc4c881712662374c5a2d4311b1d2b760e48e2d016e1cec8c18b45136e51440b48dd2936f15fc2c2821f044a4cf470241c9816e1ddc6a58e1b0e76460c0e48d8f15ba35ac03f89b71bd2028410f8d1f19ee38124dbc1c91b1e2b746b5807f016e352c70d873b008a15ac7449183006204c44db8e05297a0774393876b0e7a02cc235819295bb07246c78d4b1c361cec022856b006215fc2c293071c0a077456e81711ba602140be8de9026252fa56ec5850afe4c1c70280b70e8e3974157817302fe374c6f487a381d62b720e4cd4b1c361cec680856b19fe37a40988e0503ba097473c81c905be1e8c6e14d01809207fc05b91830afe161401d940703824c1c151821f1ad64d84a28812b1ba6343c6e14cff816e1ddc6a58e1b1c0a05fc6b58cf783023974114945c8e773a2406580cf1ad605fc6f4456b879e1cea05bcd4b0ea600c470d8045016e370c095856b192a1c8c67b8cff1d1133de67b83eb1d1533fe06880cf1c5a33fc6f44cf79d1602dc6e187530292213c25c81791d1a15642744c959b8616042c183cf0e76479474783d51d0e0f2458ec4b9109d1cee2bf8581163902de05b87a31c59072e39d8127817e523a05bc13b1c36011401886070c1e16042c1827703be09bc0938123004632540e58073016e035406c83c71bd23a2474381312855072e09d860f0c0e09dc13781270246008c64a8e1b03be0114018857f0b0233dc6f481310e460f3c0e54cf78276183c303827704de048c01180bb024e0654745852f0c0e18342b68cf6992b19ec05e80d1019a02ec7448de908a2113c0ca856d22452c7690e944691e315fc2c086550bae3a3a3d1c13b2b1515ae0f18cf11d1d072e2e3921d1d1d05e625c85810b0612fc74592f71d0d02d602281e30e4501667488059025204d46f48e8b0ade458202cc179016a01640f080450afe16140e48d1f260e087c6b5802f0e461c648c1877f0396002c05041c9808a3814a248199242502d60e482dd1752370a02cc1e10afe16041e78e910f46370c16e918b0f46370c02c8057079e3a3ca238e9b07aa03942b58e87092610f42278d8f016a338c39e41c985ce0bf40e482dd1b8636b470282ad033204cca2081e1008a05e43d187191a2e1dfc10f81cd11e23a3c2d08e87163a2e9e1f08e8a963b430c74547a38afe16041e785c723163a3a2e3c3cf1d360f542dad0c31d0d0bf634486731a4a0b2ca2741c99b5a04cca2081e1039201147028199055a072c3c0877f0eee1e8c70382fd02f233c438c85c71d1d0b5e1e791a5288d05e60f08b1d1c0a06645d38e2d1a0205e46f4877f11b6072c6e182d7027239e48b08e8b04ba15b46c780c51d1105e63ba8b1d1c0a05e46c780bf018a35ac74485b51a0237a405e8e910ae24e022dac21f047e4c241548e5c82f334046f487750b6a1e8c58e8e0500a6078412e8e7905ae0d8c17e8e5d055a05e46d645b5963a381417b85b52612370c13d8e2d192a37a4680c36b0182518473c4c95827245840bf8d6b01963a242b685711d592c7658e8e2d174f0334064836f1bd235ac5c8c17d1cb92c7617386890afe16143398d25260e513c72e8d6b0596)) (q (ReplayFast.packedGroup 6 0x2a523acc3ed23491d063a0811c82330e041da401783ce0234024803721fa1a1c3448119020e09743ac80e703ce096c0248053017a046c00b82df05ba390c0ff8141194239fa00bce1905b2384c70f81ff002d1d660f3825d0306012412d85850afe4c1c02a87590f0e219446c8e1906ce385a46cc5850afe4c1c01b8055017a0b7c16e8e031c8606640ff91e50282073403d8e8107be168473d48658f0e21941b38e0329723862432ce17297238023f5d21102351d063ab87cf0769079e06680cf0d0e1a2446c8b851c5e0124046803721fa079c08c81730ad7061408341e79b76079c34486730cf61a1ca0b85011c6210d42af933100221442261c0c701264ba4a4343e987a6433a1d6c3d5219d001e003950f000e0fa4003857f0b0a0eb40ed8ea909860704008856b0a8616fe3888eac8ad744fc0be44c39d5207a470543ad9722001c4d292750e8200f42bf85831d3a3aa4067856b0986510ca1f9413075a35c40b7807300f2104c6ea94ad290e371439b81790fd6061c43284810caa0a2471844c389863a542b58741000e269474e80cf1d52516c6d8803105862e9a2b5c0070afe4fe45c882e7122a2e346b88741000e269474e80cf24ea2d5c2b58413282632546ea85bf290d325600389a524ea24546b88b9105ce2e345ab856b08261d0474e80cf0afe161403c816f28b61c8c8c180a7043e0704705822902ea399a5d3c76b03261d025c6c031006600bc5c68d5296af352c5ab4915922a001a394c0eb0e512e460038b910afe160c1d684391ae12e463a08add000e269493a857f1d522e446d88e49174e4fe474a4ba783de1d04063802f000e011c1618733005e1c8c3a3857f0b0a160ca0983ad00f2104c051886b0012087c08781c120b5130e261800697231d04063802f15ba001c2bf8583075a4fe4209816f1baa0204051873317220b0c74a4b9183de39225c6cd5b287e358a5c4c57f0b0217042dc899682f3012c0bc4b85819a031c6af4b5f825a37125abc047008a38722b5c56b000d2d166468a5c95bb04d472449b7819e34724d1ca8f081a2d7a478c25d0cd915c62b8871090b71b6c38848098b022e14404833d0b822e223a0c8f110b6001c2b4874091e323c400349158b0615fca2148f1aa1e37ba477c203218d216e003950f1d5920262c08b8d17091d065bb94128abb1574818473b869607022edc43d0a3e576a2e3c7870e8116d609c81948ad715fc2c183ac898715fc9fc43bba112213a11acea71d2a12fc6e241e7809603f426141c9a69e0282003c0071d1615847484007800e3a2a020c0c72309003e03180651011001e003800f099e01020bec17d151d001e0038dad026e01066e180071b5a05bc0bd8dd3008237a20e1c0492541010607780071b5a061c0c28e5d1ad6020402094530e661cbc3bc875d02a20cac1b889a31c8a386ca1f93091c0906be0a183eb09dd05f62bf85811a4105e607a90fc81ef03d4a35400f801e3a2a05bc04901ed023e2c0858310b5003e00780071b5a01660a18d32801f3a347448059011e37a4067800f1ba602dc6e18179230902de0478de9000e36b405b81871cba0dcc1b3856b1c5902de0038dad01ea00e4025800f11dd023e003817b1b5901667448e8d000e36b42a2817b1bd1010610f8229044e381468f8e2c801f001c0b78dac800f001c0478e45021207ac0f38e2d05fa3812003c0b7011e391409980071b8603a40208d6b00b2043c39d800e80b3023c722857f0b0a0a8c15682ab1c0a397412281c48083001c6e180e9008602dc744808f1c8a04cc08480310afe1614065800f021e0a8c1568e0505fa50640e28e2d1d1e511c0e1400f81d2010c744808f1c8a04cc01885810b061d143a58751219e0f3ca2383d31d0e0f2425c811f05ba0eec70d4007816e3a240478e45026600c4025823502fa1d2c02c80071b1e010439187770b6a38141568233021e374c073800f035e130c6b582290391130e2c28583006e130a2dac0b71d12016411a808f1c8a04cc0038d8f02fa1d2c08486890ce616d415182cb021e03ac0ba8dd28b6b023c08482fd1c5a01047228133006215fc2c29419038a3a3c0e1c21f2879001e05b8e8900b205f43a582350096023c7228133006215fc2c285b51c5a001c702803b1a1e374c075810f05460aac1689419038a397470d8e8f043e091405a8d6b2306070a003c17d0e9616d471680b71d12016411a804b011e39140998031055a08cc0878dd3000e003c6878723006e1ddc6b58225035d16d6025808f1c8a04cc08482fd1c0a0ab4119810f1ba6039c56e8d0e80b3023c72280d1018a38b46c780590b6905f605b873b02f916d612d8e1a82fb02dc7448235011e39140998031219e011c7438ba7006202dc7448235011e391409990cf008e05f211ac3cf07a605f62da8e8a816f023c722813302121a2433982351ba603ac05b82a3059a043c17e87451c5a1ce40be8b571b1d05f604781090d1219cc05b82cd05fa38b41658e450afe161406c83751bd23a442b88195069601d40e040b7811e39140be8de9122a05f46f4808f1c8a171c05b8d8e8b8f0dac2b5c25d1cf102de0be8de9046a374c075808f1c8a04cc05b810f0e8a1ce41e3c0c1286105f60478e4502fa016462f8e1a82fb15ac70282351ba603ac0478e45026602dc087874b0e6a38b40be8d6b044a) (q (ReplayFast.packedGroup 6 0x8947f242218442240a3e9c2e526ce247c0f388cc8f830d3c1634771835e0064a9f895b12aa23ec18d8919062e238c176835b2a5625623a6c6db1f851d0609f88d08dc30d2449145fb808647da2f0d0e523c50c5e14b83168ba306b491d45a9a4d6420460c45758cc620d22b5c35b05e20dda25dc51f183111962bb884a889b1064a5e43dd876a23ac1748906876b0bc417b88dc8753186c58a438786aa449200cc019113622a444982e511190d7648682e512490c3e364871086171a642dc86b08033006444d41e7868e039a00cc06b00d2079c182835f25e200641a4830f121a23b44dc830b051a0d740ba92ec86bb1a740348039007a01b41bd84f12bd2392c79c90131c8e0c8e42a84af0e590c3e0f3801902ea0c3c976401983ce0d7c10b831f064644bc941867f00320c3e3648968803300640738968803322bc3278067003201ac03681af05121784138826d289616a40ec430b921a23b417689b883cf258c48889bd03ce2d4a0e4c07f017e0724a4741e7937a244418b9163052e24a20e7cfad066231fa0e1c28f0c4e0ccc91e41af8d1e0e1a09fc35101cf083c31a9454816f013402486130c1209d2044c0d90111023e1ee83a881130f7c227848e80af16c49034051a07a54a480640178002005c028817f1b6d014e34b8b7d0d65014600b8185002e05cc00b800100a6001c1c886870d1215fc2c2810700a2015c6cf8d7f01d203140618ded1bba4c1c3ac8c5f1bb248a46ed81891bca0abc087874d28c5015e0bf801680a300dc2c285830385005e00b80c900a238c402b8051016e000405e90a51bdd015e0448051016e000409f8def18be1d6402b808f01ce05ec17e413f98be2e4c09f916080af19ec343805709b904fe62f875900ee04fca0e82fd011e039c6e28e4905ba387a073c0070afe1604705931501ce3aa2044c08900a3005c0658051000237b40a380c91c5e02dc8b040e78b122fa2028c0bd016e40c41f580b7002e032405f8001017a35fc6ee805108a2124a028c05100021d6412d92151be637ac0248db707d602f400383910cf61a1c2bf85811be2138425f8ceb12da351c8b681f905fa050c65040b7802e02dc2af80cb000237b42b78ea2816f000404485670aca37d2044c01701963a7200bc017000235646b8856f1aed015e1ef941c802f005c6b680571ae650446b84057802e35b40008d59017a19ec343851300ae40c426d40578cf61a2434085810ce60e2c1f08d70802f3554003867b0d0e0ec41c080171aa603a402b8513097e138405b80e7035e35442228088835f12fc0038381017a47c421e808881cf12fc2898007070219ec34386890ce614040448a6d0a2e29aa05bc4bf1aa603a4003838100023564044843f1ade15b46b84057800235646b980b70aae000402b8d58816f051c6b84057817a065200bc00102f63562000c057000e031c06081e7000251146a8875904b635d46ae80511ada0e042d080171aaa02dc6ab80ef01ce06bc1dc8465283d06be0288d6d097212fc6b98d710ab206ba073c001018e005c6aa9445018235440f3825b1aba1d646ba80511ada16840738049017a1a242c086731aa635c41f5916d05fa358c1668d5b055a0b7459640b7800e01446b68381016e53b46a98d73097e05e6a4c884e802f031c00081e7288a1d646ba80c11aa2096c6ae80511ada168407380491a1e005a073c0070afe160401d80e71329005e00080c703ce03046a8825b1aba51143ac8d7500a235b42d0860f0d1216046ab80171ace0c94512830b04ba35a2073c5891ab5005e00080c703ce03046a8825b1aba51143ac8d7500a235b42d080071a4a356c2c4857f0b022a52000c0cf0002079c4db81891cc609741b38e7c800303040008d950182000400b8d91000e079c3ac8d970b0a15fc9838d810b1200dc05e858107d6039c6be8c5f1b0616844cb916d1b0e0b745f440e787d6039c00380c10002005c6c8838103ce1d646cb85850afe4c1c6c08589006e02f4025813d22da01ec6c381f31b06168409087c71662104c24741218332015c02a87870efa1f040e7946305da1742073c0c10002005c0f385850afe4c1c6c080370c0e183423380e728f603040008d9481cf10f40608d9101ce0fac6ca40e78182079c3ac8d971b2a03046be80070b12079c02a80bd0afe160462f8d8325c216843e989970f0e45b49a88d868113014c02b8740802f19ec343808f07be005c226808909b6157c9c34089818200041ef90c31b2901462278016800305cc04681e70002452a00bc5810b06534a000c017009200dc04690fd01ce079c12d87590b0a15fc983805100a6015c02a8007006a19ec3038575087a1144227886502423a646e38e231bae383c6a7838102f209740cc8db30e063a0400e86e10dc60d7408787450e961f2c3ae87130ef60ed40458089000212ec29185fb02aa0c3c3b8435d9b6616142bf93071c1e0abca06881d1cdd04862c281e70afe4c1c3ac808d009200dc87e843d08a2113c43286890ce619ec343850104b6015400383910c0e183c2c0856b04ba1c0c193801d024237e42c48d4125c2380c2d087d3144a1e1c1ae81d08243113c2288049006e023487e867b0d0e15fc53e85230a3229bc54484d7024212146508285266115ae34386890ad521960f3825b000e15fc2c08e211c1a3a5c75885890b42) (ReplayFast.packedGroup 6 0x3248674b7d8196521a372c6970a321b922d4c51f0b511fae31f846f16f917ae2f785eb17cd1bd65c98519249102c65c985190de9002e28c8b930dd21bac40392de8013077c671873d0162002400587ea973302fc8c381268ddb1a8c5c988070a321aec24d84f50bde17cc376907d10f12e4e28c887f25ca31f455349d3840e18f413e89d32ab92e461fb93d123c52e361bd8a66970b0fb424a433f867e54c41098297256618c40de959a96fb151c6518656966b1af48d543a581ca50041d2849296630f942474b2d8e361b3a54bc35b223529b694f94ea8b2303ecab843338b223e02019c03300620ccc62442b5856a46ec11849bd86720cbc59a40198032421214dc019053526e600c8ba0880b006420241b9803206e24dbc01927b926be00c92be934b0064ad844018032100210ac0190429268600c94e0933300648b649978032427a4cac01925e925de00c92a892db00648e849638032474a4afc01923a9256e00c91ce92b3006488248478032211a4aac019223d24f600c90fc8823006485d402d803200b203dc01900f5026e04d841084c7098ca8b49398bd217c467e86ca926f50bc36e493380320fac8af421d8dbe08721f4c04707d122360a2888c8cd31ae433444238dbe108a421c6a1108524a628c92ca91ff189447f43dd88da0f72492c6c724b5176e36f85da8e0f1b7c38349238662311a48fc62326f1238e09588e28dff03ac695411987a2046204ec40b01390b6604182d8894b1ab437f438f894a0e3a48cc539152d245e0419276922b020c930491181064c2a164c08305910b3e04182ce8597020c165490d8a6e319a483c0832b21179634c85e492071af479f48ff8656539247dc61f2751194e35e865291ef1a5ca9548f386b65502162c035058923b6643800691d7020c9d848e980320fbc100918091cf4d742a2918691c703a408743e9819e0fa2470c4190e81237e09580e9097e1f4ca1b48dd87362cda46cd5a711ab0cbc19d89c691a33e841b5900c88f31a8423c48cd8032183c85a48cb881253aa463c6af0ab523061ff94ea8ceb0184027804b00ca19bc33a9096917b17f43018460917704d435a48af9eba11047b048a980c2017c0ca48a3809e01247d78efb08823eaa033c13d07c2019a166c0830599226e04280c10e8a1d1c39c875d0ed24c640a985170325224e267928a911b50d40ca486581b2124a40ec43d0bb6576c28b8a868fff006493447db897e46123e9c73f0f9e53ba3b8c1432b7d1d3603980710bbd149e2938a6a8e83031ca43472587ae0f6c82246e1806200bc75f45978d364ef22b5c80d0f421a74176951705c616c48ac43dd87ea18fc22343b588e647bc28a87fe86bb0c2466781ad06ba1e4c84a8b9927210d76ae28cda839f0cc410381cf1bbe0da45cf434d80321a148b3913486470a3417692ba843300cc977409d843202e404e431788e611b460a42d986864232153c01900964642110c2d90835079e9019566835f184c21d413f9a1a436caf540e787f2438caf5406b8d4201aa036c6a10a3a4f52035c51d0dc901a641a90e52c09019e26884e8807b0d6c13e906f2a9100ee351832f12ed00e631e8658806f14643929292803301b44548037095621b440680192bd2240a00cc06b00d20c1400c806d115200dc25588670da2087c36486df00ce18f413e95490e120a243738feb11e60c5c1da403780da006401b8039195a22f201cc8cd006f039c00c806d11521b2436f8069007a01ac384813f006e18dc318893713320e6c182890305e2405201bc13f00321b7c03686c90e12083c07388a90d2e1aec01b803b049a515413b8329007226648de88730e3e15ac481403980d200e401d803d00d6165c93885b1060e23a417b8f3b0d66393c80a8fc3054e0c8a09fc20f003201b44548697006e00ec01e863d0c3604fc126945504ee0ca43c2924710de207c32c85b10b82165c1ad88fe827f006403688a90c6e18c498e801900da24cc8f188670da2552447f40e7915201b400c803b007a231c4ac8b290b621704b06895480db01b4110874101ce01b4110834d06ba06bc09f81e711960f7403688cc87bb0bdc00c8697237254aa09fc22101ce01b41a6835d07ba04fc46043dda52a00621aec1af003200dc01d88e7117623841078637049a079c474827706ba237a1a6c221035e01b4a9b8343069a23041ee88ca844301b40738019006e00ec01e89b9127a235410793e30c6e09344d78277044223b4938833f134224941aec35924f50886110801880db01b44dc895f06ba01b4370831711d91b8600c806d044326e44af86df00d200e401e806b05460bdc18387091e7640542578e4f00321aec88a890c80db039c110806d00d601a43b882a3060e06b401d86e105ee0cdc7df46e180760bdc3a6406d8ee206b400c833700da1b841ac9523154d1dc63b8850f12711f0635187da8ee31dc4a9b850f11c11dc600c850f11c20d0c48b831b11ed0f7600c831b06b23e944814221835e039c287893280db01a401d806d1f8a143427840e7915e06bc4518019006e00ec110890707ba23441078aa701ce18d4126834d0c7a0ca413b946f11d50f761108771073601ac0348305007600f43e083dd11d606b47e047c1807200ec3e042218ee20e6c0358069060a006403382210fa6087c14482f1006e00ec01e8fc11da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xade15b83529be3193c37e4a3b947652ac6fb8df09c970c248d8440388064a1a723c2e90e921e8a6dbcdb7200139161b58fea9c8719cc344868712bd38ee09681351ead38ce7b58f550caa3d8a6dbcfd10b423fda6c0cd811b6d38c697683529c5f3b3c77486551dc538b67168f3689df30542774e2d9e9219547a14e2787d61252710c64f19b9387e8558f8c9c3b47fc4084e1b94723574a55460584fa2732004c12f001106be30281ae9c33158442d41a5a14606941664e1786d23e1a62fc2cb18be0b1a083c6890d0e041a6f4c9a10595343e7078d0e9497365c6f4846d1495002616e80089bef28ec6fb94aa9c1f0f9cabe4e0580f23812037c07300de13b2704c56109cd381e1f785df1c0b01d42764241848246ba362c20119ed118e36284629bbb37ac6ee4e03941a16cc5054dfd83e60692655c5ff0c1e094263dd2b519564ad42368c7a9bf717fc307824e9b83180c9464b7f8bfa2dfa640c5c10b7232026c3cd871b810f2e1f083ca977b0ba45de4df98aee15e46984c558c324eec9de4adba6020cac62a8fbb15b509be327826e9adf3a7c7048c4b1add35466a88a8e9bef0f641ea90429bd737ac8078367200d350e3de81189a5f3ebc77c84451f5133866708d431a5d1ca609887289bbf47d41f785989b2318b4aa54d5fa926068c6ef47259b22357a2ddc5bb0e4a37c682783d1208d37ae1b58371204d37066e08f29025e3cc26f4cd97146d37767d18f9506c63e726c8c0cd1b21357e6c880d101923b220b0c02702c10c7618e868c8793117c1f083c8996f48a489b89d4952b001c1248d5f1c5638cc6258dfa927b50a454745838b062a642dc8a948e4b0f4c39245bb8b86172c2dd8d2c8b07170465b4107820e24f2015c583005537360678043025a52dca5446c59bba401c1b98fe6890737a423684828b33177c2eb81fd0b31118e7c586c51f290f26326846308be101c1e44a3b819e064c3b5876d0e4e0fa43924a3980863732241ca3f147628e42418a329bd329545278a5313ce444c5264d878262361a6efc5850d1937761b883751fd9374e022886a9b9b011c0228f509b9301340f9807a9b8f03542da4dc588e611bc4954c87990e41a26e1c367207d197e32f8a0994122a3a6e0c133026204ac7a64dbf9c7638dc34641659dc6059478e4cf7809233da5cccf6f1d9e23847fa4015802a02ba5b8cb71173136ee76b83ad1da936de7c68ff106e23faa6d6cdad20ce0f548284dad87b60f4c82e4d9f9e0e4d247674d9583f207fc1634d919b22031c0678ecc9b233b140658f8a9a7f34fc6ca8d909b2f11cc2378a2e9b2b032c0628eb89b233b2405f8ef89a7f031c06780c11d752d2e69f8b4a9b1f3d2c7b18ef328f23d7a6c3c135025a3caa6c2c04901a601ea504c5b91411197e6a885c12569197632f85e30cb9360613b8d809b07192c2ad4d81a39a0dcc1b78f989aff40741ba8fb29afb177c5fc807a9a570dcc81a4c05844a301208fc0e9023d2d0e76881c91e110eb602383ac963b036469546c586de3e72342c0df092919e648881228c231d4458e84e889b7150c36086c309b61c2c6be44db8cf2136c75a86c50a8635fa26dc4db0cf2565a300d18d194d136e0bd860102fe150c26d91610d0918060bf83290c2218042a19339049e1b1c36088d88d0b0ca43088601049e1a141658b428cf3150c36186c10e15136e34186790272051c26d4d7f8d8629e26becea51bee151475a4d6d87ae528a6b5c4b909cd35a62ff860d08751d0e22094790e86046215ec083057a1a326b1c23d2b4535766ae8d6303da077c7e94d639aba3f340f18fe89abb07840f781eb1f9d355e09e89b89917126c6454d5589361bd26a8caa708e611bc63449958c921b1c18f89950cfe156a46fc44511bd353e78384411fed351e6378443087e3c5a6a0cebd08823b7a69fceeb08823d025a5cf3b1dd63cbc7968f35025e2d2a47dc64d0a760f02390c207065a46a439088fa9a7b17ac56b403d85e200f2695c3e509293476250920d24a5346e29987008f37187440f87dd083a1e6c32b4145828a038c3ff4d17841e343e2bf86310c290d36344834c9a1b192c66e48df817e237a680c3d3215933fe06f83e5291533f606c804902921ffa39bc7d50e6d123e07283ed091d11e6147832b08f10766933851d212506960d281d895e311ac5784aef88e62bba67bc0d700f52d2e16e827294f329e45a58a9299d7203c2a447e18c7e1f82671c04d03ee01ea1d7d02d273a40da047c08f1a360eba651d08b1fc5176e8498c7c8913150c2ed44878912121c03d4b4b969629ea577c46d15dd208695d882120fd312e1148c058b12275218bc31725ae312a18bc317180a11bc6004ca19ede3dec32a8f7e86bb2d9c57c835d184d29e66508a870a2a29e2650c51d0a3229aa64acf1d024e3b8a643c54520c131fe30285fd22e10b8e35182e298cf157c24645db8bb61464524426784ce472c30a4c5f85320702624c28f06560c4a0e7c28f039d2eee34d8bba8d671f24406858d0d6606a417382c8988f1874239865e93a7126c40cc39b23ce4baa373c33d103248b220ac63d040e09f41ac832d0dce274c9a2883b0829305603b9278840707f410182cc8f53187423987a897d318ac87549a98ab626a25f3c28f08c9084610894cc974f02040a84ba183fe07ec1244b9f805e) (ReplayFast.packedGroup 6 0x54c268876120a228ec6a1416580ea1442053c14722c101d63888189030e05d40208181082608fc25c82610d861ab48f692ed0c9e132426784cd0dfa097412c8d3f014e01d4119821f1a1e392c71887450546020c0b2868d056e2d2a130c5070082176c06b8261012e150440e8eb5270613822edc507030e06240c0823f0a8220747db90651e4a3b9c5838f4689c317649ac915109e1029e69f82331c96343c370872f0326029c5be4165861a563c7a540a782ca029c1e9846f1d823b0c32a8ebc8777110c21f8ef68667128c4c5423f80820fac9ff8f8307fe08fc19984f084ab095412f86148667469c2ec423f80820fac9ff823f290a11a419483330a2609dc1dd8ab1152249042ed433380820fac9ff8f830a0e4d8c11f948501ca11a4270872506520cca392c25b22311386283948507fe01041948be106670ccc386827709c239ec4598e7f13323edc1b59022847f01041f593ff087a3e0c20987111a66176412e823f216235e49a48d9a89c30ccc73d8e7f1562176c54843bb8c361b344378871103e1c7432d85470c7a2a4a199c63d0c762a92161c9910a2101060c0804080eb3d0c64a83bb1ec5019e1e98178808305d470c818900820fbca2695071c8204a40a4813d00ea019a13fca8f081a31b2033c4b9168a0ccc2398067194236ec0218725066611dc13e827f06ea21ac76c407580820fbca8380750bbe1abc09e8e4126b2330c713934d223218bc1618e7d09c21a0c13290b88587330c9ac8e270082104ca83843d02920b0a687ce4b0e721d446c7811d109e03bc7974ca19eaa3dbc7678f371d1a3fea473c08511cd31be06c8e26979f0e041e883b896fb3de4a438ede96e315140c946e18ece1da43a891830dc252f47038ef28dc33b044278ec28cdf2554a3943339dc63d8c7d98ffb1a1e3dea119cf331d963db47458f4e80cf361c3708fb31f1a3ccc7cc8ecb1eda3d3c5be81eb00861ccc6b687491f4e08cc1994041808238641f59359092a10bc20984f1027a05240948cc3087a5274a26938700ce0b0e5e78d9e80cf104c96684b91cfa113c03385830cde57da033d0011ed63ee47a480cd18dd01060c081891c3238bc02081871c5a00c42678b7100ce387c39281311c3e2d142a28ffb0586419a020c1891c3238bc0ba81810081195642787d30ead0b0e0f6865520a20b0c399827d1afe514cad08ca08b8b17141cf4e078ece1da43a8918326ae0472687c0ef283e1d4c8c1827d28a5010670f84b919420104719812d01de04743a991831c0e514a020ce33025a01040778d0f02393a36020884f1a1f11cc6874e8b909e45eca434e8981de507a743c3ff25fd3a0650f8517143139fe8e38ab09cfb114465c4e79827a34ca721c0812695207640e95db0912295a473c0cf11cd386e031945891f71af495744158c3a1052293c5250a4d07760ee935088471ab4211411f8256047a203c40711f531ae0ee94f0919b1a24466429b921a0a6a1c7c407071d0b5633582d48b37166c63541b9868206e24dbc637136d100630984009c131d444274e0784fa3fea6aec60d0c0e35747214dbb86ea3d5a6aec4d108cd351e24d91e89a1f45ec3a04c5f87ce530a337c66f2b712f3e62f8bce9973036465c4c818006507a637cc6f109d31c67ae8f690b423d4a637c0310ea61d5c8c1827f04fa0dd495e8dba98bf4fbc1ba93491db12f3e77e93491d952dc683293771ffd2c1e0988b70879732041e54a4f86362f52301d0ef21ea00e22c9d03320360dc47d7440b850e0a1403d43c9819e030478c40bb83f202ea0e3c40b20a502ee62f81c680df3824a4d80bb09ce158c037816f028613b41f3924d1c0e4354337864d179e180c2c993f329ee0f242a18701026e160c12e8fb9200241b47b58f7f20ba03343ed44efa6d2120e91290728797502c64240bb9c12526c03784e7028653dc92680bb26fa0f2c52740bb9c1201bc73e8e05030e02ea037ce4f09de3824a4d924d090601bc5838e09293613bc9be924d0796293c27344ef89de01bc70481891c0a02ea527c50d1476293a583c4351cf128ee6a38c7118dd13be0bf806e81774dbc6c0406f9c9e4a2c05d8e092936493403784838e0213bc12e83c880df02ec73e8e092936493436183cb26fa139c702806f1c0e0a2489e91eb0c9e0954679936f0cde19fc46f8a3b0a1a2c1c0ba82cb09052c1e0c5834b090528ee1f58b0691bf343c9fd44838906237a05dc4ef017516ee107826e81774a2c704949b249a381c7048e7d1cfe139c05d949b249a38142dd92f7227a14140b08a3b031516ee9b78e1f1c5a04c4717802f21aa19bc32687010a861c94926845d0c06383c2c982690b76386a51cc1751b0102ee704949b249a381c704949b249a0f2c73e8e7f09ce150c3928e1f1c5e38b401781311c0a01bc05d802723d609a41d3936f1aba28e273fd28b1c12526c9268e071c12526c92683c90796139c46f8d470a1a293e52a8a532682293a73ec563215136b606480cb1ff528ee2a18e2f1c5a1c9470f850d02ea04c465080eb1cfa0a8c51d44ef87d6157c27748df9b5a3d8c7718f4320a2419446f8f1c9cfb065c9f64d01887e340273dc61b21ee1e1273cc55f0915392e098812d1e5928ee040942d0326087c3b38e4b06a528e651c8a3a9cbb26841674e598ab2139a727c50b09cd37de06080c71d79)) (q (ReplayFast.packedGroup 6 0x6240c281731ab61a242bf8585260e0b3c00c88dd137b2b0473348dd8d1215fc2c29307059e006400380a9020e45046c98b511cce26f459f832f11b9356e2868189030a05cc00c86890afe16146ad8e6715b62b043388d6792a60b2a6adc60f0bfe02a41258107170634e23f2c007072237947318d6722b6362c3f28e6a999735a400383910afe16048ad8de11cde312e1e58c82925f15fc2c08cca846b08d44974b87989639aa5b2c24b1ab52d46003857f16ca2d441cd8b8692271a24165803f1ad2001c1c88e2b1b5238046b3915b122638fa625c0070afe3ac46b98c4b1c19379e6b485109bc3001c70085891cdd19b633681ef03c6384a336ce4d03c2388a1b1c66d1bce37841b18de49c6f00645604e2d99563846003857f1ce63adc6bb8c4b1c21357e7398db5055e38426adcac11ce52d5e54a8ac116bd089e5ab8df48447088c1138d5a8e77001c1c8867b0d0e1a042bf85850ce61cec6af4da5826204d46d24e198c1e17fc1268007072215fc70c4e0b883235d2478c03f022623c44ad4dd9952a2d7c1b98c049ba3312c7054c059956001c2bf8dd8857f001c1c8867b0d0e1a042bf867303f60afc6af4b5f800e15fc6b38e01180a39ba5abce3706e639ca192c00116ae0c944358d70951b001c1c8860d0bfe38b24b5d12b0a21254e00383910bfe16140fd92a6925f001c2bf892f12a60e6c4b54325951a001a0abc60f0d120c948698ac116be055a560d30126662b020abc007072237948ad8d6702ae3742719d3611ae12b6e34482cf0c1e15fc2ff824b26022b0456d83731bdd2d7e5af8dee95bb2b746f74e31800e0f5c74e4e2fa8b637ba716c6db058537666ec8de51ab2312c6f94db9808a010c6dc4a6d8ca229b270fc06500be125270cd243209a2752525c0751495295e50c831b14ad385e98186f725c537de6c789e105e227da201c40308c134be21a9408951b0f4474a4a4b94962a32657c697274a1ad249ecdbb127a145c5ae4c81995e3f6440447439ff63fdc7838ff50e863dba5e0c44326312d8e5e08df716c52ef602187670ed61d44640872696bb2d743708bbc87770eec6974e0fa58243441354ac395862aec28c8ab89c0f0d6c35191891ca52dfe0088b7e9bef0bc45924b7f842618d45bf8dc10c292d763708b5c994b31d42358ca497830ba417b8bc09b3f1b6c7c74ceb835a189411849899b3e2622207c69705ee0a3c1ac840f26f533661a38df69983348c6754baf975e41825ebccc105ca2f5a651c8231449240e2508515120501a634b8068992333646488ca31a6d37de8d3821b12a936ee6dd8b2705e22dd25e6c6a1179936ee17b8dba979b1a8c5e64de9a7d240826ddcb7505d22f6a6cfc80710fe30626cdcca705ca2ee269ac1a918ab170462a47f78fee30ba670cce11a69023eac6808e979b1a5c5e64a4f949e3412116c2cd035208b2587c64b03ae16ba2b5c28b161d1156146856a879b17047d640c388aa0f32004c0c3001134866908a8e817f37dc05f8efc9ad3001c1c88d689b1f0bdc1748a109aff298c5328a1b139a4e5c5014d79938e0d5c4e24d6d8d12347c1674d5d865e0ce44f140759b2e01d20b0c91702c237a2643cc871f69350e19694509a7f0f94abe4d3da93e009ca584d1781ca2e12687c0eb2992563a5dfcd63047a0094a80436586ca3e6c70b8f8e96232efc7f883671fe52bbe07594c90f452b8e5718aef1621335e40f92dc874b0e942454cc38ca2345a650c0731d551b9e31d86e6862b296418a8a74847f18a411f4be78d7e2f9a0ecc47303b13256516832d13bd32161b8836700fb01f435a4c6d8b624f323d2c61b0c7a1e92606c64117cb18a43d2436597ca0d941b18f8497cb3e441b78f8897c30fe427e932a96fb0fe427e9256969b03048c39318969730742358c0c964703642464b07955e28b48a78a14954b05f46574a93800e0e447088e251fb2490ca314a0997be458c622499198060c6c5d64913855a089455a4851969a3212407c519093634f2392c1492285179e31482070bcd1bb600383d907a23a62375c41909851b8617882f71645197e351835b051a47222edccd723fe17bc43c86ea89b70124027845e8993126c5f2445b9502145c52844578d9e219c89486d110a10cce3db8378856f348c407426186b61bb2120c879001508fe31089d482cb14645404075947a11ac528404180ea0104008823e808301d430685ff0082001c1c889910afe16040b28711195e477c32f8ea282cb15fc2c0870d1d46029c6574041808201d41f5867b0d0e4ffc0b2853b17ba52143408175030e062412e8d5c82cb0ca4020807502ca0fac7c182338a1e1c320b2c3eb27fe3e0c3ac84690afe160413b91df0a1e007431e8eb71cf6338204bc09704ad01d603a804106a213820aed4bd269e049a03ac04102ca057403a94850e1a08cc22d8457047e0d141208da31d0908fe270804082cb01d41198535099a08fc0b2423382ea01d411f804120f614442708b4509b642c20aec04100ea08fc0ae84cd0a6a09740b2c8c10a21057611f80750082194412e93f112261442053ca0908e60f2a03ac71102ca01d411f84f30082029c25c8a4b1f6605742678f63025a05d40c48f7b1c863b8a0aec041014e292c7d984a309e60574199914b1c1e412478e9065097205d40c38f7b1e86021499b80eb1ec6) (q (ReplayFast.packedGroup 6 0x5e000803f0d1215fc2c08017028200440bf8157038a2a541678b5f0446275428782031b262afc55e8ab517962ada101c0110ce1055e01f85dd0001050600b860f0d1215fc2ff80a1049e33c40e28a95059e38dc5af40a182fe000200bc1810003041c01f85ff0ce605040ab80a1002e000400886dd1a3e35b41018d930032041c01f800707221bac4f182d706c609744e1832d0fc9080e0088d6d1a3e15fc2c082710e4a50ec6908dcb134507f66b48850800300fc083814102ae005c38880a1003a028400380351bea36d475b8d77000204c41ec8e2d289e347c151821f26c202d46a58e24803b0bf47164017807e041c0a081570142001c1c8867b0c0e183434386890afe34940fe82cd1316005c36d86fb1d6600749218fd916f214645b740178c1a041c343898b0282349434481fd059a005c01f815701420d4c466825904061bac5464203800e00d46fa8eb71c4a2a4c0008da507b21ddc05a41fd802e05040ab817512be352c2b240a1800e0e4433d86070c1a1a1c2c091f90eb24694a1d8d6907c62a3c2068cc704fe135c22e8e93197a0ecc64b40178282349401f801703fa1bac05041fd807e004430681070d0e262c00383910bfe0b0a00bc011043e05046928157020e00fc33d860d0d0e1a2434085810ce607f44c5834b1a961c948a09433234238bc00b8b051b7214441c584130dda21ac1928d5883fb0d2ca134157828206240ab857f0b0a4c1c6788689059e07f46c988091cde16dc6f941fd8afe16149838689059e45120abc6890ce61a1c083867b02e6140401f81410afe161498381890c1e004441785108283183c2bf85ff19e205040ab824f038a37620abc1411a7205046788107007e19ec343860f0d1219cc0b9850103fa055c0e241fd82821a2416782fe828300fc42d814082af00444b54141820e00fc0a0815703fa1cec0e28dfb01be10d47138eac83fb19cc33d86870d1247946df8e7306de39420abc15703120afca024157807e041c0a0860d0d0e1a248f28ca9040607f44c581890c1e17fc12686070cf61bec7598fd9209a2b0a0a0caa51d663a8c2a28df4820f00fc083814102ae05ec0c0817f0dd64ce417e8cab0eb238420abc157020e050401f86eb0cda061c68846eb8e22004428791528cdb055c08382fd0141055e083814104e2041c0a082270cd905060a0818102fe05ec083803f26720bf4655938482831bac0ab81410bfe19cc36e801906c61bdc1b041418dd6004408381ff11ba06140b781412286044caa6895a91bb055c37581070022354a428c00707221a242bf82c919562b046f0915b10a238fa39dceb7000e0e44344857f0b02490c1678d5f17011bae01f810702ae006467887110afe16047398df51d6e33847568adb065e504412c8cd51449055e083803f02ae004436d84e11d59055e083803f02ae061c69287110141055e083803f03fe0bfc151936f000e0e4430685ff02ea06240c38e2f058613cc6b88db102ae37522b2c1ff0c0e183caa7427180224972113c0e507d62662083c10702f6089c69c8107044e0614678860f0bfe093c2bf943f1bb1089e0c38107807e089c94081070022089c01f86890afe1614138929103820b3ca9c8d3884e3041c113803f0db60d3ca9c9404820f041c13880190c1e17fc0bf824f0d1215fc2c085d7038a0b3c5ab41c58d1215fc2c28d670389041e2b282711a721bac1388019044e00fc39d89531bf602a40b994a5020d1cee2ff8689059e183c5b246eb84e2089c2bf858107de487469c427184e200fc113856503123864948873a84e300fc9048227807e183c344857f0bfe16141138ead04e205fc12787110ce20b2c0e285dd152a2d7c1b78e488bbb15fc2c090e716ee1772338c6890ce222344a982ce84e3089c69c866d044e00fc33882710d1200444a982cf0a1e50d4a19849484e3089c33680111d5a19c4287803f0c0e254c30786eb28364cc41384671802219c2336cead0acb00fc3884227807e216c75641578102343a01fc03f0abe1594756403f82ae35a401f8561000e15fc2c0822723f23adc7518d7711da1064625422782ae00fc2b08563044e50142c0857f167d055e0c2803f0ac206240ab857f0b0a4c1c34482cf0e4a32020abc03f0ac206242b1822681431a24497403f807e15a4756403f937a02840b7818711ba14347188543000e33c465b8add02ae087c01f811312b6096c33688f11bda35646ed80cb0832374a478c5430a1a2374050818702de26f465b88f102af1a2468f82c902ad32de00c943f1956236473349bd8142061c46e8cf10dd6244ea1f8d388dd717fc307824f000e0e442bf8a95196e0dcc66540a18a1a237437580190d120284165803f1379028628688dd0dd600640c589130a863ab42aa8e2f0cf6181c38487032b42097400b8def296602846a9cd6d2289028610f803f054602825a8ce0b1d3d028671980a11aa601fc6bd40a1a30638cc0508d5295b70d9c74149138c1e17fc12786890afe161456d82cb038a2b044894adb8c1e17fc127867112a62b6c66546718d1215fc2c28671059e509a375c17511ba143475685810afe175c38486df0dd637ba4afc1ff0cf61a1c34486810ce64c4412e895e925f0b3464046eb86f6001c4978e9f1b6635d43758dd6925f15fc2c08cc9125d2cfe2eb82bf857e386246ec50b0a1a) (ReplayFast.packedGroup 6 0x477c03781c48f8b3e0c1f683df87be208a3d3c8bb05f60de23acc3eb13591cee2b095be8e4b4f2425547098096471237dd14d109a144c91846ed88260e44a46841d07e6119c58e845c859b061c1664597a1424b544ea44f79fe255345b68f0d02ba3b6a149c27d1391022e5188a3f0a1a09fc284868d1466022c289851518f2043e10e8196811728cc286827f0a120a4c5d6869b0932022c3fc87fb0fd244343f7881310aa13dc27a92fd23f615242a390750b2e22ec1fd80eb021e11dc3e2408b8116204442b86ec81171a6c94786bd093244343f7808b09ea135c14785f310911bb62a384770a92063c34d928f21ba1af424c90750d6a0c2c26b92890fda132489485f307f613dc39680ef0039022e24c910d0fde13dc27a92fd011603bc898841a85271a6c24c82e5265e57a401a885710aa44343f787e925fa131c947909901d20e0451a86bd09ee13d41498b948dd70d24369d32121411a362868a37146614742a186df0e1e139c83485090a7d1a260a58d548d0f1a5cafc466f8936171e28c8cc089af1454250928f251212ca213cca508e611bc630440f8b8e049a1a3c35b1389080e06284410fa5071e26b8a5a822f189c101840f067e2d2207cc1c501f201bc727834681f30714702936f0aa24a2c2a18505084e071c0c3816f0286497c95880f9022d071e1848d870cde37dc811867b201a05d40c481c6884f109c18a8b0719a2135a340d0d719b519ee19c89ed13f619ce29189ea8c1f189c3108c82800f0ecc0034527a92e183ca4b85270a46291a338c0832a69127619d89c2878325541e0802c88ab0ce45a4417d894e075c0be440f8c4e1884639427186b6281a101c6290c4e2b820e3cf3b1ee23b6424e8f98838b141428681c5150a07140e386df0a0a296c1bd850514b6281c285840f14d6126436992ad143d07160e381c503fb1b7c2868b8d255a0c820e2c2710a1a080c0e382710dbe0dec0e382710aaa1b7c28681c514064d04178960503fa21b464f880d06aa542c885912508aa16c452f89cd22ea27a2337c341122d09c60e3954304e2142c1a3ca0f147a2a9c53993a7226509c6285840f068e109c337831523b2144c9268271227219c450844279436280cb058a64868f0d1c213960510da203451f8a33226627fa213d0d702964bb21a3ca3114b2109c1a3924c881f14c435691df249a15cc484912307be534c8a495b685c70bbc0f182e2838f1434282840f150a103c2828a81038e103c31e85050a1628d48f188670da2394c50341c7881e141454340b9815202e40e34671a6822832207d5cf081d16962d28876881f103c1b08da320811696403887f18f9103e339850b0a1a103c5208a3d13fe0d6c338440f8ce614341fb867b0a2615cc234868114ce103c554887d0c7a18743ee881f0cb610742108be904ee0e6c04f89dd042e169454d46818d02435c0a592b105fe37dc810468194c632b4501467b8ce6143433d8877100e21fc207850d0ce649b433dca67007e298a339c50b148614345588a690ce62abc5a98a148ce713ac95846719b5e27fa008c35b051a126c00892048cdf285c4ff82e5147d19b69ca84208cd32c2c9428b74864328ac556832114cd09c651282711451185662b916317dd183e2938a48857b149452a400180020af212ac00104a9099e00082668b2300042c8460d80022492303c00121e5026600080988bff0004ac445ed800242ca2f5c0012161177600090108b7f000448a409180020242225c0010895095e00082568207000408145b78002529a15cc00105710aee00082ba81ff000407f45a3800223aa2c2c001270503ee00080fa8b03000485e457f800243022b8c0010c291596000868c8a0314944c444918a4a12448da44d790ea2a0a213ca5914ca298c1388a60881f2aa431e8e5314250eee8728c7c87170e041dc436397d62fd21a3c51323b10c7600086c30de20c7219eca091a290c9619c89390cd10bf63228e5285af00ec66f42d594ee148c54242c394e2485a15fc7f701ad09c6b02886d0b722eea06bc6990469025e00080d7012d09361ac8a1e846b18ec2d1422392d2286a101c7090dbe25a453141fd92d229820e2c96914c9070628983ba83730cac207417d89b619ba0abc3471c2d02fe04f80be82830cbc3d340598abe0162083c56d26c502862138d3e807f43c48f08834803b199416a4019810606e200bc01115ad005610d8994802317b42f5400f8d1e377a003c5211a390006000806100ca005c2788001001e018c2c2857f003200440e0806100be019475686db0a1e005475480070afe399c6e88d708033000400b806100ca13c42df80178002013c025867b0d0e142c00b8bdd17ee08d200bc50b0002003c2bf8551002e3aa45c488ed133d005e007857f0b0226744d3833d1d5100062bf85ff0b0219cc01f81070002005c0c2818702f6006400886dd0a1e347c2eb8c050dd600445c380070afe332c00e85451add0076003817d16a209fa00cc001007e006402c85be803300040c28018802f00040bd8cf10002005c0c389130c1e17fc127857f1bb1006634486730d0e041c33d800102de140401f8de6802f0614000c03f0002005c00c80112709006600b8001007e02840a0818100324ce417e801d0ae207f20a0c0a1002e0004083803f0cf61a1c34486730eb235a40b485010a21)))) (q (q (ReplayFast.packedGroup 6 0x2546c0407180e20f1c7aa407180e23ff40028f6f02de3cdc1f580851d9e031c1d1818d001a02547f88d81029218440c980b31ffe03dc25c84bf0a363fdc9a484d481ef03a408e830d0ea60cdc8bf40b39ffa0fac0068071010a3b3c1c9815d1e0d0256002817480e33ff40028f6f02de3cdc1f580851d9e031c01783a3031a104c0598f070092025406c94ed293e3ffc7fb83c71eaa03a425f941f0eae01c403d8149147102ce0428ecf000a3dbc7fe800d01663d54a3e845301fa04f484d8fff09723fdc222947f0e7a1ef408c83ec81670214767807f08263ff40028f6f02de3cdc06383a3001a03a407b84b9023a1d5c39f80b3087a4d6463340f787d606349108a38810b22bc002c14b1ffa0e8c0068005010a05241e38f5501de139c27895bf287212e41f58ff51fee12f408e8ffb07024d1c3ab843d0f9e520a042c00503121712002cffd000a2ea47aa80ef1d9e00340c38ff1010a35aca0f4005800a3b3c0a58ffd07463cdc07583c71eaa03dc22c83cf07d63fec5cc94ad0e661d54177811a88b33ff40a4848081ef0f1c7aa8f37000a3b3c07b814b1ffa00347f584591732521c7fd841326b2389a22cc73308b21d5426043c79ffa04f40068b4509e252941f59370800b3b3c7fe800d000a1a447aa40059ffa0f9c1c8800507460034a2684e709e23cdc25c81491c8a0f1a22cce470e650f1e0778081023a4d2c18687530936460c3af84b128a605445e387ec81ef3ff400680f6800b3ff4006800501ef033c0638ffb1d9e0fac9c340858b6a1d4a002c0051ffa00340428ffb14ba15147ff80f71eaa03bc0c28ecf030e3fc41e384190ee23fd21e3c74114621cbc287875d14ce0cbc5d3408580b23ff2002cffd0746003479b803101d6024c86687450e961d740028fff113615147838ffb009203641f58865089e3fdc9c38ecf0102130c0a984130a2a01c49aa807b027a3d52002c18d1e6e03ac04987450e721d443ae874b00623ff41e38ffb099e11640028081010a3b3c78380d3009215fc0c48729162236040ed814904d201ec1f7900088b33ff41d1800d02a613cc3548f070a7a11647fb83e905de13044498f5485df076c177936f1fd5133e7fe84b9099e4d547aa46a99ffa0034a3c80b31fee10f4a6f43c79ffa00341f58393078e3c1a2dad1830ebe16d22fbc0f5244517160c68d808b6b031c3fb417582ea3dba26acd3d1e0d132e16e84c1825a4c6a25ec3eb07ce0f843a14481801a13c2038c04703b601c403c800d219e0f4c24a8ffa87db56fc7fa43c5808e00d41e894aa87271144432413b82763d5407780e9103a3dba09dc13b02d23dba09dc139001a371c2da807326be3fec1c9817b1e6e439c9888feb026602f478393190e7a1d2409d886a87273c1c21e84431a9e3ffca6284d507890aee26582ba864b0fb4671400d801a21d47c642af83de0eb209dd58f0dfe0abc7f58b831f79003609d8f6f031a00347aa8325227504ee0c6800d1eaa04ec192c13d038904ee1d18543064a50b4767813b1e0e4d1c21e94f50a16141428681851e6e120405580eb03123fc40c6800d1eaa07142a8855f1ff6317c0678ff527da064c86683d705460aac15787670ede3fac7de87cb072607ec6c28d5707de3fdc7ee8db7076d04ee1d18543064a50b4767850b0a0a14340c28f37090202ac0c48ff1031a00347aa804b01824fb415582af1fd63ef409d81fb00f6544427181c489033b3c4e689d113ba272499891e324da3c1c43784810fba2ec2192c00d1eaa0c94285821f09820e8c2868543097a4fb2260c0c701823b3c9988f06897b03ac10f81930ece1d7425e8ecf03124cc47f88f070662202225ec1930ece1d7407582a30212087c0a5818d013e02040c5815106120d4a240c13111cd003643a800d1ff60a862af81c4801b00340c28ecf001a21d47c680cf025a150c0c9876923061204a4480a31fea104ca468ff7097a3ffc3ed82a0897b15447fe448181020a860b78f6e801b21d47c680cf025a150c71c8e351e6e03a425e8ecf032643343b387690eda1d448c187470f121f44a0f841b11c61264354828d20fa1cb441e87ed09620f5c20c8dcd291236743b78481001a187c2e282a0897b3cdc07488751f1a033c2a18e391c6a3ff42a88fff115e17dc9f68767230a1f6ca3490cd0e7212f42608ff7051a0f8439687ed096237340ed82eb1fd605246c2885a915f05cc7b748758ac63ff2435c1811fe1216e5e08f06903b058c79b46118c221d9a303c1490aa2541a134c1e304d23f422bfc3d307ae3ff47fb8ff508b2133491f43a3825a04c47aa832597523cda12fcf931d8e10647ca41e7915e3bc2012c3a3004a084c1a2906b053e18dc12f857f0a0e181c285821b0a1e0fcc1aa814b105e06dc1af881d03ce216c4f68a8714922a1453e86450649216e27c880710e22e4c558910313f521462a29018880301dc8b041e794ba2a444f78a7b1512188419c81e684bf0d141d1912d04be086a1d2c25f22590e8e1d1829f853e056490c43a3868a100489686370d8e0e8c12a8832874702b41a28213267e142c200912d0c6e1b1c0ad802d0bd609541d1920b087619dc1d2484d937e2cca344c3550d11212612c8d80906b12fc7b24809810a05423fbcd43174d1fbe52982e514891f9655082e514c11cc678282dd1de503fe07f87308fa7) (ReplayFast.packedGroup 6 0x29b4402827719ad0eb65fc806300ca177c1d683c911490eb61d688a7009e0124037853114750f26027804d27190eb61d68898878f0d7c05b8c7f0bfd0eb629984da8757012404a804f00964b147af43a380920254027804d1fae11047ed430f838222ac4488049012a01840278063060a0bc41874393930624ec878914d0dd21a544d4437b937625744b98cd1130500865c5801f0042428434783510a1e55fa187d01d0882405a183ca8f123a582c47e42ef809e0124201853c8383070418788ab11660bbc284821d11390bbe0e0870e83cf20ec96e41c18aaa079c36f8bf905de07041bd895683830124027845f03ce0bbc1c9806100be018c0328d7d03820eac45385b911550706030805f00c6079c17780651afa0124027845f072607042228443060e0e8c22e83c68747013c25c83a320950706030805f00c6079c17780651afa0124027845f07260eb421f81c109723c4c1d1c06f114d07060268049009e117c0f382ef0726018402f806300ca35f41d6843f1e023c540f183db0746150c1e387090ade0704067812d177a064a1e3c9710b7225ca1d6c04f009a01241838f030b423c421d1c04f009a01240258c710746111421f8eee8747013c024804b1eb6110c77643938dbe0dec4a142ef8092013c22f83931131079e1f6845903ce0bbc29084b900c2013c024806509d23c7a177c1e700c2019417783ad12e90bbe0f383ed07460bbc4b343a3878e079e1d1845903ce0fb41e483f908bb158438443f992ea44442858a3287930e8c22c81e7059a334444e41e787da270429289610936119c22e85430092013c025852503ce0fe425c87090ade26ec4518c190792461427e446793820bbc4c7445d80c2013c024806509da3c7a22cc89d07da11642a1806100ca0eb422e851f0a3625d222ec06500c2150c274804f00923c7a22ccc8d0a0a22821f6c049009e0f7e22f8898878f018403283ad89e21c221d1c50d26460e8a1d5c04f00924164791844120c50e8e024804f08be018402f804b00c601941c98951128e252c5fc8d7d129225342dc83a31b1a13644a2883520a90e8e024804f08be252c5fc894900c60194026859b0a1e37121cec06100be018c03288b487271c3c5a2839300c20194027804909e23c7a1c9c06100be018c0328d7d0a36145c1c983a3073a25cc4868982874725c4486897e873b11bc2dc830687272fe44b7890d12f90c1e0278049209e111478d42ef809e018403284f10092147c78f42cd86f6259215dc541223214fa155d1db0d990aa63138ce70d9509a631f92e684cb18d43608543041e17ac2ee89e513da11cc4fb89ef09e609a44e182a90dbe09944f282ab1022443415d851310ee27a215dc4f305750aae15489ef09e60aac28982bb832e08744f442ab8a8e27ba154c9ef13f618f428c90930dc909a64f7826913f212aca6a88670bde18f431f9129108227ec4f3864313d509a610f861f04fa09a432d91ad0cba18e431e89f30b6217044fd86ab221227c2134c83f101a57a44f0426593de27b44fd86c313d243742f589e6847b29245178a451a8e29320fbc1f7131a4b34a8384a722321abc324855b047a11740eb8954847b1a0c96691190c9256ec60a83ff0c5e119c132857083ef4b341f7911903ee1abc324855b09ca121c927807a847712545c283de83870d5c8ce41bf810626842b241a58092013c26d8c651c3d06865678515187d060e16682c882eb126c1fb922a82db1464402887d0aea13d209dc3ff0c19027614b834324bd0246048809c823f0d5c51340ff81fe134c94540fd81fa49ca07ac3e10aa2477205fc0f5024a53ec15d40b385460c1a04ac0951c363c2a04ac04d00963bcc3988175023e02540598eea812b060c75e802f02ea013c78b802102f63bf405f809507aa0f447938f0f03e20eac77f8587027502560ba804d00963c14779812f012a03bc1b88ef502da3c320c1c1770306069477e411f803e018c15181a11dfe06fc08f8245047a3c341b78004823f018c151801f03423bfc0df8175009a012c3988f0503c23bcc097804f1e2e4fdc75e802f03863bac08f82ab0eae3c3411d800501922e7c1d683d11e4e53a478741c3854645520d2c3711e19068615682a91dd6061c78641759e4212e45fb413b809a3c140cc804b1de61cc409d8eeb22aa0a8ca3187750efe236a09dc2ad016720dc08f409583c20b742fd407185820682006c2cb0cfe49140d240059ffa00147c68147001a4d7c0028f8d02fe3b3c0b48f6f02f63cdc0c08ff100e23fac37f874b0e6a1d143ae813b1b5a1fda042c0db206101c60028f8d028e00341ce90a4800b02540388ffb010a3b3c06380051ede0e8c006816f1e6e0f1c7aa80b309fe3ffc2a281931622057c28385090ed20d545108a3715221d1c0e188e2816701c47fd800d016603de2a28b44816700347ff80b301ee2d12059c0711ff602cc7fe860720020f6c1e38f55000a3dbc0b78f37012a021476780c7005e0e8c006853f0a8212e4266843d109e3fdc32a87571e0e0eb41348b1081ef0f1c7aa8ffd000a3dbc0b78f37012a3fc40388ffb010a3b3c1d1817508e601bc25c80f682eb02cc7fe8fff0c0e40041e38f55000a3dbc0b78f37012a3fc471c8e3514c62a0424d92b9100605d425c84cd061a3fdc41182a5153e167442541759ffa003427340b3831a)) (q (ReplayFast.packedGroup 6 0x35fa0dfc69d05da5804881401b803606fa012c01b0049091600d83c0844f006c11341458036051211ac01b19b1058600d8160842b006c205420d803639720e9c01b0699070600d8932834b006c474419d80361ffa0bac01b11dd057600d84048033006c00c4141803626da079c01b135d035e00d89a4816f006c10a40af80362662053c01b132d025600d897680f7006c4b640658036258a031c01b12b1018600d884680bf006c4aa404f8036431a016c01b0059013600d807a80974a449b7403f90a2407a00eca11003a284c501804b00de281402687050a661c1c3e99069141a4bec2dc8f672b8212fc01f885c809b012c502801d14262d1402689ff076a1424503404d803a143c509404b9422280c00e8a130c9a1b0c29d948508462d140258a0d0b721a641858c3d10ba2714415881f0c6a08d43d483b113fe3a1c1338c648097477c694821c803b1b7c364801d140a012c8ef401d94221b2436f804d1422186c36588710e3a219c894886d101a1fec34d843d0a2614cc29c8b45140e57044818841282a16e42e585490d6a03cc1fd88bb003901369a08a0d249a012e4b48a028093063c2a4403f9056035a00fc2b70a8d006e00f889f007e006c2a9801b00c200fa00fc063007e007c28688b3113a3344450403f807e006c2878e1e807f22cc00f803f1112224419c835b22f2229a01fc03f0036017c0328651092500fe025803f003e1b7c0268049261d012e107803f003e012c04a8926809700fc00f804b009e23d445f8c0d1201013e102803f003e0b5c43c9083015e230c19790de809700fc305801f0dbe013c02688c70b5e16b470d867d0d2a16c43858307014e012c461831b11a5012e00f835b0c26013c024833b009602bc43c86e90a26147428f851929ce262c64d40af8e3612aa053c8bf0e4a242a01fc03f256102564dd831b121d00fe00d803f0aa600fc289814b003e1b7c026809511420aec452914d10f2205c88688b309f20fdc2878896812b144c0a5801f02be22540a08509116500fe00f803f06b6224201fc03f1142018e00d85050a0e387a01fc14b003e00fc5a28d55113900fe00d803f113e01862af8708807f007c421863d114d007e00f8061007e0b32030c03f0e1e007a01fc3c7003e0184382803e80c3006c02f80650926069432686f700c1007e00f839d078e143445988a70a1a02540318353003611a4053804d009216ea053c32917f209dc452863b1cf5018e1a5805f00c60a2405389b10886235a053c05f00c60a241f68905124220044674095812a1434487892712c20b944dd4095aa86229c0379039065e2252025c04d00963d64043cfd505ba4032030c04d0092018c1358275041e559201fc8b311562244b0588948043188c0ba401f873a017c00d80650926013c024891923be2fe400d806100be018c0328495034a143c2898c59168a35f400f801b08d20f244be89571c3a151a00fcc59009e01349c689aa80370bbc1ce804f0092006c460889900360704453819d003e008405680490826057404a40218c36017c03182890806001413e910f1191007e00d81c1114e017c031801f015a0a24002827d0a1e235a00fc049009e006c4608413038202542878458803700fc0e088a70036007c0e98021015e021c49f8635014d00860278049117a136c05b851306aa31f443e881f014e187401040a7927e1a341a8830e804309dc31e804f009a196c01c85b12a0a22cc01080a683a7006c0ce803f0382229c30d81d3015e136c32880b70a260d549698392815f02bc49541d3833a229c64e80871261007e00d819d114e0134024826b215e0d5400f861b223a117200fc1c10036083c0268049249617f400f804f14da24fc043894e803f007c0318351126e092a0cec507112e00fc0e088a7009e0124209801b010e232c057c61d0c7a013c026894708e63f6c82880af04ee196c41d86d12a9223e2057c63d009a0124857826b12920d5488d85a122d1021e209801b043e0704453861d009202540278a3b07460fd423685131d42021c05783a0810f18f435d883d10760c043688087033a552463e914d03a60d643c1820c815f070402780491476144c453846d07460eac209801b043e187401f8095009a09dc140826b06aa22a463e923310fa07240968373103e0fe481b95cb048a20e47e4401b8382229c024809500be013c026801b00c60a24057800504fa29b446281c907f100fe0e082ef0a16229c1d68505007e013c024894112ca261c936851308be28ec4a8403f8a0a1b24027804d007e11746c195050d5e16c4594837a807f141434f88a10c36443c1ef803f24aa24b21efc04f0092144c1ef445d809e012449a897d007e4444289845f12910eb6453845d0a1a14144e0893f12c2261423382770759119e027804d009242bc53689ab129e1a7c24843ad8c7a0eb44a783a110761b44729890e875b136c1d680b70a2626141aa85a512c11176453805f00c60a24002827d0a1a235a22cc94f02bb05741fc444384fa0012201c05f009e01240318289000a09f446088c487f3013c0248d411dc50fb6002827d110d0eb629584da861f19d436e40b7809e012405b94ea85df070418783ad114e2d140cb83ed11520bba1f6c53b11310bbe0378b4517f2013c0268049190e2264452889f0c9a14e4230863b11420bbc1f988971082) (q (ReplayFast.packedGroup 6 0x75c12c92c3013e02ac054817f0476005c41183890036125c03d808b038e0c5430e84730a2a218a00bc50d168a143ca4a923507de56ec5389123011611cc23140158c8e1aac24f83930b5d003e31a800f002e013c323858106a20bfc2868b45004a084c14f850906021b04031851302ae052c0ad816902e62dfc12882770f8a07e41af92db002a068c1c291f50b62025c402803f00e5025e40f80750cb901ce2138ddc80c7003c00b8351225d013e007801706a2084c31a804f04a205cc254404f801e005c1a88cf9001e005c8518213053e0d4431a86c10cee1a2c36e804f063a05cc5bf864f046a47cc13a404f86a2005c254800e807f4ae427c83f71461005e286870f002d00862458b451b2e3b840e48f18802f003c1a8821f0d824b8c76e817316fe097417f8df71db20724785400f86a2003c00b850914b60084850802b843a2a0a010c00f0a12296c2878351002e14345a28301004227dc63b8c411a0a0cac1cd864f19ba56341ce40218a12008461d82e517a900862878509043a065c28986190f721704601808b0fd60b948ef8bb8802f003c00b850900420dec68340218602142452d850f18f21ee468a400f86020e8c007802109e60dec1a890a1043a00aa010c017004200fc2878a42807f0e8c007803f0042013c18090dd0d82018c2f58a4c80c70c0486e8c0718c60b9400e404f8c9e33741f9800f074600fc24d84f30602170402782f70d6e215c88684f500a3144c087404f801e0e8c2a1803f06024374010801706a201445a3804f20161a6469a405187460994180404f841e2d1c5ac80ad20164cfc3558b0f05a2246c1d9403f85de008600783a30a86005c180835100421c3c01f8b67199e0c1c17b85c100a100fe3dc861480430e8c18084730826003c2a184f3004200ac86e821d23be0bfc5ae848b203900ae04b826a80430e8c0078301076a29641da87b914dd003e0108a99001e16c410783a30a8613cc18083510d821a3c28790a106f647d4327948d19ba237cabe80a100e601dca198a3f08e606541e38462801f0eac01083a30602104c1fb861d08e60eb41d7883d108a1f6438e8421083a027c1c88a9906a218d49618287050a27dc1d1854309e61b0434790a106f606dc8fa864f1a2e337400786ab0ba60f2407d805f007e018c015809a807f150c0c58591009e3774a0d8d8f007d03ee07d810303150f260c6854e801f150c8fa8d1706a24284347828709e618d4ab08599001e01dca198195078f150c6ee941b04ba164c01f845f12790ebe1d183010c3a0eb423983f7082600842a183510c6a1ecc62387a904ee4b0c04f80ab08421f5c89491ef075e0dec0bf8aa104760bfc23143af85a232cc696911919d900861d1801706020d4431a86c10b0e186401083ad03520b442c6881b0f9244a441f87b3075e274c8f787a91932334c88c8cbe875f0c0430c86c10c6a0d4400b83a300420eb40d4858d0f9220fc40d91290b0e0ebcacf8a3e875f0c043d982d104ee19642f7863b1082143c6348c89223228ca1d6c20f06020d4431a882f04a2092c04f8277147e0fdc239866d188d008630c8587041e16c42d983ad0352094412583af013e09dc1fb847308421f5c3ef9129108a47bc1d0802119b6332465f8c990d560f0c922402188e600821d6c5b30b6218642c38543075a274c1d782d107660f2cacf85eb04ee32d41e0d5eb28be09a21d9c64b2532127c17f956909ce1c3c81043af93ee083c417824b1816324c644864f0d5616ac17f8bb304b2547a1d6c5b113ee336c6118cc90c9e0cac35585ab05fe2d8c1688fbe874714345a24393994256ec45b83e3042a092a127c81f0fba1874210865b013e09dc9614017872628a41c989f70a120c0431e83510c6a0a3c2868b45074614641d583f70c3a11cc0b687dd103e108496e809f04ee093c1028b350cce198400b43ab8a1e28fa1d1ca5b06022d1436f835106560dec3878d050a1e28fc239839b075d0e7617f8dbb20090e4e18086df06a218d41bd8393073a4a54511439d8c6a0d4418083930dbe0dec4f843938726278c1ac820f259d0e4e2e086190d2e18f417b820f200647049d6437b86a21b4a180c50d06010d3612c824a86030c045a2403f807e3e5a18dcb5314d10c4e30a839b17964cbc5fa430f97962fd2185cbdf16a63452183cd27184d01f634b807c86030c042848a808603298c1808aa715fe289a180caa714c613cc2a1830102960c1c971430194c6150c18084f3060f0874387430194c60c041a8850f21423b741af8c908603150c36f870f1dba1a249714097812e27a2177c50f14610bb65648a5e859b0fdc239879a857f2b1c18d8af681af083c06b42bb8c3621641d9882710520afc38d883f0f0a0dbc8d642b78a5e07de1e181f684bf15a42b081c481e70a4418940978a86299415182f7012e273419b8ac904fa297c347862d05fe280c6bf93a119760d2453087b71fc217541bb84e1258e55aa04bc9e905fe150c387864f19ba0d4431a821f14ca0bdc36080f314360cac12f83ff015a567c04b8b4284bf150c518847324dd03ce3278cdd06a218d436084a906be03cc284829f013208d4518838502e605a42458a4b1bd6097a135c26b13d2299417b8a0305fe0adc3559117143635fc1958c2a856f299453093a10b72273481283512142175a135d2850b2a) (ReplayFast.packedGroup 6 0x39940948d4d017d02ae0558e3d026604bc6d38ba91b7902ae0bd8da7025636f47328d4d05fe020c07f40a982ee3592051c2f5031e0de2050c63b2759026e1ac8207065a264a03ac6bd01cd013e027850f00e9013e0278a2d00ea00944fd8a691562028c0d6862106721b34436879710de466424d85770d7a026c0508aa681374cec04d40a396322c6c24d85770d7a17041318ad10ba22ffa050d2c917f5026e56883cd17f9013e0508a6900ea013cac089fb0142277c195807514d202840278309093623fc3c687f10a16104c04d82330155026e2878352809f161c2098b8f163234644da89b30c4a013cae68aa6809f073c103832b051e126c2bb86bd04f209ec05c882125760e641ca87990f26028c3c790950e5a043467591a90632026c027814d0e661e0c0548716817309ec13c81cf0c4a0da417a939101461eac1cc929a8157161c00284f7232a08040ff8fc7207a40342e08589096a0ab44fb40a18156188419786cd10e61c7c436879700ea02b431b89fb041e28541ab82e917d901d6534807513f6290c05080ab80022ac2054c0a90e55028e1038331051e06b4312849b0e4e1c64399877f0136042c05182310f1a1e2c3e4879717ce425415883192722053c16d80a90b1e067c1ca87128153167c0e840a3809e028a04dc20706620a3c0d6862512460ad40a780a2809f0cc404083fd009d01d65218a6900ea026c58d85c116310286311833910161b3204dc9fb012f06b44e940759486351c53440738a5e0adc9e04063807200041ae404f8936081c14783190f5a201c27d403994c6000403185950072018c0278a5d14b60d7c10b834929a20c7c897821b029619dc289850f146218741fb847309f220143ee841d0722364452f406380721bac52f40618c7a0fdc166816c807300e42868a5c809f1c141a49282807300e42a18587009e336c57c870f159209f40028b670bb20d0c14b92f32b1605bc05d8182809f296c4e6804f06920fdc13e912f0952144c0a584f9100a207c9898c46809f193c51886330692074c67c40398c32299434b85c10c0a00e441f804f06860a5c359404f8d2e27a44e681ad18a9012e0118a7c807f008c0b28cfa804714645a240218a12287a00bca29002e00843888509002e087450d4021802e1c1436f82228037155c2a881c4802f005c5158023003612e4284850d0a7a0082011ca290036142401085130a6612e4273802305fe37a2011cb45171618b451383b508e6013c52d4021803612e428684e7168a065c0d09068803700848f6851323be27d400d80170826008c02590a1168a0c5c01f8a1b009f2eac9c98b9c8097104c6218c4d16962eac612403f9882306c611813f18a5008e00d8b451452286c01091df13ea006c00b8023069e310c5908c1c8047104c17f803f26b21234011901d08d6286201fc2ff2042008e3708b211b75008600d8017186a30cc5cd8c1f09ce00841a78d09167100868508c2d0f7230c200dc0172a86143461a40179452478c436880d2bd227f200ac6a30d76203c1698c8a801f11cc2f2400d86b228a2000c0010c6a003c286870f171500060078351002a19fc00081bb27160b3c0c28ba08003003c31a83510002005400d8d490a1a2d14180850f0d5a022c23984e717161bbc378867f0a1219c40d481bd0bae083c66e826d04ea0fccac69503050e030c01082cb14e249f403084950296005c664821d001a3f8c48f88051a5a18ec1274021822a044c10a805f09160fc200ac3510002003c31a80150037428c107824b217e37f43384017a06a370c7d840158c6a0d44180800f0002005400d850f0a1a005c28495fb1716087c7108dc10046506c12e8b45038e160c01085170479008e30487031b820a1c304861328ce09d200dc08322ea06f483c82010491005e0078d49002a0d4428686c1234e020c6e0804f00bd00560078d490c6a14345a285091716143c18086c10152005423484731462022c03d801b080e08746a8401586a20004180800f002a06f42eb82392a0618d40bf86c1002e193c137826d04ce160c6958fb0802f175c327826f04da099c2c18ff8802b18d40078185015202ac04f8d49000214341a88b451716142428783010d82168c167820d058e1a2c538804b058645d400a82771b2a0a9c3278cdd07e6017c1c484dd0116187423984210fbe21141d0865d25ba332431d821d1969005631a8351294100061a8800f0a1e1aac3238001093e16bca4683e324e2549ca7e891b2b5d003667292391a09000600a8c9f0a26191c3558635001e14341a88b450a1257ec5c5850f06021b0410780d71a1a075c1f98017007e094400680630046026405c8001031a01cc91b83b100ea11cc6a8821d146101d62a581c7102a20443f1910d09ea126c51883dd148901ce2868400800309dc1f98c9f0a261aac0c581150002085424b84ad077e49142d881c700ea13d4a2f865c80c30b0453880610315018e041802d009f244499c80fa801b143428787c504ee075464f85130d561b04014838d0712000415c800d246e16c41f795bb009e048c26e404f8a1a2d140458473188e211438e8deb0a9500fe05481852a060834163838914e248da00bcd0d041e005464f863506a24b0c1258e0f0156519a00ac6470d5618d4007850d06a22d1428495fb1716143c18086c12836083c06b8d0d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x13600980351b12017472f80d71b7a01546d3857b0af210f42288e69097e0ef43ea875b109d00d62bd857d01ae36f402a8da701d2013402180271aca01fc01a405d8012396c9ad801280b715ec2bc83d5076d009e02a8da701ae36f401387d50eb6213c00980091cb610c472f80d71b7a12e425f8e591cd1009e0048e5b002610c472f94af004e016c73683d501ae36f42bd857907720edc25f843d1cd2156467f405b8026002472d94c1043e037c02a8da701ae36f499a8dff00b61dec3a588e3055a38f40a4819c80b701546d3857d0aee31ac0808e15082238f202ace65028601c4009c013009b00c4017805d1b4d004e730804d1bc6033c73280091cb6035c6de80ab0af6016c73485450026369c07481930ece1da43b687cb0ea21ddc3e88d01283e397c25c8054802705bc009405b9cca15440098e6502de369c2738e651cc2035c6de84b9099a019c72f4055870648fca46843d08261dbc23d805b1cda07c4a4880548027373c00980811aca029c3a3875f009a378c06b8dbd1cc2002472d8e6507ce17cc3338439030a52346d38e5f01260f4c03384b1014a12fc3f68e69225242542a884f52442055471e836b210d029e0268de301ae36f40778e61019e399405587690ea6507c25c927e802701346f180d71b7a03bc021857d0af61c5400987690ea61d8c260804d1bc6035c6de80ef1cc202ac2f986670bea02e40a8815322ae1ebc27a404d8012396c73283e71cc2035c6de8043015615f42bd814702d2373c077817f1aca00bc06580810e2a1c4c39780a71b12035402681db0e460f4ca4394e31cbd029e06b8dbd01de029a033c57b0af2019a053c0c50012396c06b8dbd008602ac2be857b0e2a029c3a9843d0882047472f84b9247d029e2be857b178900260048e64806b1c540e54009801239841f580351bc6051c07f40559c7a03ec6ff4035801239842af80091cc20fac01a921f1c7900d60048e611a9a00d4219842906ea0dac71482551cad00d60048e6106ea029c714400980aa15ec2bb83d7073e10646b2800902e6373a004c0550af615dc1eb839f0012369c20c8d6502fe378c06780351c7a035c6de80a509ce150c9f6946905d63732052c0d71b7a033c2bd8579097205e48c28e5f0a8a133473440358af615dc02a83d7073e10646b2803502fe378a01ac57b0aee01541eb839f083235940048da7006a033c0a480d71b7a010c05581731b9e02943a387a3054602a43b5872703b60c0a054c1930a8654e2052c0430e46076c182400980aa15ec2bb8143001239b41ec839f00e20292053d5ad1ce1002600480591cc101c63ac8e70801315dc2bd8055001201c41cf40a59cc201c620c805d830a3592004c1430afa15dc02d83d707a2398472f80a71c5200246f180fd01c61e0445b87771bfe06c411280a88013050c0538e290012362467e81028013050c0538e2907de035c6de805d02ea338c71e80091c2901762be857901be359402e8e15081e073202ec5a70e9901563e387bf0f621e1c39c874f00aa0f3c02d83d707b239947308e6d00ba369c03880d901be36240938d6480bb1d4402e407181ae36f42be8579028605d46718e3d176e385202ec0d71b7a106c47182a305d2544c71e405580e2378c3df875101ae36f473280551b4e050c02e80cd019e030c0528e291cc238546e78227099638f202ec0551b4e00d43d88e6501ae36f402180ab00ba076c0578e2903d6079471e8dff05824362057c0d71b7a010c05587b1006a01740ed8e6500aa369c0a18789038239840578d8919ee0fbc73680b5017902be73280551b4e050c3e187330f7e1f2c01a80af1cbe042c06e844d1ac902be2bd857901cd015601a87b11cca1efc3a887cb01ae36f402180ab0afa15ec2bc80e90e26213c25c805500ba036c05d8d891c5201fc6b280dd01c238f411380af1cc20f8472f80e788820eda070c0d71b7a07841108e1504b2395a02ac0711bc61ec43a787c70efa035c6de8055019a031c0678e291aca398411388e31c7a0a8c07d8435177e37fa06dc0d71b7a213c25c80430156017405d8e2901b6097472b40db81ae36f420d82df017b096c70a40bb83d607b407340a5818e05ac6b240719cca1f1c3c380fd0f861ccc3d887bf006a035c6de8043015615f42bd81071cc2043405e80e101aa036c02e8e291b12359405d81eb03ca029403f8e151c7a37fc10f871300e203a46d3410d820e39840a387c70f0e03f43df87cb006a035c6de810b1cbe531c2ae8e6882171ec43e380d71b7a010c05585790aee0f844dc81db00ba03140688d891c521b146e480af03f239b470a8e3d024237fa07fc56d09e103f606b8dbd0af20f5c1ec83d11cca39847368e5f028e038c1928145116e385471e81dd1bfd035e07f810d0216396c2bc92fb0972035c3e68bcf1cbe134473240d7821a03f46e780eb0216396c01a857d0af639942688e5f008e035a086cde30216396c0558579021a3994945889309a212e47348e5f07a20e2c5a287cb0ece157c05c8e60821b39940868e610a8639e2086c5451cca224c734410b9cca04f439d8e7082070dd471e40ff9752369a07dc57d0aee0ab40d940e79c7a524473640d78e2a02040bf8d648187033c0668e611c5207cc0e040bb83be078c71481a51cd902e60678b70815702ac6f1812d1b7a04c46d381351c7a) (ReplayFast.packedGroup 6 0x3b2062c64d0002276c10380a9151e143c5328a3f08e61874284853b1506284439091a903521eac3ee86530dda2d0454c40c18b2a28a2054c25f018227dc2868aad01520d04282802914ca2a0c19d89db0a1654c42758a3e815302a4557863d018227dc2868aad14522f9419789db01870d2c01440c18a1a2ab40548aaf06721e1405fc867017b1b44aa48a1081531414541825f017a02ec52987d3003a143455680a925da44e451440bd8a0a2a0c12f850d155a186caa18a750a422c5453240a982ce058c014832f067228a405489f68177294c8ef8a7481730d2451440b58b6217048ba8a0a81670a646a481b5059207d433840af8682058c05440ab86ca3e441b3836d1fc102a614b858a814f0ce44f440a58c9e368a04cc26902e21eca049c6970a3200d424d8c8b0516348c17382cb0fda5752020c04109cd02462398af0811b264463b408b852e020c16485c9034e056c03d4089a4be05bc167408785960b3c0fd936e810b1a5c24d8861252501d631f8074809f1944027824480ff2dac8ef8b5a80f30b54558407793be274429189ce8027157c009407180e228bc5188501147d01c693692d880bb0d4c560802880b70afc56940598a1e022a02ac35b05c5013e04c8090809b186c307404782820092021c1f7278100d635e880e8063013c54e4029a07200a47ac80471e7a03a40958e75001200d42a1804d1f42016c01890cd03261d9c3b487510e8e213c20d88e30972126414682eb278e40343c99491056207a481e4031806a01347d0805b0a8600a47ac80471e7a04ac0188043295601542af903680ab00d40268fa100b6150c0148f59008e3cf409583d307b640bc81e81930ece1d44427841b09720212026c563006b00d40148f59008e3cf4026807700f20f841f7902f00aa35ac4274055a07a40dc0148f59008e3cf409580310ea61d5c3a38055055e403405988e280ab033c06580711f41013612980591eea00d481b8fa1019e00a47ac80471e7a03a40b98edb00ba13fc02688d11b0240ac12e8f0d00fe14f421e947f0e7a1d243aa805480ff00a47ac80471e7a03a409584b9099a0474817875707a6080a026c035206e00a47ac80471e7a03a40958031008605249108607009a03d425c903d205e04743ab90cf0406076c0f68f0d19ee3fc202ec035206e03dc81d4059808e052c0c58fa1008e3cf401a9037019e00a47ac80e9025600c402c84b9023a0c348c287570546151481d84cd205e0fa41798a8a80b3011c79e80291eb2488402c92891b02540c8db405980523d647d0900d06d601fa01ac0291eb2011c79e812b07d600d47ba8059031a062c6978435087a017478680c1263236ac139873d09721d243d182e92442403202cc3eb04a63e8201ac4e7097200d402c81731db5016620980291eb2011c79e80e9025604743ab87cf0ea6460ca5e8f0d01b210bc81691f1087a113c08c902e806b139c25c80291eb2011c79e80e9025604743ab873f07d61a142458c6f1db610f401a404782f640e40238551168a139c7d080291eb205bc7ba80ef008e050c07a902f0a2604b425c8e890ea61d5c0c291830ebe1f3c76d80810e82514c9a58151082618ac27982070a2242844cd902d02322f3c47088fb2385011e7d0903b00b240e402384b9207600a47ac84bf205e050c9f9408580523d64a4890c5010d011e0148f591f42016c8c2804680ff0b7481588491fa9011e0b78f74805302940428fa100fe40ec0148545206e40e409e94f6805340e49fa80851f42016c81c813d014a02348178047011240dc1e9813708a604940498f3d1eea00a40c9876f00622d343b3876d082652ac78687cb0fa20e9c0ed847f205a0e0420c83b71db616f46c283ef2079016e067805b206d029681c813d014a02147d0807f2076029c2a28d33206d029e5a280a5810a3e845d48f3d026201fc052857309a240bc81b854309720f4c04680851f4201fc81d80b90ede1d9c20987cb2976520c816837f074d029604282a0812704f40428fa11cee04d4098900d017e3cf2046c093010a071404640938126157c0464093810a023403f903b206e15cc21f93f5205d02360468ba9087a02147d0807f20762d142a2903720720fac69784530315023681c843d00fe40ec268902f087e111481b8cb91e19016e73b80cd018e03047f88edb1e1a016c02e40598a8a40dc02c9038811302141508b44810b40e42b18085011205a47ba8edb01024a2c268902f097201fc81d843f011a40b408c87372911023609c95be8113041c81b407f912640e2038c17f1db5019e0778043019e3f2a02ed33100ce17f4318934708a2023c816805d02fe3e8202ec06700ba001404682471f8e0794044902f000a0dd4806807118de40e2038c005019a150c1e2812d02623d642fb8f3c80cf4cc41078e770b6d0176998821f011a034c73b8d63046e090c7e3844b091e096c81e8b3101123f54816902f033253cc9a98fde80b710ac21b825680ab238c7ac8fa1201a04d4174811a809b487c2ac903707b60f4c81e902f099a524201ad47f1e19009e2bc857707aa016c41685ce8027159c0e240099cca002402a8da70026019c6f180271aca031c02e8e5f01ae36f405585430ab2064c7348767097e3822004c013009a00d46c480091cb610bc5914067809a00d46c480091cb6004c1f2856d10c9)) (q (ReplayFast.packedGroup 6 0xde10e8a5a803f005c60140038746000c00f80370093142454140378a1e12e4346802780c22a9a00fc3a30006007c25c804b0a3a1b7c01380c5006e12848cf880701562e4a01bc0270a12296a013c0210a1202140ec8b72803f000c316932680070e8c25c80010a12000c287868d003e00dc024803914b62bdc61184a1004d0126286834f0972139c287868d0d42147435d80010a12126491391fd23d21dcc40c8b0b13021fb43f8828b035206ac36887e910260b3c41286e9251e426402485490a8e05bc1ea836700ce3dca01bca99003f0d3c25c850f0d1a007c350851d0d7614240178a5b0942467c2e38d23100e21549e98b92805f12648fe877310321fd414581a910be498c1644027865a00da00fc51d27c2282a001c01f0746147400089f700062f4c0504003803e27dc1d1851d01a64f8401784a10006467c4038026805f14245b940038746007c06989f700d600bc00187fd004f03945c9400389421a8428e80012652131426380e50dd22e4c43e887b11021c748cc878f101a1c7cae086b50f4e009c17c80e70a9a034400140e78f761ba2017c001005e2ada072c359163d00be1968b3680070f54162800302361d5c8678219117257d44724003800603bc5f087e6804f0bec17c83d50d760644642836b06ea1ba443d802f0eae046c26080f116fa009c425402fa19e0864017822b117101ae25086a10a3a348c03587ed09ad034e4fb86a10972031424c804b0a1227b464580b106d6171a04cc46f0892111c04c8104803f0e8c350851d0d760004284801f01a60cac14783592bda1ba443c908315da275423284a114b5038e23b85c30cad034e1d1801f0a1200e40108c2280d71fe43fd910d10f621042f7806a803f12e400f804b8a1e1a3201ac2a301a5007e24c82a30d421474000850900960fdc01a92270cde45ac2648e5517c6007c69189d506da105c20c82a50be2137a050c0a113a90246571809115be11bc573407580ea2a9a070c11f141d037e06e8021154d037601080748157368401080aa817b294c0218aa08157003455740a19416552443c871b01420cec3c240a1953609f430f863d14165524351835b10fa180c40f96090b6214342878c7b01421a3496683ca814314342398b44808318ec41881e6804314345a280210a1a0bdc05585090a1e0104531821d2042139c9ac91df091a292c80e40418a1e1424055800100420bdc02089cd017a09ac51880dd066e187c05086db0dae1b642398fe114c22bac07285d505110106286821d20424a0402084e11b01037617689cc81431a6405040bd8c0a298a055c2a305fd008605580bd0042000419b89de817b0374151850d069202f494082f7111a402205ec2a305ee02f206ec00100420a8c0558c9501ba060406f850d2a721b6c7da40df854600840558c9501ba0604ab48d9f1f3103762869569017a22349409008817b14347c795391f3d008617b802109e6322c01c802101560bdc64581b91435008605e80ab03720cdc01082f705461424025862d0d1e00e41389177066502f617b800101b902ae17b8001017a02ac06ec50913a2322c4e640ab817a02ac17b80e1066e037450d8c8b01bd03861ac919c81bf4a5401040dd8d2e142401c8c8b0d6a09c4ac340bd85460bdc055800113be0cdc000850d0e1e2aac01480050082451481040ab800202ac4ef827d155502ae1b682f7054614340558023252a32bc31e80bd01a7142402540bd8dd6289a055c69706da4b9443d880d20e5012e06e80d30002143405589d1017a341417b86970d6a2154368804b104a2f5205ec0ab15060cdc17b86970d6a215c3ca8323140d02ae28680ab151e103401c40ab81be018c1af850d05fe36ec1a480010d82086c42986f301c202ac254821702b2143c05e842700be1b642b840e1869205a425440df81be018e185806281bf0d2489740dd81ba29f406f8331051e36ec5ed92bb284a46a206fc0dd14fa5494564835717b1037600089d081b72a9c05f8a0e81b328643f78a0081af0a4c57340d381a6310206ac00113bd034e59d8c3b187e2b240008ad48197446c4eb40a18b720282054c0a9154d031e178835b11ed0316284803881872a1415e8ab08183097c00240bf944e0b9453140078d4a001a05dc25f0e2102e603a8aad01722abc30d80bf0d9502e60548a8f0182294c237863f017602e403a8711032e2ab4a6a89db01860cbc51480470df25672060c0bb017201d43618aad0bd628444ed84ab10ce42548d49457145102ee0548a8f00ea1c440cb8aad0d7227dc9b48867225203042378a53017614e45418841094217cc9e38a10818301d455689f701521c4419c8029017237dc17f901d0c9e1b0c95684290b0a0d4a05cc0a9151e28fc03a8aad0e22065c28980b901522a3c51f847300ea1c440cb85390a6e122c037906081732a0c9368a6480eb00044ed827d00ea27dc05c8a29142237dc0e140b9817200044ed807513ee0cdc13e80a9151e143c51f8473069200a405e8fed182a1d647f740bd8bb2454c8a1835f22c2377205cc00113b601d44fb83370152143c51f8aaf0e1e105405c802880eb00044ed80a9151e143c51f847300ea2abc31e9609017a20ea03ac00113b609f40548a8f0a1e28fc239861d069e2994060832d040e00a400480c70a120314541807514a5031e2738baf22a6) (q (ReplayFast.packedGroup 6 0xc5406c905f017100ae12f8df1011a47ac8b284a5012200ac00a80d9010a036c15d80b8805700ac52c4095811a097c88b409184be346a046c67f06be4a8a045d0771461011e1d2804681130a34159408783ca00da000c001018501e60008078810b000419040818002236203fc00112d101d600088b080df0004456406b800202ea033c0010e1901960008a7680c7000452a40618002284a02ec0011559016e0008a8480b30004533405780022a8a028c00113f1012e00085108093000452040418002277201cc001153500de064918e806b057c254402f80022aa200dc6ad04be14c46794007815200040038a6704be280cb05801b1435001e003802b005d00c612f9542805f097caa1913d062900ae00085430a2614b4298902914d629cc1d48a76800f000412f80070642006e00d913c800f006c12f924d0d3600143618007268209f430d84ef13ae4f2c4f9864f085a160a003c007004f1414540400784be493454f800714a21c04507835f017d00860399119078614bc0be40198002017200aca250fca2832007c001150a2a1c50f897b140d00260ad921880072ac4000c50f00320024000800300422b9a001c0190006005428491df154e087400740218a1a2d14007801900120004284850d1612024422d8baa8033037c00c801500120004284850d15722aec55b850f00962ad200cc0090002273400c8015001200044ed85090439006600a800323be020c00480010a12143c1a78b8b0b2e17f430b88690a260e8c00c80210f72323c585402184d6005200cc009000214245188ae101ae0f0456f4003802a002400180010a12143457d8afd1602143c5198af3006e2c0a00ac50d168a006418480150012000402d8027002a00641ac8b93100e14640048001093602c400584f510f217e48418c490042143c55a40218a1e0d3c0244019804e0054004800100322b640108ab3069e024c5694019802a009c062802f00560024000850f003100be0048001068e02c2015c34900120004287809315d2483c05840278012000428489d0803f0bd4ade4019958a098455a401581aa0026004800f8002142401c8d7e8013143c2868c8d001e000c2848015003229ac004834f21424c84284802a80130d3c2848009003e142435f8207065a00a410e8c771a0a2a9c315839b08e61b9c68580270fc2329a013c6ad0a764b341e181f72b76448a004c509004e081c19680090cc619ac19e824d149e023404d95ed08fa366c3e4915d21c222042d8911b259a2f5c68540279882300c61d8c450b522f2c5658057182500261a78509040e0cb4004833d049a293c046809b1b361f045ed819b159657945eb40198006003c2868c8d0a122a0c00a850914d60d3c2ca82970a124bc4958835502b2056c0b78161120e0b9c0438a870a1201f465785130912190426c83c314fd005628489ed0a120084541400f805e18ac1d18015006a0064013803100ea003c512803705ca2fc2007c509001e08745908bcb1716477c3168cb08063009c00a8019006a0e8c017862b07ee1af4001834f00b22a9c6778c3304fa081c0204027802a165400cc02f07460054013849b0006142428680190062215c8868a79233d006601783a3002a009c01a80190cfe1a54028834300c2018c032830f1415019624d932f073634c49d08d3680c734ec4e981a901110186557834309360c444018f771fc5014601783a3002a009c5834019805e0e8c00a8027006a126c35e80191bf22a744e981a900c201441898c5d17fa1a9c148909d235101860418343052e16fc032808b0129006601783a3002a009c00c8b0680a30d8c6a24035805e0e8c00a8027006a014458340598a12087401b8029065a30c2028c50900ea08745c5924d0c5a144c00b9227268500d600192b10b2a052c0b78fe305b2200c0d4880d13a600c43578019174634ea018ccf52bd22f42013c6df0162483c6d14015874600bc01880150042025c1308027141500561d18031005e27dc28c80b1002a489c0428b2a806300c41d1802f0006142401a884d13ee0874590807e806b00845538031874600bc01a8031006e01d201ac3a3005e00d406e804b93ee00de239850900a22eaa01ac3a3005e27ec0108bfd0dd6018462e40198c5a0062017c035005e000c51989e50a1a09fc1a780370093024c51f403780ea143413f8509006e303c10e91df181243746004037869e14241968029043a290a01ac02f13ca0274286827f28ae126c0a58349042e432c1aa86f5148500be0108a3e8007037c1d18003005e00dc25c8035154d00de28783a3000600bc01b8a3d23de200c3f887fb101a298c34d95e909ad00de01784b9006b0ed402c402f8a1e00bc02480010a1200d46828b0b18ee2a9c2398a5b23fa48e43f985ef103e582201ac50d0e1e142401b402f8092012c01a84b90a1200bc5b982ff1b7601bc810402f8a1a142425c834f0b2a00a452d84e71d5e018c5538c751a061a6c01740638002142402c8017065a27543dc8668806b012401a404b8092142463c8063009214246838001161a0d3c52d8cc51a2647f41cd881908e61fcc01487dd0452107a024c04b00910186196820704fa455c39087ab0352207c87485b1188d012e25c85090a1a0084025850f214251b42738187031206047be8f451dca36640408aee8097142401b8509150d) (ReplayFast.packedGroup 6 0x14d402182d7141900ee0048b2c806300245968240805b17bc37190711405007e4e6801f139e002401d802d139200c436a403b803e273c004823f0d9a00c6436880d13b644cc4e2402d8c5e276c00f89cf00121a6c367886d101a313c839802c803f007c30d89d8803f008c4ef801f00622d1200fc9cd0046277c00f8ae5139601ac8ef402d8106270a011c00900462724313802d13a244444e586cd008e219c4eb86d1068e446a016c6df0059008e28389d10076142c011403b8076272c28389d1008e275c34f92551399011e02392cd0b62276459489da8077002401d8b450a06013201dc6df001200ec026c45713a1011e4e789cd0dbe33444e8802d805a00ee4ef89c5068e00ec4e189cd051a1a8c00486cf10de21b4433887319d21f743cb86d10e3e02244128e53211e141c25785450bc617bc20e89c88077277c4e2931f0076271a00fc01f13a100d60358018803f271401a802d0012220c44289c71af20a4402385071392189c36a886f10da219c43987dd0f2e425438f95d101e6052c105829b20f6270c4e689cb05d24cec00f82a9072e42440438376808f271401a89c7139e546c4e64035811a193c95b835f0a720242016c5051689002619d803500122744029802d0012011c19d809513bd00b6004833b005a013483b805e809b1a5c4ed402d80a600b40ac86df0012011c01a833906760ca4026806913860a5c4e28347120e2094065851300ee0f0c15b84d880d300b40a58879167a017e004833b13990136004833b139500b6004805325620272004c04d067200244fb869700be014c016921910660a2c1aa91c9164a36bc5b0402d867200244fb805f009a011c285814b00fa01a44f2400980e2014c14f80470a160ca414b9531067e02cc05780090ca201ec016407180be013402380530a1601cca98814b00e2149451790d7148901ce02f804d008e142c19c89f700e61a5c0458b4680e70ce402f804d2222279a02fc04d008e142c01a833900e62c9c22a805f16aa19142f08e5280bf013401a833900e62c9c1ad89f700a60ca402f8b6f2a5e2dca02fc29f0d8e020402f8cc2810318c4109829d043606dc1a6821080e7011c029850b053e0ca414b9531067e02cc0578009005a01cc328807b80f601ac07c407b8a5e023c1c7407380a656741aa8035008e0a5c004832901660ce42858117009a01cc03d85bf0d5e447453f407380a656741aa8035008e0ce42858117009a1b7c5e68527255501a6313911117224b4c88e84970ce627cc03989e6809b00d40298081150e011c285832900d254c419f814b009a1b2c436880d1922029caf4809317de2ed425b8bc2814f1a046494093abd202d435b406986722132023c0350096014c053804700a6029ca2b80a7006a0cec4e88b4501520cec19489df0a32024c0348af481530cec4ed40a780a60ce419d80251385011e023959c81030ce419d8081138602040298025006a0ce44f680a700a60ce419489e521ae052c2544081a8ae014a03ec35b13c100d6040807d0672213402983290069027619c849c81034c7c029407d80a64c7c19c833b1386014c194815f02ba144c283833916d20d5403e882510f21c6c8f19605169d01f6a988b2f07765812029c09d065e28b40298b45065e02a403e8519143d01f60298b45015a02046ae832f016201f449485db142e308c05b80ab25a502c6197809d145901f60298b45065e02b40548c4100fa0dc49284053815a02a404e832f00a6142c50b91e30162219c05f86d101762a1c30082fd173902ee05d8a57172d02ee2928a2c8163189c05880ba817f310462e8525183502ee6208c23162a306a058c62725a62a1c9368c2680a702ec19780810a16285c05480b105ce02746ae808306521ae48f1886d0fe2203450d8053150e317424d926d2af2144c61b80bf144a486c94b856b18ad014e19780a9015a142c50b862723c6219c3688a1b10da203405d80b105ce447451280c1188255e402995e5185103066ae8083065e0ca42ed8cd10a2602fc53a93fd186102fe88c83c303ee43242e440bb865e02042858a171aba06a40de91e310de466450d92eb144502c60568081013a01ac05880bb038a03e427284e3042902ee04e856306c24102058c0c106de2dea056c09d1b4500360068c5c815302746d180a88157188461040a9810202746ae832f015202ac62d8acf25ca21e438d91e3142e02dc92c8c508157186c054832f013a1b2c43386d127fa28b2054c32f013a31745538daf1749027604e832f144d0276197833b138e02ac2348d5d0d860cbc19480a9142e02dc31b80ad017630842858a5d08de304404e864d016102ee19780a9142e142c19780a9142e02b431b8d5d016e02ac23486c306522d14237960510da1fc405d864d07fe4f9c1c893f923f63a1c230853b04ae027461640bbac0a219c8948507015a18dc05b8c1718263a0404e907104ee0fcc2f7843b21f24fe42d885b3194502c61ff93e704ae3332055c8d5065e02a450b8329015618dc36185ed041e567c32785eb0ae20fccb0282770c3621bc433881f2252196c32e863b0c7e16c45128c13093e1aac8388259220d02ae1978a1a81530cbc00b40a18c3a11c204ec0ad22561a4c0d781a9072245ba04dca0f005e298c53980e117e5025e02c90dd00b5024603591650dfa1ab404680db002a)))) (q (q (ReplayFast.packedGroup 5 0x17403582f1007a1734002837d06521764aba80cf24be4c7c33c8e3b0296016402d8d55295500060138043010a0cfc030800306b61a8c31e90ef10fa21fc3ee881f0e3a011c0128081009218740008b4525ba11cc13b83732402027c566805b02be4b440ae4001867e0094024861d053e004c00186a306b643bc440871f10fa1f74028828d05d218f470386310d8e01d403785430a0a016c1fb804d06fa09dc900809f00b200442108513005e0004234804e809b1874351835b21de21ec3d0887d103e18f41b9812d0cb6180c1ed847500aa52aa023c00300c21a8c1ad90ef10f61e5c042833f00a20a34174863d008618c4a3782772a5a06a41584043868a021201dc269001d00be33d8078805301ac014402794c6009c18480da804f00bc0048a27007e009a018c499278d009e01786cf10ce010c0138543006200ea021cacf005e1b3c433803b80762aaa01fc08d00d6445a01dc6d1104a283a013cb45004e097c01d954314e500ee0138095144e00bc00484b90135009e0178aab001629cc6688026806300fc55540038026000a00fc01f008100b60c080f880470cd42f34021801200a2009c02f002601243278085011a02541af8021168a02445898065076a016a009c1fd00250086327835f28e20242009c02100b617b4020801300b9008602e8b4509e600bc3618097001e17ac020801380b200bc36f8c3d00fe015c8b2835f0109003e0318a512c0a21b44068a532bd22802006c64f0121002e005850500260034010800f1489008600585050026003400486cf08ae219c50091290da223cc1ad865f0d4643b450c89e70bde466cab3400d801209c45038a490d46191400692468027002c2828009002600849c7803a8043004c005800900460084501938f152d008634f857900121b7c35d849b0d9e21bc43688671056212c89486d10516446c54b83551b46194410b83270296435c27d89ff07e6121409d86fb141e18bc70140138016004c0104023801228341ad86a32bf22a7a007c00908ad0036313850b1469002e5a2800f001a219c368912900161224412879d1405002e5a2800f001a219c36891290016002436f806700520d1401180430a3200c48a68825141a00b45078c6d2599010e1388a0727be2a0201dca7f152e281a007cb450016128c00688670da2003c83d92b100760d6c4128a97224e144c4f381bf017900ee43386d1140212ec508400f82be002a006c0090d9d002e005803b10f1002e5a28009001a1b7c6d1800b001d00365a280090dbe128c0218359001a286429a840900ce262c014400d8dbe12ec00640438012446c8938043143225ec50040438946) (ReplayFast.packedGroup 4 0x42548ab82050a8621b43cb801f05d24cec1bb81a904ee14a402540079bee0ddc13b800716890016002800d802200044f0800d142a11e40058a04801b009c1848013140a006c5a2801113c20a3c4458003003e0004004861b26d20074437886710e6003c00687dd0fc6207c84a871f0c7e0d543d98269247a31240f682810bf2082c05180990a2e281c2f689ff0002186c5a2888b111e280c84880a1006d004e00889e10002009c9b4886d101a41d4508401180020024001801f069600a2002c001001225ec8b18aae8007000c00080051002280a002c0130002001440080110c9e28440008b451002223c00486cf10da1fc46b0880d10de1e3c15182070c5212c42598109002a0a2c33286b10d6a07bc173822d0045005600080090d9e21b43f884b309620c2435c929700421aac00a40238cca0a5435886b507b20bec8eb402180121b3c438871d10de1e3c1038629004625e41aa87030a260aac2a4836d0f4608bc3a5873511c1004e0008801061219ac24d849912f2281c50280a506aa30e2008c21f061200d2002c00304be0c240008021003600b2001c001004e1e941848b068003009c0018061000200e4063805c80030214030800306b61a8c03a806f00020104013863d21de09f4a90861f10fa22040288603103e1c7c14b960907b6)) (q (ReplayFast.packedGroup 3 0x28a40018005001628b400080270c361b2c035886d101a27f4178950b221630bc2d88a23144a45d48b28387003d002e0008027000a000c00486df1452368c343400780162872002c00100120d040144003800600040048011001a0d5c14886cf084a2c5c43688670f2e00142798505168a004c004909522ae082410585f10bd243fc41e87b50f3e0a441ab86b905d2423c0518089267600cc1bb80cd01d607940a987610eca1d8c3a487790f2204440d882830062038c9a590cf008a0b82002c0010012001400690ff0f6a0d5c008800700020034008800f0027582c4fb400f801a0004001835721fe1ed400486cf10ce) (q (ReplayFast.packedGroup 2 0x34516863d00da001a006c06b000627f4002800100120064361800b168a000c4f1936910da1e5c437881f0c364cec00b81a9041e285c29485eb04ee00ea005c001000a000c4f1936910e61c7c43386d110da1e5c00489fd2676552417481a9145a005c12f802b142e00641aa820f17920dda002c003000a) (ReplayFast.packedGroup 1 0x4e0014001803f0002285418d8aae80030004002800901721a1c34b835b13c2000430d80b909061b2a001c0010c36000c004800b168a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33000 : (runProg 6 (evenMask 217) (s33000,get4 s33000 0) p33000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h58 h64 h78 h79 h87 h91 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7687 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z5521,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6362,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2056,Z5693,Z2056,Z2056⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4352 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5161 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2347,Z5822,Z2347,Z2347⟩,⟨Z3261,Z6964,Z3261,Z3261⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4637 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6046,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,(R Z7410 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R (R Z7726 u44 44) u64 64),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z4972 u15 15) u79 79),Z1082,Z1082⟩,⟨(R Z1948 u46 46),(R Z5545 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),Z6438,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4092 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1282 u91 91),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),Z5723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R Z6669 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,(R Z4408 u120 120),Z523,Z523⟩,⟨Z1496,(R Z5315 u91 91),Z1496,Z1496⟩,⟨Z2412,(R Z5843 u120 120),Z2412,Z2412⟩,⟨Z3341,(R (R Z7030 u44 44) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5425 u91 91),Z1741,Z1741⟩,⟨Z2623,Z6114,Z2623,Z2623⟩,⟨Z3575,(R Z7452 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R (R Z7790 u44 44) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,(R (R Z5000 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1984,(R Z5563 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6495,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4134,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,Z5086,Z1328,Z1328⟩,⟨Z2208,(R Z5763 u106 106),Z2208,Z2208⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4512,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1532 78),(R Z5336 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2451 u79 79),(R Z5865 u120 120),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3388,(R Z7157 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z913,Z4732,Z913,Z913⟩,⟨Z1802,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1802,Z1802⟩,⟨Z2677,Z6198,Z2677,Z2677⟩,⟨Z3633,Z7514,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3864,(R (R Z7836 u44 44) u64 64),(R u68 Z161 68)⟩,⟨(R u87 Z1165 87),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2026,Z5655,Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z6545,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4266,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1362,Z5130,Z1362,Z1362⟩,⟨Z2241,Z5791,Z2241,Z2241⟩,⟨Z3230,Z6871,Z3230,Z3230⟩⟩,⟨⟨(R Z651 u79 79),(R Z4584 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5378 u106 106) u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u110 Z2492 110),Z5985,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3445,Z7280,Z3445,Z3445⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5488 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6306,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3680,Z7633,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z7692 u44 44),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),(R Z5528 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6378,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4060 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5036 u15 15) u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2065,(R Z5699 u124 124),Z2065,Z2065⟩,⟨(R u121 Z2943 121),Z6606,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R (R Z4359 u91 91) u124 124),Z440,Z440⟩,⟨Z1447,(R Z5168 u120 120),Z1447,Z1447⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z5828 u120 120),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6982,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4652,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u65 Z1698 65),(R Z5408 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6061,Z2576,Z2576⟩,⟨Z3521,Z7425,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7736 u44 44),(R u65 Z32 65)⟩,⟨Z1093,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1093,Z1093⟩,⟨(R u110 Z1952 110),Z5551,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2762 53),Z6453,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1299,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z6682 u44 44),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1500,(R Z5320 u91 91),Z1500,Z1500⟩,⟨(R Z2426 u15 15),Z5852,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3355,Z7038,Z3355,Z3355⟩⟩,⟨⟨Z864,(R Z4700 u124 124),Z864,Z864⟩,⟨Z1761,(R Z5443 u91 91),Z1761,Z1761⟩,⟨Z2660,Z6130,Z2660,Z2660⟩,⟨Z3593,Z7468,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R Z7807 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R (R Z5004 u15 15) u79 79),Z1123,Z1123⟩,⟨Z2001,Z5567,Z2001,Z2001⟩,⟨(R u117 Z2844 117),(R Z6514 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4160,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,(R Z5094 u91 91),Z1336,Z1336⟩,⟨Z2216,(R Z5774 u106 106),Z2216,Z2216⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),Z4536,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),Z5355,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5869 u120 120) u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R Z7172 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z917,(R (R Z4909 u15 15) u79 79),Z917,Z917⟩,⟨Z1815,(R Z5476 u91 91),Z1815,Z1815⟩,⟨Z2681,(R Z6230 u64 64),Z2681,Z2681⟩,⟨Z3641,(R Z7556 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R (R Z7847 u44 44) u64 64),(R u68 Z165 68)⟩,⟨(R u87 Z1172 87),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2030,(R Z5660 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z6557,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R Z5135 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2290 u106 106),Z5800,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3234 u64 64),(R Z6883 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4598,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1611 32),Z5383,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u110 Z2496 110),Z5994,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3470,Z7290,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5494 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6318,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z7641,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7704 u64 64),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R Z5532 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2750 117),(R Z6398 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R Z5040 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5704 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2979 121),(R Z6626 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4366 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1464,(R Z5174 u120 120),Z1464,Z1464⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5833 u120 120),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7016,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4670,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1712,(R Z5416 u124 124),Z1712,Z1712⟩,⟨Z2602,Z6074,Z2602,Z2602⟩,⟨Z3550,Z7435,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7754 u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1101,Z1101⟩,⟨Z1963,(R Z5555 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2786 117),(R Z6474 u44 44),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4115 u15 15) u79 79),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1310 u58 58),(R (R Z5056 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5739 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),Z6702,(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4484,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,(R (R Z5324 u91 91) u124 124),Z1505,Z1505⟩,⟨Z2433,Z5856,Z2433,Z2433⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩,⟨⟨Z887,(R Z4716 u120 120),Z887,Z887⟩,⟨Z1765,(R Z5449 u91 91),Z1765,Z1765⟩,⟨Z2666,(R Z6150 u44 44),Z2666,Z2666⟩,⟨Z3613,Z7477,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3841,(R Z7822 u64 64),(R u4 Z144 4)⟩,⟨Z1127,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1127,Z1127⟩,⟨Z2012,(R Z5573 u120 120),Z2012,Z2012⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6530 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R Z5101 u91 91),Z1340,Z1340⟩,⟨Z2224,(R (R Z5779 u106 106) u120 120),Z2224,Z2224⟩,⟨(R (R Z3182 u46 46) u64 64),Z6829,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4552,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1546 78),Z5361,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u110 Z2481 110),Z5954,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3422,Z7220,Z3422,Z3422⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4913 u15 15) u79 79),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1822 4),(R Z5480 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6254,Z2690,Z2690⟩,⟨Z3647,(R Z7577 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1179 87),(R (R Z5024 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2042,Z5678,Z2042,Z2042⟩,⟨(R u121 Z2931 121),(R Z6565 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4312,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1401 32),(R Z5144 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5809,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3244,Z6914,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z686 78),(R Z4608 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1618 32),Z5392,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2500,(R Z6010 u44 44),Z2500,Z2500⟩,⟨Z3477,(R Z7352 u64 64),Z3477,Z3477⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4946 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,(R (R Z5499 u91 91) u120 120),Z1865,Z1865⟩,⟨(R u53 Z2729 53),Z6338,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3710,(R Z7651 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7718 u44 44),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4968 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1937,(R Z5538 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z6414,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4080 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R (R Z5714 u106 106) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3001 57),Z6646,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨Z1472,(R Z5189 u120 120),Z1472,Z1472⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4678 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R (R Z5421 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2611,(R Z6098 u64 64),Z2611,Z2611⟩,⟨Z3568,(R Z7443 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7762 u44 44) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R (R Z4996 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u110 Z1968 110),Z5559,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2806,(R Z6491 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u87 Z323 87),Z4125,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1316,Z5080,Z1316,Z1316⟩,⟨Z2189,(R Z5748 u120 120),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6716,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4502 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),Z5331,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2441,(R Z5860 u124 124),Z2441,Z2441⟩,⟨Z3382,(R Z7123 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z899,(R Z4722 u124 124),Z899,Z899⟩,⟨Z1789,(R Z5456 u91 91),Z1789,Z1789⟩,⟨Z2671,Z6182,Z2671,Z2671⟩,⟨Z3617,(R Z7488 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,Z7830,(R u4 Z156 4)⟩,⟨(R u87 Z1160 87),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2021,(R Z5582 u120 120),Z2021,Z2021⟩,⟨(R Z2881 u64 64),Z6534,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5112 u124 124),Z1347,Z1347⟩,⟨Z2237,(R (R Z5785 u106 106) u120 120),Z2237,Z2237⟩,⟨(R u110 Z3198 110),(R Z6838 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4574 u106 106) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1557 32),Z5368,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2485,Z5970,Z2485,Z2485⟩,⟨Z3428,(R Z7256 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4917 u15 15) u79 79) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5484 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6294,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3672,Z7620,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨(R u121 Z2935 121),Z6570,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4328 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1412 32),(R Z5156 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2319 u46 46),Z5818,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3257,Z6940,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z690 78),Z4624,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5397,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6028 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7382 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R (R Z5504 u91 91) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3718,Z7676,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7688,(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z5524,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6366,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4049 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1205 u23 23),(R (R (R Z5033 u15 15) u79 79) u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2057,(R Z5694 u120 120),Z2057,Z2057⟩,⟨(R u121 Z2940 121),(R Z6598 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4354 u91 91) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5162 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u110 Z2376 110),(R Z5824 u120 120),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3263,Z6965,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z695 78),(R Z4640 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1689 65),(R Z5404 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7422 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R Z7731 u64 64),(R u65 Z28 65)⟩,⟨Z1087,(R (R Z4973 u15 15) u79 79),Z1087,Z1087⟩,⟨(R Z1949 u46 46),(R (R Z5548 u106 106) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),Z6442,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4098 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,(R (R Z5049 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5725,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R Z6670 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4410 u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1497,(R Z5316 u91 91),Z1497,Z1497⟩,⟨Z2413,(R Z5844 u124 124),Z2413,Z2413⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4690,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5427 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2634,Z6118,Z2634,Z2634⟩,⟨Z3581,Z7455,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,Z7797,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R (R Z5001 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1986,Z5564,Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6498,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4136,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,Z5087,Z1329,Z1329⟩,⟨(R Z2210 u44 44),(R Z5766 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4516 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5338,Z1533,Z1533⟩,⟨Z2454,(R Z5866 u124 124),Z2454,Z2454⟩,⟨Z3390,(R Z7162 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z914,(R (R Z4905 u15 15) u79 79),Z914,Z914⟩,⟨Z1808,(R (R Z5472 u91 91) u106 106),Z1808,Z1808⟩,⟨Z2678,Z6202,Z2678,Z2678⟩,⟨Z3635,(R Z7521 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,Z7840,(R u68 Z162 68)⟩,⟨(R u87 Z1166 87),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2027,Z5657,Z2027,Z2027⟩,⟨(R u57 Z2921 57),Z6546,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4274 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5131,Z1363,Z1363⟩,⟨Z2273,(R Z5792 u120 120),Z2273,Z2273⟩,⟨Z3231,(R Z6873 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z679 78),(R Z4586 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1607 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u110 Z2493 110),Z5986,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3446,(R Z7282 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4938 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z5490 u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6309,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,Z7634,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,Z7694,(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R Z5529 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R Z6382 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1235,(R (R Z5037 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z5700,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2944 121),(R Z6610 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z450,(R (R Z4360 u91 91) u124 124),Z450,Z450⟩,⟨Z1450,(R Z5169 u124 124),Z1450,Z1450⟩,⟨(R u110 (R u78 Z2389 78) 110),(R Z5829 u124 124),(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6991 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4660 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1700 65),(R Z5409 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u58 58),Z6062,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3527,Z7428,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7740 u64 64),(R u65 Z33 65)⟩,⟨Z1097,(R (R Z4977 u15 15) u79 79),Z1097,Z1097⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z6454,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1300,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R (R Z6685 u44 44) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4472,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1501 32),(R Z5321 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2429,(R Z5853 u120 120),Z2429,Z2429⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩,⟨⟨Z877,Z4704,Z877,Z877⟩,⟨(R Z1762 u106 106),(R Z5445 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z6134,Z2661,Z2661⟩,⟨Z3594,Z7471,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R Z7818 u44 44),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R (R Z5005 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2007,(R Z5568 u120 120),Z2007,Z2007⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6515 u44 44),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,(R Z5095 u91 91),Z1337,Z1337⟩,⟨Z2219,(R (R Z5775 u106 106) u120 120),Z2219,Z2219⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z6792 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4540 u120 120),Z599,Z599⟩,⟨(R u78 Z1543 78),Z5356,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5871 u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3417,(R Z7187 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z4910 u15 15) u79 79),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1816,(R (R Z5477 u91 91) u120 120),Z1816,Z1816⟩,⟨Z2683,Z6234,Z2683,Z2683⟩,⟨Z3642,(R Z7565 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R (R Z7848 u44 44) u64 64),(R u68 Z166 68)⟩,⟨(R u87 Z1176 87),(R (R Z5021 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2032,Z5661,Z2032,Z2032⟩,⟨(R u57 Z2928 57),Z6558,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4302 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨(R (R Z2291 u106 106) u124 124),Z5802,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),(R Z6900 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4600,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1612 32),(R Z5386 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2497,Z5998,Z2497,Z2497⟩,⟨Z3471,(R Z7292 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4943 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R Z5495 u91 91) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6322,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,(R Z7642 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7707 u44 44),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z5534,Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6406,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4066 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1250 57),(R (R Z5041 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2081 u120 120),(R Z5706 u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2981 121),Z6630,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4367 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1469,Z5176,Z1469,Z1469⟩,⟨Z2401,(R Z5834 u120 120),Z2401,Z2401⟩,⟨Z3317,(R Z7017 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4672,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1717,Z5417,Z1717,Z1717⟩,⟨Z2607,Z6078,Z2607,Z2607⟩,⟨Z3563,Z7436,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7756,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,(R (R Z4993 u15 15) u79 79),Z1102,Z1102⟩,⟨(R u110 Z1964 110),(R Z5556 u124 124),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2787 117),Z6486,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4116 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1311 u58 58),Z5074,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5740 u124 124),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6706 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4490,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,(R Z5326 u91 91),Z1507,Z1507⟩,⟨Z2435,(R (R Z5857 u120 120) u124 124),Z2435,Z2435⟩,⟨Z3375,(R Z7081 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z888,(R Z4717 u120 120),Z888,Z888⟩,⟨Z1782,(R (R Z5451 u91 91) u124 124),Z1782,Z1782⟩,⟨Z2667,Z6162,Z2667,Z2667⟩,⟨Z3614,(R Z7478 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R Z7824 u44 44),(R u4 Z152 4)⟩,⟨Z1128,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1128,Z1128⟩,⟨Z2013,(R Z5574 u124 124),Z2013,Z2013⟩,⟨Z2865,(R Z6531 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z361 68),(R Z4180 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1342,(R Z5105 u106 106),Z1342,Z1342⟩,⟨Z2225,(R (R Z5780 u106 106) u124 124),Z2225,Z2225⟩,⟨(R (R Z3183 u46 46) u58 58),Z6831,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4556 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1548 u96 96),Z5362,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 Z2482 110),Z5958,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3424,Z7224,Z3424,Z3424⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4914 u15 15) u79 79),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5481 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,Z6262,Z2695,Z2695⟩,⟨Z3649,Z7586,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1180 87),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,Z5681,Z2044,Z2044⟩,⟨(R u121 Z2932 121),(R Z6566 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4314 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1405 32),(R Z5148 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2295,(R Z5812 u120 120),Z2295,Z2295⟩,⟨Z3245,(R Z6916 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4612 u124 124),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1620 32),(R Z5393 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2505,Z6018,Z2505,Z2505⟩,⟨Z3481,(R Z7357 u44 44),Z3481,Z3481⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z5500 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z6342,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3712,(R Z7659 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7720,(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,(R Z5539 u124 124),Z1943,Z1943⟩,⟨(R u53 Z2755 53),Z6418,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R Z5045 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3002 57),(R Z6650 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4394,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1473,(R Z5191 u124 124),Z1473,Z1473⟩,⟨Z2406,(R Z5839 u120 120),Z2406,Z2406⟩,⟨Z3331,Z7025,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z817 1),(R Z4679 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5422 u91 91),Z1729,Z1729⟩,⟨Z2613,(R Z6100 u64 64),Z2613,Z2613⟩,⟨Z3570,Z7444,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7767 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,(R (R Z4997 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1973,Z5560,Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R Z6492 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4126,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1317,Z5081,Z1317,Z1317⟩,⟨Z2200,Z5752,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4504 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1515 32),Z5332,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2444,(R Z5861 u124 124),Z2444,Z2444⟩,⟨Z3384,(R Z7127 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z901,(R Z4724 u124 124),Z901,Z901⟩,⟨Z1790,(R Z5457 u91 91),Z1790,Z1790⟩,⟨Z2672,Z6186,Z2672,Z2672⟩,⟨Z3619,Z7502,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R Z7831 u64 64),(R u4 Z157 4)⟩,⟨(R u87 Z1161 87),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2023,(R Z5583 u120 120),Z2023,Z2023⟩,⟨(R Z2883 u64 64),Z6537,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4188,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1348,Z5113,Z1348,Z1348⟩,⟨Z2238,(R (R Z5787 u106 106) u124 124),Z2238,Z2238⟩,⟨(R u110 Z3200 110),(R Z6847 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4578 u106 106) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1560 32),(R Z5369 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2486,Z5974,Z2486,Z2486⟩,⟨Z3430,Z7272,Z3430,Z3430⟩⟩,⟨⟨Z970,(R (R (R Z4918 u15 15) u79 79) u124 124),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5485 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2715 u120 120),Z6298,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3674,(R Z7622 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1196 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2052,Z5687,Z2052,Z2052⟩,⟨(R u121 Z2936 121),Z6574,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4330 u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1413 32),Z5157,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2320 u46 46),(R Z5819 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3258,Z6943,Z3258,Z3258⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4626,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5399 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6030,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,(R Z7387 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R (R Z5505 u91 91) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6354,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3719,(R Z7677 u64 64),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,Z7689,(R u1 Z8 1)⟩,⟨Z1023,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5525,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6370,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4051 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1209 87),(R (R Z5034 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2058,(R Z5695 u124 124),Z2058,Z2058⟩,⟨(R u121 Z2941 121),(R Z6600 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4356 u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5165,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2378 78) 110),(R Z5825 u124 124),(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨Z3293,(R Z6970 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4644,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1692 65),(R Z5405 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7423,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7732 u64 64),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z4974 u15 15) u79 79),Z1088,Z1088⟩,⟨(R Z1950 u46 46),(R Z5549 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6446 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,(R (R Z4104 u15 15) u79 79),Z251,Z251⟩,⟨Z1294,(R (R Z5050 u15 15) u79 79),Z1294,Z1294⟩,⟨(R u121 Z2123 121),(R Z5728 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z6672 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4414,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,(R (R Z5317 u91 91) u106 106),Z1498,Z1498⟩,⟨Z2415,(R (R Z5847 u120 120) u124 124),Z2415,Z2415⟩,⟨Z3352,(R Z7035 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),Z4692,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R (R Z5428 u91 91) u124 124),Z1750,Z1750⟩,⟨Z2635,Z6126,Z2635,Z2635⟩,⟨Z3589,(R Z7460 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3831,Z7801,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1119,Z1119⟩,⟨Z1995,Z5565,Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4148,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1330,(R Z5090 u91 91),Z1330,Z1330⟩,⟨(R Z2212 u44 44),(R Z5767 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6781,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4520,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1534 78),Z5339,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2463,(R Z5867 u124 124),Z2463,Z2463⟩,⟨Z3412,(R (R Z7166 u44 44) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z915,(R (R (R Z4906 u15 15) u79 79) u91 91),Z915,Z915⟩,⟨Z1813,(R Z5473 u91 91),Z1813,Z1813⟩,⟨Z2679,(R Z6214 u44 44),Z2679,Z2679⟩,⟨Z3637,(R Z7526 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R Z7841 u64 64),(R u68 Z163 68)⟩,⟨(R u87 Z1167 87),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2028,Z5658,Z2028,Z2028⟩,⟨(R u57 Z2922 57),(R Z6549 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4289,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5132,Z1364,Z1364⟩,⟨Z2275,(R Z5793 u124 124),Z2275,Z2275⟩,⟨(R Z3232 u64 64),(R (R Z6877 u44 44) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4588 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1608 32),(R Z5380 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u110 Z2494 110),Z5989,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3447,(R Z7285 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4940 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5492 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z6310,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3689,Z7635,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7696 u64 64),(R u1 Z14 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z4961 u15 15) u79 79) u91 91),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1914 117),Z5530,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6390,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z5701,Z2078,Z2078⟩,⟨(R u121 Z2945 121),Z6618,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z456,(R Z4362 u91 91),Z456,Z456⟩,⟨Z1455,Z5171,Z1455,Z1455⟩,⟨(R u110 (R u78 Z2390 78) 110),Z5830,(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7000 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨(R u65 Z1703 65),(R (R Z5412 u120 120) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u58 58),Z6066,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3530,(R Z7433 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R Z7747 u64 64),(R u65 Z34 65)⟩,⟨Z1098,(R (R Z4978 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1957,Z5553,Z1957,Z1957⟩,⟨(R u117 Z2784 117),Z6462,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4113 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1302,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R Z5735 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z6686 u44 44) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4476 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1502 32),(R Z5322 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2430,(R Z5854 u124 124),Z2430,Z2430⟩,⟨Z3359,(R Z7052 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z882,Z4708,Z882,Z882⟩,⟨(R Z1763 u106 106),(R Z5446 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6138,Z2662,Z2662⟩,⟨Z3595,(R Z7473 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,Z7820,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R (R Z5006 u15 15) u79 79),Z1125,Z1125⟩,⟨Z2008,Z5570,Z2008,Z2008⟩,⟨(R u117 Z2846 117),Z6526,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4174 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,(R Z5097 u91 91),Z1338,Z1338⟩,⟨Z2220,(R (R Z5776 u106 106) u124 124),Z2220,Z2220⟩,⟨(R (R Z3180 u58 58) u64 64),Z6823,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z618,(R Z4544 u124 124),Z618,Z618⟩,⟨Z1544,Z5357,Z1544,Z1544⟩,⟨(R (R Z2479 u44 44) u64 64),Z5914,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z4911 u15 15) u79 79) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1817,(R (R Z5478 u91 91) u124 124),Z1817,Z1817⟩,⟨Z2684,Z6250,Z2684,Z2684⟩,⟨Z3644,Z7567,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R Z7852 u64 64),(R u68 Z167 68)⟩,⟨(R u87 Z1177 87),(R (R Z5022 u15 15) u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2033,(R Z5665 u106 106),Z2033,Z2033⟩,⟨(R (R u57 Z2929 57) u58 58),Z6561,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u1 Z395 1),Z4306,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,Z5140,Z1398,Z1398⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5804 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3237,Z6910,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z684 78),Z4602,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1614 32),Z5390,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z6002,Z2498,Z2498⟩,⟨Z3472,(R Z7306 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4944 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R (R Z5496 u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2727 53),Z6326,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3707,Z7646,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7711 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,Z5535,Z1928,Z1928⟩,⟨(R u117 Z2752 117),Z6409,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4068 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),(R (R Z5042 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u120 120),Z5707,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2999,(R Z6634 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z478 78),(R Z4368 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1470,Z5177,Z1470,Z1470⟩,⟨Z2402,(R Z5836 u124 124),Z2402,Z2402⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4674,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1720,(R Z5419 u91 91),Z1720,Z1720⟩,⟨Z2608,(R Z6082 u44 44),Z2608,Z2608⟩,⟨Z3564,Z7438,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,Z7757,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R (R Z4994 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u110 Z1965 110),Z5557,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2788 117),(R Z6489 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4118 u15 15) u79 79),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1313 u58 58),Z5076,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5744 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z6708 u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4496,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,Z5328,Z1509,Z1509⟩,⟨Z2438,(R Z5858 u120 120),Z2438,Z2438⟩,⟨Z3376,(R Z7106 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z895,(R Z4719 u120 120),Z895,Z895⟩,⟨Z1787,(R Z5453 u91 91),Z1787,Z1787⟩,⟨Z2668,(R Z6166 u64 64),Z2668,Z2668⟩,⟨Z3615,(R (R Z7482 u44 44) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3858,(R Z7825 u44 44),(R u4 Z153 4)⟩,⟨(R u87 Z1157 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2016,Z5575,Z2016,Z2016⟩,⟨Z2878,(R Z6532 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z4182,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,Z5107,Z1344,Z1344⟩,⟨Z2233,(R Z5782 u106 106),Z2233,Z2233⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z6832,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4566 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,Z5365,Z1553,Z1553⟩,⟨(R u110 Z2483 110),Z5962,(R u110 Z2483 110),(R u110 Z2483 110)⟩,⟨Z3425,(R Z7237 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z4915 u15 15) u79 79),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1828 4),(R Z5482 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,(R Z6274 u44 44),Z2696,Z2696⟩,⟨Z3651,(R Z7596 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1181 87),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,(R Z5683 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2933 121),(R Z6567 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1406 32),(R (R Z5153 u106 106) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2316 u46 46),(R Z5815 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3246,(R Z6931 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4620,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1623 32),(R Z5394 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2507,Z6022,Z2507,Z2507⟩,⟨Z3488,(R Z7361 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5502 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6346 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R Z7666 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7722 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z5540,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),Z6422,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R (R (R Z4084 u15 15) u79 79) u106 106),Z225,Z225⟩,⟨(R u121 Z1279 121),(R (R Z5046 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5719,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3003 57),(R Z6654 u44 44),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4396,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1485,Z5192,Z1485,Z1485⟩,⟨Z2407,(R Z5840 u124 124),Z2407,Z2407⟩,⟨Z3337,(R Z7026 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),(R Z4680 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R Z5423 u91 91),Z1734,Z1734⟩,⟨Z2621,Z6102,Z2621,Z2621⟩,⟨Z3572,Z7447,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R Z7768 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1114,Z1114⟩,⟨Z1977,Z5561,Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z6493,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),Z334,Z334⟩,⟨Z1322,Z5083,Z1322,Z1322⟩,⟨Z2202,(R Z5754 u106 106),Z2202,Z2202⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4506,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨(R Z2449 u79 79),Z5862,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3385,(R Z7136 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z908,(R Z4726 u124 124),Z908,Z908⟩,⟨Z1791,(R (R Z5461 u91 91) u124 124),Z1791,Z1791⟩,⟨Z2673,Z6193,Z2673,Z2673⟩,⟨Z3620,(R Z7511 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R Z7832 u64 64),(R u4 Z158 4)⟩,⟨(R u87 Z1163 87),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2024,(R Z5585 u124 124),Z2024,Z2024⟩,⟨(R Z2884 u64 64),Z6538,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z5114,Z1349,Z1349⟩,⟨Z2239,Z5789,Z2239,Z2239⟩,⟨Z3206,(R Z6855 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4580 u106 106) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1566,(R Z5370 u124 124),Z1566,Z1566⟩,⟨Z2487,Z5978,Z2487,Z2487⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4919 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5486 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),Z6302,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3675,(R (R Z7626 u44 44) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u32 Z1197 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,(R Z5690 u124 124),Z2053,Z2053⟩,⟨(R u121 Z2937 121),Z6578,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1418,Z5158,Z1418,Z1418⟩,⟨Z2321,(R Z5820 u124 124),Z2321,Z2321⟩,⟨Z3259,(R Z6945 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z692 78),Z4632,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5401,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6034,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R (R Z7391 u44 44) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R (R Z5507 u91 91) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6358,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,(R (R Z7681 u44 44) u64 64),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7691,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5526,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6374,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4052 u15 15) u79 79),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1211 87),(R (R Z5035 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2061,(R Z5698 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2942 121),Z6602,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,(R (R Z4358 u91 91) u124 124),Z436,Z436⟩,⟨(R (R Z1446 u96 96) u124 124),Z5166,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z5827,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z6981 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4648,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1694 65),Z5406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3505,Z7424,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7735,(R u65 Z30 65)⟩,⟨Z1090,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1090,Z1090⟩,⟨Z1951,(R Z5550 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z6450,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4108 u15 15) u79 79) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1296,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1296,Z1296⟩,⟨(R u121 Z2125 121),(R Z5729 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),(R Z6678 u44 44),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4416,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1499,(R Z5319 u91 91),Z1499,Z1499⟩,⟨Z2418,(R Z5848 u120 120),Z2418,Z2418⟩,⟨Z3353,(R Z7036 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z859,(R Z4696 u120 120),Z859,Z859⟩,⟨(R Z1760 u106 106),(R Z5430 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6129,Z2649,Z2649⟩,⟨Z3591,(R Z7467 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,Z7806,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,(R (R Z5003 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1998,Z5566,Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R Z6513 u44 44),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4150 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,(R (R Z5092 u91 91) u106 106),Z1335,Z1335⟩,⟨(R Z2213 u44 44),(R Z5769 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6782,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4528,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1535,Z5352,Z1535,Z1535⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5868,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z7171 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z916,(R (R Z4907 u15 15) u79 79),Z916,Z916⟩,⟨Z1814,(R Z5474 u91 91),Z1814,Z1814⟩,⟨Z2680,Z6226,Z2680,Z2680⟩,⟨Z3639,(R Z7530 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R Z7842 u64 64),(R u68 Z164 68)⟩,⟨(R u87 Z1169 87),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2029,(R Z5659 u120 120),Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R Z6550 u44 44),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,Z4290,Z387,Z387⟩,⟨Z1394,(R Z5134 u120 120),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z5794,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R Z6882 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4596,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1609 32),(R Z5381 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u110 Z2495 110),Z5990,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3469,(R (R Z7286 u44 44) u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4941 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5493 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z6314,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,Z7637,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7699,(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R (R Z4962 u15 15) u79 79) u91 91) u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1917 117),Z5531,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6394,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R (R Z5702 u120 120) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2977 121),Z6622,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4364 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1459,Z5172,Z1459,Z1459⟩,⟨(R u110 (R u78 Z2394 78) 110),(R (R Z5832 u120 120) u124 124),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7015 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4668,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1706,(R Z5414 u120 120),Z1706,Z1706⟩,⟨(R Z2585 u58 58),Z6070,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3531,Z7434,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R Z7753 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R (R Z4991 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u110 Z1961 110),Z5554,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2785 117),Z6470,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z277,(R (R Z4114 u15 15) u79 79),Z277,Z277⟩,⟨Z1305,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1305,Z1305⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨(R u121 Z3039 121),(R (R Z6687 u44 44) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4480,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),(R (R Z5323 u91 91) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2432,Z5855,Z2432,Z2432⟩,⟨Z3372,(R Z7067 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z885,(R Z4714 u120 120),Z885,Z885⟩,⟨(R Z1764 u106 106),(R Z5448 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩,⟨Z3596,Z7476,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,Z7821,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R (R Z5007 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2010,Z5571,Z2010,Z2010⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6529 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4176 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,(R (R Z5099 u91 91) u124 124),Z1339,Z1339⟩,⟨Z2222,(R Z5778 u106 106),Z2222,Z2222⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z6828 u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z619,Z4548,Z619,Z619⟩,⟨(R u78 Z1545 78),(R Z5359 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5947,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3420,(R Z7201 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z941,(R (R Z4912 u15 15) u79 79),Z941,Z941⟩,⟨Z1818,(R Z5479 u91 91),Z1818,Z1818⟩,⟨Z2689,Z6253,Z2689,Z2689⟩,⟨Z3645,Z7576,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1178 87),(R (R Z5023 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,Z5674,Z2038,Z2038⟩,⟨(R u121 Z2930 121),Z6562,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),Z5141,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2293 u124 124),(R Z5808 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3242,Z6911,Z3242,Z3242⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4604,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1617 32),Z5391,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2499,Z6006,Z2499,Z2499⟩,⟨Z3475,(R Z7342 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4945 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z5498 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z6330 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3708,(R Z7647 u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7717 u64 64),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4967 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1936,Z5536,Z1936,Z1936⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4076 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3000 57),Z6642,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4374,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1471,Z5185,Z1471,Z1471⟩,⟨Z2403,Z5837,Z2403,Z2403⟩,⟨Z3321,(R Z7021 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨Z1723,(R Z5420 u91 91),Z1723,Z1723⟩,⟨Z2609,Z6094,Z2609,Z2609⟩,⟨Z3566,(R Z7439 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3808,(R Z7758 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z4995 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨(R u117 Z2789 117),(R Z6490 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4120 u15 15) u79 79),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1315,(R Z5078 u106 106),Z1315,Z1315⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5747 u120 120) u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z6710 u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4498 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1511 32),(R Z5330 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2439,(R Z5859 u120 120),Z2439,Z2439⟩,⟨Z3380,(R Z7117 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z897,(R Z4720 u120 120),Z897,Z897⟩,⟨Z1788,(R Z5455 u91 91),Z1788,Z1788⟩,⟨Z2670,Z6174,Z2670,Z2670⟩,⟨Z3616,(R Z7487 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3859,(R (R Z7826 u44 44) u64 64),(R u4 Z154 4)⟩,⟨(R u87 Z1158 87),(R (R Z5011 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2018,Z5576,Z2018,Z2018⟩,⟨(R Z2880 u64 64),Z6533,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4184,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z5108,Z1346,Z1346⟩,⟨Z2236,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2236,Z2236⟩,⟨(R u110 Z3196 110),Z6837,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4572 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5366,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u110 Z2484 110),Z5966,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3427,(R Z7247 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z4916 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),(R Z5483 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6286,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3671,(R Z7617 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5027 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2047,(R Z5684 u124 124),Z2047,Z2047⟩,⟨(R u121 Z2934 121),(R Z6568 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1407 32),(R (R Z5154 u106 106) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u46 46),Z5817,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3247,Z6939,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z689 78),Z4622,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5396,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7369 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2734 53),(R Z6348 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3716,(R Z7672 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7724 u44 44),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4971 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z1946 u46 46),(R Z5542 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),(R Z6430 u44 44),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R Z4088 u15 15) u79 79),Z228,Z228⟩,⟨(R u121 Z1280 121),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z5720,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3010 57),Z6666,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R Z4406 u120 120),Z517,Z517⟩,⟨Z1495,(R Z5313 u91 91),Z1495,Z1495⟩,⟨Z2409,Z5841,Z2409,Z2409⟩,⟨Z3339,(R Z7028 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z833,(R Z4684 u124 124),Z833,Z833⟩,⟨Z1735,(R Z5424 u91 91),Z1735,Z1735⟩,⟨Z2622,Z6110,Z2622,Z2622⟩,⟨Z3574,(R Z7448 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z7785,Z88⟩,⟨Z1116,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1116,Z1116⟩,⟨Z1982,(R Z5562 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z6494,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4132 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R Z5085 u124 124),Z1325,Z1325⟩,⟨Z2207,(R (R Z5758 u106 106) u124 124),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6733,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4508,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z5334,Z1531,Z1531⟩,⟨(R Z2450 u79 79),(R Z5864 u120 120),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3386,(R Z7144 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z911,Z4730,Z911,Z911⟩,⟨Z1799,(R Z5463 u91 91),Z1799,Z1799⟩,⟨Z2675,Z6194,Z2675,Z2675⟩,⟨Z3632,Z7512,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R Z7834 u44 44),(R u68 Z160 68)⟩,⟨(R u87 Z1164 87),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2025,Z5586,Z2025,Z2025⟩,⟨(R Z2885 u64 64),Z6541,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4258,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨Z2240,Z5790,Z2240,Z2240⟩,⟨Z3211,(R Z6868 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z635 78),(R Z4582 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 Z1594 87),(R Z5375 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u110 Z2491 110),Z5982,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3443,(R Z7277 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4920 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5487 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6305,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3677,(R Z7631 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2055,Z5691,Z2055,Z2055⟩,⟨(R u121 Z2938 121),(R Z6582 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5159,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u110 Z2325 110),Z5821,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3260,(R Z6958 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4636 u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1659,Z5402,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7397 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5508 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6361,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3733,(R Z7686 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33000 ok33000)
