import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s27830 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211625) (lf 120960776110168) (lf 90119)) (node (lf 1351717) (lf 1026919677798285340) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 14362001484) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 855787292689154060) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 126452897726492) (lf 1812062219) (lf 1812062219)) (node (lf 24741897609229) (lf 8855211861385427648542) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948559) (lf 1135024762163740748) (lf 16174948559) (lf 16174948559)) (node (lf 2056419) (lf 108861181181966) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 1080962874132037637) (lf 5570207763) (lf 5570207763)) (node (lf 8855234388183685070992) (lf 6641611587432091074604) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777879) (lf 1022431474152505358) (lf 1777879) (lf 1777879)) (node (lf 1720444884563640382) (lf 91269531746326) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102815008776339) (lf 1026937269984591879) (lf 102815008776339) (lf 102815008776339)) (node (lf 1135011022429913260) (lf 927837185985052718) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 124807724630084) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 7969849211738563002400) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3391859) (lf 114362363281476) (lf 1335435)) (node (lf 8412526037914533249156) (lf 927843783054671900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 139652204838996) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 5903624714399380570126) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 1026907585519583262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 8486313008707584557086) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 6493974571253223391252) (lf 2007253) (lf 2007253))) (node (node (lf 83417800140907063963435012) (lf 15435874309) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 125355869110316) (lf 29140480991253) (lf 29140480991253)) (node (lf 2089175) (lf 1022405086409916438) (lf 2089175) (lf 2089175)) (node (lf 3211529) (lf 14765178902) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1144031962157006934) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 8486529190285791756334) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257833) (lf 1022435875957178438) (lf 15638257833) (lf 15638257833)) (node (lf 3342661) (lf 127554087092256) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3408255) (lf 15571058792) (lf 188423)) (node (lf 7046766631) (lf 963883575726948380) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1026922976333365306) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 7010456380421731205134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113811198713999) (lf 963864887183458348) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 8412553054010376405022) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510330671253) (lf 9372026969911710318676) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 12617678868) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 954865381221548037) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 8486430109994477797420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836769) (lf 1022413883174158368) (lf 14832836769) (lf 14832836769)) (node (lf 3162391) (lf 120958896783386) (lf 3162391) (lf 3162391))) (node (node (lf 88521357582479) (lf 774706000279355420) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 1135006070465986612) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 5682236762817187397644) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 990896382766727206) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 1105948) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 1035953265466703900) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 9371972912422530613306) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 91268994875406) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1035923580733145134) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 8855392005370522796062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134423) (lf 1022407284762116108) (lf 14430134423) (lf 14430134423)) (node (lf 2056379) (lf 7231817313704694988822) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 131948912148485) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 98967723868206) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076771388835266596) (lf 15235055652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 90170691190816) (lf 3227941) (lf 3227941))) (node (node (lf 2214846493) (lf 94563100622876) (lf 2214846493) (lf 2214846493)) (node (lf 1026930679425286276) (lf 9371972909123995729972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389533805) (lf 84671790792716) (lf 8389533805) (lf 8389533805)) (node (lf 3359067) (lf 990906279042613296) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 990899682912272446) (lf 286731)) (node (lf 55528894308389) (lf 1144013269854748700) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 16912449612) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 990896381021896716) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 774706006252159006) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 95668115193886) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1080978823360086160) (lf 1144039658134208588) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 14765113358) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1144013270325116980) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9297942734051098345516) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1022401787740766228) (lf 14564368585) (lf 14564368585)) (node (lf 17114783935) (lf 990893083158052886) (lf 17114783935) (lf 17114783935))) (node (node (lf 102265185853586) (lf 1080980467727859796) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150149804) (lf 1144009971320061998) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076843046387410583718) (lf 15235514556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 990899680899006496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3449251) (lf 127556503011396) (lf 1597603)) (node (lf 10846892702916925472774) (lf 1080966172666970140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8560262142083443769540) (lf 138552827412566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9372026984762097385646) (lf 5682272792713718054926) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 79174300680324) (lf 1144001175697211422) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707709976289488486540) (lf 102265185058846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974708232082422267924) (lf 9371972923417646891086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 7969714097152671875092) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283283) (lf 16107217008) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716796102272647188) (lf 139649520484396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2089119) (lf 15234940950) (lf 2089119) (lf 2089119)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 18144022421519) (lf 1080989263820882020) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044462) (lf 9372026949020989390894) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175145129) (lf 1022435876628267088) (lf 16175145129) (lf 16175145129)) (node (lf 3375437) (lf 990888686051000356) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 3825606697) (lf 1135020364117164060) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 7822347331036307374138) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057660081) (lf 990876589946519566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842263877932630150) (lf 1080958477495304236) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 927828389892030494) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406036) (lf 9371972927815693402198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580633) (lf 990899680093700116) (lf 16443580633) (lf 16443580633))) (node (node (lf 1677910037) (lf 1035930177937129530) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 7896161321232462676012) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 1022431475360464928) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 990896381961420826) (lf 3326231) (lf 3326231))) (node (node (lf 10805829775) (lf 86866519113756) (lf 10805829775) (lf 10805829775)) (node (lf 13624729795) (lf 8855364995867386429492) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 846758103201513484) (lf 1958115) (lf 1958115)) (node (lf 3424597) (lf 855787295105073200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646725) (lf 8926101532) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 1080990361923141660) (lf 3959808043) (lf 3959808043)) (node (lf 13893197967) (lf 1026933971449659468) (lf 13893197967) (lf 13893197967)) (node (lf 811059) (lf 96766553096206) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 8855401012569777553438) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650839) (lf 1022425976460066828) (lf 16577650839) (lf 16577650839)) (node (lf 25502392436) (lf 6493974572352735019030) (lf 25502392436) (lf 25502392436))) (node (node (lf 14563877013) (lf 139647037456460) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 102266258800686) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 7010555469509138186272) (lf 3260711) (lf 3260711))) (node (node (lf 10625473221738958618640) (lf 1035922479140667420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 7231844329804901122060) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 14765391920) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 114361960628286) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 14227767324) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 125358150811726) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 990900779068473356) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 10604306462) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 7895990176750040891422) (lf 97318390292645) (lf 97318390292645)) (node (lf 712787) (lf 1144052852273938508) (lf 712787) (lf 712787)) (node (lf 8389566565) (lf 990874391325884436) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1089612) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 7896017206044386557996) (lf 3959840787) (lf 3959840787)) (node (lf 23220338762) (lf 1022421578950361108) (lf 23220338762) (lf 23220338762)) (node (lf 3227907) (lf 7674701301061115166742) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 1144030862041055239) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 8486430111093989425198) (lf 8523341883) (lf 8523341883)) (node (lf 13282128667113555558440) (lf 1022431477373730878) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522875) (lf 108862389141536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3391869) (lf 1044956073117417542) (lf 172037)) (node (lf 8486285992611741450374) (lf 116553870311452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 630859) (lf 138553766936676) (lf 630859) (lf 630859)) (node (lf 62129454063665) (lf 7010438366023221690382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789811215) (lf 11543085061) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 117658348077086) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530389) (lf 9372081009808703979598) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 9371783753541599313964) (lf 101716973740181) (lf 101716973740181)) (node (lf 139652339712158) (lf 1022421579353014298) (lf 139652339712158) (lf 139652339712158)) (node (lf 3162383) (lf 7969714100451206758426) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870935) (lf 1080990363332509798) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228325425) (lf 138550545711156) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 124809335472216) (lf 892971) (lf 892971)) (node (lf 3539277) (lf 12617809956) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598023) (lf 94566925828124) (lf 598023) (lf 598023)) (node (lf 11879653543) (lf 1035944469373550620) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551622) (lf 9371873833230728282170) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8892402629997261095088) (lf 7010483402019495477262) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904807) (lf 1035914782559535134) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306680024) (lf 114359142055956) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 9298122878036193493036) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 15235022880) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 990906277566218266) (lf 3490077) (lf 3490077))) (node (node (lf 10671579279) (lf 1026907583170199580) (lf 10671579279) (lf 10671579279)) (node (lf 46734412128323) (lf 9298113875234985246772) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859787) (lf 5903633720499123699724) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 12617908272) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384601) (lf 116557158711324) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 1144046255204073500) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 1144027563506122828) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 120958896685070) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 98964972601396) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526737) (lf 8855464062964560855070) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106603593) (lf 1044959917515800588) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104127525053) (lf 7231844335302459260950) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7969822190145161576596) (lf 1080977169192976462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 138550143057966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003056068993060733092) (lf 1022431476434206768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 101165807632416) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 11677319196) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 117660227125306) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 846766899294666764) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 104465953177656) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 14765506622) (lf 1597573)) (node (lf 125906229436579) (lf 16107044892) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 117661971955796) (lf 14564270279) (lf 14564270279)) (node (lf 17114734831) (lf 990910674673270796) (lf 17114734831) (lf 17114734831))) (node (node (lf 42333143932939) (lf 927828393583034398) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 810734799445983262) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 9298113889528636407886) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 7010456383720266088468) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 11543347244) (lf 12550824099) (lf 12550824099)) (node (lf 190221015138330) (lf 124809334915092) (lf 190221015138330) (lf 190221015138330)) (node (lf 3514795) (lf 990906277297782806) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1080981567239487574) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705583) (lf 9371900848231422787630) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 990910676015448096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 3506557) (lf 14765654096) (lf 1220741)) (node (lf 1384489) (lf 131948912148508) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 139654083887216) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 82472901722126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370651179753903570950) (lf 94566926090284) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 139648580960286) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237781) (lf 8486529211176512684116) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089207) (lf 990888684977258516) (lf 2089207) (lf 2089207))) (node (node (lf 10256524826167014998022) (lf 17046683655) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973625493) (lf 1135001672419475500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777873) (lf 15234973722) (lf 1777873) (lf 1777873)) (node (lf 3195157) (lf 990888685379911706) (lf 3195157) (lf 3195157))) (node (node (lf 88521357615255) (lf 1144040758250029158) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926021652528) (lf 963869282075770932) (lf 175926021652528) (lf 175926021652528)) (node (lf 811051) (lf 2056412) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 990888686185218086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 98964972404764) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300615) (lf 8412679170193105797178) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 990879888481452046) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 95666437718062) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 9298086841542593069086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384967) (lf 1022398488668962828) (lf 14564384967) (lf 14564384967)) (node (lf 135255501242552) (lf 5903651740395191353366) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5972959257) (lf 117656670355532) (lf 5972959257) (lf 5972959257)) (node (lf 1414164371814563866) (lf 9371981911925203976236) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731139018789) (lf 138001327095844) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 127553684439066) (lf 3211553) (lf 3211553))) (node (node (lf 12819095695) (lf 1144001175226662940) (lf 12819095695) (lf 12819095695)) (node (lf 55531042086981) (lf 8855401024664405458996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 846761401736445964) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 990899681972748336) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138699) (lf 125351036682245) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 6862963501421172195358) (lf 11745452171) (lf 11745452171)) (node (lf 12396576851988690042896) (lf 1080980466318344268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056439) (lf 104463134605326) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 954862082686615559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 9298194927933650157598) (lf 132503030833321) (lf 132503030833321)) (node (lf 1549287205854838808) (lf 1022401787338113038) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1139548160517701820) (lf 990879889018322966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946378259) (lf 1144027563506122759) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021045) (lf 7896044228741662457902) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 16845766704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 120958896832544) (lf 3457327) (lf 3457327))) (node (node (lf 11476967587) (lf 98961147199516) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 846773496364531724) (lf 16980484325) (lf 16980484325)) (node (lf 3408231) (lf 13154877508) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 14497054808) (lf 155655)) (node (lf 29140078338083) (lf 1035926877187244060) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416071) (lf 15301640268) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 120958896668684) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 138547391594524) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 9297933719155262193694) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595473) (lf 1144031961552699468) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056403) (lf 114358739402766) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1080962875541815348) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 95669054717996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384921) (lf 124809334865934) (lf 14564384921) (lf 14564384921)) (node (lf 210015244697662) (lf 7010555464011580047382) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 102815008776331) (lf 1035944471454072916) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198964) (lf 954858784151928878) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805189808295) (lf 124807858847814) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506485) (lf 990896382364074016) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3424627) (lf 990910678431367236) (lf 1597579)) (node (lf 8412526040113757855876) (lf 954865381221548060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564335817) (lf 125358687682646) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 846758103335731214) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 1035914784640122910) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 8855247890182446678046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623812) (lf 9371909873022863589454) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007221) (lf 846764700808249364) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 126455380754476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761439) (lf 1022408384944848918) (lf 1761439) (lf 1761439)) (node (lf 3227913) (lf 127553416003606) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454295) (lf 1035953267547095140) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866527) (lf 9371972905825460846638) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175145189) (lf 124809335324742) (lf 16175145189) (lf 16175145189)) (node (lf 3162439) (lf 7674593222366639472676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 1026933971449659420) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 1080966172667117626) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507191877809) (lf 7231817309306648477710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198828687) (lf 1026915279751708677) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155307) (lf 8855274911780210950174) (lf 105015240155307) (lf 105015240155307)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798361) (lf 7969849205141493235732) (lf 16577798361) (lf 16577798361))) (node (node (lf 963857191877664902) (lf 954865384510095418) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759956) (lf 8855364991469339918380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832771233) (lf 124807187529760) (lf 14832771233) (lf 14832771233)) (node (lf 3227927) (lf 12617728026) (lf 3227927) (lf 3227927))) (node (node (lf 105014166282391) (lf 810734797835190300) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 1144013269854945332) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 5903597691702104670220) (lf 2056429) (lf 2056429)) (node (lf 3293521) (lf 104464745218086) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1187973) (lf 102258473926661) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 1080989262411497500) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 9372026955618059157562) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 846773496498749454) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1080959577006932014) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 9298113863140357341214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1022408384273760268) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7674539171474529533974) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 131950321729612) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 810743595539005486) (lf 103916399648923) (lf 103916399648923)) (node (lf 130307766132933) (lf 16845668388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 8560036935707285307424) (lf 3260709) (lf 3260709))) (node (node (lf 2214846489) (lf 927836086473162780) (lf 2214846489) (lf 2214846489)) (node (lf 8412670170696942895236) (lf 9298194940028278063156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194637) (lf 6493974566855176880140) (lf 7584194637) (lf 7584194637)) (node (lf 3391835) (lf 114361021104176) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 107764890763326) (lf 548875)) (node (lf 55528894341157) (lf 12482723868) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 17046683724) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 104463000387596) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 783713205506916382) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 6862972508620426952734) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 1135033558256894028) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 127552879132686) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1144013269854748679) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9371729710346070769708) (lf 3959857203) (lf 3959857203)) (node (lf 14564368537) (lf 1022405086275698708) (lf 14564368537) (lf 14564368537)) (node (lf 17114718399) (lf 855787293360242710) (lf 17114718399) (lf 17114718399))) (node (node (lf 102265185853578) (lf 1135023663256404052) (lf 102265185853578) (lf 102265185853578)) (node (lf 1564735) (lf 7822347324439237607470) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1859772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 7674737335355692335136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 990906280519008326) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1135009369000722460) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 5903633721598635327502) (lf 1974385) (lf 1974385))) (node (node (lf 94567463469188) (lf 1144001175226662919) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 10603823134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 9371981930616901648462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 990879888884105236) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 16107044871) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741415444) (lf 7600896322462261133356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 17114521807) (lf 16845553686) (lf 17114521807) (lf 17114521807)) (node (lf 3195149) (lf 7231844337501482516506) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121431) (lf 1135032459349426276) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796044446) (lf 12080218164) (lf 139650796044446) (lf 139650796044446)) (node (lf 8855486620552901755048) (lf 124809335406672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440973) (lf 96768029491236) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 98964972404743) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 1144027563506122780) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531337228) (lf 7896134307331279798330) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789224625) (lf 84671925010446) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600842271574581174406) (lf 1135001673023848492) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 954849988058906654) (lf 105015240155279) (lf 105015240155279)) (node (lf 9002984002601856041108) (lf 9371981935014948159574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580601) (lf 107762072190996) (lf 16443580601) (lf 16443580601))) (node (node (lf 2214797335) (lf 1080966172666970117) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 8486457131592242069548) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 843875) (lf 1022435873407041568) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 104463939911706) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 927828389891653660) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 9298086853637220974644) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 7010429357724455305228) (lf 2056431) (lf 2056431)) (node (lf 3473749) (lf 891816092124102704) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253521) (lf 9060319260) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 1135033558256893980) (lf 3959775267) (lf 3959775267)) (node (lf 13893165199) (lf 1035941170838618188) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 990893082621181966) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 837768490630152197) (lf 14026940559) (lf 14026940559)) (node (lf 7583703087) (lf 9298122870339612098590) (lf 7583703087) (lf 7583703087)) (node (lf 135804116066455) (lf 1022431474018287628) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502392428) (lf 6789122477532624715798) (lf 25502392428) (lf 25502392428))) (node (node (lf 12416458905) (lf 954876379626373198) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 116559910174766) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 15235072038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 990888685782564896) (lf 3309863) (lf 3309863))) (node (node (lf 10805829785) (lf 1080958476085461020) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 12482871354) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 7674566187574735667212) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 127555160834096) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 990910678028714046) (lf 1138821)) (node (lf 125905424130211) (lf 14362001436) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047159881) (lf 131955220676686) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 108861046964236) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 837756401035460638) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511147) (lf 9297942726354516951070) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150867) (lf 7896161339924160348238) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 82473304375316) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 1105996) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8486313016404165951532) (lf 12550840499) (lf 12550840499)) (node (lf 23220338714) (lf 1022424877485293588) (lf 23220338714) (lf 23220338714)) (node (lf 3326211) (lf 990896381692985366) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 1144030862645379156) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228243487) (lf 9298086850338686091310) (lf 4228243487) (lf 4228243487)) (node (lf 13282160193960348811304) (lf 1022435875420307518) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3350935) (lf 7969930276531855818784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3416479) (lf 14765572166) (lf 303109)) (node (lf 1035920284480454790) (lf 117653516156956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 139653278580836) (lf 5167996939) (lf 5167996939)) (node (lf 13577312605488510992464) (lf 7231799294908138962958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863553039) (lf 11543814188) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 125354929586206) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 8855401042256591503444) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 990883187419037716) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 16912539772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995733) (lf 927836086473424940) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810649) (lf 1130517866014703642) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 990879889286758426) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870927) (lf 1135033558861054054) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325409) (lf 139650057355316) (lf 4228325409) (lf 4228325409)) (node (lf 909411) (lf 15235481688) (lf 909411) (lf 909411)) (node (lf 3359055) (lf 104464611000356) (lf 3359055) (lf 3359055)))) (node (node (node (lf 204817) (lf 95666437472284) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 1080980466318344220) (lf 12416524455) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 7896161328929044070458) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1085498367919390896) (lf 7231844330904412749838) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 1134993975838081054) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419557713788998) (lf 9372026978707803340900) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 135256306679992) (lf 990910675210141716) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825410069) (lf 113258623778892) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 16845635616) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 114359544709146) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 1035914782559158300) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 9371900851529957670964) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859755) (lf 990874390789013516) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 7231979457584931782704) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646745) (lf 116553869918215) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 963886874261880908) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 12617629710) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 927840488210939956) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 9298185920734395400222) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 15234859020) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054703836) (lf 7305631311597431685142) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269787) (lf 1135020364855738446) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 139649654702126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074083391570215076) (lf 124809335144496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506477) (lf 855787294031331360) (lf 3506477) (lf 3506477))) (node (node (lf 2885984291) (lf 1135002771930857500) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 125356808634426) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 90169349013516) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 14765457464) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 127556100358206) (lf 1138823)) (node (lf 125906229502117) (lf 16912449564) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 125358553464916) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 118756651761676) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 954849988058529797) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577765) (lf 7600869293167915466782) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 9371900865823608832078) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7305604288900155785236) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 14362386518) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 113261241024556) (lf 12550824083) (lf 12550824083)) (node (lf 16980353237) (lf 15234924564) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 1135024762768031830) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705567) (lf 8412679163596036030510) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175145191) (lf 15235317828) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 118757993938976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3539325) (lf 127557308317776) (lf 1351813)) (node (lf 2751782949) (lf 138546787221532) (lf 2751782949) (lf 2751782949)) (node (lf 113263322349706) (lf 139654889193596) (lf 113263322349706) (lf 113263322349706)) (node (lf 13577312605488242360368) (lf 5903651735997144842254) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723237347941498886) (lf 927836090164428844) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 837756397210255390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771141) (lf 9371972926716181774420) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 96766955749396) (lf 2023655) (lf 2023655))) (node (node (lf 84023517438318590189256710) (lf 17046757502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 1144008871808434220) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777825) (lf 16845586458) (lf 1777825) (lf 1777825)) (node (lf 3227925) (lf 96767358402586) (lf 3227925) (lf 3227925))) (node (node (lf 88521357615247) (lf 1135039056419192944) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021652512) (lf 1026919677798481972) (lf 175926021652512) (lf 175926021652512)) (node (lf 614443) (lf 15571116136) (lf 614443) (lf 614443)) (node (lf 3490127) (lf 96768163708966) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 98965106622492) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 1080981565829988380) (lf 15637749925) (lf 15637749925)) (node (lf 14027448523) (lf 8855401027962940342330) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 87970459942926) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 927837189676056622) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9371873817837565493278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384919) (lf 1022399588180606988) (lf 14564384919) (lf 14564384919)) (node (lf 134155989614776) (lf 6493947550754970746902) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5973155865) (lf 125351037075461) (lf 5973155865) (lf 5973155865)) (node (lf 1414162721943142426) (lf 9298239971626505338924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 107598678076773038304280644) (lf 1022424878559035428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 7010483411371519295630) (lf 810742494416699420) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 9298122882434240004148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 7010456379322219577356) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227993) (lf 107763951239216) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1006739467) (lf 125353251864604) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 774706002426953758) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226540187664) (lf 1135023662652096588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 7305793436785970806798) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1026919680013271092) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 9298239963929923944478) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549287205720621080) (lf 1022405085873045518) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 9335178535360133824700) (lf 87970996813846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946378251) (lf 1144027564110495822) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021037) (lf 8855274920576303972398) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 124807187726392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522863) (lf 12617777184) (lf 3522863) (lf 3522863))) (node (node (lf 12013838499) (lf 927840484519739420) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 139650460008506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676909) (lf 7231916387398939181068) (lf 15906676909) (lf 15906676909)) (node (lf 3424615) (lf 120959568150598) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 127558114312296) (lf 548871)) (node (lf 55528894275619) (lf 1080962874132037660) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286983) (lf 15435874380) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 12617613324) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 139646903238684) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 9371720695450234617886) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 1035953265466703948) (lf 16174948553) (lf 16174948553)) (node (lf 2056371) (lf 990910674807488526) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 7822203208151649861676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564368585) (lf 15234875406) (lf 14564368585) (lf 14564368585)) (node (lf 210015244632126) (lf 990888685111476246) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 837756402512576650) (lf 1035944471588290644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198956) (lf 963865983540887598) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394310) (lf 124808529936464) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 8560145022098342395936) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3539315) (lf 1044956072983199812) (lf 1335443)) (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 126458199326806) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 990873291411587086) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 1035914782559158279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 9297969747952281223198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544182333624451366932) (lf 8486529207877977800782) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549861) (lf 7010483405318030360596) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 15436144742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530148) (lf 131952938975276) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 2089167) (lf 124807187447830) (lf 2089167) (lf 2089167)) (node (lf 3260681) (lf 6493974574551758274586) (lf 3260681) (lf 3260681))) (node (node (lf 18144022454287) (lf 1035953267681312868) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551768223) (lf 8855473078959908634670) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241481) (lf 15235334214) (lf 15638241481) (lf 15638241481)) (node (lf 3260743) (lf 990883188492779556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 3825541157) (lf 1035941170838618140) (lf 3825541157) (lf 3825541157)) (node (lf 12248998395249496195084) (lf 1135009369000869946) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057856721) (lf 7674539167076483022862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6420178585566483398790) (lf 1026915281966759980) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 9297996769550045495326) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834406084) (lf 8486529212276024311894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798329) (lf 990896381558767636) (lf 16577798329) (lf 16577798329))) (node (node (lf 963857191810515078) (lf 1026922976333217797) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 9298086849239174463532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564335777) (lf 1022421579755667488) (lf 14564335777) (lf 14564335777)) (node (lf 3277079) (lf 7674701303260138422298) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 10603446300) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 7822347327737772490804) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 7674485122781442850828) (lf 1941707) (lf 1941707)) (node (lf 3342673) (lf 990893084902883376) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 102263507337244) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 1135032458745249820) (lf 3154485291) (lf 3154485291)) (node (lf 14027448463) (lf 954876376337989708) (lf 14027448463) (lf 14027448463)) (node (lf 974899) (lf 7010555459613533536270) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1135002772535476270) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 124807187365900) (lf 16577650887) (lf 16577650887)) (node (lf 208915598835820) (lf 990876590483390486) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805780629) (lf 138547391594572) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 8412526041208705155118) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307766132901) (lf 1022425978204897318) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309861) (lf 91270202834976) (lf 3309861) (lf 3309861))) (node (node (lf 2214846481) (lf 954857684640038940) (lf 2214846481) (lf 2214846481)) (node (lf 1026937276495052932) (lf 9371981916323250487348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584194605) (lf 846764700271378444) (lf 7584194605) (lf 7584194605)) (node (lf 3440987) (lf 118759067680816) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 8560181067388035842110) (lf 286739)) (node (lf 88253503491431971867082756) (lf 622620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 116562057658446) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 990899679556829196) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 810734803271188510) (lf 11476787339) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 783713201681711134) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 1144040757645852748) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 5903633724897170210836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 98967589650476) (lf 3557187619) (lf 3557187619)) (node (lf 1777865) (lf 1022407285298987028) (lf 1777865) (lf 1777865)) (node (lf 1148555360443678910) (lf 120958896750614) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102264984453258) (lf 1144030862041055237) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 7896134300734210031662) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 2056380) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 7969885240535582031904) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8560226107782356140102) (lf 1089541)) (node (lf 127005338427555) (lf 1144016568389681180) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 126459138850916) (lf 5302231115) (lf 5302231115)) (node (lf 62129856913489) (lf 6493929531958414721038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567664820356) (lf 783720902088310828) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707709976289488437388) (lf 113260301500446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486509076) (lf 9298239990318203011150) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443547829) (lf 87970862596116) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 7822257251347178405932) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430101663) (lf 1022405086678351898) (lf 14430101663) (lf 14430101663)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121423) (lf 1144039658604183652) (lf 34636831121423) (lf 34636831121423)) (node (lf 1144019321196232862) (lf 125356405981236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909421) (lf 15235416144) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 990893084097576996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 86870344319004) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 963886874261880860) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 8855364999165921312826) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587536) (lf 6493974567954688507918) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7600842271574514024582) (lf 1144008872278605868) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 963857187447865374) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002018649834291348) (lf 9372026971011221946454) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443449529) (lf 990900779605344276) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825410071) (lf 1080966174076698682) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 8855392013067104190508) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 124809335013408) (lf 1876195) (lf 1876195)) (node (lf 3440925) (lf 990899680496353306) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 954849988058529820) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 9371873829932193398836) (lf 14161633475) (lf 14161633475)) (node (lf 1958091) (lf 990873291277369356) (lf 1958091) (lf 1958091)) (node (lf 3490133) (lf 936852088397889584) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384593) (lf 113258757996572) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 1144040757645852700) (lf 3959775243) (lf 3959775243)) (node (lf 16040714383) (lf 1080977167783411788) (lf 16040714383) (lf 16040714383)) (node (lf 13651122103079349665842) (lf 101164599672846) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 9371909846634584522782) (lf 7583703085) (lf 7583703085)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598835820) (lf 846764700942467094) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14563942553) (lf 963883579015348302) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 125356003328046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229092) (lf 16845684774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 96767761055776) (lf 3375405) (lf 3375405))) (node (node (lf 10805829777) (lf 1135001672419213340) (lf 10805829777) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 113262180548666) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 990879888347234316) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 855787295641944120) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 118760007204926) (lf 1204357)) (node (lf 99517413499043) (lf 15301640220) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 138552290541646) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 990906276626694156) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 86870344695838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 98966650126366) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 8412670173988967317582) (lf 14295916739) (lf 14295916739)) (node (lf 8389566517) (lf 5903651739295679725588) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 13825515598) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 23220273178) (lf 1022431474555158548) (lf 23220273178) (lf 23220273178)) (node (lf 3416479) (lf 104463671476246) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 1026938371710943318) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 9371873826633658515502) (lf 8523341871) (lf 8523341871)) (node (lf 13282160193960214593576) (lf 15235268670) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375425) (lf 990906277968871456) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3441021) (lf 990910679236673616) (lf 565253)) (node (lf 1035923583082487942) (lf 125351037075484) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 647243) (lf 131956831289446) (lf 647243) (lf 647243)) (node (lf 13577312605488510992432) (lf 7674521152677973508110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863667727) (lf 837764097616855084) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 131951999451166) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785941) (lf 9298122900026426048596) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 91269397528596) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087250813060) (lf 17046683653) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 963864884029259820) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810641) (lf 124809334964250) (lf 1810641) (lf 1810641)) (node (lf 3260687) (lf 87971265249306) (lf 3260687) (lf 3260687))) (node (node (lf 34636696838159) (lf 1135033558995271782) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228259873) (lf 9371783757939645825076) (lf 4228259873) (lf 4228259873)) (node (lf 909387) (lf 16846094424) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 990899681167441956) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598033) (lf 95666571690012) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 1135023662652096540) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 8412670162993851039802) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367650955440) (lf 7674566188674247294990) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473615) (lf 11678048302) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 1144001175227039774) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419007622332438) (lf 9372081021903331885156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306548920) (lf 14765162516) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5972893717) (lf 116553870311429) (lf 5972893717) (lf 5972893717)) (node (lf 1414164371814629418) (lf 9371972904725949218860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 118757591285786) (lf 3522847) (lf 3522847))) (node (node (lf 10671546511) (lf 1080950779503951900) (lf 10671546511) (lf 10671546511)) (node (lf 55530505183301) (lf 8412679166894570913844) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395)) (node (lf 3490135) (lf 990896383437815856) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646761) (lf 116557292929052) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 6641602572536254922782) (lf 11745452195) (lf 11745452195)) (node (lf 44535523155985) (lf 1026937269984591948) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007251) (lf 7969849201842958352398) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 954862082686615557) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 9371972897029367824414) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691760790363645214744) (lf 16845471756) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1139548161054703804) (lf 7674566193072293806102) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 32437673631771) (lf 1144027563506122757) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 7600896323561772761134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 11811971120) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 882808891795603488) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 12080021532) (lf 3422871587) (lf 3422871587)) (node (lf 7896134315035445444742) (lf 126456320278586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980517101) (lf 990883186882166796) (lf 16980517101) (lf 16980517101)) (node (lf 3457381) (lf 12752224318) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 990900782826569796) (lf 1204359)) (node (lf 6641602578041397330052) (lf 17046683676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 131955623329876) (lf 14027399365) (lf 14027399365)) (node (lf 16175194287) (lf 14765096972) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 954849991481524254) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 7896017198347805163550) (lf 103915728511117) (lf 103915728511117)) (node (lf 963886882651390098) (lf 8412679181188222074958) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2072821) (lf 990876590349172756) (lf 2072821) (lf 2072821))) (node (node (lf 29139004497941) (lf 14362402902) (lf 29139004497941) (lf 29139004497941)) (node (lf 837768498751226002) (lf 116559775957036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16913244372) (lf 16845537300) (lf 16913244372) (lf 16913244372)) (node (lf 3383707) (lf 118757322850326) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 1135024762902249558) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216607263) (lf 9298122879135705120814) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404841) (lf 16845930564) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 1044956070567280672) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3359103) (lf 14765719640) (lf 1613957)) (node (lf 3288670247) (lf 139646433067036) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 927843783054819386) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312604388730732592) (lf 6493947546356924235790) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 96216999387275) (lf 954857684640038917) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 7822257243650597011486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 9298194957620464107604) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023639) (lf 855787293226024980) (lf 2023639) (lf 2023639))) (node (node (lf 711652314142883974) (lf 102259682131973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 7822347323339725979692) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712289) (lf 1022408385615937568) (lf 1712289) (lf 1712289)) (node (lf 3277077) (lf 990893083426488346) (lf 3277077) (lf 3277077))) (node (node (lf 105014166282395) (lf 1144046255673950320) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926021586976) (lf 1035926877187440692) (lf 175926021586976) (lf 175926021586976)) (node (lf 13355938164704931299370) (lf 16846225512) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3178833) (lf 101166210285606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253511) (lf 1089564) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300559) (lf 9298122885732774887482) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 90169483231246) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 7896161313535881281566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 846761402407534614) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 125353251864652) (lf 10268893333) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 9372026947921477763116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 107598678076773038304280612) (lf 1022431475628900388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 7010501426313609642016) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 11543085084) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 9371909858729212428340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 7305604284502109274124) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 990900781484392496) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1812045835) (lf 125353386082332) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 7822194193255813709854) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226405969936) (lf 1144030862041055308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023635) (lf 107761669537806) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1026919677798285319) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 9372026940224896368670) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384981) (lf 1022408384407977998) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 3959660571) (lf 963886877416013908) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971885) (lf 9297996778346138517550) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563297027211302) (lf 15235219512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 7231979448788838760480) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 954862082686615580) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 13825065036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484269) (lf 990888684440387596) (lf 16980484269) (lf 16980484269)) (node (lf 3457383) (lf 120960239239248) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 1802428) (lf 155659)) (node (lf 55528357437477) (lf 1135006070465789980) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 16107044940) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 7969849200743446724620) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 139646432673799) (lf 11476770955) (lf 11476770955)) (node (lf 11068262641749675245580) (lf 6641611579735509680158) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16174948497) (lf 1135032458745249868) (lf 16174948497) (lf 16174948497)) (node (lf 1859795) (lf 118756785979406) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1144013269854748677) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 7895990184446622285868) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777877) (lf 16845488142) (lf 1777877) (lf 1777877)) (node (lf 1720444884563640382) (lf 96767089967126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86871821664394) (lf 1080980466318344197) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135011022429913260) (lf 1035923578652557358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 124809066807384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 104464342564896) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3252619) (lf 14765555780) (lf 1597587)) (node (lf 56628003282983) (lf 1026922976333217820) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143177) (lf 131955757547606) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 81373390077966) (lf 16040714415) (lf 16040714415))) (node (node (lf 774698310208405636) (lf 1134993976442454046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 9371756724247253647390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623764) (lf 8855464089352839921742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549845) (lf 7231844334202947633172) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237060) (lf 16107044869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716797751741530132) (lf 138550008840236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1695903) (lf 1022435872735952918) (lf 1695903) (lf 1695903)) (node (lf 3293449) (lf 846764701210902554) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121435) (lf 1080989262411497477) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015844126878) (lf 9298239972726016966702) (lf 105015844126878) (lf 105015844126878)) (node (lf 16175145161) (lf 16845946950) (lf 16175145161) (lf 16175145161)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 7046766629) (lf 1080977167783411740) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 1144016568389828666) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057856689) (lf 7969687072256372719630) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7600770206283894702214) (lf 1035922481221517356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 9371783745845017919518) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117540287063797563540) (lf 8855464093750886432854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577667257) (lf 104463537258516) (lf 16577667257) (lf 16577667257))) (node (node (lf 1253401) (lf 1026922978548154426) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 9371873825534146887724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960776274080) (lf 1022425977802244128) (lf 120960776274080) (lf 120960776274080)) (node (lf 3293463) (lf 7969849208440028119066) (lf 3293463) (lf 3293463))) (node (node (lf 105014166282383) (lf 837756396002066460) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 7896134304032744914996) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 990869992742436876) (lf 1941675) (lf 1941675)) (node (lf 3375445) (lf 101166881374256) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384581) (lf 5100503045) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 1144039658134208540) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 963883575726948428) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 990888684574605326) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 1144009971790233646) (lf 10805715087) (lf 10805715087)) (node (lf 3288719405) (lf 8486466131094915432478) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 1022421578413490188) (lf 14430036119) (lf 14430036119)) (node (lf 208915598835820) (lf 84672461881366) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416393365) (lf 139646903238732) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276715) (lf 9371756733043346669614) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705812644005) (lf 1022431475763118118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227943) (lf 846773497706709024) (lf 3227943) (lf 3227943))) (node (node (lf 2214830105) (lf 963864884028997660) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404100) (lf 9372026952319524274228) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8389501029) (lf 7010483400919983849484) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 1044956071641022512) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 990906279982137406) (lf 548883)) (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 117661569302606) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 10604290078) (lf 13624270987) (lf 13624270987)) (node (lf 11068532859376786243596) (lf 7822203200455068467230) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 696403) (lf 1144046255204073548) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 7969669061156398088212) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 622597) (lf 12013723795) (lf 12013723795)) (node (lf 3959840803) (lf 7600869300864496861228) (lf 3959840803) (lf 3959840803)) (node (lf 1777817) (lf 124807187431444) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 12617695254) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 1144030862511161428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 8412643134799017001006) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243941) (lf 1022424880303865918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 990900780410650656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3375485) (lf 990910678565584966) (lf 106501)) (node (lf 783718705347707014) (lf 113254932774940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996995) (lf 131956697071716) (lf 5167996995) (lf 5167996995)) (node (lf 62129856716849) (lf 846759202847375374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 810742499852582956) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 116558836432926) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 9372026966613175435342) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443416757) (lf 7231862348601457147924) (lf 16443416757) (lf 16443416757))) (node (node (lf 954846693886673028) (lf 16912449541) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 8855274919476792344620) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114456223) (lf 124807187480602) (lf 17114456223) (lf 17114456223)) (node (lf 3326221) (lf 7674566195271317061658) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 1144039658738401380) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650795946142) (lf 131953475846196) (lf 139650795946142) (lf 139650795946142)) (node (lf 893003) (lf 16846028880) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 120958896865316) (lf 3490125) (lf 3490125)))) (node (node (node (lf 204807) (lf 86870478536732) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 1026937269984591900) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 9298086856935755857978) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587504) (lf 846764700405596174) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 1144008871808172039) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 1026907583170576414) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 9298194966416557129828) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 990906277163565076) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579)) (node (lf 3473693) (lf 990900780007997466) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031887) (lf 963857187447488540) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 8412670159695316156468) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 81373255860236) (lf 1958059) (lf 1958059)) (node (lf 3408215) (lf 120958896963632) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646737) (lf 116553869918213) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 1135039055815114780) (lf 11745468587) (lf 11745468587)) (node (lf 8781587041621250719886) (lf 1135020364117164108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 855787292823371790) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 98961147199493) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 8486529181489698734110) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 124809334849548) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 7010483406417541988374) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14564139161) (lf 1026933973664432206) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 131953073193006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8707908163813707907236) (lf 124807187660848) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440941) (lf 990893083829141536) (lf 3440941) (lf 3440941))) (node (node (lf 88521290481808) (lf 1144008871808172060) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 116560715481146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 87970325725196) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 12617973816) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1044956072580546622) (lf 1335429)) (node (lf 125905692565667) (lf 15435874332) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 139651802185806) (lf 14027399367) (lf 14027399367)) (node (lf 16175194343) (lf 114358605185036) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 86870478913566) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 6862999530218191224862) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 8855392031758801862734) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 846761402273316884) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 13825531982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 190221015138330) (lf 1022435872601735188) (lf 190221015138330) (lf 190221015138330)) (node (lf 3449251) (lf 990900779739562006) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1035945570965700694) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341855) (lf 8855392014166615818286) (lf 8523341855) (lf 8523341855)) (node (lf 132506789404901) (lf 16845881406) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408193) (lf 114359947362336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3473789) (lf 118761215164496) (lf 1155205)) (node (lf 1035923583015338118) (lf 126450682920988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 138554572243056) (lf 13893198019) (lf 13893198019)) (node (lf 111225344864161882050265136) (lf 990874390923231246) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 81604190059559036492267526) (lf 94563100622853) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 138549069316126) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 9371909876321398472788) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 846773496901402644) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1035922479140929580) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810593) (lf 138003474497562) (lf 1810593) (lf 1810593)) (node (lf 3326223) (lf 990883187821690906) (lf 3326223) (lf 3326223))) (node (node (lf 10551816850933027127310) (lf 1144040758115811430) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 3825606689) (lf 927840484519936052) (lf 3825606689) (lf 3825606689)) (node (lf 909355) (lf 1859804) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 14765293604) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 98959536390149) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1144030862041055260) (lf 11879653541) (lf 11879653541)) (node (lf 12322920480632667160590) (lf 9371900854828492554298) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085497268139327664) (lf 7969714093854136991758) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957263) (lf 837765197128482862) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 7822347315643144585246) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441748167) (lf 1022395190134030348) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019664322756792) (lf 127553281785876) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825475609) (lf 116557158711372) (lf 3825475609) (lf 3825475609)) (node (lf 1414164371814629402) (lf 9298194935630231552044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 59930430971941) (lf 124807187562532) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178785) (lf 14765211674) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 1134993975837704220) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 8486466143189543338036) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056363) (lf 5903651734897633214476) (lf 2056363) (lf 2056363)) (node (lf 3178841) (lf 104465416306736) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7379454317793767374980) (lf 117656804573212) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 94568603549726) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418185) (lf 1035944469373550668) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 990896381156114446) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 954862085975212084) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849681) (lf 8855473070163815612446) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691760790363645214744) (lf 1022399588314824718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1139548161054572732) (lf 7969714098252183502870) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2080612379) (lf 1144027563976278094) (lf 2080612379) (lf 2080612379)) (node (lf 103916399665325) (lf 7822257252446690033710) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 15235153968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359023) (lf 936852087324147744) (lf 3359023) (lf 3359023))) (node (node (lf 11208532131) (lf 837768490630152220) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 91268860657676) (lf 16175177901) (lf 16175177901)) (node (lf 3506533) (lf 120959433932868) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 990906280384790596) (lf 1204363)) (node (lf 8412490009117514285188) (lf 102259682131996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 138552693194836) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 127552744914956) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 1026907585385365534) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 8412526032412612132894) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 8486466157483194499150) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 84672327663636) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 1761487) (lf 1022401787874983958) (lf 1761487) (lf 1761487)) (node (lf 3178761) (lf 1044956069896192022) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 1144031962022789206) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911243935) (lf 9371909855430677545006) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 1022431477910601798) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 14765260832) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3383707) (lf 127557845188696) (lf 122887)) (node (lf 3825541159) (lf 954876376337989660) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 963872580610654266) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 846761401870663694) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938927759) (lf 954857687928700972) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 7896044219945569435678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 9371981933915436531796) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 120958896734228) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 102263507484730) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 7896134299634698403884) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832836817) (lf 792721501991600160) (lf 14832836817) (lf 14832836817)) (node (lf 3326229) (lf 855787293628678170) (lf 3326229) (lf 3326229))) (node (node (lf 10805829787) (lf 1144052852743716988) (lf 10805829787) (lf 10805829787)) (node (lf 175925618933792) (lf 1080962874132234292) (lf 175925618933792) (lf 175925618933792)) (node (lf 1958125) (lf 5534662810227242549260) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 855787294433984550) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 229383) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 1144031961552699420) (lf 15637815465) (lf 15637815465)) (node (lf 14027448519) (lf 9371909862027747311674) (lf 14027448519) (lf 14027448519)) (node (lf 958515) (lf 990883187016384526) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 1026916381478387758) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 8486457123895660675102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134471) (lf 1022405085738827788) (lf 14430134471) (lf 14430134471)) (node (lf 2089211) (lf 7010456384819777716246) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 126452763508812) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9372080991117006307372) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598382910851810972958756) (lf 1022435873675477028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 8560027928508030550048) (lf 3195173) (lf 3195173))) (node (node (lf 18144022470673) (lf 837764092583575580) (lf 18144022470673) (lf 18144022470673)) (node (lf 954873085387358340) (lf 9298185932829023305780) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194661) (lf 990876589812301836) (lf 7584194661) (lf 7584194661)) (node (lf 3342681) (lf 108863462883376) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2885787659) (lf 126452763508764) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 8486276979910565527582) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 1035945568885194828) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 990900779202691086) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1035926879268028468) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 9372080983420424912926) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384981) (lf 1022413881966198798) (lf 14564384981) (lf 14564384981)) (node (lf 210015244697710) (lf 990883187553255446) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3959676955) (lf 1026937272199315540) (lf 3959676955) (lf 3959676955)) (node (lf 103916332548268) (lf 9371783754641110941742) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108608413863) (lf 16845832248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 7674701306558673305632) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 963869282075574300) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 14227767372) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366828) (lf 96766418878476) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506535) (lf 13960183888) (lf 3506535) (lf 3506535)))))))
set_option maxRecDepth 524288 in
private def p27830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e41da878b2275462668e80310d0619c4265803d1b6a0f841e18da7008a10146425049866e0e0a620c6e12312461c3af864b10021b3c6da8daf05ca166c2d3834919ea41246205193a3261c8a8ccc40f02b213ec8cbc47d232b1f6c8c9c8270f7d412606e802f081e0f9c1f0849f0786369c0228db9098234740aa8c8580ae1c9440887dd09f5310667a8daf0dbe1b846ce8441190a31046448391209244ea400cdaf007a00dc6ce8cf5088225723afc6790b9619c4315864f0c9a1b4412e80f7084605bc6de919304fe0a7414b8cf51ac600bc12391950b2a2004416875f04220c7c1a85195880e10346d38d9d009a00f403b51938dc20e128c8c5d70b96431403b918f808e0b8a3b0c8270ec146364d689af00ed461e34085cb0dc219c42d191870c9e15b414b8380a09341241dc518b908a45dc8b247e982de01da0c5c6b50922144c3f487ef0f1e211c1ac85b70e0d06260c5801f0311462614e8384a30f1a0433c86a30b461b4c19a856ca30b0bcc8c1c61d05bd424e8288693212546061ac84cd8f221462263c4c70cea13328bfc5ef0dd544e636f862522711e463c8879b0fd545f636f86bf0c3e1c32879c6dd21e5456e8ad870c8fa320a43e847bb8fde1eea8bdc16f04ba03dc03b509182fa42428bcc79b0f2145de40d87fca2eb0b9c15e517387e6161241ec83d0f1245c6380916f8cca0d528b6c38f02fe45ac1ab85bb211d45ae1c7904ca2d30fac6d247b3907e1eca87cc54b21f1459e359860b0dfd45961f58578a22b425488a5163813e0f642245161884201da86ed0dd00ad1e1e3f687868e3b1c743b6515f8c0a42628aed0f50dfd456e33f836ca2b3181437f51578c3a194a8aac80b0b79454e30e82daa2a31ad438147158e2a20c28a7c4730c7143d641e88410e3a1c5441787e321ea45362d786eaa20710c42f69102a29709dc2ed5099a12a44543f086ff0e3a196484c5149907e1f8288ac5150a2616d488a51478c221c128a2c83110661e5a84ac83d10821c7438a882f0fc642528a1c10d0289450635384c88607125424b802a85ff0c0c03682fea27f17b489e44398c36176a21bc439086e00aa89ec6e50ef644ee359860b0e0115f62a5857ca2730e84386513784aa093c2b648078a9e154c11846678fc2201c28886670b7944d638e88070b7944ce37691318b7a20bc41f8806a25f1ebc3f787728e331c643f4512d8bda44ae89386e5225320bc38e87e1107a41d2893c4350c22196432e86ff224b41b4288512390661f8a890c6ff20db41b43f1511f804e061a88ec093079a0454015511b86f617f4152511985da18d288bd0fb1085445633186fea22715442a9802aa2231ad437f510f906e1eb640d87aca21b1794239842d013e111a885d0ed0891442641888331029441e8238812a20b10c4881c8410e2a1f8c41e871d105e1b9432e8510a203181438050ff8a9a1a942fc856ca1fb15342fd8f628ef7439441e471b8e361dea87dc8290ff543e61f5857c8fa71ff440d87d2a1ef16f43f3881b101541ee83d8706a1eb144432e86e8a1e7146c35386f2a1e31444877c44721db1f8441f87a8a1d71244874c4350a31439e3f090e5907e20ba3bcc81b0ef1438e3bc881b1089438611786230465437e025822f0c46428a86ec8110e49436e1e183f6a1b300ec12781f70441435e0258251058e08ba053c037053a029a86ac739105a1d62869c10b02121a32868c31306d93e4e01c86a10d4604d2230c41708c212227c6c53d0ca53e2e7c58f8d08063e4a7c5c405081e3e2a867c03902ce01da866c57f083642f2865c1f7043d432635183429ec71b8413885da9eb708f41218f5a9ebf43247b1823b1ebd432612082471eb542f602590bca18f0b1c1d350c58096094c03b50c3820e04b2860c3a70c4a0eaa85fc10702ce04b285ec23300520fe2272c4e509be1a3285dc16b03dd42e6026841b00ed42de7d086311f2d42d614e8306a167153c36f86bf0d1942c61a890af8d460d1a856c33506a142ae0838339025942a607681eea14f00dc05350a5905a1d7a850c04b2141428e127804b03ee08ca850c233002e01da84fc04b04a208d23d1c82b0f45427684b851506ae1f8432f909b8e3a426641786eca12f1e243c7871d0e3220bc3f490958a26145432e90938b5e1bb2848c35b211f19ac28b508d81de02a238bc20b0e2d422e36e85f90d4a1bd2844c42500ed421e08281328e2f0f6434b809f0a9215843f98717210b1dbc3d59083a0ba16ec22450818f5e16f438c880ca0ff20fc3c4507da0ca1c02836c71510811e2e41e88410e3a1c54417878b0dd2197c836505d8be2417283dd06506b1416e2a486990bd6416a83cc313068d41de2a6856aa0eb184421a86ff0cc61442839c26706b141c642483bd0f331c6c3cc506f883e1b42836c6eb0b620d52835c69520d317bc3735061a0c21c7441790570f161c5442090678e061c1432c85ad0dcd415e1ab865f20ad4196420906390661e2a830c789107a417e1ab86650e05417604f828ca0b7082c2b0505987b23fda82bc3590b621b9a82ac7e10fc61c7438a882f10821b942d686fe9013184c13287010b7a21044198808a0a70c641195051891e1442827c3c3082a1a7c35083e2a09b05fc1ac504b85ce184c1ca83b90e0241263ca9047907e20f2822c09f0335410e0358071060d) (q (ReplayFast.packedGroup 6 0x17ac17382650aba0a2446ac7f310521dba391c2e70e45202e2e786528eef20fc3bb47fd858a0b2c1ba47fb8c321c323fac0370076193c2e782a68ebf185c2c347318c361204326472384ca0aea338c6bd0a021b422eac54d0ba9199e3fd88290f6d175634f85a30ad50e062eb875f12920e0401d80370ce2199c01b803d0baa2592338c381007200dc01e89490b3616343af86df0d061b8433885e70d221cc433c87230baa257c49f839122791c8e34885e70a92259c391898e8e631d7c1c08037007625242eb86678c960a9c01c803d0b36152436f86830dc219c433385e90e6226fc4a789b3119610c4133860b0b7a202c40d87e70cf241444c547318bd200e401e858d0a921b7c34186e10ce21a4439286790e611ef640d87f48ccf259c4af893f12ca22e430582670bce1a442408953086a426c3334731928622fc4ab898f1306099c305843122651c9634885e70a921c8e1ec8d628cf3141c26545d59b5e36742208cf48b97209c391805689b311ec8c98056870313643388679213e25242d485cb0e4a194c3af87fd11aa35b42cd858d0d0a18ac6a985d50d9e1cc403b8169123a172c329838105e61ef2400c0571002083248ec6910bce15241a28201133a15723edc7f3105220d23decd7f0dbe1b841d483b31b2d1cc617d86e1070a36322eacdaf0ce219e46b68d5301c21b546da840f02b211ec3df87bd104e20ac3ed873109f613e424f84cf0baa0fe401383c31b3a128468e8167025d175626786df0baa172c6d3804509a234ac0b0807701de03a467a8d0708de01ec29881a1017113663388679213e25242d485cb0e4a194c3af88d51ada166c315844d1b5e354c07084d90daa36d42078159211a0fec48e8da701d2011403b90cf02c23474695892518a942366d78db5081e11343418679099e13e43ed88270f7e11f4846891d09da03a486dc16100ed42361fb90db00463674220908d19e913668c4850300ee03a426c891ca31311341fd891d01d2245a6b6cdbd11ba1b5262ac0fd09a213e409d896d8fae1d064158740924b1b7c0d08530922f143c03b48dd82d6315246ac5cb0b3616342a485d5008e013423788d50d9e237448e8916904320cc410866c923b36bc6d3844f1a0d245e3418049009a19e4276896d1b6a13446d348dd809234aa46ac5d5008e172c026846f0dbe19e433886d509de24ec49289170c16140448e849107d61f4a392c75f0ffa25242d4858d213e192c46a84870e4a237433c86710daa1a442f385490d06433c26583cf1ac7156c4cec7f3105220d437247258cf219c446a86d50c96166c2d485551af236d446e8077219e051c1a7816b02c234746a98d2b0062037c0208d6d133a08cc86c80291ac60f8c1218d9d0816128402b872510221f7488b475b83d21d6c3a14d6d8dbe1b841d483b51b2d23766da8d790d0619e42eb85cb0092011c025804d1a56341c6b682dd1b4e13b415984d111b9461e88b8123105b1f6439cc82d0e71445e20584fa91ab192c36788d501ea35fc88b8d7891ab1b3c32585a91afe35e446a807702da445e1db8d5291ab172c02385d700960b746bc8d071ada0acc46a493381fa04ea3fec6790b9619c43fe8653126614e436a50ad82c604f26acc50f12e7121c03b493392661b7c3708b51187524ce4a485a9213e25cc6ac8933069e0e0637083811b1935662e587fd090e194a4b9c9490b961ff4329859b0b52427c2eb8973126603c415490ad054d24ce499807698831a64411c829104619b24b9c5d70dc201741a78973133a08cc0fb838305492f8e41387da97b700fc04081e9016e1d5c5abc82b0e611d6e413875a933b1b7c2eb85cb0dc20b7416d81d9075525ce36f86e113391ff64a4859b0b5216343af909f0dbe19e437086710c96310436a918912e601ac1a7816116a21ff4179899d8752365a3fec6e116a2155417e82230ffa26725a8c39117f11ff66cb82cb0ff92676370838116ae35645f147fd8a921a0c33c85d50b9626d45a887fd133926d6359860b136a13b25a8c6b30c1611bc4dac3e90e0e445c2bc499d8dc20e045ed8d5916a11ff6359860b0e0e211440d87fd22ca30524b9c5a90b3619e433886d52312192c2c685490d0617542e5918705ee464403b90b907160b2c02489b509da11bc30586b312e626728c3d1890dc22fe436f86e10752461a8c4c6df187535661058d588fa71adc26987d30af125ce383918b12e51cae416872aa30f0e446cb4dbd82da3156079807692931d7c84f86810cf2172c338864f0c9a1b4c62a825d01ee25246de8077218a01342c39187136925264a48dbd807600f46de8d630ab236724a4c0f70ce219e4369825d05ca315403b90c50b961a0433c8587009a1a442f386710da60d2436f86e1230e25244dc83910772451437351879b7a35b42bb8da6a13f19e42e586710b4e193465cc4230da11d7e3af8d8c98ab19e433886d102de1b4a3afc6710cf21d7c36a8c418a6636e2400d0a50e411d7e3af859b0b4e461c3708c4118aa35e4325880119720e0417982971ac608ec84f8d6c99730d3c19a8d63047635b486282f7213d315611e82431ada358c19a90d898831d7c367859b0b4e461c61885cb1882194c62a8d530a8636e262acdb518aa127c37090491a3a12846ce83e7807a0f9a62acd7901be36d40ac86df0dc241248c48c551976) (ReplayFast.packedGroup 6 0x12c82943758dc20dd237bc6dd0ded02ae01b80aa815300dc0544133807204ca097c039025d04b601c812c8193011c06440cd808e03322c5c54f0b15421e01c9086827f012409f4141809205020a2c0490289050e02481428197011c06540c5808e0312063c047018d02b601b80ac826300e4098413d809204f209ac039026915b62a6856c8ae315342b845898a9e16222c3c54f0b0d16162a78584843b00ec10e42238076088a110c03b04410f8601e83e087bf00f41ef43e5807a0f921f1c03d07c50db6370836c86df1b841b743718dc20dc21b9c6e106e515be2a6856e8ae715342b946fb8dba1bea37cc6dd0df11bd636e86f48de71b7437951a7808e469a2eac5f30ba924962fb8924900f012c403504f807a413a8d7c17f212e4132372c6910dc91c3e3878010974f03140468b5b811e176a584cb5b05d60bb45844b5b974e0b9c5ad51ad87f215441e5868c9ba3374474681951db146ae2e9827d04f61a3424dc499093600aa6bfc155006a35fa7f7cf7b1fde0edc7e843cd879a10ec00f849ca353182c2bd51a781d611748c951a584de03ac07882dd21460a9a22cc45923470f241fb519b8ce619ec3685193811e031a8c3c54d0ada1b4c12c8e0ca2e71a7c2d186d0a26717ac1058288a1cb1af430d854f0b3645ca850c5530ba608841534ccf8a92152c667450b8d42142c36a48a985f622a22b5c69f20de15aa7d9cf3b032637fa7d8c6bd0d4213fc36a4f4d8926132a36dc51d0cf31a8433c46d98db219bc36d4ef18a8e245e28689169d4f06440cb8dde9ca7058c0b086d48a07140c2764e218cfe19dc706c6d10da605bc1a84d7b8d4212cc3464cf5837e151a4dbce3b1b860654710499f9ca63bc40d78f2a92ef3ccc77c81af1cb1252600d801d030d235e7648f4d032a3832284c6a10a121b42454c61b0906194a23fc61b0b4e11fc32648a384d221fe1cc861310791e2601c803d20351c7638e87888fc31a442f386e688a7153c87243bb8d721fea061c03d0baa247c49883bb11ae030c01e85d508a61f84418c39112191f8601d803d1f66466c2cd8ea688a700f42ea838b2336153c35d91868777235c49280c3070224dc35c87fb074a0e2c48688b3111e099c29085251236245421a817f09224602061cfb111ae1874498803d0baa00e401d838104ee462422988a90d460c4c1a2834907760dd40b9891f0bce1a4406186e70cfa19ec35e86c7105e176c48d84cb107e10ac48c87e1091a145a061c9250c3a179c34886e7105e20fc3f0883101860e5c44740c384ee0dd40b9806500c6019c034912b232624542a780c321420b8a418c6910bce1b9c41888330f2e00dc01d803d1f66382c89e83b91d4e0a0c6bd43bb80760c4c3518039068a0d248cf803d0baa0e2c1cf8cf506c20eec44f913310f50eee2f386910dce44f441888330f2e0eec1dc82e5211a228c0f0887e91533ec4474445384ee187401e85d500ca018c01c803b00ce01a448489ad0d460c4c1a285e70d2222a44a4867b0d761af436285db214226dc4cf864d08560b8c23880af08ba25dc376860d07d620dc3dc8452929309dc1898375002a004c0c3827706260dd40b986910bce1a8c032806300ce01a4376882f107e1f848c9854f214225228c9c5db0d1a10ac24585169153467c442839f19ea0d8489988a8a3131ae489c47818f021dc640d87709f63235c032831f00ce0d4449283891f61461e30e859b0b0e0b1c8464fb1807200ec7d88ec106463fba80dc507098d35ee2cd88c691af0e0480d8d7b0cf6461c3fd893711ae36528c3d18707513a8621a90509af7406c33d854f126200f42ea8039006e0e046bd91a3126e1fec1d191891d422344445919f06c2214c0f08d0b19be462e0ca8d2c9d43153c8d18ea1126d4626032806303dd35ee80d854f126200f42ea8381232619cc33d8065063e019c1a886d5126e1fec1d1853b231200e401d8d0f1aae0c8c6bd501b92620e0480d918b007a175402c801700ce08bc87291a3a3360e5446951a18bce1a4489e519f807200ec8cec6a320f1466e48f86912321462e8c5806700c6004c00c919b126e18647c6852505fa10ec7b1519b926e1ae43fd803900760e8c75088d111161a8c189834706c244cc4294ea18746018c01c80370076019c474888f0d460c4c1a3837706c20bf4459885d05ce07846f1cf251d4206546f1501b926200f42ea8059002e019c11790e52036464e4698695072a464648f89230bce44f280dc06700c6004c00c8381203624dc35c86190ff6072c7c6852505fa10ec7b183a6a0370e0480d918b926e1ae43fd91878a520e9a80dc03d0baa005400983812316406c35c87fb0746061c8c3501ba03626b28c5c037007609c415589370d721fec1d1918986c2461e42e888f2267078401c8037213d43962cd86bb0ebd0a4e14985daa13f3ab46f781951e69426e30d84810ca542362cd86170c9d406e031806705fa00ec47388cd05ce082c7d5500b8922144a41ec6e721ca20f2753d01b0ab2402a3dcc81b0f71235e1ca839111ad37666ec8de5032a3c9a6ecc191032e37626f4c039006e00f47538de9032a3caa6d3d09b0f11365e41d8799077135fe25091869ac7089416d491d8416247267ac06500c60e7c0f74c55863a1a324cec6b9075525260e882e2924b00dc01d82f304de0a9a48ec6990a92))) (q (q (ReplayFast.packedGroup 6 0x307428386d10daa16347c88c3721e6146c2ee85fd09be1bda7c8c0b10d7e2dbc1688c2f184e124460984350a22388634891ce893310d434b8499186e2fde2f391c520a12dbe286859f0da1137e59285110fce1fac3de917909be197c34c8baf06f22fdc0bf835689bf15742ad820b079e2ebc19b84c689331a5c75087e70f7a1264368858d22ca301a24cc69709de14cc3798f91180e16348ee42d18c3e1afc2cc86d30b0a161c12983f507960f0c8598571065e3882116c521187202c43608c130a020b44368859f04590b4634e869f186e2dbc617422d8a02304c2908c390c2202c436084350a9e2ad436886d50b1a1664617849905a22dbc61b86dd045a0fa41f884e709be13948fd8c1d1d421f9c38c87bd0f72211c7c884570e0a1bcc0d681b50a6e3bea5b7c5e722550b462908c3901621b042a7838b228e210489191d9186e1b741688ea107e2137c27291fb183924b624984c4893330e46098ab516de0ebc1ce80b51cf2479406680cb1e96007c03580e7027a3e1c13cc1a31e2908b636e80b10c461b042a7892d12522ad42c591f5045a1a2c249849b183a09e475087e70fd61ef48bc8f910bb644743f1837517ed02f613c80bd05bd0b4636e80b10c4630bc360854f125a24a455a91f50b161264249822d05a230741f18ea10fce1ef47c886f30bb614dc88e8a19180e05dc0f091f6a4031e443f151ff87c213128fec255045d47ee1f084cb02ce47e68698331025947de1ec8f2a9f231a5c7c851f58d1a13b408787d4a3e70f6c3c98056a3e317e435286f2a3b7106420d86d09f2317742ad83d9180d16967cd8f9109a23bea2b5c5a50ad520861cd830b0e0e208442051a58bf2476a855c3d9235d30d604580c492570de41d34927821a1f560b0813c816330d455a87d5184e02c461c91670fff21048918c2721562ad2058c5250162304a3eacc350a4230e48b38841224646923e7c2610b55135612e8350816318342a586b707d607d440f858d09221ae40588c370d3a1b44277850709a630743e791231d4102c6306854b0d6e0fac0fa881f0b1a10d4493892b23e202c436886a1183907d621a84910ff21ffc89187bb0faa146422b81af09a902c61f5860d086a124435b854b0d2641443f387e50f7245dc3e8882308ae114440f857d09a602d40588411048207d427987210ed608a28f8c49109de141c2698c1d0f9e448c82851ef8a36132213ac2df05c209d411951ed89a61f443f251eb82ce04b28f4c27706d9479e8e28514a3cb022c06651e3a1a604b28b2c5e922c947768ee91afa35e35628f0c841224635628efc3d9204d424e8918715212547761e783d9185e17e483b51db8d4a41da8ecd12d180d42ae85584910a3210c460351d78116031a8eac5070db1474e2c691d189de1b628e7c5e7238947362f686eca397439c37451c98bf243ca8e3c5ed237e471687386eca38703ac06551c18f721f9a8dfc491237b10c428851bb9cb606ac71c51b984ae088a8dbc69d0da546d612f85aaa36710d428851af894646a63e487e4a34b2864603919982ee10c428a516587b2156a8adc26906b91ede3db87d109a5455607480caa16b099440250ab82ee2862850c3c307f1424629986f29ab310c48284ba783a6061a499c267235d23760238ba6907f0bc48d2482b8a9a42823e9c54b0fa520a62428d58904f10c4848456b8a9a15aa412c0e12331207e35b916490371b7c8ad48198a9646a23fec6e10ff920460208932901f097446e45038d7a140a406c16106a1200e0b390aa8fdf03bc85a455b8a92156a090c031024115e62a58578841f00cc107420d806608321edc03507b50f7601a83dc814b00bc05240a1805e0282051c02f014504ee020813a8273010409c41258062049205bc03f016d02ee01f80ba817300fc05c4229808608a2093c031024d08460198210824700c409143ef808a0fba1f6c04507d915ee2a5857a8e5320fc394479f90221e7a3b4c8110ed11d8e40887628f832044401473590221cd23d2c8110f811e7640887a48e23209c388479b904e1e723b3c8270ecd1d0e41387428e77209c39d47758f361dd23aac79b0ea91d4e3cd87528fab1fbc3ea47cd8fde1f323d7c7ef0f5d1d463f78750900b206c8aa47f3903620623bfc8290efd1f2641487c88f4320a43f947938f261e823efc7930fbd1f163c987c48f4f1e4c3d347ed8fda20123b5c7ed0ed51d963f687648e1f20ac387466d904a19b2394c81f0cd916f640785bc8e4f20342de40578e52015a390c72700ad1c7e39080568e271c7c02b40118e260042388c711002141ee1ec85e90d2e112404b82ab04021582419c3990c2605f4134907a8fc70e6c0bf83570cd60d642dd86650b6e1c1c42088330fc614622aec5490ab9157e2a4855e8ac315242b047178be21c5a8d1c04d234511660268458a327011c8c948a98bee22a2856c04921590eee36f83ba8ff71b7c3fd475f8a9e1d7a1c0c6dd070146161379184a1bf093c86f50e180964382053c0ef014d44de2a69136a23709c488d51438092450a8d8c6112221434637090d0a197093c86550bf807242fa866c2552199430e01c90c2845f012c1174231809608c2119c04b046508de025823687f301341fc43fd809a0ff21fbc04d07ed0fd602683f487f701341fd470d8dbe1c3211ac04b0469087e01d821ea0a7) (ReplayFast.packedGroup 6 0x39a41d88e6c8797010c73080451d02341c682936509c64d842c192ef07961a32271c4e309d61a329b2c0431cc24d940228e8103fe4d6c119536584a2094c73483b71cd94d860218e61008a4d8474050bd80e601c485e5361a19a4d849b1c1610db14d860a090cd004a1b649afc25304654d76082815d02814d6e2bf85830da14d660fb821ca6af03bc8534b658d2a1a445b253558442436412d8586a6a70c6413d836ca3fb162c8fe8584a6a315cc12d9076a69f192432185daa69b124428c534b84b2088a9a4c02504414c9e229908d268e094499352758d3a49d29a3c6170b3619328c3c5f30d3e168c8c3534586e6074c1d753438a9e1b0493553418bea4cfe1bc9262a4d7124c935533d87460eea32bc5190e32211c8d846558cae16fc32a481f8a96207a99dc15f027d4ce637690e723654cde834910922314cd60b08142a6671a34869831323d54cc62c68632a65f02141b8532d82fe3d5a995c58f0c064462994c25705f94c9e07b82fca64b1c042db835485130bb414453238d82161288cc5e522314c8622184710c994c7e89a876ca63b1ef43f3531b8ab6110c98cc7af0fed41be1f3842120dd4c5e12d8222a62b10841f35313898a131c33e849723d61b52988c67d092a1b44987c42107c14c3626284c70cfa0cdc36a530b8c0a0e4495f53098be6168c2b683390db14c1e38c88390dd54c161a484ef0da94c0e3d7881ca6030bb41dc52ff84ce0d5297ec1e1072e41c438052fb862641e41a08167025d4be62f086eaa5ef411c38052f58b1e156a883d1070dfd4936370924ca5e34bc485652f38b52030c03b52f1821e0444361c6c90d851b1e0b086cd0d8e0504977c111021e1a323d3c08301ca02a239bc00f000e113c05c83ed0f4e1cda976c31904f60dca975c165025d4ba6322863f0bb54b9e07f8191024504c619c81308ac710842b152e58d5a15ca971c7a70e911e4e1ca838d17f51cbe1ed87930e5d4b86212842300ea01cc1a886a30da14a1e0389286801b04e40068228a5bf0c1412e825f0db14b7620d83faa5b719bc33e84c8a5b34aa409786a321a54b5e03a8304a5ab178491d52d38bfa1aa437d4113822602141b1818c8ac7158c1f052d182261a32967c0fd02454b36127822e82430484965c00701414b2634f856c8d871b0c34652c7820e04ba962c08501514b0e0488186897312e409752c1810603940635171a08e41fc8b847978f2e1e54831904722e14afe95e88050f1a21148b852bd8cc219a495dc701257341941aa52b784ae08828b0c259043d1abe01e916086071abc18184ca9d5f00c401a80331d5d4ad616a83ae8f871fb43e152b38e421fb42ca4bf78d2a2fda850c41521414ac614c821ea55f0b2c07482fca55b0c4c901c37324060dba955c271254a49d2954c16902694a9e6608c8f17ce334c38b8b5ca54b19dc1b952a38ef61baa186c09f033d080e186820306514a8618d8372a53f08cc16e529d81da02b294dc15f02854a6607380caa52f02140c352958116061a949c0e5015939460d78e50a5231aa41bc83130dea171c1b94327823e0c9a947c3a104ee44e433f8374a51b1a4c834524f8bd2493a945c30b06ad4a261d58f28a50f01ac18243cb87961272942c43108914a0e2cc8a62a503047c25544f7a1ba13da93fd1490e9549f6346927b822a49e624e8023030d206e1d0881a89ef1f7427b52778d3a1b428d5d1ab06d949d62fe837b0de949ce34e86f4a44b05fc91252718bda1baa937c10d027d49b61c982650579419e423883920cd48961c7922486570804195458989de1622935c6af0d1949a6035812e87e7188436083f30b09499e10586990ab9499634986e8a4c71aa437a52618d3a1b5292fc26f0551497613782dea4b709bc2ed525982fe0d6a92bc1a1016149562478512a4a71ae4928c5070da1493e1ec8560a49b0c4c8d590d0a4970fa42765249886a185422b524786c61a32922cf8706c23cd2921c4370bb51c6e38d85bca48346ac1b9523f905e10c491744df8d3e137a91ec08300552e963098ba4831705f40c5523b8d2a1bb291cc5ed238948de34a9055222948d60ae813ca467425438150b58c2a42d2918c6950dd10af605a8615057948be8a48514a45b1e4428a522b8bb20aa2914c491091e32ca913c435016a185422a5225a12e0d5a911c163028548863aa87eaa43f094c11a481b8c4a09dc40d521d80de0f8290dc4c9098e1aac1f052198b76146290bc17506ad48561898342a4270d840c4521182be04f2907c7390e3d483610d920b8bf615ca904c30b06b5481e1b083aaa40b0c4c346520384ee0eba8fdc719108e1c0a8fbc08d019947d613890d0a3bb09ec13e8302a127123c84951d982d601da26fc6bb09bd473e3a8819aa28f0e5c8a350b3878e0f7a55ad0550a2216bc2da87ff8dda1dec37f40b1956a02c42928c390a3e309c35a87ff239d424e349909320aa144442090b2a39f0e5c3815137a08e1444859c5b50dfd41460f090448b13163436844df8b3216142c485bf0c4644dc26f822e9f231dec3734bf7823e12ac37687cd1071137e0fb856c89330f0c1fa42d18f5a1f2a116c6bf0b3e08b436840b1982602c434784350d421a7434f8c1d186e2fdc617422d8c3e1afc20c84270b0902c6058822d0a6245f41c586bf184e12446098435156a2dbc1688c2f0932)) (q (ReplayFast.packedGroup 6 0x3c496253ef8b7e173c152508984be42229f6c0930122176a9f5c09308750c5618a802aa7d300a410f52cd83ee4b329f3c5ed0862110a902c6e124090e9631283a50e194f9616280e911b94f8e2168442a7c30bb483493dfa21218e29eec2eb0c694f6e33a867d0da94f6620b83f6a7af05940f742e18bea43ca16cc2e10b9e0b629eac52518294f4e34e86f68df7171c37d504fa226413c1e1868d063200aa9e8c5510a9a0f8a97ac5df25e94f3e07391d6a79b021485353cb8c2e16123e9c3eb0b1e1f4a967c149259d4f262f9856c8e8f0d2c3a381388c430fd431083f8a5a3045496853c780e201b40f753c5883201da743c1d51d0d4f0e86e87dd09f14f0635d85848e9306840f7413b82761d243ef84f8a77b119407580c6855b109c9de42a38546171c1564303803e007400a802506054efe362868ca77b05b49c953bb88420f8a9dcc41b07f1070e10e81c304414ede07680a88acf1a8c2b353b5878610541ef53b381ba110405153b180fa028a3adc14b03461d6c09d478784c201da3a3c7870e8d4ebe1298350a75b168c2f9864ea757041c25c53a9802a007403b53a78026006c03b539fa73e04ba19dd0d3025d0cbe19d832f0d19058e0e68162a74b01ac036832d06a14e8e1e283e0a74304b49cfcf9321a54e7635e86bb07f14e6e19782208c4318842c352e782a24b9a9ccc337217d4e5e04380890bb5058e26d8162a6b315a41f0424f849e4d629bfc03102aa103c9bf41cf839e30d2740c5f71d014e5628d926f8d4e1bda0b1c16324dd4e4e01b80ed00ed117622e84670bb54e461c8826722e14b4e1be92d2878f0f1c1f242cf8be61cc2162c2c5059e176a147c1cd24dd0a0e268813a814b0a0c0524287850e16c414745678ace436239fc73f024512e60b484b8841f08ec0f8820ea71f098412c856ca71b124c27f86a10995023604682c5019143560f490d50245422607b908883b3076446e538b8d521a9411041018bfa19cc08086f4a7130a94155938781de02a295bc5d30a9a154c95b80a900da03bc11082a4a70b022c88952b78ba64ada680c0d31a014ade15592b705514e0e0a480fd02714e060ac81511a2d4dfe86e873d02454df6697819319c94dee01d803705554de603e80a0a56f15342a992b6a6ef038c06a8d00a6eb0574082812ea6e70724171480183e220029b4cd0f032234ba965d2cb0e3d4d9e06c80e119d504862e5871f0e5a1ce409052cb8e72049a689c031006a344a88bc0e905960c12877cce5032e343a866c01b00b602a2848c33911f133f6021803f19f939b604180c88203040433985fd212104069b9837d26ce19ec33985fd21e6341c3688d510202346a6adc64b0f9d04066d981510a9a15441f288f904fe39b40808d5b19c2128488b80d90fb2065c39592cb1afd3abe0c88e7d81fe35fa080c1011cdb15342a883e502a239b49628d9b0942445c3ec873925ce34e2080c54d0aa20f9486688f91a0e15342a883e51d5e4da4527887313fa28c410485e91b3610c40a8840b222e35fc3ee80ff0202437428b80d901c243ba736c5c900de39f47408e6ca6e717f433985370de5363e68884a11b1d4dc60b28134a6df0d5c0cc87510f1d25b609d896d09e94db60838132a6d719ec33986d2a6d3065c679404f82ba013a9b3c6730bfa1bcc33d86730a661b5247cc54d0aa623e29b2c01f01514d8e23183f6a6c3052c09d535581920ea40ed51db8152007c09651d1a4320d6a866c4a11b3542f66cd84a11b653a1e23292c09d030bec3294e7d80c601b407880f7105539b62a6854f0f9e46d43cf47ed8fda1c8272ec3490771216e42c885b00ed2156429885500ed389e20e83e08b0300e42c04d0782ce04d2030c84120c60d5a02fc54d0a9e018402f85aa9a0b33bc0cb8d189973169c32649818cf619cc2128cb891fb19ec33991da91f30964110479f9aa235f41db8d768d8f0bcc327458384c20d422c0c107010a444a275c54d0a9e138e03980710b5513763f5917906ad0f2e0be928a800701040018e3880a316fc2e382de8007341c682804500863a0473080510afe160c00186d10da6137436341c38bf641da028c0431cc201147408d071a0a0144119802503fe000c27190bd0281000e350800280a30114740807500e2014474384dd07f2009c0a0405180863984129825523a1013e082812c8007070c0228e810006413c73e40038b02389c0228e810796137474384cf0386010c73084a1000623e4275855521b239742ac83231d161b2c73640038942133c001804f00a20c7c092873f8e7e1f7c27a458183861a8c84344eb800a013c02883dd89ea0f743cf87dc8797070c0218e61008a3a048668e8b07963a1c2c0807300ea0504012810509d608ca2c0c3cb1d0e011474080431cc24334745858126c605022c0c1c3008a3a040138025020a0fe4275ce27008a3a040218e610b0219bc351904f0d3e4d5473e8e5d094215644c043cb808a3a040218e61219a3a2c0e1816302820414351904f0d9a1a7c7138e7d1cda436472e83230ab223f20e1c0431cc201147408d071a0a070c0b184dd0832050401392ef0b060fe20e1c3cb1cb6010c73080451d024d6c0218e61008a3a046838d050386009c012810f0466138c03a83f88387057c0218e61008a3a046838d05028204f427181c303fe39e4119825104a6) (ReplayFast.packedGroup 6 0x3c0e1ca92f69ccb3da478181a91cc94486173926c8ebb05cca244311a2423562187c311061e1c3c3ae820ca90b0e3ca4253218bd20f6421886190bea35643f387bd0f5a4c848b254cba62a0f9c20e864ca643163499054c99daa40f42509026a64b3d5c0c88ed4a5ef184c3804f1d9f363c740d18f5490874bdc417466da0da46ca2d9c5b30cda208c8bc8843264916ce2dc85b2a98f047c76a514b8c3a452a9fbc61d27ed531636f86252295517e9f6945ea5af01bc96b54c383c205dc79a54c19f3e3b540cb8e1ca97f05f48c0417583c205d479a54a1a9420dd2a5ec3650bb552ee2cb8650a97339dc78981a91f0552de21a817f071e4602a5ac41d07cd52ce0ba8f26a9631dd43f554af8c3e161292dc5fd0202496aa1fc2eb287d52b620f83e6a10342049f154638d4a17e42b944cd84ce0e3c2664f7785d63dda855c48f28c53dde30486388adb00f401d8572843308642b64f758b1a0fca761c48f215537966f28f7708823dd2703ce071f02065c76154ab8882380aa35c5ef20d20b9c132946b106d52a62a5860d086a2012a53c61d075d529613282e728b5528e9cb80aaa94309c41c4545da8ba0d6aa4fc17d0a2d19a62dc866906a952761ba837106260e22a4dc3d927c5526608f89088acb15942ff4d8f9b1e364a15fc043007e0afa36bc6770cfe1b5aa4bc42d100952560be90e8a2db41fc8a4916ca927012c026858aa923524446f476984521da43a2530183c205dc0cc5145a0d2451498054918bf615baa47c031006a12aaa46c19d06521dfc3a6548b87660662a44c06b26c9521e8698132a90b05fca24879125153156013802918a91e0e3e68782a90711cc9f1462d87b21a5c2a484310bc61ef43d6880522ca18b4221435982fa0e341348358a90345dc40f547f89423e62a3ec26728b6027c83983b503354c6698c9284a8f70e34134947982fa51c4a3bc79106b151d68a49448a8e716ec1ac54678c0e519aa38c17d289147468a4907f23a151be00f812ea8db06f40f7546b8ee20a2aa34d44924fe0672a33c4730c655006a0094488ee71d443b95463a8c65122a32c61f0d7e161aa31c7e50fd6208c8bc85b906b907d61f581f5103d127624e818ea09b00ec01b82a2899b123c0bf8431099a413221ec43d0c7115b697294630ad951860119460a8c710841ef5461804e063aa2fd2d1031d51763348804a8b7027c2f8828aa8b3078405a81b6a8af0e4c0f08f291d4a06546f354559d7e380c0cb8f78a8a717c4402545184ba0bf2a27c3c5087551360b392c6a89709c4189837706e547d61bb91f4a1d3123c874514f8c0e453a75cceb91e7206546fe5449891e5112a23c17703c23a5283dc7bd0f5a41eaa22c4310a2d510e9cb80a8a7134e2404282aa8e531ca43f8544181de02b237dc6fb06e550fe3048634a87b1664a1dc6bb0b0d50e67388f7903523c3210cc2190055508e9a8942307bd447e011911ea86f0f141ef5411873e504202bc0570f8a11e2a1ac1a31ed550ce34f859909be4ed42b8542780de01cc0f74ba99752509c5ae53cd81e24f32a18d043285f03cc0f7542d84be0c1a5d4c2ed05ce2ea2a15c48f0a2d50a607b8306a84f0bac585542586324cbc1ba5423a6a201d4210821d0ad950862f2828a893b008c24e541f85b60b8ca0ec0e9060d4d462b993510439506e1cb9150a83309dc1cf8374904f0e5c38245bd886216f440291790fce209a892d11109224492a0bc7190a29458604280aa86870c4ca0b810720f245841a1541786264bec10f807104b204bc1a140938126061aa0ac5f70ca504fe0b0813e97df2fbc1c88c20a827163431a541184ee4342a07c105027d503630a82e704ca0af2a05c58d0402179c348855ca6131824984471b82ee445215ec4350e360af2976d32f25d9502617382652265501e35c870ca7ef09bc2fb85daa7c305fc38287030b6e16d43319180a7bb106c1fa532f804200940c350718c260bac8388704a3cf10c48f34df1813e37c2043c0ab010e4cba988c77510753e467c8870092e712144b952178616485a97fc30b25fd4bce2d392f2a4831b8492051ab8dc246aa4dac54b136943560a890d48e8f05343a344af895e4c42986c6a3261946b602691aca1e310c487843dd880a0f729cdc5e127c14c262f093dc8eb7040c3ad52b78b824ada39bc0d70e6d4af63519308a46b041491a45b38b664af28d7c48f235d42ae34b90aa9057170441543178c3e0c5a052c0db01490a0e0a7828296df1aec5b7535988ca4fda1edc25b07b50c0e0948302a56309649cd52ab88424d62098c1670261207e306881ea41b0dec9554e6d84ae4ac240cc6b3103120460a48810900700e440147ef84ba1fba2e1c165258d000e01f800281cb039473644998d5a483222cc4150931105e20b84588703170c1c050df83ee437a865c03b21950c5e35f91fc862b0c5c18a54058e32145a39fc1550e7d497e179925ea4c70df493154038b461932a00c79106b54ffe83687068fd309743f453fd87c2008c85343dd829e0f0426883dc867b059c09a833d06754fee07880aca7f31aac2b844c3882e117c1fd44b7896e130c34653f783aa470a5adc07500de0bf430e8306811b03a4064808d16b54fd6075846503a2475a3cdc62708dd0f6e2b48220800b00d43cd85cb000a0f6a9f9c0ef279930d60748c34a7e3)))) (q (q (q (ReplayFast.packedGroup 6 0x4f42ad0c54d0aa60a5c10fc257043d1e06185869904ce082c89987810649109e36a842723694e160869384ab3f19ec2a6854f0ce6095436a84270b55536630e94d8a933526444251ef8d4e47ba93fc43524fd56762809276ab37171c2e7864ea8a303cca28558f8d6619b2a50c39505d63f5a1b7d4a106dd3d86ac78e1c9d6300e401b803b1d6237cc0cb8f60ab33082c08f8eb0ab2f0b9c17688e2ab2b13fc3685593866e0d42ac8c5a70b5201daac7cf9f032e064c76a92c71ead56361f59032ab1716645fa5589886a449222dc61b0b8a116c32655878b364f02a6cc5f705e6461432980af29b1198613285ef072a184c218917f106e20bc40290470cc24bda8bac26522e9561638a86eaa27f26243498963227e26c2ac1c0a9015a17dc9cb53c5809a4f128e7c09f239e41caa71c22529c50a3e0b0828eab033fdc75f84a1200155fe08f9300a96f09a4a5b557d873255ee309883caaf31a6c1935507886a51bc8e08456a8e7065c7005209905e4524a2247078d6a1c1a87cc6b721f116ce24686b50b6516f613385bc8a330e4435a849102fa1464a839472a26305f49044da78a92179c89887e08897369c1ad4445889616bc22252b9a39a1f6c927483d907a55e432f92b8aaf31c0432c883ca42f0e3c90b55778bde099c3c7883902fa1bb432f835a8dcb17a437247278a92099c39355758e32211c3f591790b6f0e442db535384b6087a9a8c09f1bad3c3e218927e878b17cc9a9873723d20f1433b93509ce73c3c0d48e72aae7452482385150a2616d43318706a4ff145493f9044a1f3183487c4ab589221ad455a5571886a1452ab7c69b023e0ca2950c13326da4a82ab6c5ed247547ee042802aa2b747ec28a507d8cd6198c1cc907d22b555ae351803b00720d121a3c6a306820cf41a3474380861d0aa06c3932819553605a954d1d4155a620d83f6a4bf17dc92f55678bce4ce204ec70f013a1c4aab2c17714ad558e7ed85591f554f3e0dd93ce83bf077c04e819aaac30e64549555f813e549289bd149226d55763de9164aab71c0caacc3971389555e308861316e945be3bd870485530624962827105510a062dd82808b6f1c1438185b722dd42061ec9080aaab123c1ec84aaa6330f6498c924ea21f177c1ec910f2399424e35a9092aaa718143825339891e4ce20fac6b703e9552eaa58d58aaa303dc244510fa21e520aaa7c6470bb555363f387b9249115f602280430af9552e8e09226a7ff4ffc8055549886a54d2a2cc39328b1551e41b87f32611551628395438d421b52aa0c07300e216ac36c47ed8d3e1fb2a9fc5a30ca954f6105953a85030a0422447ed8c321ae42b545938fda164aa9dcd59263a493aa9cd1cd105e45ee8a48d58a29f0bac8a7456b8be6168c9d691730ad619348bd86d2a5fb181417692fc8f0f10943c355378bfa43caa9ac611224943c62f8809f21e154ce176914ea0e30e5483855318b1a499a400c83722fd0b062fa8c4483fb09440fe82c1045d1d9e1cb8a2c8e8708ec400400d8e861d9c006552f853a4fcaa96c143027a1af4977552b8d3a1bcaa94cfe51d7612847ed552782ca430a907c3b51fe11cf60aa80ff241d049639e8124aa4b45941ec9318a10b027c2f89084aa4702ac8b0827d06e5548600f806b025951be24891b2a6af51bc9ab5425898e12541f0514b88622012832c39b20c91cde370914a84f709eca12440388061cdaa5dc5f329754ac635a94fca49f1a5c927457d8d6615f28e6c6932399496e36e925aa2cb1a5c8b252678bd6499a929c6a124a507ee0fd92b0a09f0134827551f95ea1c5c55354af8d7e52ba2dcc7e50fd6208c8bc85b906b5546e039951aaa3b17e42b6505d813e381238ec71d20b942062169080aa3701ac2445519879e16348d25517a0c609a41aa514f8bc6453aa8ac9ef24c6282237cc5f50df1544e1e183e0a6e7072c9b946c78bee187436355118c3611baa87c6050c6552ee30b94baaa1b17b42f38a34a487186c921496d829e25b2a4bc5ed292d542e309826910091aa635486f6a3c34784383466d8cda53f2931c5fd24c54f86313925ca0cb1f8c83293e0aa1309bc30e82f305b5541e8bc88490f1e1c6424887070b6a1462a82c61d05b917662ec82dca41f483c092550385e654062fa909aa9ff05f4a2254fd8c221c1aa7bc61329ed53ee13782dca9f317142e6864ea39f473c3c7429185220a6c2ed54f78c222e4aa7ac26505d2516a356c27105f908662f986ad04311ca68b2848d0e5153ce13494f0a647188c99146c1879e4f8a2cbc6170d82165c2c254f19b4e0d52a77c1d1252953b62f086eca9d7097486752fb86260d1c08392faa9d305f428954dda5de051213ac2d904aa09d290cc26929b90d760be921906b943461bc90d10b8e4cfaa29c267085a514aa73c255046941b6805906d2221493635483792499539630291108e4f17ac393545d84ce1794a2e53b7810a4eda95dc3990c2609a495d51a9894e46a428854e3815e0b8aa70d07f0fe1537e2388654a9bb18542169134a9b7173c15454d988e21152a6bc5f7054d53562fb82a88afb182c2be487f84ce17bc43f54d3907248c292cd07f24b15346042818ea99f039c0635061872241829fdd3fb2882194aa66c3ab03c23e1aa07d3910ed949b62fa86f2843315b410c4f69a08e1db20aec15d281d) (ReplayFast.packedGroup 6 0x338402a80530a7a348202ac53d1a95014e06d80d10376014c02a8d9b0a9a153c29e8cfb1a82351c3b482c90782134468983ef18fe33143d183d90fae13d2670ccf319b703740dd8d490a6e36aa16dc54f0aa24ee48cd41bb80aa366c06c80d321aa06ec9b38cd70ed20b246788ce325c233a41e0857705b6336c9fa8cdd0206068c67083ef25c64d82670d2e119d2134429c8cec85b703640dd90d526ce1da467880d319ae0b2467192e119d215dc6708047270a0b6a670cd9b0a9a153c01d89a30ab2338216dc0d90376337486a8ce52b4206ec06c90d501a6335c1648ce319c2366c9b3876919e215649708ce90aee15342a782db19ce069c0ea8aee85b70b2c9ac41bba1aa03849b581bb05b636129b5c53921aa1da48cd52e188c646d62a7855127b11da621291b482731da409c50d581be35da68bc0ff034a435268acd17032e33b2675cceb032e3452686d0ef2b424b8468652af83421f5291ec71f0e56064c9d84d019372340290eca4d14a20fac51f51fb9a6a064468c4d8b881e11e48ca84f4822f068c08b4d2782b2052c6934d01808a010c6b24bdb834a2f6a0ddc0e11a01045e081896c81070984867402b8aa61544023808300561a1c34481c10376045a3f4c7e90da534e66c58d38a36b15342a7864b236912ae24684aa9b37366c8fd8d399a72466a8fdcd8b1b35463e07693d689ef053c26884f69b2b107c1f04d8b8a0e4f426bec085243a02a2403c049021a201a69cc54d0aa24c3a09dc14f027533de20784f8927719ec3438939809201342764935808e48f241fc0472859201e2a98551006e47ea164c2510592201a3b5c16b09a91abe0b5946c839f09741658351255e0e9c0e7944a85b7020c053423785c6463c16f42298cf619ccacf86d283e353c40d181a519ed017e11481f1071617242e98237231e1abc5b982e312761534619805f0d1219ccad882f3165256ac6b08d8b04162ecc1c28345285a0dd211bc1f10716153c2a982db046e20fc5b942db80be07c41c5867b0b92174c33982db22d21b4a357c937127607c41c585d30d121e4c1c983750d5e2ae20f8c22903e24dac6bb8d9522d2017c3cf893b0cf617242e986730daa05b4ad98c392b4a0bac5b982dd038f071c0f741f19b1607c461d82298b8219cc379936b0b1a15346198101165217ac28d8c0b1842557c50e41f180be19ec33986d32b62192c2c6854d18661a442f395a1231e0b9449a893900be36546be8d611ad61f846d6824503e220dc41d87bd0f32156c1de840902ae0384390876b04520abc1d48361143a34e40c9946b19e60a7459455b38b92170432980f525e556c602f84278cf615342a78673084e1b4a8c7c54f0aa6094411948f991f2012c2e485d3073e463c47cc68911f153c669081af19f550b601c85530aa2022c083802aa8530d841c153c582fe05f44ec53bb84ce53c29b5c05f26d54ea6ad2942ca6c7170433986f2a5c3065c67051698a9e154c889c255046534b62a086d4907f35acad88d9480bf017c41f8d2d0a0e466a6ddc5232469353e039807506a134f634891c69a5b4f448cd4d139a8e34f42bb8d4e9747059cac949b98a9e154c9af497b89a24f0a41fc9b900be170441f85c90c9e568432680f704ba19ec970854d233605bc4bd918c937326e402f919a937320fc02f85c90b8226e4211864c937305bc5d1883f00be17242e0854f0aa61544339864d0c9e1bd412e80f704664ea49d380c300564f144dc8d6b0aee369247cc6af283120fe41f88f9066a362a5d1c05f1b752d5e12e942896ab0cdc683497b9b76366c2ac8d60907f20fc2a7855304ba08cc02f867b0d121a042a686732336143428091ad1b76366c6b08d6b1b4a15dc2ac8cd0907f017c33d85c90ba615342e0854f0aa236ec6cd8d611aee15644d68cd319a218c417682eb233636b45aa8ba302de4b8441f90c51ad60b742bb93631b491abe0c08183222502ee5ab80ba80bf362c130897b09d60d442a6854f0f9e109402f95a50d5e1b3c34383370cf2344c3f78d2c9a2725ec02f95a504c213ac3578351066e0cd418f854d0a9e1f3c21283ff0d9e154c1198d6122d236b46bb8d1301c636cc6b58d1b02aa0bb43a1516992f6017cad2826109d61abc36786870cf242f46604d5ba6ca47aa4d0cd1b1d5e34e24bdc6cf2b66356c9dd867b0b921744343854f0092011c02689b908de13b44bd9169134156be2208ce2a77756bc9dd95b30b4e098486782f716e556be13085d30d120abcada806b2776564c9a2836d2b5d4d162e98689268a0ea2ad6c1d306e54eee36785a70a9a1544adb93bb2b5956de343854d0aa256daadac5a704c21a1c2a68551219e56d461095b787c219e2adac6cf0a9a154424f93bb217956ce2d386cf04c21724343854d0b821544329848707c224ec86786792b59356e2a6854f084a356aad8c2b11aed56be3c98d94ab53098433d854d0a9e19cc3e78d6d2b5156b685e8c20a9c3499ca7092fea317462c684c19703263422ad5c54d0aa6087aad4c5c90b82194a6c0cce51b0211046c24d2d9b5a33cc6cd8d2d217b42f468d4d2d888231f268fc221054d33e668f8cf9035234b28c5d18b1a15569e033806305f94c461e784ca9b2f365c3f04d9fa0d24c44a044d999b3e36642208ce8ab4b15342a795a380de01b42d555698a9e1544ab453d1883e)) (q (ReplayFast.packedGroup 6 0x251c132872484331f6c20a8059103217b43488219114622d210cc69110fe243202cc059002a004c00c86ab043120660ba88d3062655ac1a484151032231443d904b013e1964a354819872a184c189956b06921b8420a85ed09ae1a448d08d971f220b9c35a88bf118e4d0c46047db8bee1f6a2d9c6172b0d10562d98963082a1f6e37180c28b7b09a4abd45b389ae16cc4b189570d5605d42de83132ad60d2446c895d05ce0e546cb45bd927e17bc133957d0b791c961cc883c8b7b05d446c45b389ae258c48c88f102ea234c34a86ab1b3e25722c8c6932671135e494869302ea234c1ca8067002e08bc01e85d508a6464220ac5f711710d7601e85d508a6268a190c3d90fb50c7634f8570858f15f42c84175864224c418e892512520c741638175126a20c42de8415105e4524823907f22022434331866506ba217220ac69329d90c8618e82c706fa105218ec5bd063a1a5c3498cda863b22cc18e85bd19b621744888037007a33c218ed069106e45dc3f98321063a247a190c2c70d4600ec01e85d510310c762de9069105e45240ba8ea1212620dc3f987ad1236245418e8929265637cc7ba8922863b16f48a481751d422454849891b0a9217bc872891112460f6495c84310c160a0489a42c7944a22cc13783210b7a26c434b817500ca00e401b803b00ce0d4418e82c7108221248318799126223a42fe8a2110ba0a9c486811f05ca0e4494583bd0326373a18ec92512510b1e13785bd02ea00e401b8015002e00ec302893111d21b7434e81010bfa288442e82a7063a243408f839106163b1c89d87010b660b3416389230d62246c2c5868d09ae1b52190ca25136205d43f0882f208e3a5c49488e90642459c491432192221f8441a87c90b7a1a5c2a4817507b24ae4392910f0b1a24541f9891b0d6a1234255832110453a5e49288b29d2b181431a4e6d8bfa54aa728c5f52a5528964d888e910ba16f401c803b2b3126c62de8175007600f44d888fb0962175434f857119fe2414481858d115e1a4c3029336936326c448f8cff116526c64d88a250b7a257443d8039006e047c04f8dce9ac73f6c2208dfe936300ec01e906b106e45dc3f989b1123e1a7c40cc8190ae526c601e85d5123d20662e385bf0dc609fc2de849f02ea018c01d803d00ce0c1c2ff869f0ae216642c68df3227e26c41c58d63103137ce302911899ff00ec01e8cfe8fb741ac3ed905a9a5b17c48b145bd8b7a34b448c47898a361e22696c03d00724e340ba891f12361754488892913571814453499b8c16229a4c5c03d135617544dd48f7908221c638a917e8b7b34b44cd85bd10e21f844c5487192ae21c4a9585fd117e00dc04f8e1c8b7b34b44cd817500ca1f844c5869d12ae21c42188e51224a25f435e85012b3a1b542de88bf082a0df42c145bd8bd2152401b803b013e37cc10585bd11ed39460ba86050c1626244c1853318831aec2cd86d0933705d401c803d271a1e2433c851b0cfa1f844cd896508624494302860b137631044d94e0fa7b619e2696c919007a00e49c6882f208e05d448d94e512524444305892319c31aec620c59b12871a8492848f791ee250c620919e8adf17cc2b747ff8c0a17843ff4c4191ee0de44a144fdaaea3562265c039007a124c27e84ca914f10c48924899806e00f470f9029088240ea355c03b007a1aac44ac5f30ae5220e2a48c4090d31c6441c927082eb338449b86b9074a05d2426c5dd0bce17842b689a882eb05d43128789280e149428d838b074222644268895114e224c21a8d2d0bda42720c7c5ed23cd05d635c9139002a01940d0803d00721ae431286df0026006401d806700d2501c3c486790a4a56dc1c5818f2a8a14dc28d868b087642c41c2826f0bb617744868175110621a46fdc17f086242726f4cf291ca23bba670cce1126d372626e85129ae31a4c2f0933899c32464312806500c6005400994070a520e840c381ef10ba34b4670888f83c2223a670c03919c237a2696c17d02ee224a670cf330a663382689cf8928fe3aaa4a8c951110a00e400a801302fa063474f4cff8d3e482a67dc3d9013e37ea678c09f07b2383a674c379233d338e6e48ea303263a5a670cf3109423a524a7c9470962253a66dc91f144b12c44984a2186f6105249ac377233d1e8e2f793ba89eb082c1ec8fb4897b0f6482d44b18d4a547220ac26f0bfa4dea1f7c4152a250f060c0831b28310d061cb838f16fd0b6e36e86e10705015625884bd0d19014e34e8a2b0d42288c0298a2d00aa288428f90931449015634f8a270d3a28ac0298a2d0fc220bc82391472362271c2918a2480a71a7c513869d1456179c3508a230d1e149499c8a20805700ac16d85431b6d00ae16d8053019e01541e08341005613d41f79440805700dc01590ba87df0b6c029805507820d040b586890a9a154c27a8e6d04ba0a7485843c18f4e36ac06b8d0286830d0416d405580a60b6c1f783c100a90d0633d86731a5901560b286890a9a154c3398055025a13d473683410a0b0a74a2043ef85b6059402980cf1b360f3c343867307de015497584f504ba141429b84c48a0b14149d380a889eb4ddc67f80d71ae10fbe02983c1819e4d9216dc1bb1aa1015601b85530aa224d2029ccf300a614e466d405399e6037433d868700a613b428f91b51b59014e67981bb05b6) (ReplayFast.packedGroup 6 0xc3c4718607050a0864472869508e6005c9cd88ac802f05d4187843f11c611cc303821911ca17b4216806300d210cc24483d7050a005c01d8067099655b441b87b90fe6114431983e90b1a12c4a57823111c215dc7d144d799fe16aa265c03d204112c60ba803b007a16342ac9490887f0f5c142830f043210fc4dd86950a42471c4cc443f80c601a41878433091211cc187817500c6019c18282eb1fc510ce29283d7805a0c3c4de8219137e05d4473828525aa20dc3f993090b1a018c0338305007600f41eb831d13590f5e016817511ce08644df92d5106e1fcc98482eb06bb00ec01e956286a706b40da8ee8850b0a14016852912110a16187890302ea2344175806300ce0c1400980c5111a0a1447980b51cd10a160168525121100660ba8017003201a4142430f86a60864187890502ea234401e85d50b3623ec06188ff0d2217dc323860f11e222bc13282e728d6369c21f8fda86a70864187835302ea234406185f72b4e22bc1738fea86a70c3c0ba88d1043200ec01e858d06a623ec06185f72b4e22bc173956286a700ec01e856e861f0864498830f007a175448883532a7225fa1a9c9110432030c2fb83532a7222fa1a9c32112310c3e350802d09ae24dc03382190d72030c70685f70b1a00f42ea88b3123a247a180c1752b2e0bac45642bf8de617f41bf42bb807200dc6f1421984320a4e0168936844f14cc6ac86d10fce1634aae4219843217d4a95842f0dba05d400980190c32149429a843b0ca6569c080829284330afc3c484b1005a018c00c806700d208644c7895713121ae4292822712d612244c183f70b5611cc2c7959d205a0fac4be4219857e00b40ba806300ce0c3c4738967137a221410c88cd06020ba415d4219805a0c3c10c927529322542187c2bf0d3a12c40ba806700d21ae429282270b561b442778353061e3b0c46c43539d86254a187c6b9044e185418742278a4a05d400b801900d2187c113430f891e1ae415f869d0962019c03485ab0da256742778ec312c625643e9895e857f1e24258802d02ea0194031806700d2463446f897f12ba14944b782bf135211ccaa58529113d0afe258802d00ce01940318069231a14944b7878912fe05d446f869d0bea148493685290a6a265444f93472a9a0fac4d142bb806e00f467d42858c3e1afc113c52107ea47f2107c39904d252fa02cc20b0e3a4bfa016c17500c6019c016830506ba12c426b8613072a083c175822704d2016410c8797077a0ee4142830f11f50a1626b822704d20e54309817500c6019c016830522e2204c01d820f05d600f42ef9563287d0166113835309ae083c175839502ea018c033802d060a016437e803b007a0ea47d38fd3050a204c66d85df0ab250fa142c22709ae184c9c888b2844f0d741138ce91219089e0ba806300ce00b4182835d0076089c88d890c844f22cc10784d705d605d40318067005a0c147e884d7041e0bac0ba806300ce00b4182835d0962016401c80370576089c4a7828510f50aee26b820f05d605d40318067005a0c1401c803711da2164142cebb1bfe52840ca83611e75089e10784d705d605d40318067005a0c1401d803d2ac62472107c02d1251049e01d803d0ada15c42ee9412805b135c2198395044e099430982e709963c0c422877905760afc8ba88490f3209fc0ba95a7007200dc016803b007a3eac75d8fdb1bfe35d482583bd048a0a14068807b02a6065c404843f01461cb439d87610b96049c1eb820e8997016449886b3044e09fc0ba85f5264e248a219c22709ae0b9c1ca861300b210cc35984cb0bea12c413f81752b4e00ec9938fab0416268a265c62b1366262c2299409044a1db43bb87228867135c113827f02ea569c17383950c5601648258f03108a21243b8879928120ef44c584b1061f0c3c43d4227844e016421788cb0bee030a217c5f524e5089e113835d80b224c2187c03903ba0edc75883231d75089e2de837b121a17d42de869d2a561aac26584b109ae184c1cc82690e4a089c95f858d0fea0b943ed92bb061610c4478422789ae0e64309826922e21fc400b806702ea08c401c803d0e4a089c35a86b306ba257c4cb9165271a260a113c4d70732184c13492bf22e21fc401692f72576211432f830b22ee23c442588fb11fe10cc217855d0af6089c18747db89ae0e6430982690f2e1ac472e91b68e4b005c03381750462135c392830b25761acc1ae85e912bd1c9647885e911f51aae2cd86bb268e14fc36845bd8bea135c0ba95a7072a4c9c463913b1082448c3c49501117e3a8445d44cb86fa22ca10cc17500c6019c1be83052099016626b8395099608642de8935062655ac1a480590d26246202cc059228a22ca2dec91111d21a5410c80590bc200eca76913d105e248c48c90472866440448f866307b22fdc42e44d782ea234a265c17511a6243402c85e1082b0e642de421984324be402c4219905e411c35084cb1236539402cc17500b2238c30984d71312105401c803d271a229c4cc4059807a175402c87db082a05d410c88d1115a237c1058175115a1b8c01b803b10a60e246f842198fb622cc02c891f04ca184c20a806500c6019c03487e11b4e20dc3de8219013e10fc82d885a84331f8441b8771082a09942f6828d041623a202cc17511a61f6c20a8059103217b43098219118a))) (q (q (ReplayFast.packedGroup 6 0xd42c7855e91271fcc6f94783891e1a6ca4787830651223e01980350d3215823a6c74d091e1f24a47488d8cbe1974017803102fa06748e8874a9117123ca4748898d6a19b2442c6eb21ce51ba10dc5fb04e20ddca25821b271121fe65c825f105101a63d680688f6f1adc1f5860d086a12443db845090f740ac2208e108027004c47c4865802656a242ec0132b211fb600987ec90b7004c92148598026493242ac01312e50c56009831490a7004c827485180264772426c0132481212e00991aa8937004c24d482b802620aa41ec013223920d60098ef09063004c48b4829802635b2411c0131b79203e009880e9013004c4144437802610da3f4c0132189184e00990b880ef004c03b45dd8dc206222e1c6130e490af60de838b03ba05cc3f493d70b86463c0b2942f00de01b402d80cf01ce03d424f82e10a0e4af41c08655246a1f4c2c6859b2b663a0432985c70bba4cbc119935305ba0e9c1d783690d7214942908537096e0fec1b08809057a20366fe8fe108823f6215ecb19101a0af44118b84901b1f6c56442bd84ca2ff4602860f0a960af2404c80d1012208c1738b3314f607d459b4823951a2e1c0fa8b8090133fdc4048f190882374a40cc9e313d207d44e0480d901a2c7c17389f124fe2e32406cb8505ce2cd2404c0411fee00d4800840b029e321411e82431f491fa60de92130fd203b407980f501ce06f43e98809075e0eac92f836b233a0b7486594bb2145202600981bd0fa61fa407980f500b61fb432a8e8103124cbc9a9919c8fd31a8c40487e9101a1ae429d86d0901b06f440483ab0d5e199a404c6a3037a42ec1b081ef0a1e267436a47e980261a8c3f49591069e05b486487f58cfe1b523f4c1bd00ba07ba3edcfcd1f96113c73147d38c32529a342c0130d0a0c6c18c8271248508d611a921f04aa1b623ddd1cb0a251e76343867d0d0619d4a6e4797a2de53b23c4d38b0de91e1e8dd81b5035a3bea3bbc14f09a2113c6c5476d8d2e4c82127c24f25990166133805880330c2c00c41cf81d2073a3a1c0330e851d862f4949a8e771a5cab342818b620a02392c6b527fd0fb60c883ec857711cc15d47238c2641f238ec6972aa907d630681f48d7f17a4a9243c78bd24c62144c69b0511002e00583c686bb03ac1ae46678d4648522dec6a3240916ae0b381690db10d0e3518342895f4fb45d343278d464bea144c30b064d028e2f28288802f05dca2c400b8cea12ba002c5e32905000622080050e5a028c000800b002d15ee14c93f28af31af493545779e4206bc7444571834a38da2b7c1a31e41136e24984da8adb16fc2e2846e8ad719bc33a84ec89b7013402484ff0d7a13b226bcd59263a4592127c0130c3a428c35d859b0d8e093c86586a30ad511b623684690bb5132e1c2838906c60d1635183448963136c91144ad82c254b2252cd9b19ce11046c844638f76207221fc0130f0d01560b4805525b110ce017923c87db034c68b43d781a62f6a05cc7350f3a02e400583ec814b1104052413184b20ce49a4813086bb118c063431d8af2199c228430f802619f436893db04c24762182c0132112192c82143018d42132215dc42d0c0e114215ac2b505663f02158ce671cbe0ac473b42938d7a1a84aca42859d82065c70242198046009c0c64185830a3e1c1d88f70830b0edc907417581aa036c6e3412782c22034351952c818712b432e84a480cf1e3c8bc87191076453428b406583f20882031c01301ee42243f4403d8be6168c964403b8026012486d4039a01e38242209008806f1a4c8e2942a805b489c8e090e8802f00d4220840923e5005629283f4802705d44698013018600ec459401382ea018c0168065007200dc00a801300ce0e9c00b889310ca07bc0c29456802f24a4175838d050a09a400b86a3109a00f437540678a520a4a01dc02d00760e34486403b805a243401d826505ce0a1401e87e1123d00f600b882f107641fc3cc835507720c241a4956a807700ec1c68066807700ec01e80170d464b942f982e7050a17bc016894d0c12049cac2881480cf00ec01e801725ca17cc494803b007a005c35185710b1a0b9c1428609024e4cdc40a865f2a2d00b6016806712ce005c3518039007641e40168067110a0a141bb88cd02ea239ca528771106e49c2034c8370dd5019e00b86a3007200ec83c83770432019c1d183bb02ea565c18088c880cf086400b86a3007200ec83c837702ea0194031806700d20aec42a82e710a10aee00b86a3007200ec83c837704320aec0328015027a018c0f7801302ea031401b81e1060a22b4acb83bb06c237444db88d9035e4d42182c219002e1a8c01c803b20f20ddc17388b2857705d444582e711110866294801700c601943518039007641e40f7817506ee569c00a801310ba223c0c382ba818717dc10c80c2850b08644984017850a163400b803b007a0c1418e895c860b005c187896302ea2364175828500c6019c182835c850b0c3c00b896307ae005c142821912ca551c96a43d782ea005c46c42318b7e1c3200cc69529e5005e187817500c600dc01e80670462005c1828d62802f10cc00b830f12e208c40ba88db00c601a424483d700ce0ba431888bb1132006426b42318866005c187897102ea236c1758063061e05d4033830508660c3c031806909123f8a00bc43f02ea) (ReplayFast.packedGroup 6 0x1cbc43d81ad035638a249ec93d127e037406b8dc2927f37ac0688e54927b036407080d31b8924de79a8e5b035e3bea31ece8303523c6a1a2c25704ba0d1231dc63d0b5a18ea1e1c42107860fbc2cc83f68183030407c49359ea63e5c0d18f1a924b0544492493183523b8a497c1ff214642ba27bc04109ed24a679181a91d1524960aa81491ded248e0a581591d1d24862fd869f20ed01561998054923f247c7e282431f59247e12282491f5124767de823d1f8d1e76270879c9237027c9424919908205dc48bd1230a2523c66ec8ce290f73b7c79481a91c811cbe39781b3034e06c4715472f9bd206940d18e3080130acc004400f832606446e740079afe1284003800f0e5d1dde238887b20390d4629485370d721a7436e926d0de647c437b85bf0b82171c2fe94070a4214f429d88f10daa1b440b5826103de50bc94e80cf01ce4e94ad1868d00160d441bc8337074e0b749ad8915207253247908e89207a1ddc8194915a07238742209026922339a42278fde921f09141248faa80031024000490d8c4a501a484c14103b524161898a0a920712448f6946e92030bb458248ff8bc61fcc3d684432a3218ca47dc69b2501018e35d806291f305ac07a843e83f307e410e48f5881e04ea2e8c5d10b9211ba048c08b01220b7a090c031024123ce2b493e92555020e026841b010504fe086813e91e34bbc99d48ef89a203f439f4139a26e20bc09c48edaaea1462475c6232879206640c89e691d338f479281a91db5239e23990f091ab082c89988d5249d232695488c88d2f1a5c34d8a0091cb3a6479481971bb5238e2c6948083ff07fc1194137826e25dc0d181a91c9123860be8ac291bf4f1456348db82ee170a46cc6b30d6a3092469c69d0a36141c9894297813e0a5a468c19503263a92466c40f09f5232e07480768c5f0f3c9878d9b18a9111e04f85e504ce10c4a38817d0fce1fac3d6877122f2111ca2d862f28b90956025825500ed0a26185848f02fa4744144416f82fa505c0b748c9a90e341c09a86bb2a81182630486070c062e42463c491091e2d22461c6970d362f82445c88b1ee5230638c9254917f134409d48bd94f205dc4ef48b79e763d4c3188f5891670faca8348b196c20e7454a48af9f0a15647be48ad8d320c2c2f4916507b21fc498d907f0b760d5244fd2b12276309244dc559081a4aca44cc5110862144c50f817715750b4e16991a70bb5223630591248df71a8c18983790df5222ea398ebc90f31244a5b486f88e6552a433c68d1a721312421c84324c9218e1cb957f02ee55cc3a5485780d60d423e6c22f04a60954369443d8c0a099c176839127221dbc95f881308791f2e12d82610689120e24182f7018215b432942f181820bc4a7d47bb8c1618145d247b1866e013a3d5c1d724691e2e2fa86190c991e0e0a7840509a213e2397d3b308821cba3bac54d0d3e1a322c4d579023e522a269c6590cc61eea09cc6eb0dd216b432c915c801b135c2c48ec2801308f40068733016e001c004813888471aec2cc869f0da505be0be84d280c71a742cd908d268e524c8db86d1084605bc03145098d76167c28444d3908e1e3c82f44a78d7616cc2cd83e90da213bc26942518d76166c84682511c190a263e3877d0d36047c1449305094d1dbe133860505da503ca10475fa8ee43a2355c5f50d3a1aac728425fa72e429a128c25f04a21d7a3a6c5f10ee21eb404f908280d302ac056801f24d100be034802e8bd71af428091728abf182c888406980d2243a254c6a10a0e111635c86d4878f0d3486743b581e2122214bcdd51c361344709428d883a12220cfc25906a106761c8878b0e01030e2c681f480d317b4034889e805f248449780c3033e00bc019819d0bfa17e445b83c711850676458869d0dea498c93a803300620674431878310ad06760178033006a067449e88eb078e1a6c4a288b31116178c3e5894b0f5a00f42d18445052e537a0cec02f006205f4446874d0339067e061802f006600c40cf88bd24c649d447a8941061621bc0be888d2919067e87985fd1161030e1da828d0bd617c4061869d033e12a44c389a70a364e542af87f70f5e22fa2afc033006a416c2af89010b1a1b4436c833725b5067e14685f921e6067a2f5c02f006625544b0851b05da0a1c8f8876f12b61e8444c428d876a0a344b082ed005e00cc01a82870ede1e843e488ad12b617e444588670d362234477933f12790a360178033006a17c41e392850f561ec43e4877511161a6c2f58287051a0bb4133894b06f224022f5c02f0066422c45789a6876b0b840cf890f0be200bc01a928522f61ea20cfc02f006600d4018895510de17c494287a90f62411c3a98775033e4c0414383b5113644ec294898c8187141c06185eb130e14cc72845eb92aa12a62f8802f006600d41768287225e4a12061c4ef006600d401880c30d2e17ac2b087f70f9a123c25440c3918213bc01980350062256c0618879118b1f2484248c189de00bc0198035006247c429f80c30f961eb43b8828705ca54fc17688bf805e00d44b088bb8be24a1245cc5f71152217439848b585da00bc01982869133177c44c48b3805e00d494282d1111522be1768286915b1a5c97a48a3a24651ba0f5c1eb03da01da2ecc5d90f350b3e2d182ce913f00bc01a92848f070c2c3c148998066)) (q (ReplayFast.packedGroup 6 0x3c4c0d68e3699b333640d581a31e91336677281a71e25315662a8f6b01b637b262ac0df01b237f2427c01d0036011c024818712c607c44274c2592921882602c48f23511d7e0be875e85ef0bd417b807685f30be417d807697ef0d3403b4bdba24e44a4374473baa722b2439d8ace864327bc5048a3d0642299a5d3d29d1c392e968c982c483ef0b6c0fb8382859b17848af42c385860b342ed49a38bc24f7c97c48a5914a268c0d881b31c71268e72581b51dcd229673c8f15035e3d2a408c9a31d7502e640880b90e8915f6455857d11492e4691a94c0970f043494b4b85a0323c840da8e888d0b1a24342400181ba00023cbc6050f2d13ae33d84ea89070564466429b8c8e0a6a031c5f500c510f630e8482849f178c21e404b8096093a43dc0ed10f508de2e482369247054449148f384b623ca5b0c6bd2b390f162a683c48e7b00c439e431d8c1a0c72219c0d90865214e3708852966f3d9478081a91cc10d4e73283531c5a06ac7264b07832633ba546c10122c126fe4df8188944b1acc1884a21871a2aa24efc79120e50d061c983408ecf0e3c3b3497d808a25f21d9cecd1e9e06547084185830a0ecc7eb49bf8dc2491a4dec0d301be399a4aec95d1d99269e17582ed160d267e75f8f7903223d024cbd1070c7105360a68b2092cf38946e381951c9124a67cf8e1d03263d5a43dd36525d515ce4cb8f6c8ae303fc7734217842e15ca142c2851ef5003e84f800f0ae23a7a3e6c2bf0d4e0e0a3cfc02707c10afe15f83828d9b17842f18a3a810b3d5c76a81951c390156042805502d2141c96346c99ce63dea237c3ef274611ba333c9291f41109e70f8fa1032e3b5a174c529031108a678381ab1fad044e384887a810b01542948189010a1b3c17440858a5208a429985390d72015436f81130cce0ba4364808522c2061c95b92d085d3015429c853304524b14077899e8227021436f952f06c2044c0c39407022a1724361899e845314a402a818905d21b3c8c486cd0a52015429d8533084e4cbc35c87cd28ca149488f945523ca143c29c81630dbe13bc31593eb0452267c12e894b0e160da417f90b11b6e0a42213c52900aa1b3428386b90dbe0d841b194070b9249f2174c05502c614ec29c85290a4a109c31291e50a661c2c28785071ec2252c17444278a7601540b185070a6614a429284270d3a26f4a2a81892312259c8f29438884f501c283853b0a521ae402a86df0c561b4c0c489a7084e1e7a4d3d2d1134d26f6a0380550a52484a275c67309d61b4a4d6c0212225253e175894e934f0da493c86c29347065c6ff463d8c7a3e5a4b9cf971c2e065c768496793ae27346b889ca926306447a143b39eda0ecc7e341f183e233e22b8c1971bc109e64b38279034a24c213cce45034638d202ac5330a7240e429d85250a5214e4299805505d209e42b882cb134d15c636f89ad0add0ba64b9903884f3015429985290a4a14ec277917d04523e7c911827880ab015429d85070dbe14e429986b90a1e0ba44bf87a70a5214944d18137215a26f44d642e985d215c24d1c6b90dbe268c7c98db7067526f600f938693771c2c2ed49b39cce3c140d78f388aef15dc7ab42cb859645524bfc97f1ef118c64c788b7034624d44a686311e4526c613c8f351df606c47c349a99bfe387c3188e1684f309e47a581ab1dcd09e60d382788f6f069473c4229939625cc4e787b713a501564d48533045218ac0b486b90dbe0154213833709a908a629c89a90a52141c292853b04510ba66d5939e8453057435c86df02d218ac09a812f16aa4e7c19f89b1003e17042e985c927a2569411480c701520b7449b8915054e2a3453d82e91ae526c635183370da5267e81c8fe90c624102397c99f0e5e06940d18e32935b3fa43188db725e2410249bc93712ee392c0d48ee6935314cc29c853b0a4a14a44d192230add269e9118136934740e44b9899da64a3e7a4bbc1a5034638e2474c8e912ee06940d18e2c92ef39340d78ee88adf15bc7cf496b9e0a50d479c49679dea39540d78f2e929b253479d456f8ade3d5a2b8cf511d9e06447ca42b99f2e3b440c88f52826f25ac09b857112ed0ad64b38f9e85630ad415882b91fa92666a4e8384932f3aec0c88f3a932b3b3c70a81951ea1263e85b8f6c93173be40da8e5893133dfc77a81b11e5d261e7b389871d6d05362c789e8801305340044987832e37e24c1c3132a4525fe70181931e8125f60208f1692e7272c23989c8846f174c11b42b985723ee24b8c169258d25be02280411de525ae09b8ee492cf3a9c74e81931b9925962f0888492c7462c66f8d0919b2064466e49619ba6065c748495f9df23e0c0d88f32856b0ad4158495d832e38424add0c306de0e0a155c5c10ba60aaa02ac05527410636083818c92b3171491544198b7e536a066c41907f5023e04780cc92af2aa41c88ab892ab10dc237487b86d21a32310c87b0c41254e0d88f268e5f390c0d48ee08087010402146219bd21cbc71d81b51db107de1af868c8387070c01481f70c41010e02280431df925160208944915f22bc7ae4951807e38da4a7cf6d1cd206a4783494d9eda068c783494b8f0e39e47c381a91e2907360e684ec928f15641ee4945807e38aa4a0c0312595159606e80e11bdd0a6e14d85649197011c465493f819e24f4023807690f7) (ReplayFast.packedGroup 6 0x238c36343cb8512124434e830b0b72124464d8cc11bda05f421a861d085e018c3f38dc906fe32fc3dc838b0c1a5362144c3cb11da0a245ec8bc70c3a018c1c8848f2b1e2f5a144c69d0e461a6c1858c6702fa0a241c886b121550f2e4768c9302df10d41c8816e80c3018434e83cb0ebf328c65b8bdd0e47123c39143cb87962ecc34e84910b731c8c2dc42d187b20b443b047238d360c2c0be8723292916e65e68c7102fa0a24185869b0b7237aa1e5c49117a60c2c0be8bef1b910186302806107951c8e14485b98d6216e21e5c39111da324c5e38c6707961e44a38447d8d3a37a21ccc0b308fa0e62146c507261a002c264833302560cdc25b86d90d76568c1468d8b26e6151a23ec0c9272a43cc2e385bf0a364d8c8e492d305c21a9c36e8507261a002c264833302560cdc25b86d90d764c3cad18219015a362c9b9892880c305f4030439981660d6628d82bf8d4e0afc9ca40db88e623fa064c0c901b60d645ca8b99292a05f43f387e50fd61dc43bf875322f216245b39263161651f45c4435996d60d64aba8ea086b30e4441940db81920e641ac947b01b50d6664d8cb71bda1fac8bc8358873303241cc826908fa1d7c23e839904d2062c5bf447d873209a423e8b9d18e610b40be872323012e761cc818a96ff51e4633447d873211f46494b6991fe1f9a445d4f5225e4432419c18b171916565a394a518e109562a4908081b709a46388c8302fa124421a859481930b8428d86a70dba0684879850723e237a49e985c10bfa4c3417f83a9001613249ae833302560cdc25b86d90d761084ad18255261e4ff401182190192036c5d4817d1e71036e1c880da8dff3dec70281931e8506367b98e011116064c0c68f3e88471a8c211422b84561684a1d447d82fa170a059c5270165108e5fb86d4841f0e545b441398d6a124409c40b38a52108c059820f187611f46268c5c844b0fac2a584912366541c6fc87e7015e098c8bb822505c511f60be88ed19421844030c4352aea423c030420f8c3a083c23e8c5f18a251bc3f387190f5a20e43f08c610be6168c2ea864d079e311c23893e688fb384c15bd54917d9083e5b78c2b0c3a305ca3787192aee38447068b28816702cc5fc80b3187605f415b8ca1173a10d4391820e856f1ad437f8833172502ce211862b189e374c5bf8c5f18a2185421a946f0fce1c643dc917710721f8463085d508b216cc5fa854b07d6207c87c924908a2090415b80b3292e11f26e9cc4f1ba6384e5ed8c4a9ba7313caab958916ea0e5487a9150989f2dbc0be909706b22dca5b7c17d20c102fe229822b16de3104287883110120bdc05f8dd2884714a421148438c16210a211c423185630a428ccbdb181d108e2118519187519a683f838d0cd2486228ccc1712ca30e2211c4230a323136aa48c4e8a33146465686ffaaea37b228cc6b50c0a1bfc42091230a31108e70984230c0a3744888442388463132709c3910d6a05f49194e11982e30cc705ce2128dd108e35a861122b9070e35d869f09be1664a19842316de116412c81c28dcf0f249f5444ba39605f422585af0a2919ae2488e0b2365112e373882f229205f428a85130b7619ac2254e0d85e64eb2705c71929a537f6a999303221937e621a90f728dd37c634a818e99b7168c01e8cdb0db137be1f5831c9bdb05f48754deb892253fa6f4c2bf27a5358e33d8d62844b089487c495d92ba3e3a3e1c3c102591ab613b86ac8b2b0e348c0447d882216543e1847c9bc747ec6a64de1a6d2350a6edc61d1bab0bcca0a49319d8224c47bd4dcb9f663db22c4c30b0b124a2a030c39100c21c124d4cf031ed252924c7cbf70711239638c883925f1234647288d11bce06446e54019871a006245bc8b7131e064c4d448518d16214206dce0b1fae036c6ea400981aa002205ed0e1017917162e285cd0c99376633a867d0da537567eb8f151cf23fc40048fc29ba701448ab445b88b654426e8c5e12545092649189251d5108fe11f82491f75373633986872622366a510ca211511214642883749b8f50948a0449d822a12726b1c6730d121a1c4334cdb84b208724c4cd63131106d60da8e771e2606bc7a441b5836a39240d88e368367336c0d98f809b8b1074a1b41b399b63cc40d98e569b7b469c324864327c9369e33e867527b61b443258b569b3f0d044ab4d8b884209526bac40508264032161c2c3075935ce36593be9adb3cd472d81b31f0d358e6b181a703463c426b1cf4503563b8a66dccdb1e8e069473a4cdb834e06b472344ab895640024c5ccdb131652e269cc6d90daa1a7c98a42178bf6085a203c413080e40ba0adc14f02b63baa190c32114e50a0e08182828caf10d432b40b989a202e21f7c3ef2976428268bc67d09892f3e35a8a128e0723643814b7d8d261a4434a8bce86430c8452b439d9a2e2b141ce8b7c9a2f0e6cab04d098c0a0c4267fcef91f1e13447cc4cfb8c0a41b267ccabd15820f6455d44ab9ff6134478642d185a212aa5fbc34f17ed33c633a867d0da133a642e86d0878f0f1c8f5489b848e226a1a3c215068d339e94384d484bf03c412f4ce3a896074c8fa44398bee10e266ec5c50b9a194a4b0c9611df1336630c9414836b06cc0da8ee48b3b101c206901c84eb187413a864e8b0b185c2ce858492bf33644af4cdb99b606ac0d48e7699b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c64d40c9996637f4639401380ae1bbc378851b0166149c93a80c904a200bc0e180130c2210d41bf83cb1d421f9c38c87ad108e1124aa4916718fd112604f85f11a5a11241e785d5224a459c66243cb8166015c28d80132a9230621bfc435118e14443f387e50e321f244238b1d07960dfc58c43cb96262c4430886b525623c0c1c58b0104ee18741e5437f823e089647d871d079e17545904013844a004c5fe843106fe2f1c64f8717017e32745c6854d09190dfe2f8809f086235643f387ad1a5a11241e785d5111a3292009cbc51926319435a8491135243c48de8b8b08e21f9c00987370b8a1ef42c685a324ce3252112cb33167e266c5a041c38c5612dc23a84eb091e302c21a85f103862f745f2860d017e08945b341c38e2e0dfc0e18cc886ff1c5c2f8809f086a51bc3f387ad08920f3c1bf44eb886a31f465b8cbf0be2183405f8b99044b0e7c30e822488eb10d458b8b53119e2d3c59d8b590d36047ca3783eb0c1a1f9c3f28c050f7245dc3e484f109e6114440f90f90e3a11d412092b2896f017c5e68c71168e326c6558717086202fc6548b95091b17542d187371b8a17120e1c5d5007a0f3c10088c511f5032637786f10a3649d437083bf0192070c30884350666449461343c5886a18448928cb2866710d43089125066637f46004333966a2c445a48473023e14d476841c38666304c30282ed078a070c6338bb720da047c0b98ebb0a6e510400741c385da086404f8bc7023e070a168c33305a2325c5e48c6d0e2e329a168c60505da0f142468bb705a231a2246c219193a1c5c5e343c59926229c632433396862ccc59e8219167d0b46acc811f23723aea0e1cebb2882373a064c6e1077e070c59480c9091e302c4738c3881930324660428da54e0324247828d11ce302a146c8c3162e2d4c59d8b21023e11cc16841c380be1b845e68c71168e326c08f8717013e51a46548173051a4a7419994a3073e070c31443bf826a04cc68384eb004e0094a1188c886fb02aca9080ac86b30bfc82187c285171f2438e40638be209940314199a6da515205fc5f10a960994307806281374824ab640578a4e14a402b8c3b00ae30a404d80b300ae02fc189941902e6124432b8c14817f015c059809b017e30a435a8491073e09dc0098c15086a1844a3787e70fca1ee4a6c8389293a47a40c18309033230c44418bb0833317cc1e2843b0e6d02fe02b8c2900ae55246568605224a10c4637409b80ae30ec02b8c2900ae53dcac486b509222e4c7818841224646f4637405781660d64009839f096e0c4c8fa94190306146402b8ca316a6026c66680bf0fc2066466440bf862650646518173086a48bc417409b8c0e0bb44d184731905015e1899419030605cc1cf91f50d46004c02b946f0e3220e43f0809b0c3a0e7c0098199164226bc2f780bf06fa334204dc39f23ea4be48bf8b5c80af25d44bc8b4700ae32bc04d871910721f8465481998be612342ea409b89221c8a02bc5ef09220bb48bf8837105e20e441d87710fe645243a88799269a51142dd85b501460a2c88c8639048e026c208805703ce06640a983be896f14642ca8c2b182e51bc38c8839096e20e48358b288b2b02cc1ac851918560e7c60b946f0e3220e43f387b9086a1654a6c86c70b5a18342cd923b17c91656a378719107216e4ab6923b0bc2323a25bd17f162d0d66059866b0a321d7c25b8b5310020d645cf44b78b2a51bc38c8839096e45fc58544b78b2a51bc38c8839096e2ca23afcce301651656651875f168e45fc651875f106e2e543b885948ebf124410d944b195205cc3f0882f22921c8ea228c70896f10d42f79069096e19743f391b28cd714646158bb30cd6305a2dcc96517cd146609c8518896f41a432d90b4891b513c39b4457973e320ca528b5287970fac3dc917708ae538c87c437f8baa30ca1bec60d0449036e06d91bc86b31dc4a528c82866702ac0569293003e01ac484432b8c460b7a146c11f1b9d086635a8d0881b752c4a5240b38a4e018629480610166086406d828d18a2318c62f8c57091a10d475087e70fca1f243d6842f188e0cac63085d5007a0f3c10088fb0e9a2ed49318b3086570f6469688fb16620df45da428d80c20a3215bc6a506562252146c2b717e1036e10c80610166036c6288c4718be315c2398ea10fce1eb43dc80050ec20aec1e7833318c1036e06d828c86670facac591a481b7181434e8435224a314c61f8ea106221f9c35880db001a3162146c6051896229c61e421980c202cc170821918c6316c35a82e10a361a9c36e90f306b247c49e985bf0b82171c2fe8c43051a2cbc4d48b7a843302cc030837f05c2146c35386dd21e6141c1ac91f127a616fc2e085c7261a0a34005830106660cdc9ae84b70db21aec2c6930f17ea568c011821926aa07741cc8c5f20e22de21ccc81f11461fe21bfc2e10a361a9c36e8c5118961ad4879835923e24f4c2df85c10b8e17f461e828d165626a45ba40618a520182031d31f29490186059839900c601849318c1706fe05f4a4a87e70fd61dc43a99179165251f4605437f996e2d3c0be84350922099c5f79180819332dc5a78c7d0922239a031c16f11da303a030c0c900c2018a144c7eb22f21d4c3f2877f0b11018e34e82890ebe0a241e58bd317ce2f3430e842f00c652541bf8be50fce) (q (ReplayFast.packedGroup 6 0x1b5407881670da207c42e9868906e60cdc2c140f18cf619cc36880a703e2184c6cd83cf0b921a1c2e0854f0aa20c1c3a689630cf20d8429a94070a3a040499f801301e24ea43158cb9027e55a428f93b8827f258c339867b0daa1b441308d9b1a020a74729813f137224fc26782c919be35246858d4b088205540e642c999d64e046868d151b36102401a93c3039a08ecad7429d9b3619ec343802b049213b4298844d0ba20b2414e8cdf1a92351c6a58d21088211e214ec02b1b3600d46758d0d081211ec26c87bf04762f8c6b48d230f063592078c5c10e9a19cc33d851d267e1b4436a85c90ca6220a052cced014a357a053c1f1053a029c28392a912e20f12053c29d03e2184c33d85d30d1219cc36a858106e603c4053851b16a916068668580814f19cc33d86d50da20a740f886130b92174c344837301e20cdc29a83891ab6029ca0a95a4853b0a7436dc5331b6d0a7633d85c90b8219cc368829d0202228c9fd95a4853b184c36d80f10a6a174c0f8868906e619cc33d86d50da217242a685c10a9e029c32987cf2b4a02b4a258d4e814f17242e080a701de1fbc14e801b1972263a36dca8d0c2621ec3438d9b079e1b6a441c54d0a9e353c3e7447989a211e21e2d44b00d107c6309867b0b8219cc05983c510ce36dc29a85330da21b544418dcd21e643343d390912092230c07794eb01060ffc91a81f1117e34bc0818d24918717242e985c10ca60a94ad280ac910719cc6db867b0a661b5436882610a6a219c1e28613110620ec9ba8167025e2d5400f80fb118603bca75808319d20ffc45f81f1222e06aa45fcd871a4a22fc6c148c38b92170432995a50151220e43383c50c26378444180ef053a228c1c248838cf619cc6db85330da214d41e285c90b82194c44195a5114704040564895848608f46aa48838a3a36da078c67b0ce61b442a386d5084a098407890cd219e378a43dd3f10a8d0f16309886704ea14cc1e289630cf6170433986d510f643cc824487b92c619cc33d86d516aa0f1213ac2751a99219e0c480b38a4602ca42bc6810e9a1abc2838d628d5f19ec3398971289a1b52309cd9b0cf61a1c34486810ce614dc29d853d23361b54433826102d61abc42b80ed10f64edc3d386130ba234d46d58db11a32368c68184a1089e05f462448578a76466c339867b0daa14dc29e88831b111abe0b585370a7a14ec2e485d30d12170442b888306da0dcc2e286af285e2232441c16b0ce61a1c34486810cf6219c2e485c116aa220c67a942f03de223632995a4910734d467781951a31215e0b580ed253a4edca258853802607ba2ecc6270bb10a6614c93289077007402e812e906703bcac14275960e34d2028c05104e9202e66e951088d311a430d846527ca194a270c4e909c216f20cbcf651d6a065c6fb480183a6484a3fcc6412a9d1fd604495108ac724d42078f1c88db008c2f985631c4e19520c9c1931f3508fe11f891c835b35b40d681a71c950dae370836b1375106620c82a312b243f4110408f8bb611b404747c389d21a32183d0ef1a85061618381848e9b34146a643cb8026495c5518afb07962bf20d5c74d0356254c77642738042006c00f827310b51dce2fb8619288603c4740475f802606221bfc37f1c9d06467c38ec703223d2a0d5c1ab034e3b723a6cf731e16068c79f44018802102c6d0421da1fe469410e802907bd1c8e7378f0b035e3cfa335cffd081e400232bc6a723e247fa31dc06d00e2476a314d59b29ad0736207919719ed06060c081cd2719183e01880351d95183635e850124c117c633b87f48b8b56b41b644b780a212da2dccddd1d36065c79645b59a3a34ec0c88d528b5b1af49ed84ec8b2b171c40541939eaa064c70d454ba34613b228cc0f1288513ce37094bc8493248c1244437852a0a842ed4217842e10da199ce0306663d02278d0351d9e128480f44b784de12dc15344eb9a9e070c24444d38bfa4582124c9250492053c74644b7a4ba437c16c415b82b2056a23cc40f08f2465467b400980123fb201fc041007e38ba1e2d37d1a8500267378f0b00123efa009c5230025083e1c8820e839b13fc24986bd039a060c429437f9c46064471f40138a52004a199c1951d7d0b460b291e2838701b442b40c982ca4e82009c05700264e54059852724ea422c064842f0385032600980b30a4e49d4064939521161b7434e842f24e64f4c2e088c905a20ccc5d740c980264e548458527016649d436e869d085e49cc06485c111920b44199837f078a301c38b8c2e891b1dcc82244759da63e640cb8e1888930b9431d43cb89a648da1acc5f328050a361be899c84a34dc404240138166015c293801304a20b848f8927511a6141c1e7845900164504027835906fa0a341bf83cb184e0bb46ff809f18010f2e24883cb175e301c61791bd04161d343f343cb85da3c1c7ef84d11fc90dfe1bf8b1f0c22229c58c437f96862cfc4d58b32851b2ca460b828d092230aa146c28d06fe2f9c4738bc286ff416c3f89149237a302a146cc8911ce334a128c057002602cc29380c9a6c647c493a86e10d3a394446481c305a210d48f8825101923a843f387ad2a920a34a638bb8851b44346968cc68193184421a91250191094646391b30e32211c1288ed52362047c5884251969a53945a441c3851a32a45e68c71168e) (ReplayFast.packedGroup 6 0x1aec362802f02b608fc6424571a4064ab408491eb0be10a6e14d85290a3a1a847a6829b00ae19e42b881730d9a126430290990a9d15c63508f4d0b8a15c21f6cf4b1f0e39e41f68ec68ae312642b88a0d027e2d422e2c851071615c624c86050e0a210438a92f90a9f28ec4538a5c86d729cc51e8a09145a4f146f8429b800214743508f4d0a9e19e433e86d10d0655142568497093e00042c685c1024653bc4a5921301260624307824904c219f4345848b0b8a126489c85c906d60a6c4a74123849224d478e88cd0fb21ce42e58123259e15c22e5cead1d3e068c74945c9a27227c224cca73147a297c8e391bf0d2a1a4438c8a0914ce20e424c917f13dd171637e86050a6217140b994ef0f0e1c1448b88408b8b24d449b89b11e3a158c3d3846b256a445c2b28043129a0bbc64245c18d9a27244eb89cf237e04fc3f389d90fe61494a3389ca81d3455400080e917490a6e1309287053642c204dcad501362a9a2a7c51d0cf2153c00084970cfa1a0c24586a12a8a1b44256858d0b02154c57f8ad30a4a178c8de8ad90fce1fcca334553a5f220bc8a485528b0313dc0c4929729de0a141b0894a8aa7154c292857ba36646f45644553a37a2b522a7c54f0a390ea637e83a925f1153e33c867d0d061a847a695450da2081c2a74551a5f220bc82394e5027e30022a7c6050dfa125c15284a5061e4a5ca7782850a9b481c4a542a5a5f20a94417904729ca2ac227bc00f0f4e24da252caeb114e2b4a13cd051163902f613c82cb131102b6056944100da02f223cc391141510063838a12875320bc823895707510a9697c882f208e0a921d4c60507521c021e2c9310a0a003a1d4c6b515610cf600086c506790db68849466817b1e9c05580ad05b2008405e431d801e06443d381ac861f003c11bc7a7046d0c1e3b382c98722271a155cad908e62b4a152c3972aa50a763028611148d09d61d78998846f24dc0a19489028908ae1d7836e840f000436584ac83e3000421b94a2835b0e2c0d641cd8bee1a120e0c089289d06ee311822a827f440c8ac86590862198c91c8510825300cc44d41018cea0c3a053c40509ed020e20288ee80f331d48d08c76800f070491a40018db6001c00080790d0214dc6b18082800f029c0038d88814f14dc00040078db6466c00080070cf619cc47c86d4800f466c33d86730daa000405380f30cf619cc0b58ce902021fbc19b8006814f466c33d86730daa029c00080790a9e154c43288fd1a0204a418f8337066a4d7c0f84129800204060b585828107366c2a68082800300046db40f194a6298c1ec8a38800314cc00040a589ce050a02fc1d72669000633d86730daa000409480011b360f3c29a810100f219ec2a685c10a9e19cc368898101e221eca95876904c21f3c0b0834f014a426c8da805f1b06361c6878d252b0223ba080c67b0ce61b5408080010253059c078c47100f219ec2a685c10a9e19cc36889810b1a1da413087cf21362154440893b10ee21b443586b707d610b418e408390fa21d41ec886a80bf10046cd40018cf619cc00086d4805736ec9ae400180be36242e0805f24e603c4848802b0556366c1e780790a9a147424f8d811b0a33946ab8083146a278410380008107350c0ac8d86805719ec33986d1027e02b407881670cf619cc368813f1ab645a418f85c100be49cc84880a70ba609fc1528083025243343d383c725e64b5c11b87ab0055020e9ba802b8056020c6b087431ad504fe2e485c101de2232078c007233617242a685c10a9e0404403813f0af6194c07887ce827f017c3438d9b079e19e434490af037504066a88d9b134236ca041cd270105029e6cd8409081636a202fc67b0ce61b54053805e800f366c6d9840b00f2366c6d98dad1a36001c679405f8d0e366c1e786790ce619ec36a813f0da216342a380790b9215342e0829d069e0734294805f0a3a04041bc8505275218ac65c82c905ee0ea41078274859321f443584d710e90736339867b0daa0a741a7813f0da217242e082c902020de428293a9109e062465c82f71256501c6cf81cc85931a1c6cd83cf0cf214742a3429d827e56843438d9b079e19e40dd42759b360f3c6c98d8f1b2212944128d44837701e46cd8035079e15346d990bd1aa2358468d840b02aa27f44398a4f03760824642413f8ce619ec36a86d100f217242a685c10a9e194c3e783ff11fa340409f831f066e0cd48b481f08477326465e8cb503ea2b8a0f8cd9b079e36cc85e8dad1aee346c0aa80e3112a25020e6c0791b36364c6888e7d1a6104fe2e485c10ca619ec33986d111061b5207cd25713a903c647e83ff00f2366c1e78db3217a369468d88ef1a51029e33d86730da209845d140a590560e22041cd4b029e348203cc613014e01e4299885704e901e605381f10c2619ec2e485d30d1217042a785530aa219cc36886d501e2059c848813f0d5e041c9cc883f10ae127c1b685c5055614d491a935f1292061c49e807901064ea43158cb905ee4d1429093b91a86366c6c38159081633f46cd8035190a13ec3ee87a5014a359c11d8d5c814b366c1e7882508f63664220844f19ad020e67e893d2122366c01a85c90a9a17042a7865301f21f3c04183ff014a351c6a58d411a423d6c27b40a59ade22546938d9b006a172c642872d014a36a209fc6730cf6))) (q (q (ReplayFast.packedGroup 6 0x9c4740808f1bca53ac90989b684eb06ac3f08ba103ea2e6a139c1ab0fc230420d5c82f2292153a02cc51d00b200ac35083810356124c35e938d1f62064c14941ab83561a8462085d504e629cc6678a3b14ca29ac52e8a2b092210c42f4860b0a221f9c38c950b0e4e27cc6ed89ec84e706ac3508c410baa062ea86818b0dd620bc823907f22ce16dc5fa41ab80020e0435081ab09261af49c693331f6106ae50d85d50356149ca8686a11882062c375882f208e459c52c95491489085e44f913b148906ae3508c410baa0636a86818b0dd61c54420916713a6506c52c418b947a299c69e8a5e80b3045c02c415d8be61942095d5710183488400b409b95da2bfc248809a812705dc04940ad83c23c3a049c515201610c4640405980560e0402c86bd0a3a250caa286a1092601d60c9938c80b31474000802b00ea062405683810a62186c02c85f711523754234944301262bfc5758ac5073a062a049c3ad068218840ae88d080b317541c2809301822bfc5528ad315e62a0c562839100b103061b483ab0355024e1818145075606ac57f8aeb158a2d440c540758a3a000401583810a6201d42fb82730126512c17a409381260c0c0c34075805614c403a829b0127186c3508c41265e447c04990bf0cf219f424b883d128653bc9dc951081271b6470793b9020e53bc4aa4075805614c4056838106060c4c0a28075240603040498aeb15062a4c24880db15a5030630d86a118820e0413b818d042e1b6470780c10b4e04ac17b8cdc842f1a84620834f066e19e433e8495128633a49dc843c818300041c086d91c1e1fe409580c110b9024e00083af04ea18842e38468812307840bb8f0e80eb0c0c298861b06261a846208173223e024c0c39297011654449dc83f90db2250c32a806f00ea19f417e867901220cdc1c5836f08ae324464082171915115e0f08de486df2bfc57c821715d502b6056851c853700041c4838102e2480c2b885f111e2070cac1418d80021e9c41980ab0caa26b416e41718b9e1f4ca4e40ad80560a6c0b88383031214c41c083ab06d206ac05680010c3617dc4548dd504e6510c510818c86d305743ce867882e314c4181814502e202b60c480ac82e317dc45488b908fe2fdc0958170815b0eac1c281ab06d202b437f4369875628847fa42f58002186c1c085f7039a09c421c8dd5075e09ec1b7885b107a172a14dc02b0d42310429885d505360bd460585c511b22ad482a871b15990bd62ea861b22060bd46ea83890ba23fe47ff870308820e2c0568e04853714c430d86a118820c0c189829b06d202441c590f50e06302a1b4c145075e43d41b48ad115aa157c566436986d2160214dc3130a62186c2f6910308ae02441c587030dd60a6c417865d229246f222bd10308620ebc8fa9271106e20bc3b89149237e14548de845702ee198c7818a908ba30a6c34a869117c10bd62ea82f48b97041c33c45c58d2a1a445dd42f585ea171434a869111622f822e2c29b116237c48e3817715610bd617a86950d222d945f08bd511b62a7a17ac29b0bda471c0c786ed02ee20bc57390472275024613b827b06ea061ca77809105c60bd4119429ba38e0a6c0c745638c0a45bc97c454f82ee402cab885150862319a24cc177201655c428a843118e2147c64144779e563cbc2208dd688372bfc30284a486d305741b443dda9d222621d4c695238d0da64a589b105df041ca7742bb82ee237a14dc17715d900ae01580b1053628e453785270a52291c8968a708537045c05842178c161c920add25715f900ae28e829b096a038c015815b0a4612d407186cd0a4e085c302854f046f44ac09f8a2e842f127c52f8a73147a292c8df91c708e61f9c348935d206e408478d87b907ba0aea0adc51d053612d4071802b022f148c02b40e38d421b7c35c9253032612a2015c51d053612d435080e3022e133c33886bd1f62064c2ee8d531b5e34ec070875b005634aa08bc4990c0a15442a740e38a3a0a6c25a86a1093e038c26786710d7a3ec40b3815b0312064c6da8d531b3a36bc69d84091b1a045c3d88d2a83cf11cc69941938002059c8fc8d7282b7000437085bd23c5038e14d80e3031205741d589b1157218141d484a481c71474350829b096a14c40ae849f046e038c083809329de30ec0b9815b12962b5491f92f882b7000488f932f020e4b0c35086e10716484c1d783690c4e1e6c346939d0d7601d420d82330db20b741a4880305ca4fe43648d9715e9038e07194c315fd038e0ae92f9106e20bc3f9914901c626c456a91bf15d9038e00085710dc214c41d7835f0d1a1aec017815b01c616342d586d9066e2e8c26a863b116d056e3018ccb237e3232071c0010dc21a3435d86270bc215c40ae86350c66446417280e305de158ca258c0b042e11dc013802502b618c47d0903f1156079c642415b800235cc9dc91130bb2010c3d3819302b6321210bd1eb042e1b622b1cb53237e2cea10bc389025a138c10b90fc846f000435084b50dc214c40ae849f0c0a08dc083932f223e4a5c04994ef127a000c15284a5129618f490983af06d2400c3cd868d081e4e7435d8075083600bc1198667166e09046428159029e3bea11bc0010c0a1a8425a86e10a62057424f8571054a129449b89b11e3a158c49a823708d60ebc1af856505aa1ff434680430c62) (ReplayFast.packedGroup 6 0x18641dd87ed0b660e2c317950d120a2fdc740881904ce1e8c1aa86910f1a290ca548a6081370c24294818924a6163424f809b145248944ea409b82461702002c001005612cc04386df00860f3c35c92530a4a12a48c485290b9216f46bd858d0842116418c8317000a03e430c87fb0fda070c1af83672746032c50785db0ff217dc40c82e70fb5001630485c1141e02d404d80051465026e05a800503ea28da002c42d000a11cc3d487b308a9021e043851c812700145374087810e00ac021809b0a3e148c0498381015602f451d8a4901c629ba05ec3810179038e2398dae817b038c51c86cd046d02ae0c48a3d145a292c9e281e714e1026e0218a1b0056010c25f8087017a026c62081710a4e02aa0b8c531059e062a04dc4c1013602f2071c13f01f1026e071849f0136149caac83ab20223b1c7c390151e964b9c416848281c70624293809a817b29cc05dca3d0bda297c98391be810f021c02185270a46286c50e80ab815628ccaa48a2e815744b4507409b853a026c2d785e1224a296a04dd12b046e291a043c02b0086286c25f84b30dc2024c0478a1d0aa203e462082cf0319018e2e385cf0c99010e28e80430a52010c290806280f70d14a0e40638056010c05d800100c600ac25f84b30982010c04380ab01361c242de807a81370eec043c5250982021c187809b0571021e25f84b30982044c000932f0d72494c2549189280e16f44df83db19ce4fbc0438b09130d02ae00086190dbe1dcc9fd883308da02aa031c02b0086018c05dc1890a4a130418780010dbe003c49881c1070a10dc38586251442064203dc0010e1201ea031c0010056010c25f84b309821b7c1e786b9095216f46bd93350636070c03180010d7216f436f86190776560c03dc11303ee23c2031c5810a4a2aac55680b1000a1ea43d69149106e55b48df8a9c80b3027c45d404380c600ac021805900f5024e25984bf011e14c203dc51d022e127c26084b3097e16d400783c5011e1e9c1d5853107da4f846cf405980c6045c02c802b0126147437084b3097e01ea049c0930a39026e1558afa81271b8408b84b3097e023c05d8afd15fe2bb4248855280c7010c015809b00c6010c015851d0dc2045c26080930a3e05c40078931078a02ac0e0846d03e1024e2988093001d018e021802b00c6026e1c289310dfe1304034406380860164015851d022e1b8426084b3097e023c05d83c515fa2a1417685728087045c02c802b0a3a12cc25f85dd0312010c031807b811e14c416781cc80c7045c88f81890bba147425f84b3098205cc047807b1afa086c03183ca80f70a141bb80bb0135010e08b911f265e06242ee802b0a3a12fc25984c100b2458403d862b022e023c620802f0a62450c850844d059e092498783e10db20ffc9af804312e6109c0cb85650482136205dc0b1054a106a03dd161022e17740478531050a0e24000921306ca450c8b0932f0bba0c4c2de86b10d76428403d80bb0c4e02f436c834d26be507a05ec00111e635cc26540bb8f764574252407b95aa2a1414b8aec80c71b84047841b0aa2026a02cc51d0342018c0c480590056130425984bf00f5024e000861b0f4e4fec41983ef0ad901ee00081a10702023c62085312142186c167807b0bee11fc234846e80f70e1407188f1015e1fd405540638a3a02f401584bf0966130424f86e100b206841e78c41011e42840178531089a0b3c0e6806303c20e5c7c581cf072e07840d081770126511cab98f311e5e3ca43f581550e9613ec1d7875503361f5c15781b700f6037405d41cfa1423e2c997911f2286458498783e1049225bc36c865508b601cc9af821f039e3d7c6f38e071efe03746424063992233542f48062817b00ac25f84b30dc20684047802b098202f40d085310456016205ec1e1034202f20e6c5f7039a11fc88f83e084570b3c24c871910721f8461941cd9bb60734a25822a80b301640d081d98312530a02cc02b00b2147437081a1096612fc04784c103c2068461d80bd872e0c3c7c388011ef5018e6488b5f093210c4031408f8002147c35e8fb1052612b41e184ec80c7027c88540598056018c0d0808f03120162047c00103c2068437092571ef6147425984bf011e13dc18e830f06be1f0a047d2f9105e45240f08f7b02e649141cb849880c700ac260851c80b30eac18e402b80c6286c0318059005614a4290808f139e27248df87191072175437289d0811f018c506806300b200ac28e85250a5214841dd85d50d42494c254808f1882163499a848b092e02f41c591bd0e3220e41d38ddb103224cc3728a26817b1ae41dd91890b9202f43f391bc817b000430c86df0ef2283c89088190bee33643b98e8103b212bc05e406380c60164015851d0a4a14a429086a124a612a40478c410b1a4cd424b84b50b022bac56c839915f106ae0148021087502f605e872f016a11046e08dbf0346370a089c0010dbe044a071c8f10f4e0dfa031c0590056147429285290c32148436f85d50d42494c2548c410b1a169c103808f0916125c25a858101c6018c5668ac91c162b3a071c18912620f14a0a8384818303042a740638baa0eec29285290a42462403180e30fc22aca071c82f229215ea047c0e30cf1018e00085ed0c321b7c0f08273085a09d405a861503561bb43f0865b00c62c842fb8cd90ee6)) (q (ReplayFast.packedGroup 6 0x28c4218922d0fc5080e51e8a57290a5452100c20113b227344e484fd138d08060bd817f04021f8c1cd878f118228c44f28431245a41ca100ca3d14ae13344f7417b945a287c51187671ab21c64423815ba276056a05fc51b03b205ec05f92630402080c0be821315320a2492a421382fa498ca3887e50fd61c643bf875322f2211c1c8947b0b120d5c54386652a0653f454d42038402123c54b82030fca0f72101c7c911f60f3c2ea8cf8817f062410080bf157629ec0be92550722277a05fc201017e55d4a3840bf8402123c05f82030fce0f72101c5f50d461bd453c86dd0f5a1dc402c94a5079e33e454594630c3a0cfc18c800e84032af4565817d086255d428a40bf94f22a5c38b8ac10d36047c04f848f237a1f9c3f287eb0f5a1dc43bf875300b20c341e780be82f72b1c15d8ae515aa512420d8ae505762b54a2487eb22f21d4c3f38771158e51f4542415b8d562fd2008c3cb010e146c0ad801104ae4d04508817b1392270c4e08d590fce1ef425e817913a105ee12b8a11091e4d040bd89e113f217d43558179146e28d41cb86b3227619b44228a2f0f7a54c4398417b84ae4d046ac87e70e321ef442386ab02f205ec10084bd03162982100c18b13d105ee0c58a0282f3168c01e8cdb0db2084c6a7821c8023021c1e5815b073a0044555848f268202ac38c88470d56218c0c58bbc8023056c12b934107da004205fd463056e08041db828680230894355802f017e027c08f946902f605e438b869b0862123c3158d5921e230143f387e50fd6103c3d691770efe1d4c02c857d04060c341e783d10022056407085d50e221f143ef8aef0e6611ec27c80db0c1602dc45940bf88622a8405f8a870c3a10c42478d5921e21f9c23887ad06b234b454f4225891e29d408f8d590fca1f2411243ed891e095c9a0817701561fac3a99051091e02ac38c88470d56218c0c58b12873b0f2c28d839d15960e5c56581770d5631dc305913b0e4a210463991230a3e0fb21cec3cb04ae146c557843102ee145438c88470fd61d4c355905103162d2a0adc51b02b628720b7d11f265e508a0adc2572682056c5728ad5154e2a1438b8af5059e17ac298415b82b602b4605415b87f231f2043c3cb02b6021c0b783070796271428d839d14a628e45149485099a281493189ea873b554c4209123073a05fc67d92552ae2293428f8a3e873b287c6ac8a2285530784a59416f8162021c154816f03120e741c8817d06d10e7630281890a362aec10c8abf16c218342c6839d012e1afc5608599144a2fd20b7c51b15c22af4302839102fa1c940b78add0a3e2b5a154c3972999021e28d8087145a28f44ec8a57290a1334a8a40878a3606241548c47010e2b52154c2a915ca2bf456382bb088e51c4542841b8512498c55342a983120aec1549263083651243f587532afe2eca20dc1e118ae0e3c94442a983c20aa4a2487eb0ea6411459442a983c2315c5a7838f239d056e0ad83cb0552283428d89c5072e1a7420d8719108e44ecaa98a5314d21aec00692830da1106e6ac8a10855328740adc3cb02b6095c1548c0a84af0dec12b42a988360aa4555441b8a3610dc939851b083510de1bc92ed0685056e0ad83cb086e0f2c1bd86ef06f20aa421c80b10c0a10f424791bd06221f9433286b10efe1b5400683492af22a7a21ec605091e46f418887e70d621acc3f986d10b1a16646f98a7e8873146c55742a982ee0e5c0f0924484af4bb42fe8271241a4e243c4806d04ae0aa21a1d08b068510de845851b24ea49cc04d841b8b8e4a8449884d30509056e1e5851b0836056a1a1c3432521106e2f1927507f235643f387ad0ee2106c1bc80ad150a2a9c176809f0e2e246c1438af5079e109e1009462883749d41fc908b013602b4a8f8a84815b35643f587532afe05dc0568b1687f32b940488b4e87df05dc47043ed98ca048c56543dba23e4faa1e5c53500090f0e5628ad315c62a944568af2875b1adc6f7408783c2021a1cec00f16aa1bfa1ccc6ad03ed0b5e8e182d705a50dfea728a1286df03ac8eb436987563d2a000c00109c10d9e00092e886cb000428c435f80021dca1aac00109e5032600080c885a3000416843478002478a1a0c0011ae50b0e00082c2867700046de432f80020d1a12fc00104bd0c76000843886370004a2143198002528a169c00105a50c3e00088c8824f00040934309800212b2148c00105210c0e000857885fb0004ac142f78002517a17ac0010e6d0b1600093ec85730004a6242ab80024fda046c00101190a9600085bc8537000422e429780020b1213ac001274109ce00092d0846f000419d422b80020cba10fc001273d07de000934e83eb000493541f180024bba0f3c0010d85073e00088dc839b000486941c1800213920dbc0011ec5065e00084ae832300042ed418d80021a320c5c397227505c635e8422824705dcab841138bde17b459d40f9a4f6044a071c3970d66210a05ec10d09d902ae0bb851281370c4c90192ed0685024e8b68c56810f4f1479a404382ee0b32015c17724aa402c65b40058a3a021c2908005005612fc0438043079e494c292858d0a52026c51d8a5d1456275c0bf8a4903ea402c53587e718821eb4049409b8002021c25486df005612fc29484ad0d7235ec184852508b2494c210858d000a12cc26080430136) (ReplayFast.packedGroup 6 0xa6204ac5a70b5221749c9942f01ce33742ca8094817b01d428e85eb0b4e0f9c15d85a90a0209f42a380bd058a057c9c98914817b0aec280852325da147c2d3859b0d7a126c05e830c858b0aec03a851d0a0209f42a3851f0b4e166c35e802307ee13b42b585ad0d160404425884d057b0af40e1427d8a464bb4280851f0576169c2d4859b0d7a0e04243864b0c8a18fc211831b08320b64011801f04fa0b141fb83730d1617c43ea84ec85b3140403a851d0a3e0aec2d3859b0d7a126c29180bd061a14f44bf864b00ea14742f5852105b20c82186c5010a3e0aec2d385a90b36148435e8547299e0c3407988290d5a4a9205ed11f030e0fdc05e430d8b2a0dcc1b89053075e1f4c0bd42d98a460aec24d85010a3e169c2cd858d0d7a0e04243853d018e0b2427683f72ab2447c4da813713a50b261038fee80eb1af428083810d425514249808f09261a8435e8074811f148c04742bb9226140429085eb0b1a136c16480490d7a0134276848b0b360aec1c591bd0fce1c643de8847227626148b289a485770aec2f5858d09b6148c16c8049008e309216cc897113a135c45042bb8a02012402685ad0a460aea164c9691326135c4d742bb80b642ea10bc21714390a660af93db0a050016002854681df03bc14c42b994ba27c45398a4909220e5444442b78a020152154c45f27b10056a30852100290a760c4893685133e3429e887f0c990a1629b8533079509e60f88144849f1af415240a3849e028a131cea121da1d820abc2ed1631028e30285e504ce1dbc176907301460ee431c83bd048a10440ab8432813749d499f83790bf24e54a08809a844f003c2a342258d7a1a84249818c842b0854008421d9446293c4fe94e113c9084e16c82018f260802107c01301664d0408b420382fa3d5a100c20f16e507669e282bb145905ee2ca82dc82f314cc007413194e2296c8498a528257003c28386e30a3904666ed82ab234e461207cc6a30019030e2c6946681834524750916d187902fe331915a810f014c6ac403782fe1a4c18586ed006e20bc2dd925880a71c64423955280231af424d82a4801f003c29483cb001e004404380530a36287429386ab0a4602fc505848f11b20e443368a2f148a182c8f040bf944628fc5288a4d07221acc248866c810f0f2c02980110a364d0493a8179142228344ee8d590fce1ef44fa8059897a2852029c011001e0f2c506851b143a148c2938bcf053a0c445084011801e0044059402d85d62402008c00f00260f2c1bc94112682146c93a929121160bfc4c183271fde04c4142400f801e28340078011079600b404380530a36273434e86b90fda089c4e840538796003c28d805301f22842029c00f0796004401680870a36288c02986b90fda089c513400f87961b74008802d010e17d409581890a3601640078abb02fa148456686dd0bea04ac34e86ab0d7214943688445067a2b4496e8ac907d616e2007c0bf22da1d2c9808119001d02fe2908c3f0d3a1aac35c85250da22fd40618c3c80b30f2c36e8011005a021c2fa812b0312146c060817d00b251c43f387eb05121dc43a9917928fa02fca3887eb22f21d4c3f387ad02fa10c42fa86190dba0784980916b1e62128413185b11e56110c0c88471286e10843c540598a362abc8b6874b05521bbc0f0817d071e3ca428d827924c60162060c0c102f61a7435c87ed044e2b020bdc5f50c32146c0bb81e10a6a1fb4a6584768183148428d8abd02ee07847878b2d0a6a14946ed8c4901822dda095c61906be4fea043c087141a021c28d812b13aa146c4e684310a421a7435c8525139e272c113860708e651bc5b489d08257284450580f9a90a13344ee926313e9021e0c4808729862aaa043c51b03b22abc043817d28e21f9c3f582890ee21d4c8bc947d017f29dc9318a94810f07645544059874e430492d851b088a353c29a943708ed00b602c89c500b228341e5851b0022095c21b802d00b203e44f88a11010e277413282e711aa1fb450a408793b635643f385250ef244844fd40598796004412b852101f2146c02c8087025605ec5554087951e2b2c53e8add0922036a02cc52104ae10dc0bb81e100b2021c7878bab2afe1d2c8a4900b1801021e0bb80870fd651248058b34810f1d4cabf8b0c80b307840bb80871e1e2ffa016c02d138a00b428d8a1101f227c405f805881f3206c94786f1223e14949f582b8817f0b9c12b82ff0a3610dc34e86b90a4a111436881c30b06032c0b08521126e03e41a9405984ae27ac4f08059231227c202cc52510de278a016c51b04ae10dc01680bf02562aac04f8059023e51a40b9928f02f735643f38771294a2a2202ccaa305da01643f38d5880b3027c21887ad0ee201646968287079e109c54f412b84ae29da05fcae1159629f4292918915ae222c547402d8a36095c21b8177025607840168f0f017e55fc3a591491d42402c5fe852b180102fe5df85e505da14948c48bb705fe02fc5b1402d84ae2c640bb8257086e51243f587532afe2c542929189161e2c04239802c825705dc28d825703c2021c7878c790bca0bb4292918918ca0bfc5c180bf9a7e5032043c1770a4a462459e812b160900461e58087002202fc28d820104fe05ec4ec89cd13920b246ac8719108e1aac89d89d282f705ec0bf82030426480492a421382fe)))) (q (q (q (ReplayFast.packedGroup 6 0xe44051911880fb19bc68b40459fd200fe06c80451e0e0124277803e809b04340dc9210808b3fa402285351fc501160708fe5081e01f473480b9018e3db40228fe9001e013441d8fdf093e1344201896c81c314cc7f4407d8f4e011c05c80c71fd237fc03e80e31b9501f602380b9018e3db4070814b008a3fa40f487570eb21d04395807d27663f6c26093b51fbe031c7b680451fd20bbc2998f3b05063f9203ec0c71fd201f479d80e3a756003a05cc0c71eda03840a580451d7602e440881e90eae1d049c140b99fd202e406cc5331fc902e675d80c71eda03840228fe909de103c3d3800f1cd201347ef89110171031e29b8fe8808b0774022894d045220047e840458342044c7f280fb099e139c7ef92351d7600c406c8405008a038c06393c281b3038406c80d31fc637fc7438e68818f044c07d84e9018e3f1c11f824d121e3fac2b386d4818f031c95740fb818e06840a240c7822606840ee8027003e03ec082810d0ae63cec0d281a71cd23f5c08080c708ca11ac7f18fdf008a044499a81431d763f94039806b018a0b5411f937f093e0f7ca9441119fca103c0828ebb01f6009c6bc84cf09d21cfc0f8849f2a521a7c1f240c7821a3cec0d28e6903ba04142b98ebb0222043c07d801f004e044c7f281a11af2031c037806b01d63f8c2078143099e13a439f849f2a521dd41f14113834212c2080c0cf01c2031c2328fe281c7052c0a88f07246a3aea060c0270cad02962f78590812b121c740402b805614a40099539147900ae015953900ee149404a859117f902562f38c0280f304dc1b0943880ef186435c8075a2e614e41ac402b893e00e4a9c8c0115aa00ac2ea85a3059e4ed463885b30b22323408983eb0d8e55345c4402b893e32243f0882f229200ac51e40398a0200e436c80750a4614f40b5942f0ca901d628080390d7a19c433a8939044e01dc28f807500720a4c03c85ed2a7244ac606407980722d842f58c310a46121c28f80390a021af42f58b6105261b6433886750d4601d403b8471296a14d406080950d8e032c29083af072e133c1c08c1500f201141f493cb0ad600bc0b08127124e067c11c81b3115e35d40ac81e5278502569a580a50129030601c852316c22ada052c079014a492a04ac095168902960b09087027a249c00f90a7056a286a04acbcb09ea326203cc4310c2211443da91231ab2307a03bc5230a3e01d428086bd007219c433a89390d1e0a4c5b085eb0a42003c2a3847100ee330c66a8263196101dea9c8ae52aca063a03ac03905262d842f5852100ea322463e8c910bce040203ac5010d7a00e4338867512721a8c34786770db20a4c5b085eb0a420e0403a851f00f21954acd8485090e003c291807709da038c04a83af0196252a04ad59b0caa18743638095219e029422980c106de4ad44af40c1a30624dc90393cd28aa50e44e440a58552008c01480c7253d025612981bb05ba0aa4011835c80ef058409380a5027a249c9d78585003e01dc0638375075e1f4c16e407980ea140435e80390ce219d449c86d916c2097403c816110aa001203cc0390ce219d428086bd0a4613b417280750a3e0a4c5b085eb0702025422983f100f2431c060833b03fa07dc373862101c72b4c39d8aca8183140435e80390ce219d449c86d906921a8c5b085eb0a8e4d1c09585f70582321c5e08781167101e601c86710cea1af428084ed0a3e24e433b86d916c20e04002825d090e01e435686e708760dd401090d6812b00e433886750a021af429184ed0db2097403a851f0d461a3c1498b610bd60e0403b8095082e01e204ac0390ce219d435e850112722d840024079890e0e6203bc077199e322c63d8ad31782311424786b30c16208203bc07715960e5c03c40778dd220bc8a480c11d422b2203ac0390ce21a8c28086d902d6135401c853d0ca900e615d850100ee00e460480750a3e025401c85230b3605c45ed8c6b01c62b220b8cbdb18c9025629080390bd6322404a8c910bce01d463e81018a3e164463840958576140403b40398576140401c80779ca200fe29b800e8073148c03a82bb0b36169c2d485eb0d7a14041c0851d0a3e00e401f80950a8e01dc323864101e61ab4a1781910202057c2a540778a3a169c1f385a90b36165403b80ed1229051e2f680bd96fa1bb203bc6bd00ee108c85d815f071216b42fb83f7004600a40548d1e812b01d428e803f0a02147c15d85a70b5217ac35e8381090e192c322863f08460c6c1c48271036e0a9c0d58220807f148c15d85a70d7a14041c183850d4605c42fb86d500d6121c17d83350a8e165485482a6807301d428e85010a3e148c2f585a707ce0aec2cd802f0a421af42678381017a062404a821d0a8e533c01f86470c8203cca17831b0202057c27691a3058600e40da8956807f00fc0768ff729563ff201fc5950b4e16a403b8423217602a40a3815f101a53540ba9317123e00fc800866b2785087605e850105760254291818900ea147428f85a70b1a17ac29086bd070211c4243864b0a7a108c06380a912fe0dac1648307026e0f0c39d89cc812b007c0108523031201d428e85eb0b4e0f9c15d85a90b1a148435e850107020254243864b0c8a18fc29e8423063625fc110813306d60a8c183958104390256280851f0b36169c01183f70a460aec2a3809502d6) (ReplayFast.packedGroup 6 0x95c648923b107202663a8957e806f28f40098ad502ee31f408f8c47031200dc64886dd0c561a741878e9e8127135c610402d81821a640f98bff0bd200b466186ed105e452452b801323322b92016c1f317fe03040168a5700262b9462b817d061617a44c689910d32024c0f0838f0fe21d2c9b7855b0aba066c08e811b07aa0f4c1028209013202720f9c0c109ae323c51e801315aa00ac648957f0e9e1d2c8b687bd188e499c12b8b3a818303045e141d3891e0f6438e8155094503062f48bd307b210c4483890b0a92356426b8ec32a761f9c3f287190b1a091c20987ad0f9220e422192850e3a11c406e81550e3e4294060914b0c5a18045f381d30fc22fa20e9c5f50c9903060f982810419024624f8091284e1bec35385070dba074c1688165025a19f406041d3893e02440ddd4270a0e47c46e34091805a0b8404840dba522004a048c02d2522004c048837b13ba4a4406d81bb07820e7c11f837b05da0114821812d057506ee06d837b2522004c06389dc81b74a440098a1881234e54016c03f252200b406d81bb007e0de40489411172e0e540b981d30b8632ca0e9c379064e060ca088b97072a085417f8b4d05ce074c7e441bb807e0de4217803f005a3304931826281b74d0401f4091807e4d040168090807f00b401f80db01232b8493a8b4d14a602445ff40db8026294a01fd2750d5600fc01c80db14222ffc0dd820ba33246f42488adc83771fac38c8753108e459c5a58adf013e07840bb819a81b7004c508403f807e295c0098ae503c205dc93a8b4f1e1e31f201fc02d231249d42908bff007e02fe0808e50807f294c5a68b972452036a016d275007e4624016403f8416306c61081bb0c562ffc5088013017e00fa0ddc285041606ec65d420b845a0a745a7820b06f231f45a78a5713064172105c2ed17a6082c5ff8a570026027c572828703c205dc246429d84c60332016c62b00590336315852506a20adc00781270226353c0664263a1a20e8c21b422d8aaa18ac36e869d17fe06ec187822d017f10c430282ed13ca004c53e8397059205dc05f422d8c56011482194411422004ca1781bd820253020ddc6050dfa18ac1bc809b086e0d0c86886a92522260c17f8025071606f40b9800f0e4a140425c89a7130e29320aec5a302b903360e18583091205ac2a3400b8992002c26340158a4a0052039c26300e608c200ac0cd17ea06ec35c83a50dbe148400a86a10a0e494c28482791882166407c81790a8e08b4aa88abf15822b0c0228d3d05da2b14a9b8a7881f3141caa286a10a6e14f40b581a7122a002c07c422d82f2151c24480eb0539005631286b9074a1c340668bf50376148436f82f905f60b0c34f88eb0b32137c116827905aa1b4400a853b126d0b0e17c82fb05861a3c17282f085871ae483782c30a7614dc29e8445122a03b485d42c38d7241bc36f8279045a05e416189150a72310422284892aa2070c07582f7126d0b0e96082c3126d0bee562953915790bde24e82f7031a08ac2ff93a505450be635c870d0dbe1a741a886ab045a09e40bc91f10dee41bc17c83b5091214e407584451746530414e89c485f3151c48a80550f4e484c49b8ac2819b03342908bf085e3312c62e8c530bda1642066c0cd0d1e1a74172d1c717f103365f684cf0d7215d406683eb0d6e240c81984ef0a6e003a16ec1772015031e31582ed018d0b66881941a8593246441342c58a0e4aa2161c27329a10b0631382f08577141c8f7402d805a031a156d51b0a8d0aa60bf830b09ba4d3214cc2eb018d0a4e2e785c701d6073a144ca3114761644517428586f2422a006c525001903e60c98300801b27240068521139d00364e580f90b1a00344eb85ed238e46fc34887e713a21fcc03b946713a9044629b812a81f3494c07c811113a903e64e6800d13ae1bf435c80770056274407c89c8801b00344ea82e1139a27243b689d104c304048f8400d850a17e400689cd272a146c283862b0a4a494c254835104c2151c212951b2b26371a142d0f302232734006c00d0a4a272a006c00d1ae2275a006c52100aa1ae41a8869d1392003c00691f113a1006e00d81108203006c080400580360012141c01b051109f600d82848023006c0084179803605e210ac01b0429003e00d800e8257006c09542638036108a0f5c01b03d508fe00d88508473006c1e34231803633a2114c01b17ed089e00d82f8843b006c45c41f180360c120f4c01b087d075e00d885c8373006c42c41b3803621520d5c01b0629069e00d9392833f006c15641918036126a0bdc01b106905d600d883082e3006c411416f8036203a02ec01b1011016e867801b90c2006c02d8013022e02cc0e990d080b7252400dc01b112221840098117252202ca023c53b1339007615a945506c2262a00dc05b003600740d08187008d016e02e805b0e9101861d1806082b318144cb4151908a4ac2024c61d02f5011e0248047126d052e0eb8308827b0adc093c6b924c1044e35c9276821b02d408641118d460c540c6410da29e118c303842d08e61152066c0cd25ba1b42082c869237d040629b817881f710d40bf916d071e20bc82b94ed0f1e1974a02403f8bf21a9436e91f121e600fc1df816f208650bc1e240e3872e2fea070cf870f6e3d2a06cc2310de5031e17f8044817313fc02a40a38c0a)) (q (ReplayFast.packedGroup 6 0x37635186f30b7e1aa41bc92d30dba0adca03852506a204f408985470a52026c006832d069e052c1a08da703d206240ab80dc83234c54a5a86548197032c30d81ce830317b46fd40738d4601ca0b2c6df06bd0566aa18d38829b001c4b340618a5e01820a4c02d15e9006e0d5801b03ea0cbc0c840078f4e3d5c0038928828f119c16982930535001e003808501ce05940e34007800e406208ec17d1179001e042892901f2047418f833f066e3edc0038f211fe6091408181b10e8d04760b280e710a5046e6fa81951d65039614d80e4821b070c0f740f98202401a061c61d052e193a057c3672791028e0a48031008210144bd408f815e023c07c809b0146283c30385e314e6295c349910f239a04749cd8a67106e16344f787ad0d822482047c101015e03e450780a30186141c3508531092624b404786e10bba076469b40c38a0e1a842f1852314be46fc3f387ad0fe64f8c1e784c5018633c207cca0f013644b450d40af823602bc92940b9839a47aa057c5e3141e1634a33810d023602e404d86070146148440987b3102a448c40b90fb0b1a1a8435c86df085a297440f8a6b0b32167c2d0845108aa0fa40578529001a09e407c85a512ee4d3208dc09b0a3a046a08ec5e306da473208dc09b021a1ae452a86df141e028c15b86070bc618ac81c951b043e53241e794b527c61a7c3d786d1103a4cc2086ca0f0d7214a44e2810d01f627c42e48014818f1bcc8f885fd1641026e080809b2a5503061a880c68137046c060811b141e028c2fc85fd0b7e10b42f1851b023a17e430385e300f6299c52b802d04aa099c1328a2d013627c203fc53f00fd046e08d8539023618aca8d81470d3a1bdc2fc85fd0b7e283c21686070146178c08e807b05da299c0a6858d084a18dc24488172b461e8435d916524ce1b5452b8a09066e371a0a6c6710da2297c35886bb14da163c6f7411d8c0e27bc05088450f721fcc228950f07d204720a3c69d0dee16fc36e86b906a2501c09e82b70da2052c29481e9138a484c0758136823b16349e0814c8237028c81c40dd81d623a2063c2b7001d03061a88178815b441405040a5801e151a051c473141d02860509123015a41d450740a180f6205405080a513ba028c4f88f770bc249d450d40a3814a0dfc03d89dd04e2028440a87b50c0a45643598a17014618141cf852d141e10d4228845507d202bc991832b0b1a1122056c37f0c0a209c29689c4814b11e4aa940a181421814051c827138902863029111142614b45078473141901ee03d8841015901ee43880a5142609fc063807b143601644e283c101421634176827f0c561bf404d8045141a410c26a812d1bb20aec10c8a1080f701ec056884510821dc43f99063014502b6052837e80f702943ca904706fd01660528605072e01643ca904708010166052805900f6297447b837e80f701640508a1b072e181438388410e2a21148bb87710bca0bb435a815908224b543f083bd077222d40f181e5049a0d2c3c287c1058e437202cc261072e068405280a10b1a0bb413f86050c561bf41de83b903ba0d248db80c7008a1b6433f86b10a0e488c38088450f7a01ec4fa8a0d00b2284203dc5070342026c1d5894b136225c403d40a58a3e283c05289f1015a148c4e240ada28e438c89040a5814a27148a388450ee21fcc420906310921e640518715014216343708b61143641ac94689f514220c4c18140a390be028c50540a58bca02945058267086a4c2a052c39f04fe02842c680ad16c20e248f480a50a021b5a052c39f015a09fc050858d16c209dca4e83c123d6060450d80a5142102b635e86e10bca0c4c18181b91422164450d40a18bca0bb474a88151026448c82390750bca0bb474a8813208e02841cb89c506fe14b450740a18bca0bb474a8813208e554a04cc02d14cd0036294800c8127003c07b854680ff150c007403785e609bca6b4033a5524dc4002402d984200b41ec848f0066030401b8a2d002623ec0ec94750f8d00de01683d9086200dc060827101321f9c3f287190f9220e403f86e5012629ca04ccd590059024e1bd85fd20f500b62478033006e00b42c680c1188e1b841388a3d00262b540bb80991d42145c8058c710856320c18e83f3012502663f587532afd024e646858f191d00ce01680c10126156404c87c7006631f451e807f891e23ea019c099105e1f1c3d4802d0126156406082090aae00cc185803704fe1a642aa8431028e02b4247928511f6074c251844301ba104c443871f0e564de4050807f280102b62c68a571986004c57292170f1e1c646f58b61196d026661080c122f6026204ec58d16c1026683f914918fa28f489885bb0159024e04985bb0132452404e8c7d147a02b6247949e813b54ec6104099812609ac13685b101820c2c01686990fe21d2c3be80990ac2223c92783d507a6295c4c8801302fa2b941948325023a046c126870f03be1c4a049c0c106161a642aa809d091e12445ff8cb701261df4417814719860c941a4860c813b024c06087f10132493c52b94ff0f2244c204cc77d061631f4ab78a3c8127030483f9131147a030483f91312a76295a01bcc0b18420304a9e80c1184227bc0098717015a2a12016c0c1012631f451e801315aa00b459d926701321fda016c093147a004c56a8c7d005a177c0608555006e) (ReplayFast.packedGroup 6 0x106020802f02d609740d9806302de0ffc013805104fe04fc6a7831f23ea08047628e77201e405c7e090131c12055406b8241024101460b7945116b60b8a01dc027005e05ac0eb8cf10602394401c81ef00ae195424281b304521fa412c8453007a18a41fd94b500b500d6017816b037e07ba017c027070200e40528487090a12040078e51005e166c2d486cb0d8a191431f864b25ba00ec17e803527ea09cc0cb80511316539c15889f100ae11d44ae896109a22a4201ac0a5090e00bc31f838105fa121400780270d96168c00594b50b5200ec2cd848100724b7432586451ca208a415a803500b70e2475f90011e1a3fecac08082806b168c2d4803507060a8c03294d4806b168c13881b729ae0f340fd8340805f02942438485001e39441148481004e00e46788301005e09740bf86490c8600ec1fd80f7299600d40b9805f00ae14a402d86c7057254345be818f0511016e111838900b5017e0528487070212040c483db0731016e7d7900520023c347fb8ffb2b02251a01ac027014a121c2428229001e33c4180802f04ba00ec32180f7006a0e0409b805b05fa0ad44e2405b814a1214243802f04ba00ec0078f21004e08a46788301090200e40bf864301ee00d432494cb1ca2015c29481db0716016c15c950d017a20bc823821680b7190c324825d1ca208a41c0862b05e60e7c111825f070e01f201ac0a50c92190ca65800f1ca212041c093f5011a001c17983892b022842017c0a5001e009c01c803527ea00bc0ea9334805f001cacd94f919e20c0401780a50702092476a805b1f323dac7ce8ef9049603f46bf8f890322029c2f98c550186039202dd03d1eae03fc757805b1e3e3f9c81280df276a1d6c268903080b7104c02d8f0512d63f6409d93b509a23f7202dc24b01be029c8134035ab36009c0078cf1060200bc02f805a805f00c401a802f1d924ed42d9405f814a121c242800f1ca2009c01c828f266a058402f80570a521fa40a091530562043c1ba82011d8a39dc7c18f49202605541eb405b801e33c41809041001e016c125824704823ea40258fb880b7003c0208249014a00e4315805b137a029c06884c30aea164c209840d20450106020895081a3003c4de824912fa167481e94c91909029e31593b5032225f42aa84072565016e1248f99128a3dac72c841301aa4f0c6428cff276a344a013c38102ce009c0528487090a06cc12c800f007a08a40bd8d06804f059c1c0803900b6341c19e8f93025e0d3495e8c41004e06cc1f2865502de50bc214852707f901f60208faf200a40047018ff71ce2053c068812880b701f4670802f0d42127c0b383810072016c4a18231039a0b440c985a7019e07b499d8339066e0cc425a91ad1f5e3f3c7fd90011e1a090c053405b87021b1432a8487090a01fc02d407d8d42059c01c825d01e605bc1188ba326ba509c08082e10072015c670807d214212ac509405b82f61a842f99173271e016c96d417b84521a84005816704ea08e43cf807c82eb05fc22982530d7605d40bd80730ed505fe2d98453070200e4242848107ea07f41e481f682af27c45248a6b1476299405a83eb07b239ea0a5c49f1ca20e04118828320de02542e382371332560207bc03d04b217541c093ad06b203dc2428dc503ee08a414881f8827f1874363809503ad0476287850d044e14e466c41119ab2082a002c507000902e62bb89c4815b02b44fc808f140a044405689fb086a02e4a9a8a08822300e44ff40ad815a147c4ff40ad93f202b44fb8491017228248de8111140e055c09f8a0482231c6442387e50fa2124405c8a090d6a1a740508391140a44ec2538a02815b02b403f811d140a186c0888a070bea0b8432689fd13f2163426b814a822304740888a0482af02e45048ab50d22052e1678a00823b02b408e8a071ba202e40508a08823b02e4504851b13f227f4050807b1082276c891875d241902b64fc811d140a02e450480ad140e01ec73689da815b047450285e3017202b4504413da5460282088c0b90222282208ec0b91412394450381118222280c305803913f2229c4ff4111859e00e467089f916fa471c4ff40b981722814292808f13f102e605f8a07023a27f436f80770d721a8408895450a0e02e4005411d817e281c37e802a81bb162c9ee8586812f17dc84d8cd90a6101c67368059012e077406e809703ba530404b81dd00e224a2089c6a700b21b741a3809b083a01f2038c05926da1a9c37985f5218601ac03890bf012e0774089801324260612089c05924de044c0cc897e822701648b0837d133d03768b0828c816701641628546812f02cc04b8f9f01ba0164128809180b249bc04887cc81bb3e7c059811300b2004c04f80dd23e2509c1f38b2123be00fa089c0590ebd037602c9527002606ea059cba71f3d026e02c812d026a009c24b865680b31a8c35492d306f21bcc2fa8059013603745978c43013e02cc56181e107de06246ef929d1e65037602c86a906f202cc0c482028137026c05980590d520de49698189023a3d5a04dc0b300b21a8c37985f50d520de496982ed013502ce02c86a906f202ca04dc189008a410c282942f12510166969811300b2278403d80dd1479016635492d30226026c2938379027a27140c4876706d227140ec817f00b222f209ec0dd02271a8c37985f51431))) (q (q (ReplayFast.packedGroup 6 0x2c9c59285e100260c4c028941902e61bac41791492ae2149c58d4051964a0a64581404f8016018a014c00b00bd00860a382d68023512c0c18010803700a4010801a8087255c1c780e280670e4c55c402d8712002e080800b06a200cc02c91f1005a002c021805309de14a4290852505d2447c02a93eb00a2013a029c05900864db48f8802d00160294294852505d252d488f93eb00ca01462fa861906aa1be2021c0590016141c9ca82e10d4e0afc29280a506c2546c06c811325b500ce8f8804300a2141c35384c9098e00cc05240518016014429c852500a50196a648a53011e2ffa029c05900163944275812680a301648f8802d0016151c277852100aa3944027ca53147203c434b91ae8087002c02c852501660b1402782e10085013e016800b00b214a44e280b3009e04cc00f93bd126d00b605f802c8087025c089402d8086002c01680590199010e0808059002602c2016c0c100170234130869d005a146c28382e10016010c2a3811302ce01442d540438a36549c048403f83e22d5c8ea402d807e00b4506403f805a02341308099007e010c01683971ab21c6442395532276014c38c88470fce1ef4016808d04c202b403286ab142d019607889eb20b60192029c3971ab21c6442395530342023412b80ad290a026c514403f808600b452b9065011a00b401f8a22808704040218053005a023413080992a5617f40168071043201ec4f34071aa5617f4728802d011a09840568a632a7a27aa029c69d011a098401c8b61020216342918d5909ae05243f380c711262bc2021c08d007e0404021402d817e1a7404682610dba0c3c038802d17fe123c04e839710c602ac0298bbe813b02340098a99023e040476a4071820201c204dc7eb0e3245e442387e302b5025e0b482ac811b040402c4087872e29da041c37701f101f68f2800680cf1ba4375865d0cbe16c4033835a8087016423e40178bc2149455888851559005650a8c030862010c6178039041e308c55981e100fa05dc8cc8f0f18661fac59086b90a4a0eec30c8755012a0474608838b002e01cc5b68bad23120aa400a40438106010c6184083810601c40608c32808710c497c882f2292021c619813900862dbc6118ab317e61af40098313054a122c28b81732832512c5b686611641021e97c882f22921494608946f0a42308a041cc03010e2acc0468082810f01f40438c2e811b300c50a851b183602343f387f3041e004c617926304322c84611809d1be50236247944528e202ac0b98bf301b62aca043cc03072e020c28d80871835020e0388a1480fb00e46118c03092246f438c884700fa30c4355818b185901f601c8c2305b2300a037c6e1234e03ac17a80ca80cb02845314063870a03e202fc38301f1016e0d680e080a3138c35d850a809348d44ce4041804e12a201ac16b0069009601386d88013004c0f79427278e069c01a8009095204d429d801306a2009429286b901ea111436c869f020200bcad1861f00921484020857f23f9012699780848083111434f86d90a4a1ae407a8101005e568c30f80dd223e0212012c013231204040c480408013004c0f780e7284e4f1c01a942f0a760124a93804f025a04d4084810b1f26009400482db0192089435d823300a2256c02f83ae80a3146c04d4009804a004c90183ab1fa2002411790e104660b7c35d85d70319002610987230011012607c8013285e00d4a1393c703de069c29d804900a2016a02fc389058214c202dc0130712039c02d84b72852021202dc3af008a3fcc1d8901880a300d429d8013285e509c9e381ef034e03d402480510d421472028c38307121b5413880512a7e376ca6b8221075e09ea028c6bb0db2568c2fd82a70ad2383c28e40498d3a1b5436c86bb02021a7493691f12b4501061c18332806b004c0864033892a389a016c02d191100be29b8039004e394436c858d0b4e166c2d485a303d600d4aa286d50d4600bc0198bff047604442f68719107202f2019c0270a6e00d4aa286d50d4639440198159299100be29b8027006a551436a86a30db2169c2d481eb007214c402086fd1ca200cc0ac859b25ba168c1c089c500b617dc6ed809702ca03a4017802b02ae2972017c02f17fd010601386d90b4e16a40f58039253500be017921d0eed00ee48a8bfe806b009c36c85a70b5207ac01c86b90a6100be81a84f11e3240ac0418ece804f00bc0b58027070200e401a84810c360b3c292803b00de01b407981ed01ce1954405859b0d961b149dc8101040e46b4005911f03fe01241d782b1029606d4547403b82d6149c0f74035820200bc0138381007200d4036848701e603b40f680e72a7e1954103859b0d96002c01d81ff068249ec04280b8807703cca9f86550d96002c362906f0b364b7407380ed07020124020803b00a20af41dd853080a326540a683b311ae113c5c58b8107b22e3a01dc20701ce03b407980cf05620af475c803b02363cda020c20701ce03cc06789c513e20ac415e89b300763bfc72f81af1e6d00ee11e82b31d0a39fc71280a31c6d00d6017816b004e0e0401c81d719e20c0401a82fd0152187430b802307fa14f432a816f01de10a401e83e4806b00bc0b581ef038a00d4013802f02d6075c0f785291ca200e402b803b04ba05d40d980630392072c02084d5125e428c11a80371331) (ReplayFast.packedGroup 6 0x15e315904280ab0bcc008403d8caa0042011d1890a4a008c008803d0a52015c472805480af178455688850a422a4202ac02313e2048c16e8521171900f60118080803f050c0a2806b003d008e1578011056e0bac022802301264b7a017d32f0441005e01780a48027419c38c91bc8023495c02d8055183a01f401e801714320144009801100ad00f600b805b007a004c189806100ae1b8402a8225198100f601e8a470a4e016a00bc0170a46016a00bc01700b50186294805a808f1484023405b807a2ab4292803d155a016c28f8ae8807b01f401e805515c22f6c57e852115d251bc3f3871922ee20e43f0925315e216342cc8060807b14a403e852300ae00f45384019889605f432e80190a25018640f8af6808f011c007405580aa02c202dc07d02722bf202ac07d093e148c29480570261014e0e891e4803f007c0624003938a000c938882f2292014c01c81108007000c029803918022ffc09c802b00aa2b52001c053007200944e2917f105e4524030809f0005014e00d805a8007014c70e916100050186600813928de2b5402ec5251559016e02d803902722ac202dc03915da041456a402f8a4a00ba02ac619012a1ae408e8072809f00044e2404d8a3e2f6c556404780c20032020c577253215ba019c36101f1006e28380408023004435e801a8033439c033401780ae0032001c0690005003604c8017143a00640198a0b143203ec006403da25a28e2019c033002f005c50c80358bc204f2019ca1d0a4a283a00bca0b002e006435886bb143a06743058a1680331ae400bc0391426282c00b8033003202340328035015a01341858699007a149404386b5008e141c2a094ad20b2025a023c549011a009c36c95430b1a1ca404b403d8a7a14ec01740198066005c01c8a13003228d401a83a9015900d63518035008d00660198019015a1a8c01a853b0da900d601386cf069a14342a281710ca9006650587e1105e452401e80172a1a00e4509801913e251bc01a4047aa8a005c83786d50da615042a285a9033e245201ec4810a4a005ca868a1d141610540278ddb13e100ce0198481014a143c10e804e8067005c01c8a13006628d40468e0b145d00ce00b80391426282c019808f085a01942a485e9007a27c402380870a5227140c481012659011e216861107224ac442294530136376c36384710b1a166c1d68090807b09a430a838d007a20140a88086802f1a7c00b403d8a5221e44e24033941617b4019803513e210541c68a4b0a5206044e240358702187403a8a430fc220dc3de804f0062502c36340338bda0e0450580f9009e1bac026882f0cd227c430e8ddb00621b1c04a825b00ba01ca00bc3810baa00f42d19173083e250c3699187216608aa007c90d0a520eec05885210a52003c00b8058801f148402a81010a4a0684007803522862e12007c0332532003a01ac05b25362292005c00b23ca0dd2018c61d0bee376c1b2803680371b841bb801a804703cc96f4003a00e26740428505253a03b43d3804504fe0a7c15082950152000c01180890062127c80d8db91eae3b547448fb7063603fc06a8243006a011c0b68d950976107c0d38555271e08447f9876302a60492023ced51b72127c81e873d07fe103c202921b07c240e48198675015e1182018c085133a03b405480230f4e000c803929d053e09fc28280451eae3b547448fb70062035412180350146011c81e81550e7a1c84a64876507ca155410840a387fe0f7c813840b0812028a01ac31f064600d47f940a3a072151481e400b84ee47da002c00b00090286005811680af002c02b409d80164f5204dc00b13d902660058a1a812f002c52a4091801629aa047c00b149102360058a3a810f002c539408180162dc203ec00b186d01ee0058c0880f3002c5e0407180162f7a032c00b14c9018e0058c1e80bf002c5e8405380161472026c00b070500eea64803a808701e44c54033a3864a642a34007800e04da000c00b0a3e09f42918001006603e4021804d24264f3c5c2404381f2484c0218b9129820bbc4a54043a5822e1c4a540338a4600040c485dd02e6014c290851f0a4642540199115059a459c38c8839246245fc3f0805f008600e455140438d460c4c0e0804280bf148c01c8af08087086c53f8597150100ce56d84350a2a1c6441c923122fe1f845538a8504362bd2000c00b0086000413e8f2100be002c2678523008609f40008f211eae040c0038e89010214847cf80d326c21d1439a80b7055e0ebc80c83950065017e7ab8103099e14f429d903911ea40f2021c00b000209f4004c0070aed0006005852304fa0124290815f0012000402183ab203101660058ab680a7002c2918ab680a3002c01280510926013c07c824f0711014600581391426015c558839700a2309c670917f0ef61c0a028c3970f2e196497e402580162c9c0288b29004a2c942f08053163e44ac28f8b1a80a7002c0288b29099e00945928b2700a6021c2b140538016015c4ee4025801601445948039163e009455a8b26804b002c59386910d262c8458e85a30a0e0092028c9dd009e01440298a7680a34cf40284053801606840298b0302ee149413e8521163601f458f80b50c2a3924a83932f07d20fac18b8b2280a7002c02783a1251e14848be911f0a4a09f458f8b2307fa563458d40518016)) (q (ReplayFast.packedGroup 5 0xeac0198006800b001c00480130dc2021401c80032286001400e898b22c200441d74005800e002404280390dc21e9ca2a83630016007c01680a5000a0054286850f24f6232c00b803c8027219c0034009804602840808003000e004c00480a50036401ca6087a70031006e0118009000e040400d40098142001c00980a1000e000490380f88003000405080072286000c00481011709002629d80a1000e040401180e70f4e022c9eb9427223e061c08a830107be00ea003c0a10202000c003800125360022011c53d0142000c03f801f000d004e0118188801b02640138139001a00a4013800318020e5c00991030cc6556a006c527001a00a40138c01225a2902006c00d0056009404180ad0d2a2ad4013402b84fe00a40138a1300a2424c5084027804e003c01c80ba805300e4013c099001a008c01a8a1c803f028401580a100064fd429e801f004348d44a5401fa7e214f40de401b8a8e00144b8401783ce151a00ac3450f9600f2008c05b04de00c402a806b00e600840258010800f06840248006801f003c0438046801f000c29086df0d72040400a800f031200a400686a304f2001a00ac53b0a7a005a007d1890202149435c801b0006148400786df004e007c00a86a3054a09e493d8040804f000c01386cf266a14e401e82cb0085007e0018f6f005e39ac029801f1e7a068c784402f800606940d48f3d22863c22005c36106c60ddc02d82710dc201bc3d3800b0b9a00dc0408c3500da01d40178076806f015401b806500ea4362005c2710dc201a4030800a8033058c2a6400380be00640118ab9007e000c02c8a950d2a1ffa01fc6b5009e2ac2001c00300330064554400381f201640018377004a0134031802505da011401f8004809b271402680f906ee00941768063008a015c02e892926ae267202ed3f3258e5302026c05d003201640338521009a2b1a02ec01900b2019c55f8139158e2fac2f6888500b9019e02c812b01f20ddc012800300c70bb403e80448033271400c805880bf000c02c402ba42603e200ac521002a008c0144015869212a437e8067002a00ac5be8bff238e306200ac067069212a402f8063013a005403d8ea12a761f94191828a80bf01c403c805f1d86474c26b4011aa0a0042011c62b0045021e99e8010802f005c008400380060042018c031002100fe315803e810b083c008401b80360042013c027002101be03780108103032c008407d8c5650c203bd4d7002101d60ae8010806f00dc008403980720042015c02b002101ce08c801080d7376c0084069863a0042025c04b0021019e03b801080cb542400840618556004202dc5f70021) (ReplayFast.packedGroup 1 0x680090002003c00140018026001c0198000800705e40048085000e001408392950006002c01080048017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27830 : (runProg 6 (evenMask 217) (s27830,get4 s27830 0) p27830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s27830 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7759 u30 30) u46 46),(R u1 Z8 1)⟩,⟨Z864,(R Z4793 u78 78),Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,(R Z6839 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1082,Z4917,Z1082,Z1082⟩,⟨(R u112 Z2064 112),(R Z5678 u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2939 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4297,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1231,Z5057,Z1231,Z1231⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6078,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z637,Z4567,Z637,Z637⟩,⟨(R Z1548 u96 96),(R Z5247 u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,(R Z6538 u30 30),Z2658,Z2658⟩,⟨Z3568,Z7456,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R (R Z7807 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z914,(R Z4815 u78 78),Z914,Z914⟩,⟨(R u68 Z1860 68),(R (R Z5472 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2844 117),Z6886,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z249,Z4100,Z249,Z249⟩,⟨Z1122,Z4947,Z1122,Z1122⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7070,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z461,(R (R Z4349 u27 27) u91 91),Z461,Z461⟩,⟨Z1296,(R (R Z5096 u27 27) u91 91),Z1296,Z1296⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6174,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3352,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4620,Z705,Z705⟩,⟨Z1594,Z5298,Z1594,Z1594⟩,⟨(R u124 Z2701 124),Z6634,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3641,(R (R Z7488 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z4850 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z5526 u102 102),Z1937,Z1937⟩,⟨Z2892,Z6923,Z2892,Z2892⟩⟩,⟨⟨Z317,Z4154,Z317,Z317⟩,⟨Z1156,Z4973,Z1156,Z1156⟩,⟨Z2180,Z5785,Z2180,Z2180⟩,⟨(R u121 Z3039 121),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4381,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨(R u112 Z2493 112),Z6302,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3422,(R (R Z7358 u30 30) u46 46),Z3422,Z3422⟩⟩,⟨⟨Z736,(R Z4733 u78 78),Z736,Z736⟩,⟨(R u1 Z1663 1),(R Z5361 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),Z6715,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,(R Z7601 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z4889 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2009,Z5576,Z2009,Z2009⟩,⟨(R u57 Z2920 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4234,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,Z5017,Z1180,Z1180⟩,⟨(R u111 Z2228 111),Z5974,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7180,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4497 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R (R Z5193 u27 27) u91 91),Z1476,Z1476⟩,⟨Z2585,(R (R Z6398 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3491,(R (R Z7410 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z761 32),(R (R Z4756 u78 78) u102 102),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1761 u102 102),Z5407,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2755 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3733,(R Z7674 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z7772 u46 46),(R u1 Z13 1)⟩,⟨Z879,(R Z4798 u78 78),Z879,Z879⟩,⟨(R u4 Z1831 4),(R (R (R Z5452 u27 27) u91 91) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),(R Z6852 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4050,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1098 u30 30),(R (R Z4922 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2079 u102 102),(R Z5697 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2943 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4310,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5071,Z1235,Z1235⟩,⟨(R u124 Z2282 124),Z6106,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u111 Z3256 111),(R Z7244 u46 46),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4574,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5257 u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2663,(R (R Z6554 u30 30) u46 46),Z2663,Z2663⟩,⟨Z3589,(R Z7464 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R (R Z7817 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),(R Z4822 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1865,(R (R Z5479 u27 27) u91 91),Z1865,Z1865⟩,⟨Z2857,Z6901,Z2857,Z2857⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4118,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1126,(R (R Z4952 u27 27) u91 91),Z1126,Z1126⟩,⟨Z2160,Z5742,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z7077,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z476,(R (R Z4354 u27 27) u91 91),Z476,Z476⟩,⟨(R Z1313 u30 30),(R (R Z5101 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z6230 u64 64) u128 128),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨Z710,Z4678,Z710,Z710⟩,⟨(R (R Z1601 u91 91) u96 96),Z5309,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2710 124),Z6654,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3671,(R Z7508 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z4857 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5532,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2901,(R Z6928 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z330,Z4174,Z330,Z330⟩,⟨Z1161,(R Z4991 u102 102),Z1161,Z1161⟩,⟨Z2185,Z5806,Z2185,Z2185⟩,⟨(R u124 Z3092 124),(R Z7148 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4404,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z5148,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6326,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7366 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4739 u78 78) u102 102),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u65 Z1698 65),Z5369,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R Z6738 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3710,(R Z7643 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4002 u78 78) u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4894 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u111 Z2018 111),(R Z5657 u102 102),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2927 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4254 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,Z5025,Z1186,Z1186⟩,⟨(R u111 Z2234 111),Z6002,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),Z7190,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4512 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,(R (R Z5208 u27 27) u91 91),Z1485,Z1485⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3503,Z7425,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u48 48),(R Z4763 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨(R u53 Z2759 53),Z6785,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R (R Z7786 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z890,(R (R (R Z4803 u27 27) u78 78) u91 91),Z890,Z890⟩,⟨(R u4 Z1837 4),(R (R Z5458 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),(R Z6865 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4064 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1103,Z4928,Z1103,Z1103⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5707 u102 102),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2951 57),(R Z7049 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5079,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6134,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3321,Z7259,Z3321,Z3321⟩⟩,⟨⟨Z653,Z4587,Z653,Z653⟩,⟨(R u32 Z1557 32),Z5263,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2690 u60 60),Z6578,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3596,(R (R Z7473 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R Z7828 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R (R Z4839 u78 78) u102 102),Z966,Z966⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5497 u27 27) u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2878,Z6908,Z2878,Z2878⟩⟩,⟨⟨Z290,(R (R Z4129 u27 27) u91 91),Z290,Z290⟩,⟨Z1134,(R (R Z4957 u27 27) u91 91),Z1134,Z1134⟩,⟨Z2166,Z5752,Z2166,Z2166⟩,⟨Z2999,(R (R Z7094 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z490,(R (R Z4362 u27 27) u91 91),Z490,Z490⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6258,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3382,Z7302,Z3382,Z3382⟩⟩,⟨⟨Z717,Z4694,Z717,Z717⟩,⟨(R u32 Z1611 32),(R (R Z5325 u27 27) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),(R Z6674 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3679,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3978 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R Z4863 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1998 u47 47),Z5541,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2908,Z6937,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1166,(R Z4997 u102 102),Z1166,Z1166⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7162 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5163,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R Z7384 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u111 Z746 111),(R Z4745 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1717,Z5380,Z1717,Z1717⟩,⟨(R u117 Z2747 117),Z6749,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4010 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4900 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,(R Z5662 u102 102),Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4266 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1211,Z5043,Z1211,Z1211⟩,⟨Z2244,Z6022,Z2244,Z2244⟩,⟨Z3204,Z7194,Z3204,Z3204⟩⟩,⟨⟨Z595,Z4538,Z595,Z595⟩,⟨Z1497,(R (R Z5220 u27 27) u91 91),Z1497,Z1497⟩,⟨Z2610,Z6470,Z2610,Z2610⟩,⟨Z3531,(R (R Z7443 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R (R Z5422 u27 27) u91 91),Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z6796 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3775,(R (R Z7704 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z899,(R (R (R Z4809 u27 27) u78 78) u91 91),Z899,Z899⟩,⟨(R u68 Z1853 68),(R (R Z5464 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2834 117),(R Z6874 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z237,Z4078,Z237,Z237⟩,⟨Z1114,(R Z4940 u102 102),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z7059,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R (R Z4330 u27 27) u91 91),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z5090 u27 27) u91 91) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6154 u46 46),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3337,(R Z7279 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4606,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1568,Z5276,Z1568,Z1568⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3619,(R Z7479 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R (R Z4845 u78 78) u102 102),Z970,Z970⟩,⟨(R u117 Z1913 117),(R (R Z5505 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z303,(R Z4142 u102 102),Z303,Z303⟩,⟨Z1146,(R (R Z4965 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2175,Z5774,Z2175,Z2175⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7114 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4367 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1328,(R Z5136 u102 102),Z1328,Z1328⟩,⟨(R u112 (R u111 Z2485 111) 112),(R (R Z6290 u64 64) u128 128),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3413,(R Z7339 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z732,Z4708,Z732,Z732⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5354 u102 102),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2732 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R Z7574 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3986 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2004,Z5553,Z2004,Z2004⟩,⟨(R u57 Z2914 57),(R Z6942 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4206 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,Z5010,Z1176,Z1176⟩,⟨(R u111 Z2220 111),Z5958,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7173,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4478 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5186,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2576,(R Z6364 u30 30),Z2576,Z2576⟩,⟨Z3470,(R (R Z7397 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u111 Z751 111),(R Z4750 u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1729,Z5386,Z1729,Z1729⟩,⟨(R u117 Z2751 117),(R Z6769 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R Z7663 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z175,(R Z4025 u78 78),Z175,Z175⟩,⟨(R u117 Z1065 117),Z4907,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2052 u48 48),(R Z5668 u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2935 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,Z4275,Z384,Z384⟩,⟨Z1221,Z5049,Z1221,Z1221⟩,⟨(R (R Z2267 u48 48) u60 60),Z6038,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R Z3208 u128 128),(R Z7198 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z606 45),Z4551,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1533,Z5226,Z1533,Z1533⟩,⟨Z2634,(R (R Z6492 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3540,(R (R Z7449 u30 30) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4787 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R Z5429 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u117 Z2784 117),(R Z6819 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3786,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z869,(R Z4794 u78 78),Z869,Z869⟩,⟨(R u4 Z1825 4),(R (R (R Z5448 u27 27) u91 91) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4042 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z4919,Z1088,Z1088⟩,⟨Z2066,(R Z5679 u102 102),Z2066,Z2066⟩,⟨(R u121 Z2940 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R (R Z5058 u27 27) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u124 Z2278 124),(R Z6086 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7229,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z639,Z4570,Z639,Z639⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5248 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2659,(R Z6542 u30 30),Z2659,Z2659⟩,⟨Z3569,(R Z7457 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7808 u46 46),(R u65 Z30 65)⟩,⟨Z916,(R Z4816 u78 78),Z916,Z916⟩,⟨(R u68 Z1862 68),(R (R Z5475 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),(R Z6891 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z250,Z4102,Z250,Z250⟩,⟨Z1123,Z4948,Z1123,Z1123⟩,⟨(R Z2157 u46 46),Z5724,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7072 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z462,(R (R Z4350 u27 27) u91 91),Z462,Z462⟩,⟨Z1302,(R (R Z5097 u27 27) u91 91),Z1302,Z1302⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6182,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3353,(R (R Z7292 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z706,Z4674,Z706,Z706⟩,⟨Z1595,Z5302,Z1595,Z1595⟩,⟨(R u124 Z2703 124),(R Z6638 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3642,Z7495,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4853 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),(R Z5528 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2895,Z6924,Z2895,Z2895⟩⟩,⟨⟨Z327,Z4165,Z327,Z327⟩,⟨Z1157,Z4975,Z1157,Z1157⟩,⟨Z2182,Z5788,Z2182,Z2182⟩,⟨(R u124 Z3086 124),Z7140,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4382,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1337,Z5144,Z1337,Z1337⟩,⟨(R u112 Z2495 112),(R Z6310 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3425,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z737,(R Z4735 u78 78),Z737,Z737⟩,⟨(R u65 Z1689 65),(R Z5362 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),Z6716,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3694,(R (R Z7604 u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3993 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R Z4890 u78 78),Z1023,Z1023⟩,⟨Z2010,Z5583,Z2010,Z2010⟩,⟨(R u57 Z2921 57),(R Z6972 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4238,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5019,Z1181,Z1181⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R Z4498 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,(R Z5196 u102 102),Z1479,Z1479⟩,⟨Z2598,(R (R Z6400 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3493,Z7421,Z3493,Z3493⟩⟩,⟨⟨(R u32 Z764 32),(R Z4757 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1762,Z5410,Z1762,Z1762⟩,⟨(R u53 Z2756 53),Z6781,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3735,(R (R Z7677 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R (R Z7775 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z882,(R (R (R Z4799 u27 27) u78 78) u91 91),Z882,Z882⟩,⟨(R u4 Z1833 4),(R (R (R Z5453 u27 27) u91 91) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4054,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1100 u30 30),Z4923,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,(R Z5700 u102 102),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4311,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5072,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2284 124),Z6110,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u111 Z3257 111),(R Z7248 u30 30),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4582,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨Z2665,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3591,Z7468,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7819 u46 46),(R u65 Z34 65)⟩,⟨Z950,(R Z4824 u78 78),Z950,Z950⟩,⟨Z1871,(R (R Z5480 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2859,Z6902,Z2859,Z2859⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4119,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1127,(R (R (R Z4954 u27 27) u91 91) u102 102),Z1127,Z1127⟩,⟨(R Z2161 u46 46),Z5746,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2980 121),(R Z7078 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z482,(R (R Z4355 u27 27) u91 91),Z482,Z482⟩,⟨(R Z1314 u30 30),Z5104,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u111 Z2444 111),(R (R Z6232 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩,⟨⟨Z711,Z4686,Z711,Z711⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5315 u27 27) u91 91) u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2715,(R Z6658 u46 46),Z2715,Z2715⟩,⟨Z3674,(R (R Z7511 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3911,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4858 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1950 u46 46),Z5533,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2904,(R (R Z6931 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z332,Z4182,Z332,Z332⟩,⟨Z1163,(R Z4992 u102 102),Z1163,Z1163⟩,⟨Z2186,Z5810,Z2186,Z2186⟩,⟨(R u124 Z3093 124),(R (R Z7151 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4405,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5152,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6330,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,(R (R Z7369 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u111 Z741 111),(R Z4740 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u65 Z1700 65),Z5371,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),Z6739,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3712,(R Z7645 u30 30),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4004 u78 78) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R Z4896 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u111 Z2021 111),(R Z5658 u102 102),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2928 57),(R Z6988 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4257,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1191 32),Z5027,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z7191,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4514,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,(R (R Z5212 u27 27) u91 91),Z1487,Z1487⟩,⟨Z2607,(R (R Z6446 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3505,(R Z7430 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u112 Z791 112),(R Z4764 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1782,(R (R (R Z5419 u27 27) u91 91) u102 102),Z1782,Z1782⟩,⟨(R u53 Z2760 53),Z6787,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,(R (R Z7687 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7787 u46 46),(R u65 Z20 65)⟩,⟨Z894,(R (R (R Z4804 u27 27) u78 78) u91 91),Z894,Z894⟩,⟨(R u4 Z1838 4),(R (R Z5460 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4066,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1104,Z4935,Z1104,Z1104⟩,⟨(R u121 Z2112 121),Z5708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4324 u27 27) u91 91) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5083,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6138,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3327,(R Z7261 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z654,Z4588,Z654,Z654⟩,⟨(R u32 Z1561 32),Z5266,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2691 u60 60),Z6582,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3613,Z7474,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4840 u78 78) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1881 53),(R (R Z5498 u27 27) u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2880 u64 64),Z6909,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4130 u27 27) u91 91),Z291,Z291⟩,⟨Z1135,(R (R Z4960 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2167,Z5757,Z2167,Z2167⟩,⟨(R u57 Z3010 57),(R Z7103 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4364 u27 27) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1320,(R Z5127 u102 102),Z1320,Z1320⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6272,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3385,(R Z7303 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z719,Z4702,Z719,Z719⟩,⟨(R u32 Z1612 32),(R (R Z5326 u27 27) u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2726 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3680,(R (R Z7538 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3982 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4864 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2000,Z5542,Z2000,Z2000⟩,⟨(R Z2909 u128 128),Z6938,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4194 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,(R Z5000 u102 102),Z1169,Z1169⟩,⟨(R Z2210 u47 47),Z5859,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7163 u46 46),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4470 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5164,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,(R (R Z7387 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u111 Z747 111),(R Z4746 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1718,Z5381,Z1718,Z1718⟩,⟨(R u117 Z2748 117),(R Z6760 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,Z7652,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4011 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2033,(R Z5663 u102 102),Z2033,Z2033⟩,⟨(R u121 Z2932 121),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4270,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨Z2246,(R (R Z6026 u64 64) u128 128),Z2246,Z2246⟩,⟨(R Z3205 u128 128),Z7195,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨Z1498,(R (R Z5221 u27 27) u91 91),Z1498,Z1498⟩,⟨Z2611,(R Z6478 u46 46),Z2611,Z2611⟩,⟨Z3533,(R Z7444 u30 30),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z817 1),(R Z4782 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,(R (R Z5425 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u117 Z2780 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3778,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R (R Z7796 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z4811 u27 27) u78 78) u91 91),Z908,Z908⟩,⟨(R u68 Z1854 68),(R (R Z5467 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2835 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z242,Z4081,Z242,Z242⟩,⟨Z1115,Z4941,Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z5716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z7061,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z446,(R (R Z4334 u27 27) u91 91),Z446,Z446⟩,⟨(R u121 Z1280 121),(R (R Z5091 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2386 112),(R (R Z6166 u64 64) u128 128),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R (R Z7282 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4614,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1569,Z5279,Z1569,Z1569⟩,⟨(R u124 Z2697 124),(R (R Z6626 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3620,(R (R Z7482 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4847 u78 78) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5508 u27 27) u91 91),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z2884 u64 64),Z6917,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z304,Z4146,Z304,Z304⟩,⟨Z1151,(R Z4967 u102 102),Z1151,Z1151⟩,⟨Z2176,Z5778,Z2176,Z2176⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7117 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z515,(R (R Z4368 u27 27) u91 91),Z515,Z515⟩,⟨Z1329,(R Z5137 u102 102),Z1329,Z1329⟩,⟨(R u112 (R u111 Z2487 111) 112),(R (R Z6292 u64 64) u128 128),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3415,(R (R Z7342 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z733,Z4714,Z733,Z733⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5357 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3686,(R (R Z7577 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3988 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R Z4872 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u111 Z2005 111),Z5555,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2916 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4210,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,Z5011,Z1177,Z1177⟩,⟨(R u111 Z2222 111),Z5962,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7176,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4489 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5188,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2581,Z6370,Z2581,Z2581⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨Z752,(R Z4752 u78 78),Z752,Z752⟩,⟨Z1734,Z5388,Z1734,Z1734⟩,⟨(R u117 Z2752 117),Z6770,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3727,(R (R Z7666 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4026 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4909 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2055 u48 48),(R Z5670 u102 102),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2936 121),Z7009,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4290,Z387,Z387⟩,⟨Z1224,Z5052,Z1224,Z1224⟩,⟨(R (R Z2268 u48 48) u60 60),Z6042,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3209,(R (R Z7201 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u45 Z608 45),Z4552,(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1535,Z5231,Z1535,Z1535⟩,⟨Z2635,(R Z6494 u30 30),Z2635,Z2635⟩,⟨Z3543,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z845 65),(R Z4788 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z5430 u27 27) u91 91),Z1816,Z1816⟩,⟨(R u117 Z2786 117),Z6821,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3787,(R (R Z7750 u30 30) u46 46),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R (R Z7764 u30 30) u46 46),(R u1 Z11 1)⟩,⟨Z873,(R Z4795 u78 78),Z873,Z873⟩,⟨(R u4 Z1827 4),(R (R (R Z5449 u27 27) u91 91) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4046 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1095,Z4920,Z1095,Z1095⟩,⟨(R u112 Z2073 112),(R Z5693 u102 102),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2941 121),(R Z7027 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5063,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2279 112),(R (R Z6098 u64 64) u128 128),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7234 u46 46),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4572,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5249 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2660,(R Z6546 u30 30),Z2660,Z2660⟩,⟨Z3585,Z7459,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R Z7813 u46 46),(R u65 Z31 65)⟩,⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨(R u68 Z1863 68),(R (R Z5476 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z6897 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z251,Z4103,Z251,Z251⟩,⟨Z1124,Z4950,Z1124,Z1124⟩,⟨(R Z2158 u46 46),Z5738,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2977 121),Z7073,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,(R (R Z4352 u27 27) u91 91),Z464,Z464⟩,⟨(R Z1310 u30 30),(R (R Z5098 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6194 u30 30),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨Z707,Z4676,Z707,Z707⟩,⟨Z1599,Z5303,Z1599,Z1599⟩,⟨(R u124 Z2706 124),(R (R Z6650 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3647,(R Z7497 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z4854 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1946 u46 46),(R Z5530 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2897,Z6926,Z2897,Z2897⟩⟩,⟨⟨Z328,Z4166,Z328,Z328⟩,⟨Z1158,Z4977,Z1158,Z1158⟩,⟨Z2183,Z5802,Z2183,Z2183⟩,⟨(R u124 Z3087 124),(R Z7141 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z545 u91 91),Z4397,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1338,Z5146,Z1338,Z1338⟩,⟨(R u112 Z2498 112),Z6314,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩,⟨⟨(R u111 Z738 111),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u65 Z1692 65),Z5363,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),Z6725,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3696,(R Z7639 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3994 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4892 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u111 Z2012 111),(R Z5653 u102 102),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2922 57),Z6973,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5020,Z1182,Z1182⟩,⟨(R u111 Z2232 111),(R Z5990 u30 30),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7184 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4506 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z5202,Z1481,Z1481⟩,⟨Z2599,Z6422,Z2599,Z2599⟩,⟨Z3495,(R (R Z7422 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z766 32),(R Z4758 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1763 u102 102),Z5411,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2757 53),(R Z6783 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3737,(R (R Z7681 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,Z7780,(R u1 Z15 1)⟩,⟨Z885,(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),Z885,Z885⟩,⟨(R u4 Z1834 4),(R (R Z5454 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R Z6859 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4058,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1101 u30 30),(R Z4925 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5701 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),Z7038,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4314 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R (R Z5073 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6114,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R Z3259 u128 128),(R (R Z7253 u30 30) u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4585,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),Z5259,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3594,Z7469,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7821,Z35⟩,⟨Z956,(R Z4825 u78 78),Z956,Z956⟩,⟨(R u53 Z1874 53),(R (R Z5494 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2865,Z6905,Z2865,Z2865⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4122,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1128,(R (R Z4955 u27 27) u91 91),Z1128,Z1128⟩,⟨(R Z2162 u46 46),Z5748,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4356 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1315,Z5105,Z1315,Z1315⟩,⟨(R u111 Z2445 111),Z6234,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨Z713,Z4690,Z713,Z713⟩,⟨(R Z1603 u96 96),(R (R Z5321 u27 27) u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7518 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3974 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z4859 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,Z5538,Z1977,Z1977⟩,⟨(R Z2906 u128 128),Z6934,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z333,Z4186,Z333,Z333⟩,⟨Z1164,(R Z4993 u102 102),Z1164,Z1164⟩,⟨Z2188,Z5813,Z2188,Z2188⟩,⟨(R u124 Z3094 124),(R Z7154 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4406,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),Z5153,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3454,(R Z7373 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u111 Z744 111),(R Z4741 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1703 65),Z5372,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2744 117),(R Z6744 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3713,(R Z7646 u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4008 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R Z4897 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2023 111),(R Z5659 u102 102),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6991 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1197 32),Z5028,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z7192 u30 30),(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z590 68),Z4520,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R (R Z5216 u27 27) u91 91),Z1495,Z1495⟩,⟨Z2608,(R (R Z6448 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3527,(R (R Z7433 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u112 Z793 112),(R Z4766 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1787,(R (R Z5420 u27 27) u91 91),Z1787,Z1787⟩,⟨(R u53 Z2761 53),(R Z6789 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3756,(R Z7688 u30 30),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R (R Z7790 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z895,(R (R (R Z4807 u27 27) u78 78) u91 91),Z895,Z895⟩,⟨(R u68 Z1848 68),(R (R Z5462 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R Z6870 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,(R Z4074 u102 102),Z225,Z225⟩,⟨Z1110,(R (R Z4937 u27 27) u91 91),Z1110,Z1110⟩,⟨(R u121 Z2117 121),Z5711,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2953 57),Z7053,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4326 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5084,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6146,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3331,(R (R Z7264 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z657,Z4598,Z657,Z657⟩,⟨(R u32 Z1562 32),Z5267,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2692 u60 60),(R (R Z6598 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3614,(R Z7475 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R Z7833 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4843 u78 78) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z5499 u27 27) u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R Z2881 u64 64),Z6911,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z301,Z4134,Z301,Z301⟩,⟨Z1137,(R (R Z4962 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2169,Z5759,Z2169,Z2169⟩,⟨(R u57 Z3011 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4365 u27 27) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1325,(R Z5129 u102 102),Z1325,Z1325⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6278 u46 46),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3386,(R (R Z7306 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨(R u32 Z1614 32),Z5339,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2728 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,(R Z7542 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3984 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z4866 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u47 47),Z5545,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2910 u128 128),Z6940,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4196 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R Z5001 u102 102),Z1172,Z1172⟩,⟨(R Z2215 u47 47),Z5862,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4473 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5182,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3467,(R (R Z7391 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u111 Z749 111),(R Z4747 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1724,Z5384,Z1724,Z1724⟩,⟨(R u117 Z2749 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3722,(R Z7656 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4012 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4905,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2034,(R Z5666 u102 102),Z2034,Z2034⟩,⟨(R u121 Z2933 121),Z7004,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4273,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1215,Z5046,Z1215,Z1215⟩,⟨(R Z2264 u48 48),(R (R Z6028 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3206 u128 128),Z7196,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z602,Z4549,Z602,Z602⟩,⟨Z1499,Z5224,Z1499,Z1499⟩,⟨Z2613,(R (R Z6489 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3534,(R Z7445 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1813,(R (R Z5426 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u117 Z2781 117),(R Z6814 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3780,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7799 u46 46),(R u65 Z25 65)⟩,⟨Z911,(R (R (R Z4812 u27 27) u78 78) u91 91),Z911,Z911⟩,⟨(R u68 Z1857 68),(R (R Z5469 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2836 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z243,Z4084,Z243,Z243⟩,⟨Z1116,Z4943,Z1116,Z1116⟩,⟨(R Z2131 u109 109),Z5719,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7064 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z452,(R (R Z4336 u27 27) u91 91),Z452,Z452⟩,⟨(R Z1282 u91 91),(R (R Z5092 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R Z6168 u64 64) u128 128),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3341,(R (R Z7286 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4616,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1573,Z5283,Z1573,Z1573⟩,⟨Z2699,(R (R Z6628 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3635,(R Z7484 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4848 u78 78) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R Z5521 u102 102),Z1928,Z1928⟩,⟨(R Z2885 u64 64),Z6920,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z310,Z4149,Z310,Z310⟩,⟨Z1153,Z4969,Z1153,Z1153⟩,⟨Z2178,Z5781,Z2178,Z2178⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7128 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4373 u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6298,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3417,(R Z7349 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z734,Z4718,Z734,Z734⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5358 u102 102),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6712 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3689,(R (R Z7587 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2007,Z5557,Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4220,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,Z5012,Z1178,Z1178⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7178 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4490 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1473 u61 61),Z5189,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2582,Z6378,Z2582,Z2582⟩,⟨Z3488,Z7402,Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R (R Z4753 u27 27) u78 78) u91 91),Z758,Z758⟩,⟨Z1736,Z5389,Z1736,Z1736⟩,⟨Z2753,Z6772,Z2753,Z2753⟩,⟨Z3729,(R Z7669 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4028 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4911,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2056 u48 48),(R Z5671 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2937 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4291,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5053,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2269 112),Z6050,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R u45 Z609 45),Z4554,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1544,Z5233,Z1544,Z1544⟩,⟨Z2639,(R (R Z6530 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3563,Z7453,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z4789 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R (R Z5443 u27 27) u91 91) u102 102),Z1817,Z1817⟩,⟨(R u117 Z2788 117),(R Z6825 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3789,(R (R Z7755 u30 30) u46 46),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z877,(R Z4797 u78 78),Z877,Z877⟩,⟨(R u4 Z1828 4),(R (R (R Z5450 u27 27) u91 91) u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z6851,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4047 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1097 u30 30),Z4921,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u112 Z2076 112),(R Z5696 u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2942 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4309,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5064,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z6100 u64 64) u128 128),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7237 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4573,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1551 u78 78),(R Z5253 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2661,(R Z6550 u30 30),Z2661,Z2661⟩,⟨Z3586,(R (R Z7460 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z924,(R Z4820 u78 78),Z924,Z924⟩,⟨(R u68 Z1864 68),(R (R Z5477 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4114,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,Z4951,Z1125,Z1125⟩,⟨(R Z2159 u46 46),Z5739,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2978 121),Z7074,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z466,(R (R Z4353 u27 27) u91 91),Z466,Z466⟩,⟨(R Z1311 u30 30),(R (R Z5100 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z6214,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3357,(R Z7297 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z708,Z4677,Z708,Z708⟩,⟨(R (R Z1600 u91 91) u96 96),Z5308,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2709 124),(R (R Z6652 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3651,Z7503,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z4855 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),(R Z5531 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2898,Z6927,Z2898,Z2898⟩⟩,⟨⟨Z329,Z4170,Z329,Z329⟩,⟨Z1160,Z4978,Z1160,Z1160⟩,⟨Z2184,Z5803,Z2184,Z2184⟩,⟨(R u124 Z3088 124),(R (R Z7144 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨Z1339,Z5147,Z1339,Z1339⟩,⟨(R (R u112 Z2506 112) u128 128),Z6322,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3428,Z7365,Z3428,Z3428⟩⟩,⟨⟨Z739,(R Z4737 u78 78),Z739,Z739⟩,⟨(R u65 Z1694 65),Z5364,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),(R Z6727 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3707,(R (R Z7642 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4001 u78 78) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4893 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,(R Z5654 u102 102),Z2013,Z2013⟩,⟨(R u57 Z2926 57),(R Z6978 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4250,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1184 32),Z5024,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2233 111),Z5994,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R Z7187 u64 64) u128 128),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4510 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1484,Z5207,Z1484,Z1484⟩,⟨Z2601,Z6426,Z2601,Z2601⟩,⟨Z3501,(R Z7424 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u32 Z770 32),(R Z4759 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1764 u102 102),Z5414,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2758 53),Z6784,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,(R Z7683 u46 46),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R Z7783 u46 46),(R u1 Z16 1)⟩,⟨Z888,(R (R (R Z4802 u27 27) u78 78) u91 91),Z888,Z888⟩,⟨(R u4 Z1836 4),(R (R Z5455 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4062 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1102 u30 30),Z4927,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z5704 u102 102),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2946,Z7048,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4321 u27 27) u91 91) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5077,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6130 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3317,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u109 109),Z4586,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1556 32),Z5262,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2667,Z6570,Z2667,Z2667⟩,⟨Z3595,(R Z7470 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R Z7823 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4838 u78 78) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1877 53),(R (R Z5495 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2869,(R Z6907 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z281,Z4126,Z281,Z281⟩,⟨Z1129,(R (R Z4956 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2164,Z5749,Z2164,Z2164⟩,⟨(R u121 Z2982 121),Z7087,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4361 u27 27) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨(R u111 Z2447 111),(R Z6254 u30 30),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3380,Z7301,Z3380,Z3380⟩⟩,⟨⟨Z716,Z4692,Z716,Z716⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5323 u27 27) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2724 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R (R Z7527 u30 30) u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3976 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R Z4862 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z5540,Z1984,Z1984⟩,⟨(R Z2907 u128 128),(R Z6936 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z334,Z4187,Z334,Z334⟩,⟨Z1165,(R Z4996 u102 102),Z1165,Z1165⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u124 Z3098 124),(R Z7159 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4414,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),Z5156,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3455,(R Z7379 u46 46),Z3455,Z3455⟩⟩,⟨⟨Z745,(R Z4742 u78 78),Z745,Z745⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3718,(R (R Z7648 u30 30) u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4009 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R Z4899 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2026,(R Z5661 u102 102),Z2026,Z2026⟩,⟨(R u121 Z2930 121),(R Z6992 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4265 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),Z5042,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,(R Z6014 u46 46),Z2242,Z2242⟩,⟨Z3203,Z7193,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z592 68),Z4530,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,(R (R Z5218 u27 27) u91 91),Z1496,Z1496⟩,⟨Z2609,(R Z6454 u30 30),Z2609,Z2609⟩,⟨Z3530,(R Z7440 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4767 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1789,(R (R Z5421 u27 27) u91 91),Z1789,Z1789⟩,⟨(R u53 Z2762 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3763,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7792 u46 46),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z4808 u27 27) u78 78) u91 91),Z897,Z897⟩,⟨(R u68 Z1851 68),(R (R Z5463 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2833 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,(R Z4076 u102 102),Z228,Z228⟩,⟨Z1113,Z4938,Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z5713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2954 57),(R Z7058 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,(R (R Z4328 u27 27) u91 91),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6150,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3333,(R Z7274 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z663,Z4602,Z663,Z663⟩,⟨(R u32 Z1563 32),Z5273,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2693,(R (R Z6600 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3615,(R (R Z7478 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4844 u78 78) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5504 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2882,(R Z6913 u46 46),Z2882,Z2882⟩⟩,⟨⟨Z302,(R Z4141 u102 102),Z302,Z302⟩,⟨Z1141,(R (R Z4964 u27 27) u91 91),Z1141,Z1141⟩,⟨Z2171,Z5760,Z2171,Z2171⟩,⟨(R u57 Z3013 57),(R Z7108 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R (R Z4366 u27 27) u91 91),Z493,Z493⟩,⟨Z1326,(R Z5133 u102 102),Z1326,Z1326⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6280 u46 46),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3390,(R Z7328 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R Z729 u47 47),Z4706,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1623 32),(R Z5352 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2729 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3985 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4867 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2003 u47 47),Z5550,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2911 u128 128),Z6941,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4198,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,Z5002,Z1175,Z1175⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u124 Z3102 124),(R (R Z7172 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4474 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5185,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2573,(R Z6362 u30 30),Z2573,Z2573⟩,⟨Z3469,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u111 Z750 111),(R Z4749 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1726,Z5385,Z1726,Z1726⟩,⟨(R u117 Z2750 117),Z6764,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3725,(R (R Z7659 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4016 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R Z4906 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2042,(R Z5667 u102 102),Z2042,Z2042⟩,⟨(R u121 Z2934 121),(R Z7005 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4274,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1218,Z5047,Z1218,Z1218⟩,⟨(R Z2266 u60 60),Z6034,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3207 u128 128),Z7197,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 Z603 45),Z4550,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1531,Z5225,Z1531,Z1531⟩,⟨Z2623,(R (R Z6490 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3536,(R Z7447 u30 30),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z840 65),(R Z4785 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z5427 u27 27) u91 91),Z1814,Z1814⟩,⟨(R u117 Z2783 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3782,(R (R Z7744 u30 30) u46 46),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7804 u46 46),(R u65 Z28 65)⟩,⟨Z913,(R (R Z4814 u78 78) u102 102),Z913,Z913⟩,⟨(R u68 Z1859 68),(R (R Z5471 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z248,Z4098,Z248,Z248⟩,⟨Z1119,Z4946,Z1119,Z1119⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7067 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z459,(R (R Z4346 u27 27) u91 91),Z459,Z459⟩,⟨Z1288,(R (R Z5093 u27 27) u91 91),Z1288,Z1288⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6170,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3351,(R Z7288 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4618,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1593,Z5284,Z1593,Z1593⟩,⟨(R u124 Z2700 124),Z6630,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3637,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z4849 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R Z5523 u102 102),Z1931,Z1931⟩,⟨Z2891,(R Z6922 u30 30),Z2891,Z2891⟩⟩,⟨⟨Z315,Z4150,Z315,Z315⟩,⟨Z1154,Z4970,Z1154,Z1154⟩,⟨Z2179,Z5782,Z2179,Z2179⟩,⟨(R u121 Z3036 121),(R (R Z7133 u30 30) u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,(R Z4374 u102 102),Z541,Z541⟩,⟨Z1331,Z5139,Z1331,Z1331⟩,⟨(R u112 Z2491 112),Z6301,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3420,(R Z7353 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u111 Z735 111),Z4730,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5359 u102 102),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2737 117),Z6714,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,(R Z7588 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4875 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2008 111),Z5558,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2918 57),(R Z6967 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4230,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5016,Z1179,Z1179⟩,⟨(R u111 Z2226 111),Z5970,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7179,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4494 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5192,Z1474,Z1474⟩,⟨Z2583,Z6382,Z2583,Z2583⟩,⟨Z3489,Z7409,Z3489,Z3489⟩⟩,⟨⟨Z760,(R Z4754 u78 78),Z760,Z760⟩,⟨(R Z1760 u102 102),Z5406,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2754 53),(R Z6775 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3732,(R (R Z7672 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4030 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1076,Z4916,Z1076,Z1076⟩,⟨Z2062,(R Z5675 u102 102),Z2062,Z2062⟩,⟨(R u121 Z2938 121),(R Z7018 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4294,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z5056,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u124 Z2271 124),Z6054,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7223 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z615 45),Z4566,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5234,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2649,(R (R Z6532 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3566,Z7455,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z4790 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R (R Z5444 u27 27) u91 91) u102 102),Z1818,Z1818⟩,⟨(R Z2805 u102 102),(R (R Z6828 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3791,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27830 ok27830)
